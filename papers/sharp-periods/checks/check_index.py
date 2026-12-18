"""Check the arithmetic of the operation tables in Lemma 4.5.

Run with Python 3.8+ and an optional path to the TeX manuscript. This
checks the written schedules. It does not certify the bound for W, the
length of an actual geometric loop, or coverage of the constructions.
"""

import argparse
import re
from pathlib import Path

ROW = re.compile(r"\\scrow\{([A-Z][a-z]*)\}\{([^{}]+)\}\{([0-9]+)\}")
TOKEN = re.compile(r"(?:([A-Z][a-z]*)|\[([A-Z][a-z]*)\])")
BEGIN, END = r"\begin{operations}", r"\end{operations}"
W = 2
FLOOR = 2 ** 20


def require(test, reason):
    if not test:
        raise ValueError(reason)


def table_rows(source):
    inside = False
    for line in source.splitlines():
        line = line.split("%")[0].strip()
        if line == BEGIN:
            require(not inside, "nested table")
            inside = True
        elif line == END:
            require(inside, "unmatched end")
            inside = False
        elif line.startswith(r"\scrow") or (inside and line):
            match = ROW.fullmatch(line)
            require(inside and match, "unexpected table syntax: " + line)
            name, terms, rank = match.groups()
            yield name, terms.split(), int(rank)
    require(not inside, "table left open")


def trace(rows):
    levels = {"W": W}
    previous = {}
    used = set()
    calls = loops = 0
    for name, tokens, stated in rows:
        require(name not in levels, "duplicate row " + name)
        require(0 < len(tokens) < FLOOR, "invalid sequence length")
        args = []
        for word in tokens:
            token = TOKEN.fullmatch(word)
            require(token, "malformed call " + word)
            body, loop = token.groups()
            callee = body or loop
            require(callee in levels, "unknown or forward call " + callee)
            used.add(callee)
            calls += 1
            loops += bool(loop)
            args.append((levels[callee] + bool(loop), callee, word))
        high, child, word = max(args, key=lambda arg: arg[0])
        rank = high + 1
        require(rank == stated, "{}: computed {}, printed {}".format(name, rank, stated))
        levels[name] = rank
        previous[name] = (child, word)
    # No forward calls. A unique unused row then implies that all rows
    # are reachable from it, including optional branches.
    require(set(levels) - used == {"Template"}, "missing or detached rows")
    top = levels["Template"]
    name, path, total = "Template", ["Template"], W
    while name != "W":
        name, word = previous[name]
        path.append(word)
        total += 1 + word.startswith("[")
    require(total == top == max(levels.values()), "path mismatch")
    return levels, path, calls, loops


def contents(source, rows):
    groups = {}
    form = re.compile(r"\\writes\{([A-Z][a-z]*)\}\{([^{}]+)\}")
    for line in source.splitlines():
        if not line.lstrip().startswith(r"\writes"):
            continue
        match = form.fullmatch(line.strip())
        require(match, "malformed writing list " + line)
        name, body = match.groups()
        require(name not in groups, "duplicate writing list " + name)
        count = []
        for batch in body.split(r"\ws"):
            items = [item.strip() for item in batch.split(",")]
            require(all(re.fullmatch("[a-zA-Z -]+", x) for x in items),
                    "missing or invalid item in " + name)
            count.append(len(items))
        groups[name] = count
    require(list(groups) == [row[0] for row in rows], "writing lists differ from rows")
    sizes = []
    for name, tokens, _ in rows:
        require("[W]" not in tokens, "unexpected iteration of W")
        require(tokens.count("W") == len(groups[name]), "W count changed for " + name)
        sizes.extend(groups[name])
    require(sizes and max(sizes) <= 9, "item bound exceeded")
    require(9 * 5 * (4 + 5 + 4 + 5) < 2 ** 19 and 2 * 2 ** 19 <= FLOOR,
            "stage bound exceeded")
    return len(sizes), sum(sizes), max(sizes)


def check(source):
    require(r"\texttt{W} has index $2$" in source, "W assignment changed")
    require(r"L_0(t)=2^{(t+1)^4}" in source, "L0 definition missing")
    require(r"L_{i+1}(t)=L_i^{\circ t}(t)" in source, "recursion missing")
    public = [int(x) for x in re.findall(r"K\(N\)=L_\{(\d+)\}\(2\^\{20\}\+N\)", source)]
    require(public == [64, 64], "public index differs in intro or lemma")
    claimed = re.findall(r"A_T\\le L_\{(\d+)\}\(2\^\{20\}\+N\)", source)
    rows = list(table_rows(source))
    levels, path, calls, loops = trace(rows)
    require(r"9\cdot5\cdot18<2^{19}" in source, "writing allowance changed")
    require(r"4+5+4+5=18" in source, "stage count changed")
    count = contents(source, rows)
    top = levels["Template"]
    require(claimed == [str(top)] and top <= 64, "lemma bound disagrees with table")
    require("intermediate index $" + str(top) + "$" in source, "intro index changed")
    length = len(path) - 1
    depth = sum(word.startswith("[") for word in path)
    require("{}+{}+{}={}".format(W, length, depth, top) in source,
            "path summary in lemma changed")
    return levels, path, calls, loops, count


def self_test():
    rows = [("First", ["W"], 3), ("Template", ["[First]", "W"], 5)]
    require(trace(iter(rows))[0]["Template"] == 5, "positive test failed")
    example = "\\writes{First}{digits, signs}\n\\writes{Template}{sum}"
    require(contents(example, rows) == (2, 3, 2), "contents test failed")
    for bad in (example.replace("sum", "sum,"),
                example.replace("sum", r"sum \ws index"),
                example.replace("digits", "x, " * 9 + "y")):
        try:
            contents(bad, rows)
        except ValueError:
            continue
        raise ValueError("incorrectly accepted " + bad)
    errors = [
        [("Template", [], 3)],
        [("Template", ["[[W]]"], 5)],
        [("Template", ["[W"], 4)],
        [("Template", ["[W]"], 3)],
        [("Template", ["Template"], 4)],
        list(reversed(rows)),
        [rows[0]] + rows,
        [rows[0], ("Template", ["W"], 3)],
    ]
    for bad in errors:
        try:
            trace(iter(bad))
        except ValueError:
            continue
        raise ValueError("incorrectly accepted " + repr(bad))


def default_source():
    here = Path(__file__).resolve().parent
    for base in (here, here.parent, Path.cwd()):
        for filename in ("paper.tex", "versions/final/main.tex", "main.tex"):
            file = base / filename
            if file.is_file():
                return file
    raise SystemExit("Specify the path to paper.tex or main.tex")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?")
    parser.add_argument("--all", action="store_true", help="list every computed index")
    args = parser.parse_args()
    file = args.source or default_source()
    self_test()
    levels, path, calls, loops, count = check(file.read_text(encoding="utf-8"))
    if args.all:
        for name, rank in levels.items():
            print("{:16} {}".format(name, rank))
    print("{} rows, {} calls including {} loops.".format(len(levels) - 1, calls, loops))
    print("{} W calls, {} listed items, maximum {} items per W.".format(*count))
    print("One longest path (brackets add one iteration level)")
    print(" -> ".join(path))
    print("W = {}, Template = {} <= 64.".format(W, levels["Template"]))
    print("Checked the printed index arithmetic and list counts only.")


if __name__ == "__main__":
    main()
