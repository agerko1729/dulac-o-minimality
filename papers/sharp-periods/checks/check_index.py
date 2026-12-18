"""Check the arithmetic of the operation tables in Lemma 4.5.

Run with Python 3.8+ and an optional path to the TeX manuscript. This
checks the written schedules. It does not certify the bound for W, the
length of an actual geometric loop, or coverage of the constructions.
"""

import argparse
import re
from pathlib import Path

from period_bounds import INDEX, FLOOR, formula

ROW = re.compile(r"\\scrow\{([A-Z][a-z]*)\}\{([^{}]+)\}\{([0-9]+)\}")
TOKEN = re.compile(r"(?:([A-Z][a-z]*)|\[([A-Z][a-z]*)\])")
BEGIN, END = r"\begin{operations}", r"\end{operations}"
W = 2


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


def iterations(source, rows):
    """Match each bracket to exactly one earlier producer in Appendix B."""
    lists = {}
    group = re.compile(r"\\ranges\{([A-Z][a-z]*)\}\{(.+)\}")
    pattern = re.compile(
        r"\\stepbound\{(\d+)\}\{(\d+)\}\{([A-Z][a-z]*)\}\{([^{}]+)\}"
    )
    for line in source.splitlines():
        line = line.split("%")[0].strip()
        if not line.startswith(r"\ranges"):
            continue
        match = group.fullmatch(line)
        require(match, "malformed iteration list: " + line)
        name, body = match.groups()
        require(name not in lists, "duplicate iteration list: " + name)
        lists[name] = []
        for item in body.split(r"\quad"):
            match = pattern.fullmatch(item.strip())
            require(match, "invalid bound for " + name)
            a, b, child, label = match.groups()
            a, b = int(a), int(b)
            require(0 < a < b and label.strip(), "no earlier producer: " + name)
            lists[name].append((a, b, child, label))
    loop_rows = [n for n, xs, _ in rows if any(x.startswith("[") for x in xs)]
    require(list(lists) == loop_rows, "iteration lists disagree with table rows")
    for name, xs, _ in rows:
        specs = lists.get(name, [])
        expected = [(i, x[1:-1]) for i, x in enumerate(xs, 1) if x.startswith("[")]
        require(expected == [(b, child) for a, b, child, label in specs],
                "wrong bracket position or body in " + name)
        for a, b, child, label in specs:
            require(xs[a-1] in {"W", "Prepare", "Refine", "Cover"},
                    "unexpected producer in " + name)
    return lists


def pairs(rows):
    """Second calculation, independent of printed indices and paths."""
    counts = {"W": (0, 1)}
    height = {"W": 0}
    for name, terms, _ in rows:
        h = c = m = 0
        for word in terms:
            if word.startswith("["):
                depth = counts[word[1:-1]][0] + 1
                times, extra = 2, 0
            else:
                depth, times = counts[word]
                extra = height[word]
            h = max(h, depth)
            c += times
            m = max(m, extra)
        require(len(terms) <= 9 and m + 1 <= 5, "fixed sequence grew in " + name)
        require(c <= 2 * 9 ** 5 < FLOOR, "composition count too large")
        counts[name], height[name] = (h, c), m + 1
    return counts


def check(source):
    require(r"\texttt{W} has index $2$" in source, "W assignment changed")
    require(r"L_0(t)=2^{(t+1)^4}" in source, "L0 definition missing")
    require(r"L_{i+1}(t)=L_i^{\circ t}(t)" in source, "recursion missing")
    public = [int(x) for x in re.findall(r"K\(N\)=L_\{(\d+)\}\(2\^\{20\}\+N\)", source)]
    require(FLOOR == 2 ** 20 and INDEX == 24 and public == [INDEX, INDEX],
            "calculator and manuscript must give L_24(2^20+N)")
    require(formula(2, 1, 0, 0)[0] == "L[24](1048578)", "calculator formula changed")
    require(r"A_T=N+2+s(T) \ \le\ K(N)=" in source, "lemma cost bound missing")
    rows = list(table_rows(source))
    levels, path, calls, loops = trace(rows)
    require(r"9\cdot5\cdot18<2^{19}" in source, "writing allowance changed")
    require(r"4+5+4+5=18" in source, "stage count changed")
    count = contents(source, rows)
    top = levels["Template"]
    require(top == INDEX, "lemma bound disagrees with table")
    lists = iterations(source, rows)
    require(loops == sum(map(len, lists.values())) == 47, "iteration count changed")
    require(len(rows) == 54 and calls == 254 and count == (139, 360, 9),
            "review the schedule totals")
    p = pairs(rows)
    require(p["Template"] == (9, 99) and max(x[0] for x in p.values()) == 9 and
            max(x[1] for x in p.values()) == 99, "second calculation changed")
    cols = ["Pair", "Diagram", "Assemble", "Template"]
    require("&" + "&".join(r"\textsf{" + x + "}" for x in cols) in source,
            "pair table headings changed")
    lines = {s.strip() for s in source.splitlines()}
    for k, key in enumerate("hc"):
        line = key + "&" + "&".join(str(p[n][k]) for n in cols)
        require(line in lines or line + r"\\" in lines,
                "wrong pair table entries")
    require(14 + p["Template"][0] + 1 <= INDEX and p["Template"][1] <= FLOOR
            and r"L_{23}^{\circ99}(t)\le L_{24}(t)" in source, "margin check failed")
    length = len(path) - 1
    depth = sum(word.startswith("[") for word in path)
    require("{}+{}+{}={}".format(W, length, depth, top) in source,
            "path summary in lemma changed")
    return levels, path, calls, loops, count, p, lists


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
    sample = [("First", ["W"], 3), ("Template", ["W", "[First]"], 5)]
    record = r"\ranges{Template}{\stepbound{1}{2}{First}{list}}"
    require(iterations(record, sample)["Template"] == [(1, 2, "First", "list")],
            "failed to read iteration")
    require(pairs(sample)["Template"] == (1, 3), "failed to count fixed compositions")
    for bad in ("", record.replace("{1}", "{2}"), record.replace("{First}", "{Other}"),
                record.replace("{list}", "{}"), record + "\n" + record):
        try:
            iterations(bad, sample)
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


def test_mutations(text):
    """Try one error at a time in a source that already passed check()."""
    trials = 0

    def reject(a, b, s):
        nonlocal trials
        try:
            check(text[:a] + s + text[b:])
        except ValueError:
            trials += 1
            return
        raise AssertionError("accepted replacement of %s with %s" % (text[a:b], s))

    for row in re.finditer(r"^\\scrow\{\w+\}\{([^{}]+)\}\{(\d+)\}", text, re.M):
        reject(*row.span(2), str(int(row[2]) - 1))
        for token in re.finditer(r"\[(\w+)\]", row[1]):
            reject(row.start(1)+token.start(), row.start(1)+token.end(), token[1])
    for entry in re.finditer(r"\\stepbound\{(\d+)\}\{(\d+)\}", text):
        reject(*entry.span(1), entry[2])
    for row in re.finditer(r"^\\writes\{\w+\}\{([^{}]+)\}", text, re.M):
        parts = row[1].split(r"\ws")
        for i, group in enumerate(parts):
            items = group.split(",")
            for j in range(len(items)):
                shorter = parts[:]
                shorter[i] = ",".join(items[:j] + items[j+1:])
                reject(*row.span(1), r"\ws".join(shorter))
    for hit in re.finditer(r"K\(N\)=L_\{(24)\}", text):
        reject(*hit.span(1), "25")
    for line in re.finditer(r"^ *[hc](?:&\d+){4}", text, re.M):
        for num in re.finditer(r"\d+", line[0]):
            reject(line.start()+num.start(), line.start()+num.end(), str(1+int(num[0])))
    require(trials == 54 + 47 + 47 + 360 + 2 + 8, "mutation tests missed an entry")
    print("All %d deliberate errors rejected." % trials)


def default_source():
    here = Path(__file__).resolve().parent
    for base in (here, here.parent, Path.cwd()):
        for filename in ("paper.tex", "versions/final/main.tex", "main.tex"):
            file = base / filename
            if file.is_file():
                return file
    local = here.parent.parent / "output/arxiv-effective-periods/main.tex"
    if local.is_file():
        return local
    raise SystemExit("Specify the path to paper.tex or main.tex")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?")
    parser.add_argument("--all", action="store_true", help="list every computed index")
    parser.add_argument("--test-mutations", action="store_true",
                        help="test the checker on individually altered entries")
    args = parser.parse_args()
    file = args.source or default_source()
    self_test()
    source = file.read_text(encoding="utf-8")
    levels, path, calls, loops, count, p, lists = check(source)
    if args.test_mutations:
        test_mutations(source)
    if args.all:
        print("Procedure        Index   Depth    Count")
        for name, rank in levels.items():
            print("{:16} {:5} {:7} {:8}".format(name, rank, *p[name]))
        print("Earlier call -> loop (positions numbered from one)")
        for name, bounds in lists.items():
            for a, b, child, label in bounds:
                print("{} {} -> {} [{}] {}".format(name, a, b, child, label))
    print("{} rows, {} calls including {} loops.".format(len(levels) - 1, calls, loops))
    print("{} W calls, {} listed items, maximum {} items per W.".format(*count))
    print("One longest path (brackets add one iteration level)")
    print(" -> ".join(path))
    print("W = {}, Template = {}, calculator index = {}.".format(W, levels["Template"], INDEX))
    print("Second count (nested loops, compositions) =", p["Template"])
    print("Checked arithmetic, list counts and bracket references. Semantic coverage requires proof.")


if __name__ == "__main__":
    main()
