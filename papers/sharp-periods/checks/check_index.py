"""Check the arithmetic of the operation tables in Lemma 4.5.

Run with Python 3.8+ and an optional path to the TeX manuscript. This
checks the written schedules. It does not certify the bound for W, the
length of an actual geometric loop, or coverage of the constructions.
"""

import argparse
import re
from pathlib import Path

from period_bounds import INDEX, FLOOR, FIXED_ITERATES, formula

ROW = re.compile(r"\\scrow\{([A-Z][a-z]*)\}\{([^{}]+)\}\{([0-9]+)\}")
TOKEN = re.compile(r"(?:([A-Z][a-z]*)|\[([A-Z][a-z]*)\])")
BEGIN, END = r"\begin{operations}", r"\end{operations}"
UNIT = 4096
DIRECT = {'W', 'Sign', 'Heights', 'Mesh', 'Alter', 'Types', 'Tables'}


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
    levels = {}
    used = set()
    calls = brackets = choices = 0
    for name, tokens, stated in rows:
        require(name not in levels, "duplicate row " + name)
        require(tokens, "empty sequence")
        total = 0
        if name in DIRECT:
            require(tokens == ["direct"], "invalid direct row " + name)
            total = 1
        else:
            for word in tokens:
                if "/" in word:
                    require((name, word) == ("Template", "Pair/Diagram"),
                            "unknown alternatives " + word)
                    choices += 1
                costs = []
                for part in word.split("/"):
                    token = TOKEN.fullmatch(part)
                    require(token, "malformed call " + part)
                    body, batch = token.groups()
                    child = body or batch
                    require(child in levels, "unknown or forward call " + child)
                    used.add(child)
                    calls += 1
                    brackets += bool(batch)
                    costs.append(levels[child] + bool(batch))
                total += max(costs)
        require(total == stated, "{}: computed {}, printed {}".format(name, total, stated))
        levels[name] = total
    require(DIRECT <= set(levels) and choices == 1, "missing bound or choice")
    require(set(levels) - used == {"Template"}, "missing or detached rows")
    return levels, calls, brackets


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
    require(list(groups) == [n for n, xs, _ in rows if 'W' in xs], "writing lists differ from rows")
    sizes = []
    for name, tokens, _ in rows:
        require("[W]" not in tokens, "unexpected iteration of W")
        require(tokens.count("W") == len(groups.get(name, [])), "W count changed for " + name)
        sizes.extend(groups.get(name, []))
    require(sizes and max(sizes) <= 9, "item bound exceeded")
    require(9 * 5 * (4 + 5 + 4 + 5) * 4 < UNIT,
            "stage bound exceeded")
    return len(sizes), sum(sizes), max(sizes)


def iterations(source, rows):
    """Match each bracket to exactly one earlier producer in Appendix C."""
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
            require(xs[a-1] in {"W", "Refine", "Cover"},
                    "unexpected producer in " + name)
    return lists


def check(source):
    for line in (
        r"L_0(t)=2^{(t+1)^4}", r"L_{i+1}(t)=L_i^{\circ t}(t)",
        r"A_T=N+2+s(T) \ \le\ K(N)=", r"4+5+4+5=18",
        r"9\cdot5\cdot18\cdot4=3240<4096",
        r"2+\max(55,83)+138+1=224",
        r"224\cdot4096=917504<2^{20}",
        r"A_T\le E^{\circ917504}(t)\le E^{\circ t}(t)=L_1(t)",
    ):
        require(line in source, "missing expression " + line)
    require(source.count(r"U=E^{\circ4096}") == 2, "unit changed")
    public = re.findall(r"K\(N\)=L_(\d+)\(2\^\{20\}\+N\)", source)
    require(FLOOR == 2**20 and INDEX == 1 and public == [str(INDEX)]*2,
            "calculator and manuscript must give L_1(2^20+N)")
    require(formula(2, 1, 0, 0)[0] == "L[1](1048578)", "calculator formula changed")
    require(formula(2, 1, 0, 0, elementary=True)[0] ==
            "iterate(L[0],917504,1048578)", "elementary bound changed")
    rows = list(table_rows(source))
    levels, calls, brackets = trace(rows)
    count = contents(source, rows)
    lists = iterations(source, rows)
    require(brackets == sum(map(len, lists.values())) == 19, "bracket count changed")
    require(len(rows) == 36 and calls == 140 and count == (72, 188, 9),
            "review the schedule totals")
    require([levels[c] for c in ("Pair","Diagram","Assemble","Template")] ==
            [55,83,138,224], "summary changed")
    require(levels["Template"] * UNIT == FIXED_ITERATES == 917504 < FLOOR,
            "total iterations changed")
    return levels, calls, brackets, count, lists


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
    for hit in re.finditer(r"K\(N\)=L_(1)", text):
        reject(*hit.span(1), "2")
    for word, wrong in [(r"Pair/Diagram", "Pair Diagram"), ("3240<4096", "3240<4095"),
                        ("917504<2", "917503<2"), (r"E^{\circ917504}", r"E^{\circ917503}")]:
        pos = text.index(word)
        reject(pos, pos + len(word), wrong)
    require(trials == 36 + 19 + 19 + 188 + 2 + 4, "mutation tests missed an entry")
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
    parser.add_argument("--all", action="store_true", help="list the unit count at every row")
    parser.add_argument("--test-mutations", action="store_true",
                        help="test the checker on individually altered entries")
    args = parser.parse_args()
    file = args.source or default_source()
    source = file.read_text(encoding="utf-8")
    levels, calls, brackets, count, lists = check(source)
    if args.test_mutations:
        test_mutations(source)
    if args.all:
        print("Procedure        Units")
        for name, units in levels.items():
            print("{:16} {:5}".format(name, units))
        print("Earlier call -> independent list (positions numbered from one)")
        for name, bounds in lists.items():
            for a, b, child, label in bounds:
                print("{} {} -> {} [{}] {}".format(name, a, b, child, label))
    print("{} rows, {} call sites counting both alternatives, {} independent lists."
          .format(len(levels), calls, brackets))
    print("{} W calls, {} listed items, maximum {} items per W.".format(*count))
    print("{} units of {} iterations = {} < {}. Hierarchy index {}."
          .format(levels["Template"], UNIT, FIXED_ITERATES, FLOOR, INDEX))
    print("Checked arithmetic, list counts and references. Coverage requires proof.")


if __name__ == "__main__":
    main()
