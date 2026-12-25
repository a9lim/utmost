#!/usr/bin/env python3
"""Collect the docket's certificates into one file and one table.

    assemble.py

Reads the certificate files under `decidability/docket4x2/` in the order
below (a machine keeps the first certificate found for it), and writes

  decidability/data/4x2-certs-docket.txt   the certificates, each after a
                                           comment with how it was made
  decidability/data/4x2-docket-sample.tsv  the 141 machines: route, options

Routes: `search-120s` (the default search with 120 s), `menu` (one labelling
of the probe's menu), `ladder` (windows of up to three cells, run lengths),
`cyclers` (the closed set built from the machine's cyclers by
`autocycler.py` or completed by `fixset.py`, then the ladder), `built` (sides
or a labelling chosen from an analysis of the machine), `open`.
"""
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data")
SOURCES = [
    ("search-120s", "triage/slow120.certs"),
    ("menu", "menu/stuck.certs"),
    ("menu", "menu/slow.certs"),
    ("ladder", "menu/rest1.certs"),
    ("ladder", "menu/rest2.certs"),
    ("cyclers", "menu/rest3.certs"),
    ("cyclers", "menu/rest4.certs"),
    ("built", "built.certs"),
]
NAMES = {
    "0,1/4,2/4,3/4,1/4,5/4,6/4,7/4,5": "q3", "0,1/3,2/3,1/3,4/3,5/3,4": "q2",
    "0,1/5,2/5,3/5,4/5,1/5,6/5,7/5,8/5,9/5,6": "q4", "0,1/2,1/3,1/4,1/2,1": "z3",
    "0,1/2,1/3,1/2,1": "z2", "0,1/2,1/3,1/4,1/5,1/2,1": "z4",
}


def short(how):
    how = re.sub(r"^# cargo run --release --example docket -- \S+ ?", "", how)
    how = re.sub(r" ?--(quiet|conflicts \d+|first \d+)", "", how)
    for table, name in NAMES.items():
        how = how.replace(table, name)
    return how.strip() or "(default closed set, no labelling)"


def main():
    sample = [l.split("\t")[0] for l in open(os.path.join(DATA, "4x2-core-sample4000-no-certificate.tsv"))][1:]
    why = {l.split("\t")[0]: l.split("\t")[1] for l in open(os.path.join(DATA, "4x2-core-sample4000-no-certificate.tsv"))}
    found = {}
    for route, rel in SOURCES:
        path = os.path.join(HERE, rel)
        if not os.path.exists(path):
            continue
        how = ""
        for line in open(path):
            line = line.rstrip("\n")
            if line.startswith("#"):
                how = line
                continue
            spec = line.split("\t")[0]
            if spec and spec not in found:
                if route != "built" and "--regrow" in how:
                    route = "cyclers"
                found[spec] = (route, how, line)
            how = ""
    with open(os.path.join(DATA, "4x2-certs-docket.txt"), "w") as out:
        out.write(
            "# Certificates for machines of the (4, 2) core that `utmost rank` at 30 s gave none,\n"
            "# from the sample of 4,000 of 4x2-core-sample4000-no-certificate.tsv (2026-12-25).\n"
            "# One machine a line, in the format of `utmost rank --certs-out`; read with `--certs`\n"
            "# (every line is checked again as it is read). The comment before a line is the\n"
            "# command that made it; lines with none came from `utmost rank 4 2 --time-limit 120`.\n"
            "# decidability/targets/4x2-docket.md has the account.\n")
        for spec in sample:
            if spec in found:
                route, how, line = found[spec]
                if how:
                    out.write(how + "\n")
                out.write(line + "\n")
    with open(os.path.join(DATA, "4x2-docket-sample.tsv"), "w") as out:
        out.write("machine\tat_30s\troute\thow\n")
        for spec in sample:
            if spec in found:
                route, how, _ = found[spec]
                out.write("%s\t%s\t%s\t%s\n" % (spec, why[spec], route, short(how) if how else "utmost rank --time-limit 120"))
            else:
                out.write("%s\t%s\topen\t\n" % (spec, why[spec]))
    routes = {}
    for spec in sample:
        r = found[spec][0] if spec in found else "open"
        routes[r] = routes.get(r, 0) + 1
    print(routes, sum(routes.values()))


if __name__ == "__main__":
    main()
