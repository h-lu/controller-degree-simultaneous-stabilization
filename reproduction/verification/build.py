"""Compile the supplied sources offline. The TeX engine runs without shell escape."""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "paper"


def run(args, dest, env, name):
    with (dest / name).open("wb") as log:
        job = subprocess.run(args, cwd=dest, env=env, stdout=log, stderr=subprocess.STDOUT)
    if job.returncode:
        print((dest / name).read_text(errors="replace")[-2400:])
        raise SystemExit("TeX did not complete.")


def build(draft):
    dest = ROOT / "work" / "build"
    dest.mkdir(parents=True, exist_ok=True)
    for source in sorted(SOURCE.glob("*.tex")):
        shutil.copyfile(source, dest / source.name)
    env = os.environ.copy()
    env.update(TMPDIR=str(dest), SOURCE_DATE_EPOCH="1797948000", FORCE_SOURCE_DATE="1")
    engine = ["pdflatex"]
    options = ["-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
               "-file-line-error"]
    fmt = subprocess.run(["kpsewhich", "pdflatex.fmt"], cwd=dest, env=env,
                         stdout=subprocess.PIPE, text=True).stdout.strip()
    if not fmt or (dest / "pdflatex.fmt").is_file():
        if not (dest / "pdflatex.fmt").is_file():
            run(["pdftex", "-ini", "-etex", *options, "-jobname=pdflatex",
                 "pdflatex.ini"], dest, env, "init.out")
        engine = ["pdftex", "-progname=pdflatex", "-fmt=./pdflatex.fmt"]
    for index in range(1, 3 if draft else 5):
        run([*engine, *options, "main.tex"], dest, env, f"pass{index}.txt")
    log = (dest / "main.log").read_text(errors="replace")
    diagnostic = r"Warning|(?:^|\s)warning\b|Overfull|Underfull|^!|Missing character|duplicate ignored"
    problems = [s for s in log.splitlines() if re.search(diagnostic, s)]
    print(next(s for s in log.splitlines() if s.startswith("Output written")))
    print("Log flags", len(problems))
    for s in problems[:30]:
        print(s)
    if not draft:
        if problems:
            raise SystemExit("Review TeX diagnostics before issuing the PDF.")
        shutil.copyfile(dest / "main.pdf", ROOT / "Controller-Degree.pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draft", action="store_true", help="two passes in work/build only")
    build(parser.parse_args().draft)
