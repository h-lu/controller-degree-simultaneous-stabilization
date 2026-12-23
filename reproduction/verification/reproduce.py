"""Run the offline checks in a fresh copy of the reproduction archive."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PDF = ROOT / "Controller-Degree.pdf"


def digest():
    return sha256(PDF.read_bytes()).hexdigest() if PDF.is_file() else None


def run(script):
    print(f"\n[{script}]", flush=True)
    subprocess.run([sys.executable, "-B", str(HERE / script)], check=True, cwd=ROOT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--same-pdf", action="store_true",
                        help="require a byte match with the PDF present before the build")
    args = parser.parse_args()
    original = digest()
    if args.same_pdf and original is None:
        raise SystemExit("A reference PDF is required for --same-pdf.")
    print("Controller degree at the boundary of simultaneous stabilization")
    print("Offline reproduction. Finite checks and document tests only.")
    run("exact.py")
    run("identities.py")
    run("build.py")
    run("artifact.py")
    print("\n[Ghostscript]", flush=True)
    subprocess.run(["gs", "-q", "-dNOPAUSE", "-dBATCH", "-dSAFER", "-dPDFSTOPONERROR",
                    "-sDEVICE=nullpage", str(PDF)], check=True, cwd=ROOT)
    print("All pages interpreted without a PDF error.")
    if original is not None:
        same = original == digest()
        print("Byte match with the reference PDF:", "yes" if same else "no")
        if args.same_pdf and not same:
            raise SystemExit("PDF differs from reference. Check the TeX distribution and fonts.")
    print("All requested checks completed.")


if __name__ == "__main__":
    main()
