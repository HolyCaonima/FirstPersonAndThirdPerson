"""Run the same checks from any directory on Windows, Linux or macOS."""

import os
from pathlib import Path
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]


def main():
    # An already-open terminal may predate the installation of elan.
    if not shutil.which("lake"):
        elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
        os.environ["PATH"] = str(elan / "bin") + os.pathsep + os.environ.get("PATH", "")
    lake = shutil.which("lake")
    if not lake:
        sys.exit("Install elan first: https://lean-lang.org/install/")

    for command in (
        [lake, "build"],
        [lake, "env", "lean", "-DwarningAsError=true", "scripts/Audit.lean"],
        [lake, "env", "leanchecker", "-v", "Perspective"],
        [sys.executable, "-m", "unittest", "discover", "-s", "scripts", "-v"],
    ):
        print(">", " ".join(command), flush=True)
        result = subprocess.run(command, cwd=ROOT)
        if result.returncode:
            sys.exit(result.returncode)


if __name__ == "__main__":
    main()
