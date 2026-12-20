"""Build the pinned consumer, audit its claims and check the upstream finite bridge."""
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
def lake(*args, capture=False):
    return subprocess.run(["lake", *args], cwd=root, check=True, text=True,
                          encoding="utf-8", stdout=subprocess.PIPE if capture else None).stdout

lake("build")
overrides = root / ".lake/package-overrides.json"
paths = {}
if overrides.exists():
    paths = {p["name"]: Path(p["dir"]) for p in json.loads(overrides.read_text())["packages"]}
for p in json.loads((root / "lake-manifest.json").read_text())["packages"]:
    if p["name"] not in {"LeanKleinGordonDerivation", "C19Core"}:
        continue
    path = paths.get(p["name"], root / ".lake/packages" / p["name"])
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    if head != p["rev"]:
        raise SystemExit(f"Revision mismatch for {path}")
    if p["name"] == "LeanKleinGordonDerivation":
        kg = path
bridge = root / ".lake/CheckPeriodic.lean"
bridge.write_text((kg / "Bridge/KGBridge.lean").read_text(encoding="utf-8")
                  + "\n#print axioms KGBridge.periodic_variation\n", encoding="utf-8")
for file, expected in [("Audit.lean", 20), (str(bridge), 1)]:
    output = lake("env", "lean", file, capture=True)
    print(output)
    audits = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    if len(audits) != expected:
        raise SystemExit("Incomplete axiom audit")
    for names in audits:
        if set(re.split(r",\s*", names.strip())) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axioms {names}")
