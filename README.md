# Collatz Explicit Positive Density `E127` (M1 Smooth-Ramp White Bridge)

Archived proof patch, Lean 4 modules, deterministic rational constants, C++17 pre-verification (`120,000,000` samples, `0` failures), axiom audit, and 24-thread **Nanoda + Lean** dual-kernel receipts lowering the explicit triple-exponential tower bound in `AxiomMath/CollatzPositiveDensity` from `E_tow = 163` (`135` local) down to **`E_tow = 127`**:

- **Strict dominance:** `1 / 2^2^2^163 < 1 / 2^2^2^135 < 1 / 2^2^2^127` (`collatzDensity_lt_e127`)
- **Author:** Wangchaohong Ke (`kewangchaohong@gmail.com`, ORCID [`0009-0005-2875-719X`](https://orcid.org/0009-0005-2875-719X))
- **Upstream base:** `AxiomMath/CollatzPositiveDensity` (`c2e1f71e5ac8f54292d633cda70d23853c4e2c42`); local commits `979c26c` (M1 proof, dual-kernel verified) + `6328541` (docstring-only cleanup on `S02Amix.lean`, `MxBootDominate.lean`, and `PhEndpointDensityLe.lean`, re-built & re-audited)
- **Immutable trust anchors:** `Challenge/Basic.lean`, `Comparator/comparator.json`, and `lakefile.toml` are **0 bytes diff** relative to upstream `c2e1f71`
- **Axioms (9 / 9 main theorems):** Strictly `[propext, Classical.choice, Quot.sound]` — zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms in all proof and `Solution/` modules (5 `sorry` placeholders exist only in the standalone challenge stub `Challenge/E127.lean`, mirroring upstream `Challenge/Basic.lean`)
- **License:** Apache-2.0

## Key Technical Summary

- **M1 recursive smooth-ramp white bridge (`δ = 1/80`):** `C3RampPhi.lean`, `C3M1Cost.lean`, `C3M1Bridge.lean` + 39 kernel-checked data modules (`458,752` node points, `4,423,680` row points, 14 Lipschitz constants, zero `native_decide`)
- **Stage & mixing parameters:** `G_gap = 16384`, `stage_d = 7`, `stageRate = 178767/10^6`, `Aexp .b = 5/2`, `amix .b = 9/4 > 2` (cleanly split into `amix_lt_two_o`, `amix_lt_three`, `two_lt_amix_b`)
- **Seed & histogram convergence:** `cap_denom = 75`, `d_wd = 59`, `H_hist = 199`, `N_* = 7353`, `q_*` = 38-digit integer, `(800 + 317 q_*) / (200 · 2^127) = 0.926119`

See [`docs/E127_PARAMETER_LEDGER.md`](docs/E127_PARAMETER_LEDGER.md) for the full `E163 / E135 / E127` comparison.

## Repository Structure

- `docs/E127_PARAMETER_LEDGER.md` — Full parameter & module comparison ledger
- `patch/0001-e127-m1-smooth-ramp-full.diff` — Complete diff from `b85933d` (`E135`) to `6328541` (`E127`)
- `patch/0002-docstring-cleanup.diff` — Docstring-only diff (`979c26c..6328541`) after the dual-kernel runs
- `patch/e127-human-readable-no-hex-tables.diff` — Review diff excluding the two hex node tables (`C3M1DataNodeTabA/B.lean`)
- `lean/` — Key Lean 4 modules, `Challenge/`, `Solution/`, `Comparator/`, `verify_e127_axioms.lean`, plus the 3 `C3H17` baseline files needed for self-contained constant verification
- `scripts/` — Relative-path Python & C++17 verification scripts (`round52_e127_constants.py --check`, `round52_m1_verify.cpp`, `round52_m1_bridge_tables.py`, `round52_emit_lean_tables.py`)
- `receipts/` — `immutable_anchor_diff.txt`, `axioms_audit.txt`, `hygiene_audit.txt`, `numerical_verify_receipt.txt`, `git_commit_stat.txt`, and 24-thread **Nanoda + Lean** comparator logs (`comparator_e127_24.log`, `comparator_basic_24.log`, both `Your solution is okay!`)
- `SHA256SUMS.txt` — Full repository SHA-256 manifest

## Independent Verification

```bash
sha256sum -c SHA256SUMS.txt
g++ -O3 -std=c++17 -pthread scripts/round52_m1_verify.cpp -o /tmp/round52_m1_verify && /tmp/round52_m1_verify
python3 scripts/round52_e127_constants.py --check
```
