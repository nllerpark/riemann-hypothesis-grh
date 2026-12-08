# Repository metadata for author review

| Field | Finalized value |
|---|---|
| Repository name | `riemann-hypothesis-grh` |
| About | Riemann Hypothesis (RH) and Dirichlet GRH — Park Junhu’s structural reconstruction using mathematical machinery developed during the Yang–Mills mass gap investigation. 175-page proof with independently kernel-verified Lean 4 formalization. |
| Release title | RH & GRH — Mathematical Reconstruction and Formal Verification \| v1.1.0 |
| Review package | `v1.1.0-rc.2` |
| Homepage, relative to the repository | [General manuscript (175 pp. PDF)](manuscript/main.pdf) |
| Search topics | `riemann-hypothesis`, `rh`, `generalized-riemann-hypothesis`, `grh`, `dirichlet-l-functions`, `analytic-number-theory`, `theta-correspondence`, `arithmetic-geometry`, `lean4`, `formal-verification` |
| Visibility | Keep **private** until explicit author approval and rights clearance ([RIGHTS.md](RIGHTS.md)). |

After explicit author approval and creation of a clean **private** destination (do not reuse the legacy staging repository), the following commands apply the descriptive metadata without changing repository visibility:

```bash
repo=nllerpark/riemann-hypothesis-grh
gh repo edit "$repo" \
  --description 'Riemann Hypothesis (RH) and Dirichlet GRH — Park Junhu’s structural reconstruction using mathematical machinery developed during the Yang–Mills mass gap investigation. 175-page proof with independently kernel-verified Lean 4 formalization.' \
  --homepage "https://github.com/$repo/blob/main/manuscript/main.pdf" \
  --add-topic riemann-hypothesis,rh,generalized-riemann-hypothesis,grh,dirichlet-l-functions,analytic-number-theory,theta-correspondence,arithmetic-geometry,lean4,formal-verification
```
