# Erdős Problem 351 — strongly complete polynomial images

Unconditional classical formalization (port + instances), Palomar-style
package. **Not novel mathematics, not conditional.**

Theorems (exact formal-conjectures statements, main `9c07ad10`):
- `Erdos351.erdos_351` — all non-constant `P : ℚ[X]`, positive leading coeff
- `Erdos351.erdos_351.variants.X` — `HasCompleteImage X`
- `Erdos351.erdos_351.variants.X_sq` — `HasCompleteImage (X ^ 2)`

Lean proof by Opus 4.7 / GPT-5.5 Pro / Pawan Sasanka Ammanamanchi
(upstream Shashi456/erdos-formalizations, Apache-2.0), ported in
`Solution/Port.lean` (plby/lean-proofs `src/latest`, v4.33.0).
No Palomar entry for 351 in the full scan of 2026-12-11 (2,580 entries).
Palomar submission is Sven's click.

Supplementary (not an fc variant / not a registry row):
`erdos_351.variants.negative_leadingCoeff` and the exact sign
classification `hasCompleteImage_iff` (`P = 0` or positive leading
coefficient), exposed from the ported impossibility proof. Classical
formalization/port only; Apache-2.0 upstream attribution unchanged.

## License

Apache License 2.0 — see `LICENSE`. Attribution and license scope
for copied/ported material: see `NOTICE.md`.
