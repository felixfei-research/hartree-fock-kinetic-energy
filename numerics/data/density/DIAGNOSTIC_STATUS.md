# Interpretation of the density-response outputs

The `TW_FCI`, `TW_HF`, `same_density_excess`, and `density_relaxation` fields
are the finite-basis quantities used in the paper. Their three-grid comparison
and the independent density trace/kinetic checks are reported in the supplement.
They are numerical quadratures, not rigorous continuum error enclosures.

The following raw fields are **rejected exploratory diagnostics**, retained for
audit and not accepted as converged physical results:

- `relative_fisher`
- `weizsaecker_linear`
- `relative_fisher_identity_defect`
- `finite_basis_HF_Euler_defect`
- `three_term_sum_with_Euler_defect`

The sampled HF orbital has small negative tails after fixing its positive
central phase. Nodes invalidate an unqualified positive-density relative-Fisher
calculation. The relative-Fisher integral also varies substantially with the
grid; dropping low-density points does not control its singular weights.
Projected finite-basis stationarity cannot replace the continuum Euler equation.
The main paper therefore uses only the stable two-term Weizsaecker decomposition.

`minus_HF_effective_potential_delta_n` is a well-defined finite AO matrix
expectation. It is not, on its own, a validated component of the continuum
three-term identity for the approximate nodal orbital.
