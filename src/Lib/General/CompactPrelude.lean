import Lib.Base

/-!
# The environment of the compact edition, scoped

Sernau's compact edition (lsernau/grh-lean) proves many results in fewer lines under a global
environment that `Lib.Speed` only partly has. A file that says `open scoped Compact` (best as
`open scoped Compact in` before one proof, so that no statement changes) gets its remaining parts:
classical equality at priority 101, above the computing instances, and the `simp` lemmas that the
compact edition adds. No other file sees a change.
-/

scoped[Compact] attribute [instance low] Classical.propDecidable
scoped[Compact] attribute [instance 101] Classical.decEq
scoped[Compact] attribute [instance 20] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit
  FinEnum.decEq instDecidableEqFin instDecidableEqSigma Sigma.instDecidableEqSigma
  Subtype.instDecidableEq instDecidableEqEmpty Fintype.decidablePiFintype LinearOrder.toDecidableEq
  ZMod.decidableEq Matrix.decidableEq

scoped[Compact] attribute [simp] ZMod.natCast_self Finset.prod_mul_distrib Finset.sum_add_distrib
  MeasureTheory.integral_const_mul Matrix.mulVec_diagonal Matrix.mul_inv_rev
  MeasureTheory.integral_mul_const Ideal.map_span Complex.norm_exp Set.range_subset_iff
  Nat.factorial_ne_zero finrank_real_of_complex Subgroup.mem_subgroupOf Matrix.sub_mulVec
  Matrix.add_mulVec Matrix.blockTriangular_diagonal Matrix.mulVec_smul Matrix.smul_mulVec
  Module.finrank_pi_fintype Matrix.mulVec_add Pi.single_apply sub_eq_zero
  Subgroup.index_ne_zero_of_finite
scoped[Compact] attribute [simp↓ low] finsum_eq_sum_of_fintype
