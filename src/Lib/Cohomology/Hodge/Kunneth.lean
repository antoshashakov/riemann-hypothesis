import Lib.Cohomology.Hodge.DepthVanishing
import Lib.Cohomology.LerayHirsch

/-!
# Künneth formula: Hodge classes on X × X are sums of external products

The Künneth formula for Hodge cohomology `New.Variety.HodgeH`, in the weak form that the fixed-point
formula needs: cross products span.

* `New.Variety.kunneth`: over a field of characteristic 0, if `X` has an atlas, every class on
  `X × X` is a sum of cross products of classes on `X`.

Hodge cohomology is an Ext group in functors on pairs `(A, M)`, where `M` is a finite free
`A`-module (`New.Variety.HodgeTest`). It is taken from `(A, M) ↦ ℤ[X(A ⊕ M)]` to the exterior
algebra `(A, M) ↦ ⋀ M` (`New.Variety.hodgeCoeff`).

The proof first treats a product of two represented functors through the Leray–Hirsch map. It then
passes to the general case by dévissage in each factor.

Notions from other files:
* `CategoryTheory.Functor.mulPairing`: For a functor Φ to k-algebras with underlying functor F to
  abelian groups, the pairing F ⊗ F → F given by multiplication.
* `New.Variety.exteriorAlg`: The functor sending a pair (A, M) to the exterior algebra ⋀_A M, as a
  k-algebra.
* `New.Variety.lerayHirsch`: For an exact functor Φ and classes θ_i in Ext^{d_i}(ΦG, F), the map
  w ↦ Σ θ_i∘Φ(w_i) from finitely supported families in total Ext(S, G) to total Ext(ΦS, F).
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.abTensor`: The pointwise tensor product over ℤ of two functors from C to abelian
  groups, as a bifunctor.
* `New.Variety.H`, `New.Variety.TotalH`: The group Ext^n(N, F) in functors to abelian groups, and
  the direct sum of these groups over n.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

namespace New.Variety

open CategoryTheory MonoidalCategory TensorProduct Abelian Function Finsupp AddSubmonoid Module
  Basis Algebra.TensorProduct CommAlgCat CartesianMonoidalCategory TotalH Ext Comparison
  IsCohomEquiv Eqv Finset

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
/-- Künneth: over a field `k` of characteristic `0`, if `X` has an atlas of dimension `d`
(`HasAtlas`: it yields a subfunctor that is locally all of `X` and is built from charts represented
on `HodgeTest k`), every class `z` in `HodgeH` of degree `n` on `X × X` is a finite sum of cross
products `x × y` of Hodge classes on `X` of degrees `a` and `b` with `b + a = n`. The cross product
is the cup product `cup` for the multiplication of exterior algebras, pulled back along
`ℤ[X × X] → ℤ[X] ⊗ ℤ[X]` (`New.Variety.freeAb.prod`). -/
lemma kunneth {k : Type} [Field k] [CharZero k] {X : CommAlg k ⥤ Type 1} {d n : ℕ}
    [hX : HasAtlas d X] (z : HodgeH (freeAb.obj (X ⊗ X)) n) :
    z ∈ AddSubmonoid.closure
      {w : HodgeH (freeAb.obj (X ⊗ X)) n |
        ∃ (a b : ℕ) (e : b + a = n), ∃ (x : HodgeH (freeAb.obj X) a) (y : HodgeH (freeAb.obj X) b),
          w = HodgeH.map (freeAb.prod X X) (cup (exteriorAlg (k := k)).mulPairing x y e :)} := by
  classical
  -- Replace `X` by a dense subfunctor `U` built from charts (`HasAtlas`), and use Leray–Hirsch
  -- in one factor and then in the other.
  obtain ⟨V, h, t⟩ := hX.exists_isCharting
  have hU := hasZariskiDescent_hodgeCoeff (h.whisker (HodgeTest.sqZeroExt (k := k)))
  have u {P} (hP : IsClosedClass P) (h : ∀ c : HodgeTest k, P (freeAb (reprBy c))) :
      P (freeAb (V.whisker (HodgeTest.sqZeroExt (k := k))).toFunctor) :=
    t _ (hP.comap (restrictAlong _)) fun b _ ↦
      hP.freeAb_of_bijective _ b.exists_univPoint.choose_spec.2 (h _)
  refine (mem_map_iff_mem
    (((hU.preimage (fst ..)).inf (hU.preimage (snd ..))).isCohomEquiv n).1).1
    ((DirectSum.of_eq_same ..).subst ((((of_isIso (freeAb.map (NatIso.ofComponents fun _ ↦
    (Equiv.Set.prod ..).toIso).1 ≫ freeAb.prod (V.whisker _).toFunctor _)
    ).bijective_pullbackAlong.comp
    (u (isClosedClass_isLerayHirschBasis (Φ := abTensor _) (θ := fun i : Σ n,
    ofVectorSpaceIndex k (H _ _ n) ↦ H.push _ exteriorAlg.mulPairing _ (i.2.1.mapExactFunctor
    (abTensor.flip _)))) fun c ↦ ?_)).2.forall (p := (· n ∈ _))).2 (·.induction_linear (by simp)
    (by simp_all [add_mem]) fun i y ↦ ((hU.isCohomEquiv _).2 i.2.1).elim fun _ e ↦ ?_) _))
  -- U × c: the basis of H(U) is exchanged for a basis b of the forms on c
  · let b := (ofVectorSpace k _).smulTower c.formBasis
    refine (bijective_iff_of_comm_sq (·.induction_linear (by simp [↓map_zero])
      (by simp_all [↓map_add]) fun _ r ↦ ?_) (curryAddEquiv.trans
      (mapRange.addEquiv (b.repr.symm.toAddEquiv.trans (.trans (.symm .ulift) (sectionEquiv
      hodgeCoeff _))))).bijective (u (isClosedClass_isLerayHirschBasis (Φ := abTensor.flip _)
      (θ := fun j ↦ mk₀ ((abTensor _).map ((homReprEquiv c hodgeCoeff).symm ⟨b j⟩) ≫
      exteriorAlg.mulPairing))) fun c' ↦ ?_)).1 (Finsupp.domLCongr (.prodComm ..) ≪≫ₗ
      curryLinearEquiv k ≪≫ₗ
      mapRange.linearEquiv (DFinsupp.basis fun _ ↦ ofVectorSpace ..).repr.symm).bijective
    · simp [DFinsupp.basis]
      conv_rhs => rw [lerayHirsch_single, TotalH.smul_eq_comp, map_comp_assoc, map_homClass,
        ← homClass_comp]
      conv_lhs => erw [lerayHirsch_single, map_homClass, (mk₀_bijective ..).1
        ((push_homReprEquiv_symm (CoeffAction.act r).asHom ..).symm.trans (mk₀_comp_mk₀ ..)),
        toTotalH, ← of_comp_homClass, ← map_of,
        ← TotalH.comp_assoc_of_sq (naturality (abTensor.flip.map _) _), ← homClass_comp]
      congr 2
      exact abTensor_hom_ext fun _ _ _ ↦
        congrArg _ ((mul_smul_comm r ..).trans (smul_mul_assoc ..).symm)
    -- c' × c: the product is affine, and its forms are the tensor product
    · let z : (reprBy c' ⊗ reprBy c) ⟨c'.baseAlg ⊗ c.baseAlg, _ ⊕ₗ _⟩ :=
        (⟨ofHom includeLeft, semilinearOfBasis _ ((Pi.single · 1) ∘ .inl)⟩,
          ⟨ofHom includeRight, semilinearOfBasis _ ((Pi.single · 1) ∘ .inr)⟩)
      let s {c I} g (ε : I → ℤˣ) := ((HodgeTest.formBasis.reindex g).groupSMul
        ε).repr.symm.toAddEquiv.trans (.trans (.symm .ulift) (sectionEquiv (@hodgeCoeff k _) c))
      refine' ((of_isIso (freeAb.map (isoOfAppBijective (pointMap z) fun B ↦
        (bijective_iff_existsUnique _).2
        fun fg ↦ (existsUnique_tensor_desc fg.1.down.1 fg.2.down.1).elim fun _ ab _ ↦ by
        refine' ⟨⟨_, semilinearOfBasis _ (Sum.rec _ _)⟩, congr((⟨$(HodgeTest.hom_ext ab.1 _)⟩,
          ⟨$(HodgeTest.hom_ext ab.2 _)⟩)), _⟩ <;> try exact fun _ ↦
          (congrArg _ (semilinearOfBasis_single ..)).trans (semilinearOfBasis_single ..)
        rintro _ ⟨⟩; exact congr(⟨$(HodgeTest.hom_ext (by tauto)
          (by rintro (_ | _) <;> exact .symm ((semilinearOfBasis_single ..).trans (congrArg _
          (semilinearOfBasis_single ..)))))⟩)).1 ≫ freeAb.prod ..)
        ).bijective_pullbackAlong.of_comp_iff' _).1
        ((bijective_iff_of_comm_sq (curryAddEquiv.surjective.forall.2 (·.induction_linear
        (by simp [↓map_zero]) (by simp_all [↓map_add, -mapRange.addEquiv_apply]) _))
        (mapRange.addEquiv (s 1 1)).bijective (s sumEquiv.1 (Function.uncurry _)).bijective).1
        ((equivFinsuppOfBasisRight b).symm ≪≫ₗ (c.formBasis.repr.restrictScalars _).lTensor _ ≪≫ₗ
        finsuppTensorFinsupp ..).bijective)
      swap
      · rintro ⟨⟨_, _⟩, _⟩ _
        simp [s, b, lerayHirsch_single, groupSMul]
        conv_lhs => erw [map_homClass, pullbackAlong_pullbackAlong, ← homClass_comp]
        refine congrArg _ ((Equiv.eq_symm_apply _).2 (congr(exteriorAlg.mulPairing _
          ($(add_zero _) ⊗ₜ $(add_zero _))).trans
          (congrArg _ (?_ : exteriorMap z.1.1.2 _ * exteriorMap z.2.1.2 _ = _))))
        erw [exteriorMap_smul, exteriorMap_smul, smul_mul_smul,
          exteriorMap_formBasis _ (.sumLexInl ..) (semilinearOfBasis_single _ _),
          exteriorMap_formBasis _ (.sumLexInr ..) (semilinearOfBasis_single _ _),
          ExteriorAlgebra.basis_mul_of_disjoint (I := Lex _) _ ⟨_, rfl⟩ ⟨_, rfl⟩
            (disjoint_map_inl_map_inr ..)]
        simp [z]; rfl
  -- U × U: every class is a sum of products of classes that extend to X
  · apply y.induction_on .. <;> simp_all [add_mem, lerayHirsch_single, comp_of, DirectSum.of_apply,
      dite_mem, (hU.isCohomEquiv _).2.forall]
    rintro _ _ rfl
    exact e ▸ ⟨_, subset_closure ⟨i.1, by tauto⟩, (H.map_comp ..).symm.trans
      ((cup_map (h := freeAb.hom_ext) ..).trans (congrArg _ (comp_assoc_of_third_deg_zero ..)))⟩

end New.Variety
