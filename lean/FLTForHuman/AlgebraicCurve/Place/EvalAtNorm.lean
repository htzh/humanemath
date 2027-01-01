/-
The value of a norm on a fibre, and the descent of Riemann–Roch coefficients.

Two companion statements of the place dictionary.  The first is the
valuation-theoretic form of `ord (norm f) = ∑ inertiaDeg · ord f`: at a rational
place `v` of `F`, with every place of the fibre of `v` in `F'` rational and `f` a
unit at all of them, the value of the norm of `f` is the product of the values of
`f`, each raised to the ramification index of its place.  The second says that the
`K'`-coefficients of a Riemann–Roch element are themselves `K`-Riemann–Roch: if a
`K`-linearly independent family of `K'` multiplies a finitely supported family of
`F` into the `L`-space of the pushed-forward divisor, then every coefficient lies
in the `L`-space of the original divisor.

**The norm computation.**  Write `f = c` in the integral closure `A` of `v`'s
valuation subring in `F'`; integrality on the fibre is
`Place.exists_integralClosureAt_of_ord_fiber_nonneg`.  The two sides are compared in
the residue field of `v`, where `algebraMap_residueField_injective` makes it enough
to match the residues.  On the left, `residue (norm c)` is the norm of the image of
`c` in `A ⧸ conductorIdeal` (`residue_norm_eq_norm_mk`), a finite ring over the
residue field of `v`.  The conductor factors as the product of the fibre-centre
powers (`conductorIdeal_eq_prod_fiber`), the fibre ideals are pairwise coprime
(`isCoprime_fiberIdeal`), and multiplicativity of the norm over a coprime product
(`norm_mk_prod_fiberIdeal`) turns it into a product over the fibre.  At a rational
place of the fibre the centre power has residue ring of `K`-dimension the
ramification index (`finrank_fiberCenterPow`) and the image of `c` differs from a
constant by a nilpotent (`isNilpotent_mk_sub_algebraMap`), so its norm is that
constant to the ramification index (`norm_mk_fiberCenterPow`); the constant is
`w.evalAt` of `c` by `sub_algebraMap_evalAt_mem_fiberCenter`.  Composing the
residues gives `residue_norm_eq_prod_evalAt`, and `algebraMap_evalAt_coe` promotes
the `K`-residue computation to `v.evalAt`.

**The `L`-space descent** is the pin's two lines: the hypothesis is the pushed
divisor's order inequality at the lifted place, and
`Place.ord_sum_algebraMap_mul_le_ord_of_linearIndependent_of_constantFieldExtension`
bounds it below by `v.ord (g j)` for each `j`.

Statements from the `Theorems/` wrappers, proofs after the `P2M/Sol/S_` files of the
pinned FLT (`anthropics/fermats-last-theorem`, `aa2d8b3`).  The pin's `S_` files carry
a private engine (`conductorIdeal`, the fibre ideals and their norms); it stays
private here, exactly as the pin keeps it below its headline.

The third statement, `Divisor.evalFun_algebraMap_pushforward`, is a separate bookkeeping
identity of the same dictionary: the `evalFun` of a base-changed function on a divisor of
the extension is the `evalFun` of the function on the pushed-forward divisor, one fibre at
a time.  Its only helper is the exponent bookkeeping `zpow_finset_sum'`.

The fourth statement, `weilReciprocity_algebraMap`, is the same dictionary at the level of
the reciprocity law: for a finite separable constant extension `F' / F` with principal
divisors on both sides, Weil reciprocity for `F` transports the `evalFun` identity to `F'`.
Its statement takes `WeilReciprocity K F` as a **hypothesis** — the row is the
compatibility used to prove the general law, not the law itself — and its proof is the
chain pullback (`evalFun_pullback`), norm-vanishing on fibres
(`Place.ord_norm_eq_zero_of_forall_fiber`), pushforward (`Divisor.pushforward_div`) and the
base reciprocity.

spec-pin: Theorems/Thm_AlgebraicCurve_Place_evalAt_norm_eq_prod_fiber.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Place_evalAt_norm_eq_prod_fiber.lean   -- comparable copy
spec-pin: Theorems/Thm_AlgebraicCurve_mem_riemannRochSpace_of_sum_basis_smul_algebraMap_mem_mapDomain.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_mem_riemannRochSpace_of_sum_basis_smul_algebraMap_mem_mapDomain.lean   -- comparable copy
spec-pin: Theorems/Thm_AlgebraicCurve_Divisor_evalFun_algebraMap_pushforward.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Divisor_evalFun_algebraMap_pushforward.lean   -- comparable copy
spec-pin: Theorems/Thm_AlgebraicCurve_Divisor_evalFun_pullback.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_Divisor_evalFun_pullback.lean   -- comparable copy
spec-pin: Theorems/Thm_AlgebraicCurve_weilReciprocity_algebraMap.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_weilReciprocity_algebraMap.lean   -- comparable copy
-/
module

public import FLTForHuman.AlgebraicCurve.Defs.PushPull
public import FLTForHuman.AlgebraicCurve.Place.ConstantFieldExtension
public import FLTForHuman.AlgebraicCurve.Place.IntegralClosureAtFiber
public import FLTForHuman.AlgebraicCurve.Place.ConstantFieldExtensionRamification
public import FLTForHuman.AlgebraicCurve.Place.OrderArithmetic
public import FLTForHuman.RingTheory.Norm.Elementary
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve

open IsDedekindDomain WithZero IsLocalRing UniqueFactorizationMonoid

-- The pin's instance wall for the valuation-subring algebra (as in `P1/UnitFinite.lean`).
attribute [local instance 0] Place.valuationSubringAlgebra

namespace AlgebraicCurve

/-! ## The `K'`-coefficients of a Riemann–Roch element descend -/

/-- **The `K'`-coefficients of a Riemann–Roch element descend.** Statement from
`Theorems/Thm_AlgebraicCurve_mem_riemannRochSpace_of_sum_basis_smul_algebraMap_mem_mapDomain.lean`;
proof after the pin's `S_` file: the hypothesis is the order inequality at the
lifted place, and the non-cancellation node turns it into the inequality at `v`. -/
theorem mem_riemannRochSpace_of_sum_basis_smul_algebraMap_mem_mapDomain
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K'] [IsCurveOver K F] [IsCurveOver K' F']
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (lift : Place K F → Place K' F')
    (hlift_ord : ∀ (P : Place K F) (f : F), (lift P).ord (algebraMap F F' f) = P.ord f)
    (hlift_inj : Function.Injective lift)
    (D : Divisor K F) {ι : Type*} (B : ι → K') (hB : LinearIndependent K B)
    (g : ι →₀ F)
    (hmem : (∑ j ∈ g.support, algebraMap K' F' (B j) * algebraMap F F' (g j))
      ∈ LSpace (K := K') (Finsupp.mapDomain lift D)) :
    ∀ j, g j ∈ LSpace (K := K) D := by
  classical
  intro j₀
  rcases eq_or_ne (g j₀) 0 with hj0 | hj0
  · rw [hj0]; exact zero_mem _
  have hj0supp : j₀ ∈ g.support := Finsupp.mem_support_iff.mpr hj0
  have hgne : g ≠ 0 := fun h => hj0 (by rw [h]; rfl)
  refine mem_lSpace_iff_ord.mpr (Or.inr fun v => ?_)
  obtain ⟨hne, hle⟩ :=
    Place.ord_sum_algebraMap_mul_le_ord_of_linearIndependent_of_constantFieldExtension
      K F K' F' hfg hfg' hgen lift hlift_ord v B hB g hgne
  have hordSig : -(Finsupp.mapDomain lift D) (lift v) ≤
      (lift v).ord (∑ j ∈ g.support, algebraMap K' F' (B j) * algebraMap F F' (g j)) :=
    (mem_lSpace_iff_ord.mp hmem).resolve_left hne (lift v)
  rw [Finsupp.mapDomain_apply_of_injective hlift_inj] at hordSig
  exact hordSig.trans (hle j₀ hj0supp)

/-! ## The private engine: conductors, fibre ideals and their norms

The pin's `S_` file derives the norm formula through the conductor of `v` in the
integral closure of its valuation subring in `F'`; the block is private here, as the
pin keeps it below its headline. -/

section Engine

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [CharZero F]

namespace Place

variable (v : Place K F)

instance integralClosureAt_free : Module.Free v.toValuationSubring (integralClosureAt F' v) :=
  Module.free_of_finite_type_torsion_free'

abbrev conductorIdeal : Ideal (integralClosureAt F' v) :=
  (IsLocalRing.maximalIdeal v.toValuationSubring).map
    (algebraMap v.toValuationSubring (integralClosureAt F' v))

omit [Algebra K F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
  [CharZero F] in

theorem conductorIdeal_ne_top : conductorIdeal (F' := F') v ≠ ⊤ := by
  obtain ⟨Q, hQmax, hQover⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (R := v.toValuationSubring) (S := integralClosureAt F' v)
    (IsLocalRing.maximalIdeal v.toValuationSubring)
    (fun x hx => by
      rw [RingHom.mem_ker] at hx
      rw [show x = 0 from algebraMap_integralClosureAt_injective v (by rw [hx, map_zero])]
      exact zero_mem _)
  intro htop
  exact hQmax.ne_top (top_le_iff.mp (htop ▸ Ideal.map_le_iff_le_comap.mpr hQover.ge))

omit [Algebra K F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
  [CharZero F] in

theorem conductorIdeal_ne_bot : conductorIdeal (F' := F') v ≠ ⊥ := by
  intro h
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have hπmem : algebraMap v.toValuationSubring (integralClosureAt F' v) π
      ∈ conductorIdeal (F' := F') v :=
    Ideal.mem_map_of_mem _ (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)
  rw [h, Ideal.mem_bot] at hπmem
  exact hπ.ne_zero (algebraMap_integralClosureAt_injective v (by rw [hπmem, map_zero]))

instance conductorQuotientAlgebra :
    Algebra (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ conductorIdeal (F' := F') v) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map

omit [Algebra K F'] [IsScalarTower K F F'] [CharZero F] in

theorem residue_norm_eq_norm_mk (c : integralClosureAt F' v) :
    IsLocalRing.residue v.toValuationSubring
        (Algebra.norm v.toValuationSubring c)
      = Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
          (Ideal.Quotient.mk (conductorIdeal (F' := F') v) c) := by
  have key : algebraMap v.toValuationSubring
      (v.toValuationSubring ⧸ IsLocalRing.maximalIdeal v.toValuationSubring)
        (Algebra.norm v.toValuationSubring c)
      = Algebra.norm
          (v.toValuationSubring ⧸ IsLocalRing.maximalIdeal v.toValuationSubring)
          (Ideal.Quotient.mk (conductorIdeal (F' := F') v) c) := by
    have hequiv := Algebra.norm_eq_of_algEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (A := v.toValuationSubring)
        (integralClosureAt F' v) (IsLocalRing.maximalIdeal v.toValuationSubring))
      (Ideal.Quotient.mk (conductorIdeal (F' := F') v) c)
    rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk] at hequiv
    have hbase : algebraMap v.toValuationSubring
        (v.toValuationSubring ⧸ IsLocalRing.maximalIdeal v.toValuationSubring)
          (Algebra.norm v.toValuationSubring c)
          = Algebra.norm
              (v.toValuationSubring ⧸ IsLocalRing.maximalIdeal v.toValuationSubring)
              ((1 : v.toValuationSubring ⧸ IsLocalRing.maximalIdeal v.toValuationSubring)
                ⊗ₜ[v.toValuationSubring] c) := by
      rw [Algebra.norm_apply, Algebra.norm_apply, ← Algebra.baseChange_lmul,
        LinearMap.det_baseChange]
    exact hbase.trans hequiv
  exact key

end Place

/-! ### The fibre-centre power and its residue ring -/

namespace Place

variable {v : Place K F} {w : Place K F'}

abbrev fiberCenterPowerIdeal (hw : w.restrict F = v) : Ideal (integralClosureAt F' v) :=
  (fiberCenter F' v hw).asIdeal ^
    (fiberCenter F' v hw).asIdeal.ramificationIdx v.toValuationSubring

omit [CharZero F] in

theorem conductorIdeal_le_fiberCenterPow (hw : w.restrict F = v) :
    conductorIdeal (F' := F') v ≤ fiberCenterPowerIdeal hw := by
  classical
  let P := (fiberCenter F' v hw).asIdeal
  have hP : P.LiesOver (IsLocalRing.maximalIdeal v.toValuationSubring) :=
    fiberCenter_liesOver hw
  have hfac := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := integralClosureAt F' v) (S := v.toValuationSubring)
    (p := IsLocalRing.maximalIdeal v.toValuationSubring) (maximalIdeal_ne_bot v)
  have hmem : P ∈ (IsLocalRing.maximalIdeal v.toValuationSubring).primesOver
      (integralClosureAt F' v) := ⟨(fiberCenter F' v hw).isPrime, hP⟩
  have hmem_finset : P ∈ ((IsLocalRing.maximalIdeal v.toValuationSubring).primesOver
      (integralClosureAt F' v)).toFinset := by
    simpa using hmem
  change Ideal.map (algebraMap v.toValuationSubring (integralClosureAt F' v))
      (IsLocalRing.maximalIdeal v.toValuationSubring) ≤
      P ^ P.ramificationIdx v.toValuationSubring
  rw [hfac]
  rw [← Finset.mul_prod_erase _ (fun Q : Ideal (integralClosureAt F' v) =>
    Q ^ Q.ramificationIdx v.toValuationSubring) hmem_finset]
  exact Ideal.mul_le_left

omit [CharZero F] in

theorem fiberCenterPow_ne_top (hw : w.restrict F = v) : fiberCenterPowerIdeal hw ≠ ⊤ := by
  have hpos : 0 < (fiberCenter F' v hw).asIdeal.ramificationIdx v.toValuationSubring := by
    rw [← ramificationIndex_eq_ramificationIdx_fiberCenter' hw]
    exact w.ramificationIndex_pos
  intro htop
  refine ((fiberCenter F' v hw).isPrime.isMaximal (fiberCenter F' v hw).ne_bot).ne_top
    (top_le_iff.mp ?_)
  calc (⊤ : Ideal (integralClosureAt F' v)) = fiberCenterPowerIdeal hw := htop.symm
    _ ≤ (fiberCenter F' v hw).asIdeal ^ 1 := Ideal.pow_le_pow_right hpos
    _ = (fiberCenter F' v hw).asIdeal := pow_one _

instance fiberCenterPowerIdealQuotientAlgebra (hw : w.restrict F = v) :
    Algebra (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberCenterPowerIdeal hw) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_fiberCenterPow hw))

instance fiberCenterPowerIdealQuotientFinite (hw : w.restrict F = v) :
    Module.Finite (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberCenterPowerIdeal hw) := by
  have : IsScalarTower v.toValuationSubring
      (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberCenterPowerIdeal hw) := IsScalarTower.of_algebraMap_eq' rfl
  exact Module.Finite.of_restrictScalars_finite v.toValuationSubring
    (IsLocalRing.ResidueField v.toValuationSubring)
    (integralClosureAt F' v ⧸ fiberCenterPowerIdeal hw)

omit [CharZero F] in

theorem isNilpotent_mk_sub_algebraMap (hw : w.restrict F = v) {c : integralClosureAt F' v}
    {r : v.toValuationSubring}
    (hr : c - algebraMap v.toValuationSubring (integralClosureAt F' v) r
      ∈ (fiberCenter F' v hw).asIdeal) :
    IsNilpotent (Ideal.Quotient.mk (fiberCenterPowerIdeal hw) c
      - algebraMap (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ fiberCenterPowerIdeal hw)
          (IsLocalRing.residue v.toValuationSubring r)) := by
  have halg : algebraMap (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberCenterPowerIdeal hw) (IsLocalRing.residue v.toValuationSubring r)
        = Ideal.Quotient.mk (fiberCenterPowerIdeal hw)
            (algebraMap v.toValuationSubring (integralClosureAt F' v) r) := rfl
  rw [halg, ← map_sub]
  refine ⟨(fiberCenter F' v hw).asIdeal.ramificationIdx v.toValuationSubring, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hr _

omit [CharZero F] in

theorem norm_mk_fiberCenterPow (hw : w.restrict F = v) {c : integralClosureAt F' v}
    {r : v.toValuationSubring}
    (hr : c - algebraMap v.toValuationSubring (integralClosureAt F' v) r
      ∈ (fiberCenter F' v hw).asIdeal) :
    Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
        (Ideal.Quotient.mk (fiberCenterPowerIdeal hw) c)
      = IsLocalRing.residue v.toValuationSubring r
          ^ Module.finrank (IsLocalRing.ResidueField v.toValuationSubring)
              (integralClosureAt F' v ⧸ fiberCenterPowerIdeal hw) :=
  Algebra.norm_eq_pow_finrank_of_isNilpotent_sub_algebraMap
    (isNilpotent_mk_sub_algebraMap hw hr)

private lemma algebraMap_residue_quotient
    {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
    (P : Ideal B)
    (h : IsLocalRing.maximalIdeal A ≤ Ideal.comap (algebraMap A B) P) :
    letI : Algebra (IsLocalRing.ResidueField A) (B ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap h
    ∀ a : A, algebraMap (IsLocalRing.ResidueField A) (B ⧸ P)
        (IsLocalRing.residue A a) = Ideal.Quotient.mk P (algebraMap A B a) := by
  intro a
  rw [IsLocalRing.residue_def]
  rfl

private noncomputable def quotientMaxLinearEquiv
    {κ B R : Type*} [Field κ] [CommRing B] [CommRing R]
    [IsLocalRing R] [IsDomain R]
    (P : Ideal B) [P.IsMaximal] [P.IsPrime]
    [Algebra B R] [IsLocalization.AtPrime R P]
    [Algebra κ (B ⧸ P)]
    [Algebra κ (R ⧸ IsLocalRing.maximalIdeal R)]
    (hcomm : ∀ a : κ,
      (IsLocalization.AtPrime.equivQuotMaximalIdeal P R)
        (algebraMap κ (B ⧸ P) a) =
      algebraMap κ (R ⧸ IsLocalRing.maximalIdeal R) a) :
    (B ⧸ P) ≃ₗ[κ] (R ⧸ IsLocalRing.maximalIdeal R) := by
  classical
  let ee0 := IsLocalization.AtPrime.equivQuotMaximalIdeal P R
  let eeAlg : (B ⧸ P) ≃ₐ[κ] (R ⧸ IsLocalRing.maximalIdeal R) :=
    AlgEquiv.ofCommutes (R := κ) (e := ee0.toRingEquiv) fun r => hcomm r
  exact eeAlg.toLinearEquiv

private lemma quotientMaxFinrankEq
    {κ B R : Type*} [Field κ] [CommRing B] [CommRing R]
    [IsLocalRing R] [IsDomain R]
    (P : Ideal B) [P.IsMaximal] [P.IsPrime]
    [Algebra B R] [IsLocalization.AtPrime R P]
    [Algebra κ (B ⧸ P)]
    [Algebra κ (R ⧸ IsLocalRing.maximalIdeal R)]
    (hcomm : ∀ a : κ,
      (IsLocalization.AtPrime.equivQuotMaximalIdeal P R)
        (algebraMap κ (B ⧸ P) a) =
      algebraMap κ (R ⧸ IsLocalRing.maximalIdeal R) a) :
    Module.finrank κ (B ⧸ P) =
      Module.finrank κ (R ⧸ IsLocalRing.maximalIdeal R) :=
  (quotientMaxLinearEquiv P hcomm).finrank_eq

private lemma quotientMaxFinite
    {κ B R : Type*} [Field κ] [CommRing B] [CommRing R]
    [IsLocalRing R] [IsDomain R]
    (P : Ideal B) [P.IsMaximal] [P.IsPrime]
    [Algebra B R] [IsLocalization.AtPrime R P]
    [Algebra κ (B ⧸ P)]
    [Algebra κ (R ⧸ IsLocalRing.maximalIdeal R)]
    (hcomm : ∀ a : κ,
      (IsLocalization.AtPrime.equivQuotMaximalIdeal P R)
        (algebraMap κ (B ⧸ P) a) =
      algebraMap κ (R ⧸ IsLocalRing.maximalIdeal R) a)
    [Module.Finite κ (B ⧸ P)] :
    Module.Finite κ (R ⧸ IsLocalRing.maximalIdeal R) :=
  Module.Finite.equiv (quotientMaxLinearEquiv P hcomm)

private noncomputable def quotientPowLinearEquiv
    {κ B R : Type*} [Field κ] [CommRing B] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R]
    (P : Ideal B) [P.IsMaximal] [P.IsPrime]
    [Algebra B R] [IsLocalization.AtPrime R P] (e : ℕ)
    [Algebra κ (B ⧸ P ^ e)]
    [Algebra κ (R ⧸ IsLocalRing.maximalIdeal R ^ e)]
    (hcomm : ∀ a : κ,
      (IsLocalization.AtPrime.equivQuotMaximalIdealPow P R e)
        (algebraMap κ (B ⧸ P ^ e) a) =
      algebraMap κ (R ⧸ IsLocalRing.maximalIdeal R ^ e) a) :
    (B ⧸ P ^ e) ≃ₗ[κ] (R ⧸ IsLocalRing.maximalIdeal R ^ e) := by
  classical
  let ee0 := IsLocalization.AtPrime.equivQuotMaximalIdealPow P R e
  let eeAlg : (B ⧸ P ^ e) ≃ₐ[κ] (R ⧸ IsLocalRing.maximalIdeal R ^ e) :=
    AlgEquiv.ofCommutes (R := κ) (e := ee0.toRingEquiv) fun r => hcomm r
  exact eeAlg.toLinearEquiv

private lemma quotientPowFinrankEq
    {κ B R : Type*} [Field κ] [CommRing B] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R]
    (P : Ideal B) [P.IsMaximal] [P.IsPrime]
    [Algebra B R] [IsLocalization.AtPrime R P] (e : ℕ)
    [Algebra κ (B ⧸ P ^ e)]
    [Algebra κ (R ⧸ IsLocalRing.maximalIdeal R ^ e)]
    (hcomm : ∀ a : κ,
      (IsLocalization.AtPrime.equivQuotMaximalIdealPow P R e)
        (algebraMap κ (B ⧸ P ^ e) a) =
      algebraMap κ (R ⧸ IsLocalRing.maximalIdeal R ^ e) a) :
    Module.finrank κ (B ⧸ P ^ e) =
      Module.finrank κ (R ⧸ IsLocalRing.maximalIdeal R ^ e) :=
  (quotientPowLinearEquiv P e hcomm).finrank_eq

private lemma quotientPowFinite
    {κ B R : Type*} [Field κ] [CommRing B] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R]
    (P : Ideal B) [P.IsMaximal] [P.IsPrime]
    [Algebra B R] [IsLocalization.AtPrime R P] (e : ℕ)
    [Algebra κ (B ⧸ P ^ e)]
    [Algebra κ (R ⧸ IsLocalRing.maximalIdeal R ^ e)]
    (hcomm : ∀ a : κ,
      (IsLocalization.AtPrime.equivQuotMaximalIdealPow P R e)
        (algebraMap κ (B ⧸ P ^ e) a) =
      algebraMap κ (R ⧸ IsLocalRing.maximalIdeal R ^ e) a)
    [Module.Finite κ (B ⧸ P ^ e)] :
    Module.Finite κ (R ⧸ IsLocalRing.maximalIdeal R ^ e) :=
  Module.Finite.equiv (quotientPowLinearEquiv P e hcomm)

private lemma finrank_fiberCenterPow_aux
    {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    [IsLocalRing A] [IsDomain B] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    [FaithfulSMul A R] [IsLocalHom (algebraMap A R)]
    [Module.Finite A B]
    (P : Ideal B) [P.IsMaximal] [P.IsPrime]
    [IsLocalization.AtPrime R P] [P.LiesOver (IsLocalRing.maximalIdeal A)]
    (hpos : 0 < P.ramificationIdx A)
    (hI_ne : Ideal.map (algebraMap A R) (IsLocalRing.maximalIdeal A) ≠ ⊥)
    (hlen_eq : P.ramificationIdx A =
      (Module.length R (R ⧸ Ideal.map (algebraMap A R)
        (IsLocalRing.maximalIdeal A))).toNat)
    (hpiB : IsLocalRing.maximalIdeal A ≤
      Ideal.comap (algebraMap A B) (P ^ P.ramificationIdx A))
    (hinertia : P.inertiaDeg A = 1) :
    letI : Algebra (IsLocalRing.ResidueField A)
        (B ⧸ P ^ P.ramificationIdx A) :=
      Ideal.Quotient.algebraQuotientOfLEComap hpiB
    letI : Module (IsLocalRing.ResidueField A)
        (B ⧸ P ^ P.ramificationIdx A) := Algebra.toModule
    Module.finrank (IsLocalRing.ResidueField A)
      (B ⧸ P ^ P.ramificationIdx A) = P.ramificationIdx A := by
  classical
  let e : ℕ := P.ramificationIdx A
  let I : Ideal R := Ideal.map (algebraMap A R) (IsLocalRing.maximalIdeal A)
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal R
    (maximalIdeal_isPrincipal_of_isDedekindDomain R) I hI_ne
  have hn_eq : n = e := by
    have hlen : Module.length R (R ⧸ I) = n := by
      rw [hn]
      exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R n
    have hlen' : (Module.length R (R ⧸ I)).toNat = n := by
      rw [hlen]
      simp
    exact (hlen_eq.trans hlen').symm
  have hIpow : I = IsLocalRing.maximalIdeal R ^ e := by
    rw [← hn_eq]
    exact hn
  have hpi_le : IsLocalRing.maximalIdeal A ≤
      Ideal.comap (algebraMap A R) (IsLocalRing.maximalIdeal R ^ e) :=
    Ideal.map_le_iff_le_comap.mp (le_of_eq hIpow)
  have hpiB' : IsLocalRing.maximalIdeal A ≤
      Ideal.comap (algebraMap A B) (P ^ e) := by simpa [e] using hpiB
  let : Algebra (IsLocalRing.ResidueField A) (B ⧸ P ^ e) :=
    Ideal.Quotient.algebraQuotientOfLEComap hpiB'
  let : Module (IsLocalRing.ResidueField A) (B ⧸ P ^ e) := Algebra.toModule
  let Q := R ⧸ IsLocalRing.maximalIdeal R ^ e
  let : CommRing (R ⧸ IsLocalRing.maximalIdeal R ^ e) := inferInstance
  let : Algebra (IsLocalRing.ResidueField A) (R ⧸ IsLocalRing.maximalIdeal R ^ e) :=
    Ideal.Quotient.algebraQuotientOfLEComap hpi_le
  let : Module (IsLocalRing.ResidueField A) (R ⧸ IsLocalRing.maximalIdeal R ^ e) :=
    Algebra.toModule
  have hcomm : ∀ a : IsLocalRing.ResidueField A,
      (IsLocalization.AtPrime.equivQuotMaximalIdealPow P R e)
        (algebraMap (IsLocalRing.ResidueField A) (B ⧸ P ^ e) a) =
      algebraMap (IsLocalRing.ResidueField A)
        (R ⧸ IsLocalRing.maximalIdeal R ^ e) a := by
    intro a
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := A) a
    rw [algebraMap_residue_quotient (B := B) (P ^ e) hpiB' x]
    rw [algebraMap_residue_quotient (B := R)
      (IsLocalRing.maximalIdeal R ^ e) hpi_le x]
    rw [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk]
    rw [IsScalarTower.algebraMap_apply A B R]
  have hfin_equiv : Module.finrank (IsLocalRing.ResidueField A) (B ⧸ P ^ e) =
      Module.finrank (IsLocalRing.ResidueField A) Q :=
    quotientPowFinrankEq P e hcomm
  have hmap_le : Ideal.map (algebraMap A R) (IsLocalRing.maximalIdeal A) ≤
      IsLocalRing.maximalIdeal R := by
    rw [show Ideal.map (algebraMap A R) (IsLocalRing.maximalIdeal A) = I from rfl, hIpow]
    calc IsLocalRing.maximalIdeal R ^ e ≤ IsLocalRing.maximalIdeal R ^ 1 :=
          Ideal.pow_le_pow_right hpos
      _ = IsLocalRing.maximalIdeal R := pow_one _
  have hmapp : Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    exact (inferInstance : P.LiesOver (IsLocalRing.maximalIdeal A)).over.le
  have hpP_le : IsLocalRing.maximalIdeal A ≤
      Ideal.comap (algebraMap A B) P :=
    Ideal.map_le_iff_le_comap.mp hmapp
  let : Algebra (IsLocalRing.ResidueField A) (B ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap hpP_le
  have : IsScalarTower A (IsLocalRing.ResidueField A) (B ⧸ P) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hpi1 : IsLocalRing.maximalIdeal A ≤
      Ideal.comap (algebraMap A R) (IsLocalRing.maximalIdeal R) :=
    Ideal.map_le_iff_le_comap.mp hmap_le
  let : Algebra (IsLocalRing.ResidueField A) (R ⧸ IsLocalRing.maximalIdeal R) :=
    Ideal.Quotient.algebraQuotientOfLEComap hpi1
  have hcomm1 : ∀ a : IsLocalRing.ResidueField A,
      (IsLocalization.AtPrime.equivQuotMaximalIdeal P R)
        (algebraMap (IsLocalRing.ResidueField A) (B ⧸ P) a) =
      algebraMap (IsLocalRing.ResidueField A) (R ⧸ IsLocalRing.maximalIdeal R) a := by
    intro a
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := A) a
    rw [algebraMap_residue_quotient (B := B) P hpP_le x]
    rw [algebraMap_residue_quotient (B := R) (IsLocalRing.maximalIdeal R) hpi1 x]
    rw [IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk]
    rw [IsScalarTower.algebraMap_apply A B R]
  have hfinBP : Module.Finite (IsLocalRing.ResidueField A) (B ⧸ P) := by
    have : Module.Finite A (B ⧸ P) := by
      have : Module.Finite A B := inferInstance
      exact Module.Finite.quotient A (P : Submodule B B)
    exact Module.Finite.of_restrictScalars_finite A (IsLocalRing.ResidueField A) (B ⧸ P)
  have : Module.Finite (IsLocalRing.ResidueField A) (R ⧸ IsLocalRing.maximalIdeal R) :=
    quotientMaxFinite P hcomm1
  have : IsScalarTower A (IsLocalRing.ResidueField A) Q :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hlenA : Module.length A Q =
      Module.length (IsLocalRing.ResidueField A) Q := by
    exact Module.length_eq_of_surjective (S := A) (IsLocalRing.residue_surjective)
  have hlenRestrict : Module.length A Q =
      Module.length R Q *
      Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField R) :=
    IsLocalRing.length_restrictScalars A R Q
  have hlenR : Module.length R Q = e := by
    dsimp [Q]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R e
  have hlenRes : Module.length (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField R) = 1 := by
    have hfinR : Module.Finite (IsLocalRing.ResidueField A)
        (IsLocalRing.ResidueField R) := by
      change Module.Finite (IsLocalRing.ResidueField A)
        (R ⧸ IsLocalRing.maximalIdeal R)
      exact quotientMaxFinite P hcomm1
    rw [Module.length_eq_finrank]
    have hdeg : P.inertiaDeg A =
        Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField R) := by
      have h := Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal A) P
      rw [h]
      change Module.finrank (IsLocalRing.ResidueField A) (B ⧸ P) =
        Module.finrank (IsLocalRing.ResidueField A)
          (R ⧸ IsLocalRing.maximalIdeal R)
      exact quotientMaxFinrankEq P hcomm1
    rw [← hdeg, hinertia]
    norm_num
  have hlenQ : Module.length (IsLocalRing.ResidueField A) Q = e := by
    rw [← hlenA, hlenRestrict, hlenR, hlenRes, mul_one]
  have hScalarBpow : IsScalarTower A (IsLocalRing.ResidueField A) (B ⧸ P ^ e) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite (IsLocalRing.ResidueField A) Q := by
    have : Module.Finite A (B ⧸ P ^ e) :=
      Module.Finite.quotient A (P ^ e : Submodule B B)
    have : Module.Finite (IsLocalRing.ResidueField A) (B ⧸ P ^ e) := by
      exact Module.Finite.of_restrictScalars_finite A (IsLocalRing.ResidueField A) (B ⧸ P ^ e)
    exact Module.Finite.equiv (quotientPowLinearEquiv P e hcomm)
  have hfinQ : Module.finrank (IsLocalRing.ResidueField A) Q = e := by
    have h : (Module.finrank (IsLocalRing.ResidueField A) Q : ℕ∞) = (e : ℕ∞) := by
      rw [← Module.length_eq_finrank]
      exact hlenQ
    exact_mod_cast h
  change Module.finrank (IsLocalRing.ResidueField A) (B ⧸ P ^ e) = e
  rw [hfin_equiv, hfinQ]

omit [CharZero F] in

theorem finrank_fiberCenterPow (hw : w.restrict F = v) (hwrat : w.IsRational)
    (hvrat : v.IsRational) :
    Module.finrank (IsLocalRing.ResidueField v.toValuationSubring)
        (integralClosureAt F' v ⧸ fiberCenterPowerIdeal hw)
      = w.ramificationIndex F := by
  classical
  let P := (fiberCenter F' v hw).asIdeal
  have hP0 : P ≠ ⊥ := (fiberCenter F' v hw).ne_bot
  have hPprime : P.IsPrime := (fiberCenter F' v hw).isPrime
  have hPmax : P.IsMaximal := hPprime.isMaximal hP0
  have hLies : P.LiesOver (IsLocalRing.maximalIdeal v.toValuationSubring) :=
    fiberCenter_liesOver hw
  let R := Localization P.primeCompl
  let hRcomm : CommRing R := inferInstance
  let hRalgB : Algebra (integralClosureAt F' v) R := inferInstance
  let hRalg : Algebra v.toValuationSubring R := inferInstance
  let hRloc : IsLocalization P.primeCompl R := inferInstance
  let hRlocal : IsLocalRing R := inferInstance
  have : IsDomain (integralClosureAt F' v) := inferInstance
  have : Module.Finite v.toValuationSubring (integralClosureAt F' v) := inferInstance
  have hFaith : FaithfulSMul v.toValuationSubring R := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have hAB : Function.Injective (algebraMap v.toValuationSubring
        (integralClosureAt F' v)) := algebraMap_integralClosureAt_injective v
    have hBP : Function.Injective (algebraMap (integralClosureAt F' v) R) :=
      IsLocalization.injective R (by
        intro x hx
        rw [mem_nonZeroDivisors_iff_ne_zero]
        rintro h
        exact (Ideal.mem_primeCompl_iff.mp hx) (h ▸ P.zero_mem))
    intro x y hxy
    exact hAB (hBP (by
      change algebraMap (integralClosureAt F' v) R
        (algebraMap v.toValuationSubring (integralClosureAt F' v) x) =
        algebraMap (integralClosureAt F' v) R
          (algebraMap v.toValuationSubring (integralClosureAt F' v) y) at hxy
      exact hxy))
  have : IsDomain R := inferInstance
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (integralClosureAt F' v) hP0 R
  have hI_ne : Ideal.map (algebraMap v.toValuationSubring R)
      (IsLocalRing.maximalIdeal v.toValuationSubring) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (maximalIdeal_ne_bot v)
  have hlen_eq : P.ramificationIdx v.toValuationSubring =
      (Module.length R (R ⧸ Ideal.map (algebraMap v.toValuationSubring R)
        (IsLocalRing.maximalIdeal v.toValuationSubring))).toNat := by
    dsimp [P, R]
    exact Ideal.ramificationIdx_eq (IsLocalRing.maximalIdeal v.toValuationSubring)
      (fiberCenter F' v hw).asIdeal
  have hpos : 0 < P.ramificationIdx v.toValuationSubring := by
    rw [← ramificationIndex_eq_ramificationIdx_fiberCenter' hw]
    exact w.ramificationIndex_pos
  have hpiB : IsLocalRing.maximalIdeal v.toValuationSubring ≤
      Ideal.comap (algebraMap v.toValuationSubring (integralClosureAt F' v))
        (P ^ P.ramificationIdx v.toValuationSubring) :=
    Ideal.map_le_iff_le_comap.mp (by
      simpa [P] using conductorIdeal_le_fiberCenterPow hw)
  have hmapP : Ideal.map (algebraMap (integralClosureAt F' v) R) P =
      IsLocalRing.maximalIdeal R :=
    IsLocalization.AtPrime.map_eq_maximalIdeal P R
  have hLocalHom : IsLocalHom (algebraMap v.toValuationSubring R) := by
    refine IsLocalHom.mk fun a ha => ?_
    by_contra hnonunit
    have hmem : a ∈ IsLocalRing.maximalIdeal v.toValuationSubring := by
      rw [IsLocalRing.mem_maximalIdeal]
      exact mem_nonunits_iff.mpr hnonunit
    have hmemB : algebraMap v.toValuationSubring (integralClosureAt F' v) a ∈ P :=
      hLies.over.le hmem
    have hmemR : algebraMap v.toValuationSubring R a ∈ IsLocalRing.maximalIdeal R := by
      rw [← hmapP]
      change algebraMap (integralClosureAt F' v) R
        (algebraMap v.toValuationSubring (integralClosureAt F' v) a) ∈
        Ideal.map (algebraMap (integralClosureAt F' v) R) P
      exact Ideal.mem_map_of_mem _ hmemB
    have hnonunitR : ¬ IsUnit (algebraMap v.toValuationSubring R a) := by
      rw [IsLocalRing.mem_maximalIdeal] at hmemR
      exact mem_nonunits_iff.mp hmemR
    exact hnonunitR ha
  have hinertia : P.inertiaDeg v.toValuationSubring = 1 := by
    rw [← inertiaDeg_eq_inertiaDeg_fiberCenter' hw]
    exact w.inertiaDeg_eq_one_of_isRational hwrat (hw.symm ▸ hvrat)
  have hST : IsScalarTower v.toValuationSubring (integralClosureAt F' v) R :=
    inferInstance
  have hres := finrank_fiberCenterPow_aux
    (A := v.toValuationSubring) (B := integralClosureAt F' v) (R := R)
    P hpos hI_ne hlen_eq hpiB hinertia
  change Module.finrank (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ P ^ P.ramificationIdx v.toValuationSubring) =
    w.ramificationIndex F
  rw [hres, show P.ramificationIdx v.toValuationSubring = w.ramificationIndex F from
    (ramificationIndex_eq_ramificationIdx_fiberCenter' hw).symm]

end Place


/-! ### The conductor as a product of fibre ideals -/

namespace Place

variable (v : Place K F) [HasPrincipalDivisors K F']

instance placeDecidableEq : DecidableEq (Place K F') := Classical.decEq _

omit [CharZero F] [HasPrincipalDivisors K F'] in

def fiberIdeal (w : Place K F') : Ideal (integralClosureAt F' v) :=
  if hw : w.restrict F = v then fiberCenterPowerIdeal hw else ⊤

omit [CharZero F] [HasPrincipalDivisors K F'] in

theorem fiberIdeal_of_mem {w : Place K F'} (hw : w.restrict F = v) :
    fiberIdeal v w = fiberCenterPowerIdeal hw := dite_eq_left hw

omit [CharZero F] [HasPrincipalDivisors K F'] in

theorem fiberIdeal_of_notMem {w : Place K F'} (hw : ¬w.restrict F = v) :
    fiberIdeal v w = ⊤ := dite_eq_right hw

omit [CharZero F] [HasPrincipalDivisors K F'] in

theorem conductorIdeal_le_fiberIdeal (w : Place K F') :
    conductorIdeal (F' := F') v ≤ fiberIdeal v w := by
  by_cases hw : w.restrict F = v
  · rw [fiberIdeal_of_mem v hw]
    exact conductorIdeal_le_fiberCenterPow hw
  · rw [fiberIdeal_of_notMem v hw]
    exact le_top

omit [CharZero F] [HasPrincipalDivisors K F'] in

theorem isCoprime_fiberIdeal {w w' : Place K F'} (hne : w ≠ w') :
    IsCoprime (fiberIdeal v w) (fiberIdeal v w') := by
  by_cases hw : w.restrict F = v
  · by_cases hw' : w'.restrict F = v
    · rw [fiberIdeal_of_mem v hw, fiberIdeal_of_mem v hw']
      have : (fiberCenter F' v hw).asIdeal.IsMaximal :=
        (fiberCenter F' v hw).isPrime.isMaximal (fiberCenter F' v hw).ne_bot
      have : (fiberCenter F' v hw').asIdeal.IsMaximal :=
        (fiberCenter F' v hw').isPrime.isMaximal (fiberCenter F' v hw').ne_bot
      refine IsCoprime.pow (Ideal.isCoprime_of_isMaximal ?_)
      intro heq
      exact hne (eq_of_fiberCenter_eq hw hw' (HeightOneSpectrum.ext heq))
    · rw [fiberIdeal_of_notMem v hw', ← Ideal.one_eq_top]
      exact isCoprime_one_right
  · rw [fiberIdeal_of_notMem v hw, ← Ideal.one_eq_top]
    exact isCoprime_one_left

omit [CharZero F] [HasPrincipalDivisors K F'] in

theorem count_normalizedFactors_conductorIdeal {w : Place K F'} (hw : w.restrict F = v) :
    (normalizedFactors (conductorIdeal (F' := F') v)).count (fiberCenter F' v hw).asIdeal
      = (fiberCenter F' v hw).asIdeal.ramificationIdx v.toValuationSubring := by
  have := fiberCenter_liesOver hw
  exact (Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (IsLocalRing.maximalIdeal v.toValuationSubring)
    (fiberCenter F' v hw).asIdeal (conductorIdeal_ne_bot (F' := F') v)).symm

omit [CharZero F] in

theorem conductorIdeal_eq_prod_fiber :
    conductorIdeal (F' := F') v = ∏ w ∈ v.fiber F', fiberIdeal v w := by
  classical
  have hbot := conductorIdeal_ne_bot (F' := F') v
  set S : Multiset (Ideal (integralClosureAt F' v)) := normalizedFactors (conductorIdeal v)
    with hS
  have hfactor : ∀ Q ∈ S.toFinset, ∃ w' : Place K F', ∃ hw' : w'.restrict F = v,
      (fiberCenter F' v hw').asIdeal = Q := by
    intro Q hQ
    rw [Multiset.mem_toFinset] at hQ
    have hQprime : Prime Q := prime_of_normalized_factor Q hQ
    have hQbot : Q ≠ ⊥ := hQprime.ne_zero
    have : Q.IsPrime := Ideal.isPrime_of_prime hQprime
    exact ⟨placeOfPrime ⟨Q, inferInstance, hQbot⟩, restrict_placeOfPrime _,
      congrArg HeightOneSpectrum.asIdeal (fiberCenter_placeOfPrime
        (⟨Q, inferInstance, hQbot⟩ : HeightOneSpectrum (integralClosureAt F' v)))⟩
  set T : Finset (Ideal (integralClosureAt F' v)) := (v.fiber F').attach.image
    (fun w' => (fiberCenter F' v (mem_fiber.mp w'.2)).asIdeal) with hT
  have hsub : S.toFinset ⊆ T := by
    intro Q hQ
    obtain ⟨w', hw', rfl⟩ := hfactor Q hQ
    exact Finset.mem_image.mpr ⟨⟨w', mem_fiber.mpr hw'⟩, Finset.mem_attach _ _, rfl⟩
  have hinj : Set.InjOn (fun w' : {x // x ∈ v.fiber F'} =>
      (fiberCenter F' v (mem_fiber.mp w'.2)).asIdeal) (v.fiber F').attach := by
    intro w₁ _ w₂ _ h
    exact Subtype.ext (eq_of_fiberCenter_eq (mem_fiber.mp w₁.2) (mem_fiber.mp w₂.2)
      (HeightOneSpectrum.ext h))
  calc
    conductorIdeal (F' := F') v = ∏ Q ∈ S.toFinset, Q ^ S.count Q := by
          rw [← Finset.prod_multiset_count, hS, Ideal.prod_normalizedFactors_eq_self hbot]
    _ = ∏ Q ∈ T, Q ^ S.count Q := by
          refine Finset.prod_subset hsub fun Q _ hQ => ?_
          rw [Multiset.count_eq_zero_of_notMem
            (fun h => hQ (Multiset.mem_toFinset.mpr h)), pow_zero]
    _ = ∏ w' ∈ (v.fiber F').attach,
          (fiberCenter F' v (mem_fiber.mp w'.2)).asIdeal
            ^ S.count (fiberCenter F' v (mem_fiber.mp w'.2)).asIdeal := by
          rw [hT, Finset.prod_image hinj]
    _ = ∏ w' ∈ (v.fiber F').attach, fiberIdeal v w'.1 := by
          refine Finset.prod_congr rfl fun w' _ => ?_
          rw [hS, count_normalizedFactors_conductorIdeal v (mem_fiber.mp w'.2),
            fiberIdeal_of_mem v (mem_fiber.mp w'.2)]
    _ = ∏ w ∈ v.fiber F', fiberIdeal v w := Finset.prod_attach (v.fiber F') (fiberIdeal v)

omit [CharZero F] [HasPrincipalDivisors K F'] in

theorem prod_fiberIdeal_le_of_subset {s t : Finset (Place K F')} (hst : s ⊆ t) :
    ∏ w ∈ t, fiberIdeal v w ≤ ∏ w ∈ s, fiberIdeal v w := by
  classical
  rw [← Finset.prod_sdiff hst]
  exact Ideal.mul_le_right

omit [CharZero F] in

theorem conductorIdeal_le_prod_fiberIdeal (s : Finset (Place K F')) :
    conductorIdeal (F' := F') v ≤ ∏ w ∈ s, fiberIdeal v w := by
  classical
  calc conductorIdeal (F' := F') v
      = ∏ w ∈ v.fiber F', fiberIdeal v w := conductorIdeal_eq_prod_fiber v
    _ = ∏ w ∈ v.fiber F' ∪ s, fiberIdeal v w := by
        refine Finset.prod_subset Finset.subset_union_left fun w _ hw' => ?_
        exact (fiberIdeal_of_notMem v fun hmem => hw' (mem_fiber.mpr hmem)).trans
          Ideal.one_eq_top.symm
    _ ≤ ∏ w ∈ s, fiberIdeal v w :=
        prod_fiberIdeal_le_of_subset v Finset.subset_union_right

end Place
/-! ### Norms modulo the fibre ideals -/

namespace Place

variable (v : Place K F) [HasPrincipalDivisors K F']

instance placeFiberDecidableEq : DecidableEq (Place K F') := Classical.decEq _

instance fiberIdealQuotientAlgebra (w : Place K F') :
    Algebra (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberIdeal v w) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_fiberIdeal v w))

instance prodFiberIdealQuotientAlgebra (s : Finset (Place K F')) :
    Algebra (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_prod_fiberIdeal v s))

omit [Algebra K F'] [IsScalarTower K F F'] [CharZero F] [HasPrincipalDivisors K F'] in

theorem finite_quotient_of_conductorLE (Q : Ideal (integralClosureAt F' v))
    [Algebra (IsLocalRing.ResidueField v.toValuationSubring) (integralClosureAt F' v ⧸ Q)]
    [IsScalarTower v.toValuationSubring (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ Q)] :
    Module.Finite (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ Q) :=
  Module.Finite.of_restrictScalars_finite v.toValuationSubring
    (IsLocalRing.ResidueField v.toValuationSubring) (integralClosureAt F' v ⧸ Q)

omit [CharZero F] in

theorem norm_mk_prod_fiberIdeal (c : integralClosureAt F' v) (s : Finset (Place K F')) :
    Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
        (Ideal.Quotient.mk (∏ w ∈ s, fiberIdeal v w) c)
      = ∏ w ∈ s,
          Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
            (Ideal.Quotient.mk (fiberIdeal v w) c) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
      have : Subsingleton
          (integralClosureAt F' v ⧸ (∏ w ∈ (∅ : Finset (Place K F')), fiberIdeal v w)) :=
        Ideal.Quotient.subsingleton_iff.mpr (by rw [Finset.prod_empty]; exact Ideal.one_eq_top)
      conv_rhs => rw [Finset.prod_empty]
      exact Algebra.norm_of_subsingleton _
  | cons a s ha ih =>
      have hcop : IsCoprime (fiberIdeal v a) (∏ w ∈ s, fiberIdeal v w) :=
        IsCoprime.prod_right fun w hw => isCoprime_fiberIdeal v (fun h => ha (h ▸ hw))
      have hprod : ∏ w ∈ Finset.cons a s ha, fiberIdeal v w
          = fiberIdeal v a ⊓ ∏ w ∈ s, fiberIdeal v w := by
        rw [Finset.prod_cons, Ideal.mul_eq_inf_of_isCoprime hcop]
      have : IsScalarTower v.toValuationSubring
          (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ fiberIdeal v a) := IsScalarTower.of_algebraMap_eq' rfl
      have : IsScalarTower v.toValuationSubring
          (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) :=
        IsScalarTower.of_algebraMap_eq' rfl
      have := finite_quotient_of_conductorLE v (fiberIdeal v a)
      have := finite_quotient_of_conductorLE v (∏ w ∈ s, fiberIdeal v w)
      have : Module.Free (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ fiberIdeal v a) := Module.Free.of_divisionRing _ _
      have : Module.Free (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) := Module.Free.of_divisionRing _ _
      set e : (integralClosureAt F' v ⧸ (∏ w ∈ Finset.cons a s ha, fiberIdeal v w)) ≃+*
          (integralClosureAt F' v ⧸ fiberIdeal v a)
            × (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) :=
        (Ideal.quotEquivOfEq hprod).trans
          (Ideal.quotientInfEquivQuotientProd _ _ hcop) with he
      have hemk : ∀ x : integralClosureAt F' v,
          e (Ideal.Quotient.mk _ x) = (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) := by
        intro x
        rw [he, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
        exact Prod.ext
          (by rw [Ideal.quotientInfEquivQuotientProd_fst, Ideal.Quotient.factor_mk])
          (by rw [Ideal.quotientInfEquivQuotientProd_snd, Ideal.Quotient.factor_mk])
      have hkey : Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
          (Ideal.Quotient.mk (∏ w ∈ Finset.cons a s ha, fiberIdeal v w) c)
            = Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
                ((Ideal.Quotient.mk (fiberIdeal v a) c,
                  Ideal.Quotient.mk (∏ w ∈ s, fiberIdeal v w) c) :
                  (integralClosureAt F' v ⧸ fiberIdeal v a)
                    × (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w)) := by
        refine (Algebra.norm_eq_of_equiv_equiv
          (RingEquiv.refl (IsLocalRing.ResidueField v.toValuationSubring)) e ?_
          (Ideal.Quotient.mk (∏ w ∈ Finset.cons a s ha, fiberIdeal v w) c)).trans ?_
        · refine RingHom.ext fun x => ?_
          obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
          exact (hemk (algebraMap v.toValuationSubring (integralClosureAt F' v) r)).symm
        · rw [hemk]
          rfl
      calc (Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
              (Ideal.Quotient.mk (∏ w ∈ Finset.cons a s ha, fiberIdeal v w) c))
          = Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
              (Ideal.Quotient.mk (fiberIdeal v a) c)
            * Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
              (Ideal.Quotient.mk (∏ w ∈ s, fiberIdeal v w) c) := by
            rw [hkey]; exact Algebra.norm_prod _
        _ = ∏ w ∈ Finset.cons a s ha,
              Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
                (Ideal.Quotient.mk (fiberIdeal v w) c) := by
            rw [Finset.prod_cons, ih]

omit [CharZero F] in

theorem norm_mk_conductor_eq_prod_fiber (c : integralClosureAt F' v) :
    Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
        (Ideal.Quotient.mk (conductorIdeal (F' := F') v) c)
      = ∏ w ∈ v.fiber F',
          Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
            (Ideal.Quotient.mk (fiberIdeal v w) c) := by
  classical
  rw [← norm_mk_prod_fiberIdeal v c (v.fiber F')]
  have he : (Ideal.quotEquivOfEq (conductorIdeal_eq_prod_fiber (F' := F') v))
      (Ideal.Quotient.mk (conductorIdeal (F' := F') v) c)
        = Ideal.Quotient.mk (∏ w ∈ v.fiber F', fiberIdeal v w) c :=
    Ideal.quotEquivOfEq_mk _ _
  rw [← he]
  refine Algebra.norm_eq_of_equiv_equiv
    (RingEquiv.refl (IsLocalRing.ResidueField v.toValuationSubring))
    (Ideal.quotEquivOfEq (conductorIdeal_eq_prod_fiber (F' := F') v)) ?_ _
  refine RingHom.ext fun x => ?_
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  exact (Ideal.quotEquivOfEq_mk (conductorIdeal_eq_prod_fiber (F' := F') v)
    (algebraMap v.toValuationSubring (integralClosureAt F' v) r)).symm

end Place

/-! ### The residue of `c` is the value of `c` at the place -/

namespace Place

variable {v : Place K F} [HasPrincipalDivisors K F']

omit [CharZero F] [HasPrincipalDivisors K F'] in

theorem sub_algebraMap_evalAt_mem_fiberCenter {w : Place K F'} (hw : w.restrict F = v)
    (hwrat : w.IsRational) {c : integralClosureAt F' v}
    (_hc : algebraMap (integralClosureAt F' v) F' c ≠ 0)
    (_hord : w.ord (algebraMap (integralClosureAt F' v) F' c) = 0) :
    c - algebraMap v.toValuationSubring (integralClosureAt F' v)
        (algebraMap K v.toValuationSubring
          (w.evalAt (algebraMap (integralClosureAt F' v) F' c)))
      ∈ (fiberCenter F' v hw).asIdeal := by
  set lam : K := w.evalAt (algebraMap (integralClosureAt F' v) F' c) with hlam
  set d : integralClosureAt F' v := c - algebraMap v.toValuationSubring
    (integralClosureAt F' v) (algebraMap K v.toValuationSubring lam) with hd
  rcases eq_or_ne d 0 with hd0 | hd0
  · rw [hd0]; exact Ideal.zero_mem _
  rw [mem_fiberCenter_iff_ord_pos hw hd0]
  have hcoe : algebraMap (integralClosureAt F' v) F' d
      = algebraMap (integralClosureAt F' v) F' c - algebraMap K F' lam := by
    rw [hd, map_sub]
    congr 1
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply v.toValuationSubring
      F F',
      show (algebraMap v.toValuationSubring F) (algebraMap K v.toValuationSubring lam)
        = algebraMap K F lam from v.coe_algebraMap lam,
      ← IsScalarTower.algebraMap_apply]
  have hmem : algebraMap (integralClosureAt F' v) F' c ∈ w.toValuationSubring :=
    forall_mem_of_restrict_eq hw c
  have hres : residue w.toValuationSubring ⟨algebraMap (integralClosureAt F' v) F' c, hmem⟩
      = algebraMap K w.ResidueField lam := (w.algebraMap_evalAt hwrat hmem).symm
  have hdmem : algebraMap (integralClosureAt F' v) F' d ∈ w.toValuationSubring := by
    rw [hcoe]
    exact sub_mem hmem (w.algebraMap_mem' lam)
  have hdF : algebraMap (integralClosureAt F' v) F' d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (integralClosureAt F' v) F')).mpr hd0
  rw [← w.mem_maximalIdeal_iff_ord_pos hdF hdmem]
  rw [← IsLocalRing.residue_eq_zero_iff]
  have hsplit : (⟨algebraMap (integralClosureAt F' v) F' d, hdmem⟩ : w.toValuationSubring)
      = ⟨algebraMap (integralClosureAt F' v) F' c, hmem⟩
        - algebraMap K w.toValuationSubring lam := by
    refine Subtype.ext ?_
    show algebraMap (integralClosureAt F' v) F' d
      = ((⟨algebraMap (integralClosureAt F' v) F' c, hmem⟩
          - algebraMap K w.toValuationSubring lam : w.toValuationSubring) : F')
    rw [hcoe]
    push_cast
    rw [w.coe_algebraMap]
  rw [hsplit, map_sub, hres, sub_eq_zero, ← IsLocalRing.ResidueField.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

end Place

/-! ### The norm on a fibre centre power, and the product formula -/

namespace Place

variable {v : Place K F} [HasPrincipalDivisors K F']

instance placeResidueDecidableEq : DecidableEq (Place K F') := Classical.decEq _

omit [CharZero F] in

theorem algebraMap_evalAt_coe (hv : v.IsRational) (r : v.toValuationSubring) :
    algebraMap K v.ResidueField
        (v.evalAt (algebraMap v.toValuationSubring F r))
      = IsLocalRing.residue v.toValuationSubring r := by
  have hcoe : algebraMap v.toValuationSubring F r = (r : F) := rfl
  rw [hcoe]
  have hmem : (r : F) ∈ v.toValuationSubring := r.2
  rw [v.algebraMap_evalAt hv hmem]

omit [CharZero F] in

/-- The residue of a constant is that constant, in the algebra form the proof reads off
the quotient (`Place.residue_algebraMap` is the subtype form). -/
theorem residue_algebraMap_vs (lam : K) :
    IsLocalRing.residue v.toValuationSubring (algebraMap K v.toValuationSubring lam)
      = algebraMap K v.ResidueField lam :=
  Place.residue_algebraMap v lam

omit [CharZero F] [HasPrincipalDivisors K F'] in

theorem norm_mk_fiberIdeal_eq_norm_mk_fiberCenterPow {w : Place K F'}
    (hw : w.restrict F = v) (c : integralClosureAt F' v) :
    Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
        (Ideal.Quotient.mk (fiberIdeal v w) c)
      = Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
          (Ideal.Quotient.mk (fiberCenterPowerIdeal hw) c) := by
  have he : (Ideal.quotEquivOfEq (fiberIdeal_of_mem v hw))
      (Ideal.Quotient.mk (fiberIdeal v w) c) = Ideal.Quotient.mk (fiberCenterPowerIdeal hw) c :=
    Ideal.quotEquivOfEq_mk _ _
  rw [← he]
  refine Algebra.norm_eq_of_equiv_equiv
    (RingEquiv.refl (IsLocalRing.ResidueField v.toValuationSubring))
    (Ideal.quotEquivOfEq (fiberIdeal_of_mem v hw)) ?_ _
  refine RingHom.ext fun x => ?_
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  exact (Ideal.quotEquivOfEq_mk (fiberIdeal_of_mem v hw)
    (algebraMap v.toValuationSubring (integralClosureAt F' v) r)).symm

omit [CharZero F] in

theorem residue_norm_eq_prod_evalAt (hv : v.IsRational)
    (hrat : ∀ w ∈ v.fiber F', Place.IsRational w) {c : integralClosureAt F' v}
    (hc : algebraMap (integralClosureAt F' v) F' c ≠ 0)
    (hord : ∀ w ∈ v.fiber F', w.ord (algebraMap (integralClosureAt F' v) F' c) = 0) :
    IsLocalRing.residue v.toValuationSubring (Algebra.norm v.toValuationSubring c)
      = ∏ w ∈ v.fiber F',
          algebraMap K v.ResidueField
              (w.evalAt (algebraMap (integralClosureAt F' v) F' c))
            ^ w.ramificationIndex F := by
  classical
  rw [residue_norm_eq_norm_mk v c, norm_mk_conductor_eq_prod_fiber v c]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hwv : w.restrict F = v := mem_fiber.mp hw
  have hsub := sub_algebraMap_evalAt_mem_fiberCenter hwv (hrat w hw) hc (hord w hw)
  rw [norm_mk_fiberIdeal_eq_norm_mk_fiberCenterPow hwv c, norm_mk_fiberCenterPow hwv hsub,
    finrank_fiberCenterPow hwv (hrat w hw) hv, residue_algebraMap_vs]

end Place

end Engine

namespace Place

/-- **The value of a norm is the product of the values over the fibre.** Statement from
`Theorems/Thm_AlgebraicCurve_Place_evalAt_norm_eq_prod_fiber.lean`; proof after the pin's
`S_` file: compare in the residue field of `v`, where the norm of the image of `c` in
`A ⧸ conductorIdeal` is the product of the norms modulo the fibre ideals. -/
theorem evalAt_norm_eq_prod_fiber {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F']
    (v : Place K F) (f : F') (hf : f ≠ 0) (hv : v.IsRational)
    (hrat : ∀ w ∈ v.fiber F', Place.IsRational w) (hord : ∀ w ∈ v.fiber F', w.ord f = 0) :
    v.evalAt (Algebra.norm F f)
      = ∏ w ∈ v.fiber F', w.evalAt f ^ (w.ramificationIndex F) := by
  classical
  obtain ⟨c, rfl⟩ := Place.exists_integralClosureAt_of_ord_fiber_nonneg
    (v := v) hf (fun w hw => (hord w hw).ge)
  have hc : c ≠ 0 := fun h => hf (by rw [h, map_zero])
  have hnorm : Algebra.norm F (algebraMap (integralClosureAt F' v) F' c)
      = algebraMap v.toValuationSubring F (Algebra.norm v.toValuationSubring c) := by
    rw [← Algebra.algebraMap_intNorm (A := v.toValuationSubring) (K := F) (L := F')
      (B := integralClosureAt F' v), Algebra.intNorm_eq_norm]
  refine v.algebraMap_residueField_injective ?_
  rw [hnorm]
  have hlhs : algebraMap K v.ResidueField
      (v.evalAt (algebraMap v.toValuationSubring F (Algebra.norm v.toValuationSubring c)))
        = IsLocalRing.residue v.toValuationSubring (Algebra.norm v.toValuationSubring c) :=
    Place.algebraMap_evalAt_coe hv _
  rw [hlhs, Place.residue_norm_eq_prod_evalAt hv hrat hf hord, map_prod]
  exact Finset.prod_congr rfl fun w hw => (map_pow _ _ _).symm

end Place

namespace Divisor

private theorem zpow_finset_sum' {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {ι : Type*}
    (s : Finset ι) (n : ι → ℤ) : ∏ i ∈ s, c ^ n i = c ^ (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ hc, ih]

/-- **The `evalFun` of a base extension is the `evalFun` of the pushforward.**  For a
finite integral extension `F → F'`, a divisor `D` of `F'` supported on rational places
whose restrictions to `F` are rational, and a function `g` of `F` that is a unit at all
of them, evaluating the base-changed `g` on `D` is evaluating `g` on the pushed-forward
divisor.  Statement from
`Theorems/Thm_AlgebraicCurve_Divisor_evalFun_algebraMap_pushforward.lean`; proof after
the pin's `S_` file — `evalFun` is a product over the support, so both sides are
fiberwise products over the restriction map, and each fibre contributes
`evalAt g ^ (D w · inertiaDeg)`, the inertia degree being `1` since every place
involved is rational. -/
theorem evalFun_algebraMap_pushforward {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsIntegral F F'] {g : F} (hg : g ≠ 0) (D : Divisor K F')
    (hratw : ∀ w ∈ D.support, Place.IsRational w)
    (hratv : ∀ w ∈ D.support, (w.restrict F).IsRational)
    (hord : ∀ w ∈ D.support, (w.restrict F).ord g = 0) :
    Divisor.evalFun (algebraMap F F' g) D = Divisor.evalFun g (Divisor.pushforward F D) := by
  classical
  have hstep1 : evalFun (algebraMap F F' g) D
      = ∏ w ∈ D.support, (w.restrict F).evalAt g ^ D w := by
    rw [evalFun_def]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [w.evalAt_algebraMap_eq_evalAt_restrict (hratv w hw)
      ((w.restrict F).mem_of_ord_nonneg hg (hord w hw).ge)]
  have hne : ∀ w ∈ D.support, (w.restrict F).evalAt g ≠ 0 := fun w hw =>
    (w.restrict F).evalAt_ne_zero (hratv w hw) hg (hord w hw)
  have hstep2 : ∏ w ∈ D.support, (w.restrict F).evalAt g ^ D w
      = ∏ v ∈ D.support.image (fun w => w.restrict F),
          ∏ w ∈ D.support with w.restrict F = v, (w.restrict F).evalAt g ^ D w :=
    (Finset.prod_fiberwise_of_maps_to
      (fun w hw => Finset.mem_image.mpr ⟨w, hw, rfl⟩) _).symm
  have hstep3 : ∀ v ∈ D.support.image (fun w => w.restrict F),
      (∏ w ∈ D.support with w.restrict F = v, (w.restrict F).evalAt g ^ D w)
        = v.evalAt g ^ (pushforward F D v) := by
    intro v hv
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hv
    calc
      ∏ w ∈ D.support with w.restrict F = w₀.restrict F, (w.restrict F).evalAt g ^ D w
          = ∏ w ∈ D.support with w.restrict F = w₀.restrict F,
              (w₀.restrict F).evalAt g ^ (D w * (w.inertiaDeg F : ℤ)) := by
            refine Finset.prod_congr rfl fun w hw => ?_
            obtain ⟨hwD, hwv⟩ := Finset.mem_filter.mp hw
            rw [hwv, w.inertiaDeg_eq_one_of_isRational (hratw w hwD) (hratv w hwD),
              Nat.cast_one, mul_one]
      _ = (w₀.restrict F).evalAt g
            ^ (∑ w ∈ D.support with w.restrict F = w₀.restrict F,
                D w * (w.inertiaDeg F : ℤ)) :=
            zpow_finset_sum' (hne w₀ hw₀) _ _
      _ = (w₀.restrict F).evalAt g ^ (pushforward F D (w₀.restrict F)) := by
            rw [pushforward_apply, Finset.sum_filter]
  rw [hstep1, hstep2, Finset.prod_congr rfl hstep3]
  exact (Finsupp.prod_of_support_subset _ (support_pushforward_subset D)
    (fun v n => v.evalAt g ^ n) fun v _ => zpow_zero _).symm

/-- **The `evalFun` of a pullback is the `evalFun` of the norm.**  Statement from
`Theorems/Thm_AlgebraicCurve_Divisor_evalFun_pullback.lean`; proof after the pin's `S_`
file: `evalFun` is a product over the support, `pullback` multiplies the exponent at
each fibre place by its ramification index, and `Place.evalAt_norm_eq_prod_fiber`
turns the fibre product of the values into the value of the norm. -/
theorem evalFun_pullback {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F']
    {f : F'} (hf : f ≠ 0) (E : Divisor K F)
    (hrat : ∀ v ∈ E.support, Place.IsRational v)
    (hratw : ∀ v ∈ E.support, ∀ w ∈ v.fiber F', Place.IsRational w)
    (hord : ∀ v ∈ E.support, ∀ w ∈ v.fiber F', w.ord f = 0) :
    Divisor.evalFun f (Divisor.pullback F' E) = Divisor.evalFun (Algebra.norm F f) E := by
  classical
  rw [show evalFun f (pullback F' E)
      = ∏ w ∈ E.support.biUnion (fun v => v.fiber F'), w.evalAt f ^ (pullback F' E) w from
    Finsupp.prod_of_support_subset _ (support_pullback_subset E)
      (fun w n => w.evalAt f ^ n) fun w _ => zpow_zero _,
    Finset.prod_biUnion (Place.pairwiseDisjoint_fiber E.support), evalFun_def]
  refine Finset.prod_congr rfl fun v hv => ?_
  calc
    ∏ w ∈ v.fiber F', w.evalAt f ^ (pullback F' E) w
        = ∏ w ∈ v.fiber F', (w.evalAt f ^ (w.ramificationIndex F : ℤ)) ^ E v := by
          refine Finset.prod_congr rfl fun w hw => ?_
          rw [pullback_apply, Place.mem_fiber.mp hw, ← zpow_mul]
    _ = (∏ w ∈ v.fiber F', w.evalAt f ^ (w.ramificationIndex F : ℤ)) ^ E v :=
          Finset.prod_zpow (fun w => w.evalAt f ^ (w.ramificationIndex F : ℤ))
            (v.fiber F') (E v)
    _ = (∏ w ∈ v.fiber F', w.evalAt f ^ (w.ramificationIndex F)) ^ E v := by
          refine congrArg (· ^ E v) (Finset.prod_congr rfl fun w _ => ?_)
          rw [zpow_natCast]
    _ = v.evalAt (Algebra.norm F f) ^ E v := by
          rw [Place.evalAt_norm_eq_prod_fiber v f hf (hrat v hv) (hratw v hv) (hord v hv)]

end Divisor

/-- **Weil reciprocity is compatible with a constant extension.**  Statement from
`Theorems/Thm_AlgebraicCurve_weilReciprocity_algebraMap.lean`; proof after the pin's `S_`
file: `Dg` is the pullback of `Eg` (`Divisor.pullback_apply_eq_ord`), the pullback identity
`evalFun_pullback` turns the left side into the norm's `evalFun`, the base reciprocity
`hbase` and the pushforward identity `Divisor.pushforward_div` identify that with the right
side, and `evalFun_algebraMap_pushforward` closes. -/
theorem weilReciprocity_algebraMap {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [CharZero F]
    [HasPrincipalDivisors K F] [HasPrincipalDivisors K F']
    (hbase : WeilReciprocity K F) {f : F'} {g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (Df Dg : Divisor K F') (hDf : ∀ w : Place K F', Df w = w.ord f)
    (hDg : ∀ w : Place K F', Dg w = w.ord (algebraMap F F' g))
    (hdisj : ∀ w : Place K F', w.ord f = 0 ∨ w.ord (algebraMap F F' g) = 0)
    (hratf : ∀ w ∈ Df.support, Place.IsRational w)
    (hratF : ∀ v : Place K F, v.IsRational)
    (hratfib : ∀ v : Place K F, v.ord g ≠ 0 → ∀ w ∈ v.fiber F', Place.IsRational w) :
    Divisor.evalFun f Dg = Divisor.evalFun (algebraMap F F' g) Df := by
  classical
  have hNf : Algebra.norm F f ≠ 0 := Algebra.norm_ne_zero_iff.mpr hf
  obtain ⟨Eg, hEg, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) g hg
  obtain ⟨EN, hEN, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) (Algebra.norm F f) hNf
  have hfib : ∀ v : Place K F, v.ord g ≠ 0 → ∀ w ∈ v.fiber F', w.ord f = 0 := by
    intro v hv w hw
    refine (hdisj w).resolve_right ?_
    rw [w.ord_restrict (F := F) g, Place.mem_fiber.mp hw]
    have hepos := w.ramificationIndex_pos (F := F)
    exact mul_ne_zero (by exact_mod_cast hepos.ne') hv
  have hres : ∀ w : Place K F', w.ord f ≠ 0 → (w.restrict F).ord g = 0 := by
    intro w hw
    have hzero := (hdisj w).resolve_left hw
    rw [w.ord_restrict (F := F) g] at hzero
    have hepos := w.ramificationIndex_pos (F := F)
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd h (by exact_mod_cast hepos.ne')
    · exact h
  have hdisjF : ∀ v : Place K F, v.ord (Algebra.norm F f) = 0 ∨ v.ord g = 0 := by
    intro v
    rcases eq_or_ne (v.ord g) 0 with h | h
    · exact Or.inr h
    · exact Or.inl (Place.ord_norm_eq_zero_of_forall_fiber hf v (hfib v h))
  have hstep1 : Dg = Divisor.pullback F' Eg := by
    ext w
    rw [hDg w, Divisor.pullback_apply_eq_ord (fun u => hEg u)]
  have hstep4 : Divisor.pushforward F Df = EN :=
    Divisor.pushforward_div hf hDf hEN
  have hstep2 : Divisor.evalFun f (Divisor.pullback F' Eg)
      = Divisor.evalFun (Algebra.norm F f) Eg := by
    refine Divisor.evalFun_pullback hf Eg (fun v _ => hratF v) (fun v hv w hw => ?_)
      (fun v hv w hw => ?_)
    · exact hratfib v (by rw [← hEg v]; exact Finsupp.mem_support_iff.mp hv) w hw
    · exact hfib v (by rw [← hEg v]; exact Finsupp.mem_support_iff.mp hv) w hw
  have hstep3 : Divisor.evalFun (Algebra.norm F f) Eg = Divisor.evalFun g EN :=
    hbase (Algebra.norm F f) g EN Eg hNf hg hEN hEg hdisjF
      (fun v _ => hratF v) (fun v _ => hratF v)
  have hstep5 : Divisor.evalFun (algebraMap F F' g) Df
      = Divisor.evalFun g (Divisor.pushforward F Df) := by
    refine Divisor.evalFun_algebraMap_pushforward hg Df (fun w hw => hratf w hw)
      (fun w _ => hratF _) (fun w hw => ?_)
    exact hres w (by rw [← hDf w]; exact Finsupp.mem_support_iff.mp hw)
  rw [hstep1, hstep2, hstep3, ← hstep4, ← hstep5]

end AlgebraicCurve
