/-
Tate agreement and the Cohen–Tate projector construction.

This module proves that the local residue completion agrees with the trace of the
Cohen–Tate projector.  The main construction passes through
`TateCohenKernelData → CohenLaurentData → CohenLaurentCompletion`, and the final
theorem is `AlgebraicCurve.tateAgreement`.

The Tate trace vocabulary is imported from
`AlgebraicCurve/Defs/TateResidueCurrency.lean` and
`AlgebraicCurve/Tate/CommFinite.lean`; the local residue completion and its Taylor
coefficients live in `AlgebraicCurve/LocalResidue/Instance.lean`, and the
completion-uniformizer facts come from `AlgebraicCurve/P1/DivPow.lean`.
-/
module

public import FLTForHuman.AlgebraicCurve.Defs.TateResidueCurrency
public import FLTForHuman.AlgebraicCurve.Tate.CommFinite
public import FLTForHuman.AlgebraicCurve.Tate.Prelude
public import FLTForHuman.AlgebraicCurve.Tate.TraceCompat
public import FLTForHuman.AlgebraicCurve.LocalResidue.Instance
public import FLTForHuman.AlgebraicCurve.P1.DivPow
public import FLTForHuman.AlgebraicCurve.Place.Completion
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.RingTheory.AdicCompletion.RingHom

@[expose] public section

set_option autoImplicit false

noncomputable section

open LinearMap Submodule IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain.HeightOneSpectrum.adicCompletion
open WithZero Multiplicative MonoidWithZeroHom
open AlgebraicCurve AlgebraicCurve.Place
open ModularCurve.Tate
open ModularCurve
open ModularCurve.Lg37 ModularCurve.LocalResiduePin Mp72a102T1 Mp72a102T2 ModularCurve.Mp72a102T3 Mp72a103T2
open scoped Pointwise Polynomial

/-! ### Local notation for the valuation-ring completion -/

abbrev ValuationRingCompletion {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) : Type _ :=
  lg37_completion v

abbrev CompletionSection {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) : Type _ :=
  Lg37CompletionSection v

abbrev residueMap {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) : ValuationRingCompletion v →+* v.ResidueField :=
  lg37_residueHat v

/-! ### Henselian completion of the valuation ring

The completion of a Dedekind valuation ring is Henselian and adically complete for its
completion ideal. -/

section
section

namespace HenselianAdicCompletion

section Henselian

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
  (v : IsDedekindDomain.HeightOneSpectrum A)

theorem isClosed_setOf_valued_le (γ : ℤᵐ⁰) :
    IsClosed {x : v.adicCompletion K | Valued.v x ≤ γ} := by
  obtain ⟨z, hz⟩ := valuedAdicCompletion_surjective K v γ
  have h := Valued.isClosed_closedBall (R := v.adicCompletion K) (Γ₀ := ℤᵐ⁰)
    ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).restrict z)
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [Valuation.restrict_le_iff, hz]

scoped instance instIsAdicCompleteCompletionIdealAdicCompletionIntegers :
    IsAdicComplete (v.completionIdeal K) (v.adicCompletionIntegers K) where
  haus' x hx := by
    have hx' : ∀ n : ℕ, Valued.v x.val ≤ WithZero.exp (-(n : ℤ)) := by
      intro n
      have h := hx n
      simp only [Ideal.smul_eq_mul, Ideal.mul_top, SModEq.zero,
        mem_completionIdeal_pow] at h
      exact h
    by_contra hx0
    have hxne : x.val ≠ (0 : v.adicCompletion K) := fun h => hx0 (Subtype.ext h)
    have hvne : Valued.v x.val ≠ 0 :=
      (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)).mpr hxne
    obtain ⟨k, hk⟩ := exists_ofAdd_natCast_lt hvne
    exact absurd (hx' k) (not_le.mpr hk)
  prec' f hf := by
    classical

    have hf' : ∀ m n : ℕ, m ≤ n →
        Valued.v ((f m - f n : v.adicCompletionIntegers K)).val ≤ WithZero.exp (-(m : ℤ)) := by
      intro m n hmn
      have h := hf hmn
      simp only [Ideal.smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
        mem_completionIdeal_pow] at h
      exact h

    have hcoe : ∀ a b : ℕ, ((f a - f b : v.adicCompletionIntegers K)).val
        = (f a).val - (f b).val := fun a b => rfl

    have hcauchy : CauchySeq (fun n => (f n).val : ℕ → v.adicCompletion K) := by
      rw [(Valued.hasBasis_uniformity (v.adicCompletion K) ℤᵐ⁰).cauchySeq_iff]
      rintro γ -
      have hγ0 : (ValueGroup₀.embedding γ.val : ℤᵐ⁰) ≠ 0 := by
        intro h0
        exact γ.ne_zero (ValueGroup₀.embedding_strictMono.injective
          (h0.trans (_root_.map_zero _).symm))
      obtain ⟨k, hk⟩ := exists_ofAdd_natCast_lt hγ0
      refine ⟨k, fun m hm n hn => ?_⟩
      have key : ∀ a b : ℕ, k ≤ a → a ≤ b →
          Valued.v ((f b).val - (f a).val) < ValueGroup₀.embedding γ.val := by
        intro a b hka hab
        have h1 : Valued.v ((f b).val - (f a).val) ≤ WithZero.exp (-(a : ℤ)) := by
          rw [Valuation.map_sub_swap, ← hcoe a b]
          exact hf' a b hab
        have h2 : WithZero.exp (-(a : ℤ)) ≤ WithZero.exp (-(k : ℤ)) := by
          rw [WithZero.exp_le_exp]
          omega
        exact lt_of_le_of_lt (h1.trans h2) hk
      show ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).restrict
        ((f n).val - (f m).val)) < γ.val
      rw [Valuation.restrict_lt_iff_lt_embedding]
      rcases le_total m n with hmn | hnm
      · exact key m n hm hmn
      · rw [Valuation.map_sub_swap]
        exact key n m hn hnm

    obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hcauchy

    have hbound : ∀ n : ℕ, Valued.v (L₀ - (f n).val) ≤ WithZero.exp (-(n : ℤ)) := by
      intro n
      have hclosed : IsClosed {y : v.adicCompletion K |
          Valued.v (y - (f n).val) ≤ WithZero.exp (-(n : ℤ))} := by
        have hpre : {y : v.adicCompletion K |
            Valued.v (y - (f n).val) ≤ WithZero.exp (-(n : ℤ))}
              = (fun y => y - (f n).val) ⁻¹'
                {z : v.adicCompletion K | Valued.v z ≤ WithZero.exp (-(n : ℤ))} := rfl
        rw [hpre]
        exact (isClosed_setOf_valued_le K v _).preimage (continuous_sub_right ((f n).val))
      have hev : ∀ᶠ m in Filter.atTop, (f m).val ∈ {y : v.adicCompletion K |
          Valued.v (y - (f n).val) ≤ WithZero.exp (-(n : ℤ))} := by
        refine Filter.eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
        have h := hf' n m hm
        rw [hcoe n m] at h
        rw [Set.mem_ofPred_eq, Valuation.map_sub_swap]
        exact h
      exact hclosed.mem_of_tendsto hL₀ hev

    have hL₀mem : L₀ ∈ v.adicCompletionIntegers K := by
      rw [mem_adicCompletionIntegers]
      have h0 : Valued.v (L₀ - (f 0).val) ≤ (1 : ℤᵐ⁰) := by
        have h := hbound 0
        simpa using h
      have h1 : Valued.v ((f 0).val) ≤ (1 : ℤᵐ⁰) := (f 0).2
      have hmax : Valued.v ((L₀ - (f 0).val) + (f 0).val) ≤ (1 : ℤᵐ⁰) :=
        Valuation.map_add_le _ h0 h1
      have hL : (L₀ - (f 0).val) + (f 0).val = L₀ := by ring
      rwa [hL] at hmax

    refine ⟨⟨L₀, hL₀mem⟩, fun n => ?_⟩
    have h : Valued.v ((f n).val - L₀) ≤ WithZero.exp (-(n : ℤ)) := by
      rw [Valuation.map_sub_swap]
      exact hbound n
    simp only [Ideal.smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
      mem_completionIdeal_pow]
    have hsub : ((f n - (⟨L₀, hL₀mem⟩ : v.adicCompletionIntegers K) :
        v.adicCompletionIntegers K)).val = (f n).val - L₀ := rfl
    rw [hsub]
    exact h

end Henselian

end HenselianAdicCompletion

end

end

section
section

noncomputable section

namespace AlgebraicCurve
namespace Place

section Henselian

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

open scoped HenselianAdicCompletion

scoped instance isAdicComplete_placeAdicCompletionIntegers :
    IsAdicComplete (maximalIdeal V.adicCompletionIntegers) V.adicCompletionIntegers :=
  inferInstance

end Henselian

end AlgebraicCurve.Place

end
end

end

section
section

set_option maxRecDepth 8000

noncomputable section

namespace TaylorExpansion

section Calculus

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem evalDepth_pow_uniformizer_mul_eq_zero (v : Place K F) :
    ∀ (m : ℕ) (z : ValuationRingCompletion v),
      AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) m
        (algebraMap v.toValuationSubring (ValuationRingCompletion v)
            v.uniformizerSubring ^ m * z) = 0 := by
  intro m
  induction m with
  | zero => intro z; exact mp72a102_t3_evalₐ_zero_depth _ _
  | succ m ih =>
    intro z
    have hkill := mp72a102_t3_evalₐ_succ_mul_eq_zero
      (maximalIdeal v.toValuationSubring) v.uniformizerSubring_mem_maximalIdeal (ih z)
    have hgoal : algebraMap v.toValuationSubring (ValuationRingCompletion v)
          v.uniformizerSubring ^ (m + 1) * z
        = algebraMap v.toValuationSubring (ValuationRingCompletion v) v.uniformizerSubring
          * (algebraMap v.toValuationSubring (ValuationRingCompletion v)
              v.uniformizerSubring ^ m * z) := by
      rw [pow_succ', mul_assoc]
    rw [hgoal]
    exact hkill

end Calculus

section RationalFunctionFieldInstances

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable [HasCanonicalLocalResidueKStar ℚ (RatFunc ℚ)]
variable [HasCanonicalLocalResidueKStar (AlgebraicClosure ℚ) (RatFunc (AlgebraicClosure ℚ))]

end RationalFunctionFieldInstances

end TaylorExpansion

end

end

end

section
section

noncomputable section

namespace AlgebraicCurve

section LocalResidueCompletion

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

variable [HasCanonicalLocalResidueKStar K E]

theorem localResidueCompletion_eq_zero_of_mem_integers (v : Place K E)
    {xHat : v.adicCompletion} (hxh : xHat ∈ v.adicCompletionIntegers) :
    localResidueCompletion v xHat = 0 := by
  rw [localResidueCompletion_spec v xHat (x := 0)
    (by rw [_root_.map_zero, zero_sub]; exact neg_mem hxh)]
  exact _root_.map_zero _

theorem localResidueCompletion_add (v : Place K E)
    (xHat yHat : v.adicCompletion) :
    localResidueCompletion v (xHat + yHat)
      = localResidueCompletion v xHat
        + localResidueCompletion v yHat := by
  obtain ⟨x, hx⟩ := exists_sub_mem_adicCompletionIntegers v xHat
  obtain ⟨y, hy⟩ := exists_sub_mem_adicCompletionIntegers v yHat
  have heq : algebraMap E v.adicCompletion (x + y) - (xHat + yHat)
      = (algebraMap E v.adicCompletion x - xHat) + (algebraMap E v.adicCompletion y - yHat) := by
    rw [map_add]; ring
  rw [localResidueCompletion_spec v xHat hx,
    localResidueCompletion_spec v yHat hy,
    localResidueCompletion_spec v (xHat + yHat) (x := x + y)
      (heq ▸ add_mem hx hy),
    map_add]

end LocalResidueCompletion

end AlgebraicCurve

end
end

end

section
section

noncomputable section

namespace ModularCurve

theorem factorPow_evalₐ {R : Type*} [CommRing R] {I : Ideal R}
    {m n : ℕ} (hle : m ≤ n) (z : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n z)
      = AdicCompletion.evalₐ I m z := by
  rw [← AdicCompletion.factor_eval_eq_evalₐ I z (n := n) (le_of_eq (Ideal.mul_top _)),
    ← AdicCompletion.factor_eval_eq_evalₐ I z (n := m) (le_of_eq (Ideal.mul_top _)),
    AdicCompletion.eval_apply, AdicCompletion.eval_apply, ← z.prop hle]

  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (z.val n)
  rw [← hx]; rfl

section CompletionQuotientEquivalence

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (w : Place K F)

local notation "O_w" => w.toValuationSubring
local notation "𝔪_w" => IsLocalRing.maximalIdeal w.toValuationSubring
local notation "O_W" => w.adicCompletionIntegers
local notation "𝔪_W" => w.heightOneSpectrum.completionIdeal F

theorem quotientEquiv_factorPow {m n : ℕ} (hle : m ≤ n)
    (z : (O_w) ⧸ (𝔪_w) ^ n) :
    Ideal.Quotient.factorPow (𝔪_W) hle (quotientEquiv w n z)
      = quotientEquiv w m (Ideal.Quotient.factorPow (𝔪_w) hle z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [quotientEquiv_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
    quotientEquiv_mk]

def forwardFamily (n : ℕ) :
    ValuationRingCompletion w →+* (O_W) ⧸ (𝔪_W)^n :=
  RingHom.comp ((quotientEquiv w n).toRingHom)
    ((AdicCompletion.evalₐ (𝔪_w) n).toRingHom)

theorem forwardFamily_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (𝔪_W) hle).comp (forwardFamily w n)
      = forwardFamily w m := by
  refine RingHom.ext fun z => ?_
  show Ideal.Quotient.factorPow (𝔪_W) hle
      (quotientEquiv w n (AdicCompletion.evalₐ (𝔪_w) n z))
    = quotientEquiv w m (AdicCompletion.evalₐ (𝔪_w) m z)
  rw [quotientEquiv_factorPow w hle, factorPow_evalₐ hle z]

def forward : ValuationRingCompletion w →+* (O_W) :=
  haveI := isAdicComplete_placeAdicCompletionIntegers w
  IsAdicComplete.liftRingHom (𝔪_W) (forwardFamily w)
    (forwardFamily_compat w)

theorem mk_forward (n : ℕ) (z : ValuationRingCompletion w) :
    Ideal.Quotient.mk ((𝔪_W)^n) (forward w z)
      = quotientEquiv w n (AdicCompletion.evalₐ (𝔪_w) n z) := by
  have := isAdicComplete_placeAdicCompletionIntegers w
  exact IsAdicComplete.mk_liftRingHom (𝔪_W) (forwardFamily w)
    (forwardFamily_compat w) n z

def backwardFamily (n : ℕ) : (O_W) →+* (O_w) ⧸ (𝔪_w)^n :=
  RingHom.comp ((quotientEquiv w n).symm.toRingHom)
    (Ideal.Quotient.mk ((𝔪_W)^n))

theorem backwardFamily_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (𝔪_w) hle).comp (backwardFamily w n)
      = backwardFamily w m := by
  refine RingHom.ext fun y => ?_
  show Ideal.Quotient.factorPow (𝔪_w) hle
      ((quotientEquiv w n).symm (Ideal.Quotient.mk ((𝔪_W)^n) y))
    = (quotientEquiv w m).symm (Ideal.Quotient.mk ((𝔪_W)^m) y)
  apply (quotientEquiv w m).injective
  rw [RingEquiv.apply_symm_apply, ← quotientEquiv_factorPow w hle,
    RingEquiv.apply_symm_apply, Ideal.Quotient.factor_mk]

def backward : (O_W) →+* ValuationRingCompletion w :=
  AdicCompletion.liftRingHom (𝔪_w) (backwardFamily w)
    (backwardFamily_compat w)

theorem evalₐ_backward (n : ℕ) (y : O_W) :
    AdicCompletion.evalₐ (𝔪_w) n (backward w y)
      = (quotientEquiv w n).symm (Ideal.Quotient.mk ((𝔪_W)^n) y) :=
  AdicCompletion.evalₐ_liftRingHom (𝔪_w) (backwardFamily w)
    (backwardFamily_compat w) n y

theorem forward_backward :
    (forward w).comp (backward w) = RingHom.id _ := by
  have := isAdicComplete_placeAdicCompletionIntegers w
  have hfun : (fun y => forward w (backward w y))
      = _root_.id := IsHausdorff.funext' (𝔪_W) (fun n y => by
    rw [mk_forward, evalₐ_backward,
      RingEquiv.apply_symm_apply, _root_.id])
  exact RingHom.ext (fun y => congrFun hfun y)

theorem backward_forward :
    (backward w).comp (forward w) = RingHom.id _ := by
  refine RingHom.ext (fun z => AdicCompletion.ext_evalₐ (fun n => ?_))
  rw [RingHom.comp_apply, evalₐ_backward, mk_forward,
    RingEquiv.symm_apply_apply, RingHom.id_apply]

def ringEquiv : ValuationRingCompletion w ≃+* (O_W) :=
  RingEquiv.ofRingHom (forward w) (backward w)
    (forward_backward w) (backward_forward w)

theorem ringEquiv_apply (z : ValuationRingCompletion w) :
    ringEquiv w z = forward w z := rfl

theorem ringEquiv_of (x : O_w) :
    ringEquiv w (algebraMap (O_w) (ValuationRingCompletion w) x)
      = algebraMap (O_w) (O_W) x := by
  have := isAdicComplete_placeAdicCompletionIntegers w
  have hfun : (fun x => ringEquiv w
        (algebraMap (O_w) (ValuationRingCompletion w) x))
      = algebraMap (O_w) (O_W) := IsHausdorff.funext' (𝔪_W) (fun n x => by
    rw [ringEquiv_apply, mk_forward,
      show algebraMap (O_w) (ValuationRingCompletion w) x
        = AdicCompletion.of (𝔪_w) (O_w) x from rfl,
      AdicCompletion.evalₐ_of, quotientEquiv_mk])
  exact congrFun hfun x

end CompletionQuotientEquivalence

end ModularCurve

end
end

end

section
section

noncomputable section

namespace ModularCurve
namespace Tate

section AgreementDefinition

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]

def TateCohenTateAgreement : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue],
    ∃ (projector : u.adicCompletion →ₗ[K] u.adicCompletion)
      (_hprojector : SameRangeIdemProjectors (tateProj u) projector),
    ∀ (fHat : u.adicCompletion)
      [FiniteDimensional K (LinearMap.range
        (tateCommRestrict projector (lmulK u fHat)
          (lmulK u (algebraMap L u.adicCompletion u.uniformizer))))],
    tateCommTrace projector (lmulK u fHat) (lmulK u (algebraMap L u.adicCompletion u.uniformizer))
      = Algebra.trace K u.ResidueField (localResidueCompletion u fHat)

end AgreementDefinition

section ProjectorIndependence

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]
variable [∀ u : Place K L, u.FiniteResidue]

theorem agreement_of_cohenTateAgreement
    (hFinite : TateCommFinite K L)
    (hCohenTate : TateCohenTateAgreement K L) :
    TateAgreement K L hFinite := by
  intro u _ fHat
  obtain ⟨projector, hprojector, hKernelAgreement⟩ := hCohenTate u
  set uniformizerCompletion := algebraMap L u.adicCompletion u.uniformizer
  have hUniformizerMem : uniformizerCompletion ∈ u.adicCompletionIntegers :=
    (algebraMap_mem_adicCompletionIntegers_iff u _).mpr u.uniformizer_mem
  have hFiniteTrace := hFinite u fHat uniformizerCompletion
  have hFiniteRange : FiniteDimensional K (LinearMap.range
      (tateCommRestrict projector (lmulK u fHat) (lmulK u uniformizerCompletion))) :=
    commFiniteGen u projector hprojector fHat uniformizerCompletion

  show tateRes u fHat uniformizerCompletion = Algebra.trace K u.ResidueField
    (localResidueCompletion u fHat)
  unfold tateRes
  rw [projectorIndep u projector hprojector fHat uniformizerCompletion hUniformizerMem]
  exact hKernelAgreement fHat

end ProjectorIndependence

end ModularCurve.Tate

end

end

end

section
section

noncomputable section

namespace ModularCurve
namespace Tate

section CohenKernelData

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]

structure TateCohenKernelData (u : Place K L) [u.FiniteResidue] where

  projector : u.adicCompletion →ₗ[K] u.adicCompletion

  projector_idem : ∀ x, projector (projector x) = projector x

  range_projector : LinearMap.range (tateProj u) = LinearMap.range projector

  liftκ : u.ResidueField →ₗ[K] LinearMap.range projector

  liftκ_inj : Function.Injective liftκ

  tateComm_mem_range_liftκ : ∀ (fHat : u.adicCompletion) (a : LinearMap.range projector),
    tateCommRestrict projector (lmulK u fHat)
      (lmulK u (algebraMap L u.adicCompletion u.uniformizer)) a ∈ LinearMap.range liftκ

  tateComm_liftκ : ∀ (fHat : u.adicCompletion) (c : u.ResidueField),
    tateCommRestrict projector (lmulK u fHat)
      (lmulK u (algebraMap L u.adicCompletion u.uniformizer)) (liftκ c)
      = liftκ (localResidueCompletion u fHat * c)

variable {u : Place K L} [u.FiniteResidue]

theorem sameRangeIdemProjectorsOfKernelData (D : TateCohenKernelData u) :
    SameRangeIdemProjectors (tateProj u) D.projector where
  idem_pA x := congrFun (congrArg DFunLike.coe (tateProj_idem u)) x
  idem_pA' := D.projector_idem
  range_eq := D.range_projector

end CohenKernelData

section TraceComputation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]
variable {u : Place K L} [u.FiniteResidue]

theorem tateCommTraceOfKernelData (D : TateCohenKernelData u) (fHat : u.adicCompletion)
    [FiniteDimensional K (LinearMap.range
      (tateCommRestrict D.projector (lmulK u fHat)
        (lmulK u (algebraMap L u.adicCompletion u.uniformizer))))] :
    tateCommTrace D.projector (lmulK u fHat)
        (lmulK u (algebraMap L u.adicCompletion u.uniformizer))
      = Algebra.trace K u.ResidueField (localResidueCompletion u fHat) := by
  have : FiniteDimensional K u.ResidueField := Place.FiniteResidue.finite
  set T := tateCommRestrict D.projector (lmulK u fHat)
    (lmulK u (algebraMap L u.adicCompletion u.uniformizer)) with hT
  set W : Submodule K (LinearMap.range D.projector) := LinearMap.range D.liftκ with hW
  have hWfin : FiniteDimensional K W := LinearMap.finiteDimensional_range D.liftκ

  have hrange : LinearMap.range T ≤ W := by
    intro x hx
    obtain ⟨a, rfl⟩ := hx
    exact D.tateComm_mem_range_liftκ fHat a

  have hstab : ∀ x ∈ W, T x ∈ W := by
    intro x hx
    obtain ⟨c, rfl⟩ := hx
    exact ⟨localResidueCompletion u fHat * c, (D.tateComm_liftκ fHat c).symm⟩

  let e : u.ResidueField ≃ₗ[K] W := LinearEquiv.ofInjective D.liftκ D.liftκ_inj
  have he_apply : ∀ c, ((e c : W) : LinearMap.range D.projector) = D.liftκ c := fun c => rfl

  have hconj : T.restrict hstab
      = e.conj (Algebra.lmul K u.ResidueField
          (localResidueCompletion u fHat)) := by
    apply LinearMap.ext
    intro w
    obtain ⟨c, rfl⟩ := e.surjective w
    apply Subtype.ext
    calc ((T.restrict hstab) (e c) : LinearMap.range D.projector)
        = T ((e c : W) : LinearMap.range D.projector) := rfl
      _ = T (D.liftκ c) := by rw [he_apply]
      _ = D.liftκ (localResidueCompletion u fHat * c) := D.tateComm_liftκ fHat c
      _ = ((e (localResidueCompletion u fHat * c) : W) : LinearMap.range D.projector) :=
            (he_apply _).symm
      _ = (((e.conj (Algebra.lmul K u.ResidueField
              (localResidueCompletion u fHat))) (e c) : W)
              : LinearMap.range D.projector) := by
            congr 1
            rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
              LinearEquiv.symm_apply_apply]
            rfl

  have h1 : tateCommTrace D.projector (lmulK u fHat)
        (lmulK u (algebraMap L u.adicCompletion u.uniformizer)) = finrankTrace T := rfl
  have h2 : finrankTrace T = LinearMap.trace K W (T.restrict hstab) :=
    finrankTrace_eq_trace_on_superspace T W hrange hstab
  have h3 : LinearMap.trace K W (T.restrict hstab) =
      LinearMap.trace K W (e.conj (Algebra.lmul K u.ResidueField
        (localResidueCompletion u fHat))) := by
    rw [hconj]
  have h4 := LinearMap.trace_conj' (R := K) (M := u.ResidueField) (N := W)
    (Algebra.lmul K u.ResidueField (localResidueCompletion u fHat)) e
  have h5 : LinearMap.trace K u.ResidueField (Algebra.lmul K u.ResidueField
        (localResidueCompletion u fHat)) =
      Algebra.trace K u.ResidueField (localResidueCompletion u fHat) := rfl
  rw [h1, h2, h3, h4, h5]

end TraceComputation

section Existence

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]

def TateCohenKernelDataExists : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue], Nonempty (TateCohenKernelData u)

end Existence

section MainTheorem

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]

theorem cohenTateAgreementOfKernelData
    (hExists : TateCohenKernelDataExists K L) :
    TateCohenTateAgreement K L := by
  intro u _
  obtain ⟨D⟩ := hExists u
  exact ⟨D.projector, sameRangeIdemProjectorsOfKernelData D,
    fun fHat _ => tateCommTraceOfKernelData D fHat⟩

theorem agreementOfKernelData
    [∀ u : Place K L, u.FiniteResidue]
    (hFinite : TateCommFinite K L)
    (hExists : TateCohenKernelDataExists K L) :
    TateAgreement K L hFinite :=
  agreement_of_cohenTateAgreement hFinite
    (cohenTateAgreementOfKernelData hExists)

end MainTheorem

end ModularCurve.Tate

end

end

end

section
section

noncomputable section

namespace ModularCurve

section LinearWrappers

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]
variable [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
variable [Nontrivial Ω[E⁄K]]

omit [HasPrincipalDivisors K E] [Nontrivial Ω[E⁄K]] in
theorem localResidueCompletion_smul
    (v : Place K E) (c : K) (xHat : v.adicCompletion) :
    localResidueCompletion v (c • xHat)
      = c • localResidueCompletion v xHat := by
  obtain ⟨x, hx⟩ := exists_sub_mem_adicCompletionIntegers v xHat

  have halg : algebraMap E v.adicCompletion (c • x)
      = c • algebraMap E v.adicCompletion x := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K E v.adicCompletion,
      ← Algebra.smul_def]
  have hcx : algebraMap E v.adicCompletion (c • x) - c • xHat
      ∈ v.adicCompletionIntegers := by
    rw [halg, ← smul_sub, Algebra.smul_def,
      IsScalarTower.algebraMap_apply K E v.adicCompletion c]
    refine mul_mem ?_ hx

    exact (algebraMap_mem_adicCompletionIntegers_iff v _).mpr
      (v.algebraMap_mem' c)
  rw [AlgebraicCurve.localResidueCompletion_spec v _ hcx,
    AlgebraicCurve.localResidueCompletion_spec v _ hx, map_smul]

end LinearWrappers

end ModularCurve

end
end

end

section
section

noncomputable section

namespace ModularCurve

section CohenSectionHat

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def cohenSectionHat (u : Place K L) (S : CompletionSection u) :
    u.ResidueField →ₐ[K] u.adicCompletion where
  toRingHom :=
    (u.adicCompletionIntegers.subtype).comp
      ((ringEquiv u).toRingHom.comp S.lift.toRingHom)
  commutes' c := by
    show ((ringEquiv u (S.lift (algebraMap K u.ResidueField c))
        : u.adicCompletionIntegers) : u.adicCompletion)
      = algebraMap K u.adicCompletion c
    rw [S.lift.commutes c,
      IsScalarTower.algebraMap_apply K u.toValuationSubring (ValuationRingCompletion u) c,
      ringEquiv_of u,
      IsScalarTower.algebraMap_apply K L u.adicCompletion c]
    rfl

theorem cohenSectionHat_apply (u : Place K L) (S : CompletionSection u)
    (a : u.ResidueField) :
    cohenSectionHat u S a
      = ((ringEquiv u (S.lift a) : u.adicCompletionIntegers)
          : u.adicCompletion) := rfl

theorem cohenSectionHat_mem_integers (u : Place K L) (S : CompletionSection u)
    (a : u.ResidueField) :
    cohenSectionHat u S a ∈ u.adicCompletionIntegers :=
  (ringEquiv u (S.lift a)).2

theorem cohenSectionHat_mem_adicIntegersKSubmod (u : Place K L)
    (S : CompletionSection u) (a : u.ResidueField) :
    cohenSectionHat u S a ∈ adicIntegersKSubmod u :=
  cohenSectionHat_mem_integers u S a

theorem cohenSectionHat_injective (u : Place K L) (S : CompletionSection u) :
    Function.Injective (cohenSectionHat u S) :=
  (cohenSectionHat u S).toRingHom.injective

end CohenSectionHat

section CohenProjection

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

def cohenProjection (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) :
    u.adicCompletion →ₗ[K] u.adicCompletion :=
  (adicIntegersKSubmod u).subtype ∘ₗ Submodule.projectionOnto (adicIntegersKSubmod u) B hcompl

theorem cohenProjection_mem_integers (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) (x : u.adicCompletion) :
    cohenProjection u B hcompl x ∈ u.adicCompletionIntegers :=
  (Submodule.projectionOnto (adicIntegersKSubmod u) B hcompl x).2

theorem cohenProjection_of_mem (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) {x : u.adicCompletion}
    (hx : x ∈ u.adicCompletionIntegers) :
    cohenProjection u B hcompl x = x :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩)

theorem cohenProjection_of_mem_B (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) {x : u.adicCompletion}
    (hx : x ∈ B) :
    cohenProjection u B hcompl x = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_right hcompl ⟨x, hx⟩)

theorem cohenProjection_idem (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) (x : u.adicCompletion) :
    cohenProjection u B hcompl (cohenProjection u B hcompl x) = cohenProjection u B hcompl x :=
  cohenProjection_of_mem u B hcompl (cohenProjection_mem_integers u B hcompl x)

theorem range_cohenProjection (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) :
    LinearMap.range (cohenProjection u B hcompl) = adicIntegersKSubmod u :=
  le_antisymm (fun _ ⟨y, hy⟩ => hy ▸ cohenProjection_mem_integers u B hcompl y)
    (fun x hx => ⟨x, cohenProjection_of_mem u B hcompl hx⟩)

theorem sub_cohenProjection_mem_B (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) (x : u.adicCompletion) :
    x - cohenProjection u B hcompl x ∈ B := by
  have htop : x ∈ adicIntegersKSubmod u ⊔ B := by
    rw [hcompl.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
  subst hab
  rw [map_add, cohenProjection_of_mem u B hcompl ha,
    cohenProjection_of_mem_B u B hcompl hb, add_zero, add_sub_cancel_left]
  exact hb

end CohenProjection

section SingleTerm

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (B : Submodule K u.adicCompletion) (hcompl : IsCompl (adicIntegersKSubmod u) B)

theorem cohenTateCommRestrict_single_term (fHat : u.adicCompletion)
    (a : LinearMap.range (cohenProjection u B hcompl)) :
    (tateCommRestrict (cohenProjection u B hcompl) (lmulK u fHat)
        (lmulK u (algebraMap L u.adicCompletion u.uniformizer)) a
      : u.adicCompletion)
    = cohenProjection u B hcompl
        (algebraMap L u.adicCompletion u.uniformizer
          * (fHat * (a : u.adicCompletion)
              - cohenProjection u B hcompl (fHat * (a : u.adicCompletion)))) := by
  have haInt : (a : u.adicCompletion) ∈ u.adicCompletionIntegers :=
    (range_cohenProjection u B hcompl ▸ a.2 :
      (a : u.adicCompletion) ∈ adicIntegersKSubmod u)
  have hπ : algebraMap L u.adicCompletion u.uniformizer ∈ u.adicCompletionIntegers :=
    (algebraMap_mem_adicCompletionIntegers_iff u _).mpr u.uniformizer_mem
  have hcomm : lmulK u fHat ∘ₗ lmulK u (algebraMap L u.adicCompletion u.uniformizer)
      = lmulK u (algebraMap L u.adicCompletion u.uniformizer) ∘ₗ lmulK u fHat := by
    refine LinearMap.ext fun x => ?_
    show fHat * (algebraMap L u.adicCompletion u.uniformizer * x) =
      algebraMap L u.adicCompletion u.uniformizer * (fHat * x)
    ring
  rw [tateCommRestrict_apply, tateComm_eq_of_commute hcomm]

  show cohenProjection u B hcompl (_ * (fHat * ↑a - cohenProjection u B hcompl (fHat * ↑a)))
      - cohenProjection u B hcompl (fHat * (_ * ↑a - cohenProjection u B hcompl (_ * ↑a)))
    = cohenProjection u B hcompl (_ * (fHat * ↑a - cohenProjection u B hcompl (fHat * ↑a)))
  rw [cohenProjection_of_mem u B hcompl (mul_mem hπ haInt), sub_self, mul_zero, _root_.map_zero, sub_zero]

end SingleTerm

section CohenLaurentData

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]

structure CohenLaurentData (u : Place K L) [u.FiniteResidue] where

  S : CompletionSection u

  B : Submodule K u.adicCompletion

  hcompl : IsCompl (adicIntegersKSubmod u) B

  ε : B →ₗ[K] u.ResidueField

  shift_sub_mem : ∀ z : B,
    algebraMap L u.adicCompletion u.uniformizer * (z : u.adicCompletion)
      - cohenSectionHat u S (ε z) ∈ B

  ε_principalPart_mul_sectionHat : ∀ (fHat : u.adicCompletion) (c : u.ResidueField),
    ε ⟨fHat * cohenSectionHat u S c
          - cohenProjection u B hcompl (fHat * cohenSectionHat u S c),
        sub_cohenProjection_mem_B u B hcompl _⟩
      = localResidueCompletion u fHat * c

variable {u : Place K L} [u.FiniteResidue] (D : CohenLaurentData u)

theorem cohenProjection_uniformizer_mul_of_mem_B {x : u.adicCompletion} (hx : x ∈ D.B) :
    cohenProjection u D.B D.hcompl
        (algebraMap L u.adicCompletion u.uniformizer * x)
      = cohenSectionHat u D.S (D.ε ⟨x, hx⟩) := by
  have hsplit : algebraMap L u.adicCompletion u.uniformizer * x
      = cohenSectionHat u D.S (D.ε ⟨x, hx⟩)
        + (algebraMap L u.adicCompletion u.uniformizer * x
            - cohenSectionHat u D.S (D.ε ⟨x, hx⟩)) := (add_sub_cancel _ _).symm
  rw [hsplit, map_add, cohenProjection_of_mem u D.B D.hcompl
      (cohenSectionHat_mem_integers u D.S _),
    cohenProjection_of_mem_B u D.B D.hcompl (D.shift_sub_mem ⟨x, hx⟩), add_zero]

end CohenLaurentData

section Construction

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]
variable {u : Place K L} [u.FiniteResidue]

def cohenLiftκ (D : CohenLaurentData u) :
    u.ResidueField →ₗ[K] LinearMap.range (cohenProjection u D.B D.hcompl) where
  toFun c := ⟨cohenSectionHat u D.S c,
    (range_cohenProjection u D.B D.hcompl).symm ▸
      cohenSectionHat_mem_adicIntegersKSubmod u D.S c⟩
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' r a := Subtype.ext ((cohenSectionHat u D.S).toLinearMap.map_smul r a)

theorem cohenLiftκ_coe (D : CohenLaurentData u) (c : u.ResidueField) :
    ((cohenLiftκ D c : LinearMap.range (cohenProjection u D.B D.hcompl)) : u.adicCompletion)
      = cohenSectionHat u D.S c := rfl

theorem cohenLiftκ_injective (D : CohenLaurentData u) :
    Function.Injective (cohenLiftκ D) := by
  intro a b hab
  have hval : cohenSectionHat u D.S a = cohenSectionHat u D.S b :=
    (cohenLiftκ_coe D a).symm.trans
      ((congrArg Subtype.val hab).trans (cohenLiftκ_coe D b))
  exact cohenSectionHat_injective u D.S hval

def tateCohenKernelDataOfCohenLaurentData (D : CohenLaurentData u) :
    TateCohenKernelData u where
  projector := cohenProjection u D.B D.hcompl
  projector_idem := cohenProjection_idem u D.B D.hcompl
  range_projector := (range_tateProj u).trans (range_cohenProjection u D.B D.hcompl).symm
  liftκ := cohenLiftκ D
  liftκ_inj := cohenLiftκ_injective D
  tateComm_mem_range_liftκ fHat a := by

    have hmem := sub_cohenProjection_mem_B u D.B D.hcompl (fHat * (a : u.adicCompletion))
    refine ⟨D.ε ⟨_, hmem⟩, ?_⟩
    apply Subtype.ext
    rw [cohenLiftκ_coe, cohenTateCommRestrict_single_term u D.B D.hcompl fHat a,
      cohenProjection_uniformizer_mul_of_mem_B D hmem]
  tateComm_liftκ fHat c := by
    apply Subtype.ext
    have hmem := sub_cohenProjection_mem_B u D.B D.hcompl (fHat * cohenSectionHat u D.S c)
    rw [cohenLiftκ_coe, cohenTateCommRestrict_single_term u D.B D.hcompl fHat (cohenLiftκ D c),
      cohenLiftκ_coe, cohenProjection_uniformizer_mul_of_mem_B D hmem]
    congr 1
    exact D.ε_principalPart_mul_sectionHat fHat c

end Construction

section Existence

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]

def CohenLaurentDataExists : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue], Nonempty (CohenLaurentData u)

end Existence

section MainTheorem

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]

theorem cohenKernelDataExistsOfCohenLaurentData
    (hExists : CohenLaurentDataExists K L) :
    TateCohenKernelDataExists K L := fun u _ =>
  (hExists u).map tateCohenKernelDataOfCohenLaurentData

end MainTheorem

end ModularCurve

end

end

end

section
section

noncomputable section

namespace ModularCurve
namespace TaylorCoefficients

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem taylorCoefficient_sub (v : Place K F) (S : CompletionSection v) (m : ℕ)
    (x y : ValuationRingCompletion v) :
    aCoeff v S m (x - y) = aCoeff v S m x - aCoeff v S m y := by
  rw [eq_sub_iff_add_eq, ← aCoeff_add, sub_add_cancel]

theorem taylorCoefficient_uniformizerHat_pow_mul_eq_zero_of_lt (v : Place K F)
    (S : CompletionSection v) {k m : ℕ} (hk : k < m)
    (x : ValuationRingCompletion v) :
    aCoeff v S k ((algebraMap v.toValuationSubring (ValuationRingCompletion v)
      v.uniformizerSubring) ^ m * x) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + j + 1 = k + (j + 1) from by omega, pow_add, mul_assoc]
  have hsh := aCoeff_shift_pow v S 0 k
    ((algebraMap v.toValuationSubring (ValuationRingCompletion v)
      v.uniformizerSubring) ^ (j + 1) * x)
  rw [Nat.zero_add] at hsh
  rw [hsh, aCoeff_zero]

  show residueMap v _ = 0
  rw [pow_succ', mul_assoc, map_mul, lg37_residueHat_algebraMap,
    (IsLocalRing.residue_eq_zero_iff _).mpr v.uniformizerSubring_mem_maximalIdeal, zero_mul]

theorem taylorChoice_eq_taylorCoefficient (v : Place K F) (S : CompletionSection v)
    (n : ℕ) (x : ValuationRingCompletion v) {k : ℕ} (hk : k < n) :
    Classical.choose (mp72a102_t3_sigma_taylor_expansion v S n x) k = aCoeff v S k x := by
  set cc := Classical.choose (mp72a102_t3_sigma_taylor_expansion v S n x)
  have hcc := Classical.choose_spec (mp72a102_t3_sigma_taylor_expansion v S n x)
  set cc' := Classical.choose (mp72a102_t3_sigma_taylor_expansion v S (k + 1) x) with hcc'_def
  have hcc' := Classical.choose_spec (mp72a102_t3_sigma_taylor_expansion v S (k + 1) x)

  have hfac := mp72a102_t3_evalₐ_factor (maximalIdeal v.toValuationSubring) hk
    (x - ∑ i ∈ Finset.range n, S.lift (cc i)
      * algebraMap v.toValuationSubring (ValuationRingCompletion v) v.uniformizerSubring ^ i)
  rw [hcc, _root_.map_zero] at hfac
  have htail : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (k + 1)
      (∑ i ∈ Finset.Ico (k + 1) n, S.lift (cc i)
        * algebraMap v.toValuationSubring (ValuationRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hi).1
    have heq : S.lift (cc (k + 1 + j))
        * algebraMap v.toValuationSubring (ValuationRingCompletion v)
            v.uniformizerSubring ^ (k + 1 + j)
        = algebraMap v.toValuationSubring (ValuationRingCompletion v)
              v.uniformizerSubring ^ (k + 1)
          * (algebraMap v.toValuationSubring (ValuationRingCompletion v)
              v.uniformizerSubring ^ j * S.lift (cc (k + 1 + j))) := by
      rw [pow_add]; ring
    rw [heq]
    exact TaylorExpansion.evalDepth_pow_uniformizer_mul_eq_zero v (k + 1) _
  have hhead : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (k + 1)
      (x - ∑ i ∈ Finset.range (k + 1), S.lift (cc i)
        * algebraMap v.toValuationSubring (ValuationRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    have hsplit : x - ∑ i ∈ Finset.range (k + 1), S.lift (cc i)
          * algebraMap v.toValuationSubring (ValuationRingCompletion v)
              v.uniformizerSubring ^ i
        = (x - ∑ i ∈ Finset.range n, S.lift (cc i)
            * algebraMap v.toValuationSubring (ValuationRingCompletion v)
                v.uniformizerSubring ^ i)
          + ∑ i ∈ Finset.Ico (k + 1) n, S.lift (cc i)
            * algebraMap v.toValuationSubring (ValuationRingCompletion v)
                v.uniformizerSubring ^ i := by
      rw [show Finset.range n = Finset.range (k + 1) ∪ Finset.Ico (k + 1) n from by
          simp only [Finset.range_eq_Ico]
          exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hk).symm,
        Finset.sum_union (by
          rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 (k + 1) n)]
      ring
    rw [hsplit, map_add, ← hfac, htail, add_zero]

  have key : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (k + 1)
      (∑ i ∈ Finset.range (k + 1), S.lift ((fun i => cc' i - cc i) i)
        * algebraMap v.toValuationSubring (ValuationRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    have e1 : (∑ i ∈ Finset.range (k + 1), S.lift (cc' i - cc i)
          * algebraMap v.toValuationSubring (ValuationRingCompletion v)
              v.uniformizerSubring ^ i)
        = (x - ∑ i ∈ Finset.range (k + 1), S.lift (cc i)
            * algebraMap v.toValuationSubring (ValuationRingCompletion v)
                v.uniformizerSubring ^ i)
          - (x - ∑ i ∈ Finset.range (k + 1), S.lift (cc' i)
            * algebraMap v.toValuationSubring (ValuationRingCompletion v)
                v.uniformizerSubring ^ i) := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [map_sub, sub_mul]),
        Finset.sum_sub_distrib]
      ring
    rw [e1, map_sub, hhead, hcc', sub_zero]
  have hzero := Mp72a103T2.mp72a103_t2_taylor_coeff_eq_zero_of_depth v S (k + 1)
    (fun i => cc' i - cc i) key k (Nat.lt_succ_self k)
  have h := (sub_eq_zero.mp hzero).symm
  simp only [aCoeff, ← hcc'_def]
  exact h

theorem exists_approximant (v : Place K F) (S : CompletionSection v)
    (a : v.ResidueField) (M : ℕ) :
    ∃ ℓ : v.toValuationSubring, IsLocalRing.residue _ ℓ = a
      ∧ ∀ k, 1 ≤ k → k ≤ M →
        aCoeff v S k (algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ) = 0 := by
  induction M with
  | zero =>
    obtain ⟨ℓ, hℓ⟩ := IsLocalRing.residue_surjective a
    exact ⟨ℓ, hℓ, fun k hk1 hk0 => absurd (hk1.trans hk0) (by omega)⟩
  | succ M ih =>
    obtain ⟨ℓ, hres, hvan⟩ := ih

    set b := aCoeff v S (M + 1)
      (algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ) with hb
    obtain ⟨n, hn⟩ := IsLocalRing.residue_surjective b
    refine ⟨ℓ - n * v.uniformizerSubring ^ (M + 1), ?_, ?_⟩
    · rw [map_sub, map_mul, map_pow, hres, sub_eq_self, mul_eq_zero]
      right
      exact pow_eq_zero_iff (by omega) |>.mpr
        ((IsLocalRing.residue_eq_zero_iff _).mpr v.uniformizerSubring_mem_maximalIdeal)
    · intro k hk1 hkM
      rw [map_sub, map_mul, map_pow, taylorCoefficient_sub,
        mul_comm (algebraMap _ _ n) _]
      rcases Nat.lt_or_ge k (M + 1) with hk | hk
      ·
        rw [hvan k hk1 (Nat.lt_succ_iff.mp hk),
          taylorCoefficient_uniformizerHat_pow_mul_eq_zero_of_lt v S hk, sub_zero]
      ·
        have hkeq : k = M + 1 := le_antisymm hkM hk
        subst hkeq
        rw [← hb]
        have hsh := aCoeff_shift_pow v S 0 (M + 1)
          (algebraMap v.toValuationSubring (ValuationRingCompletion v) n)
        rw [Nat.zero_add] at hsh
        rw [hsh, aCoeff_zero, lg37_residueHat_algebraMap, hn, sub_self]

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

end ModularCurve.TaylorCoefficients

end

end

end

section
section

noncomputable section

section

namespace ModularCurve

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

section CoefficientProperties

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem taylorCoefficient_section_lift_mul (v : Place K F)
    (S : CompletionSection v) (m : ℕ) (a : v.ResidueField)
    (x : ValuationRingCompletion v) :
    aCoeff v S m (S.lift a * x) = a * aCoeff v S m x := by
  have hx := Classical.choose_spec (mp72a102_t3_sigma_taylor_expansion v S (m + 1) x)
  have hax' := Classical.choose_spec
    (mp72a102_t3_sigma_taylor_expansion v S (m + 1) (S.lift a * x))
  set ax := Classical.choose (mp72a102_t3_sigma_taylor_expansion v S (m + 1) x)
    with hax_def
  set aax := Classical.choose
    (mp72a102_t3_sigma_taylor_expansion v S (m + 1) (S.lift a * x)) with haax_def

  have hsmul : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (m + 1)
      ((S.lift a * x)
        - ∑ i ∈ Finset.range (m + 1),
            S.lift ((fun i => a * ax i) i)
          * algebraMap v.toValuationSubring (ValuationRingCompletion v)
              v.uniformizerSubring ^ i) = 0 := by
    have e : (S.lift a * x)
          - ∑ i ∈ Finset.range (m + 1), S.lift (a * ax i)
            * algebraMap v.toValuationSubring (ValuationRingCompletion v)
                v.uniformizerSubring ^ i
        = S.lift a
          * (x - ∑ i ∈ Finset.range (m + 1), S.lift (ax i)
              * algebraMap v.toValuationSubring (ValuationRingCompletion v)
                  v.uniformizerSubring ^ i) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_mul, mul_assoc]
    rw [e, mp72a102_t3_evalDepth_mul, hx, mul_zero]

  have key : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (m + 1)
      (∑ i ∈ Finset.range (m + 1),
          S.lift ((fun i => a * ax i - aax i) i)
        * algebraMap v.toValuationSubring (ValuationRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    have e1 : (∑ i ∈ Finset.range (m + 1),
            S.lift (a * ax i - aax i)
          * algebraMap v.toValuationSubring (ValuationRingCompletion v)
              v.uniformizerSubring ^ i)
        = ((S.lift a * x)
            - ∑ i ∈ Finset.range (m + 1), S.lift (aax i)
              * algebraMap v.toValuationSubring (ValuationRingCompletion v)
                  v.uniformizerSubring ^ i)
          - ((S.lift a * x)
            - ∑ i ∈ Finset.range (m + 1), S.lift (a * ax i)
              * algebraMap v.toValuationSubring (ValuationRingCompletion v)
                  v.uniformizerSubring ^ i) := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [map_sub, sub_mul]),
        Finset.sum_sub_distrib]
      ring
    rw [e1, map_sub, hax', hsmul, sub_zero]
  have hzero := mp72a103_t2_taylor_coeff_eq_zero_of_depth v S (m + 1)
    (fun i => a * ax i - aax i) key m (Nat.lt_succ_self m)
  have han : aax m = a * ax m := (sub_eq_zero.mp hzero).symm
  simp only [aCoeff, ← hax_def, ← haax_def]
  exact han

end CoefficientProperties

end ModularCurve

end

end

end

end

section
section

noncomputable section

section

namespace ModularCurve

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

section CoefficientProperties

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem taylorCoefficient_eq_zero_of_evalDepth_zero (v : Place K F)
    (S : CompletionSection v) {n : ℕ} (w : ValuationRingCompletion v)
    (hw : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) n w = 0)
    {k : ℕ} (hk : k < n) :
    aCoeff v S k w = 0 := by
  have hspec := Classical.choose_spec (mp72a102_t3_sigma_taylor_expansion v S n w)
  set cc := Classical.choose (mp72a102_t3_sigma_taylor_expansion v S n w) with hcc_def
  have hsum : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) n
      (∑ i ∈ Finset.range n, S.lift ((fun i => cc i) i)
        * algebraMap v.toValuationSubring (ValuationRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    have e : (∑ i ∈ Finset.range n, S.lift (cc i)
          * algebraMap v.toValuationSubring (ValuationRingCompletion v)
              v.uniformizerSubring ^ i)
        = w - (w - ∑ i ∈ Finset.range n, S.lift (cc i)
            * algebraMap v.toValuationSubring (ValuationRingCompletion v)
                v.uniformizerSubring ^ i) := by ring
    simp only at e ⊢
    rw [e, map_sub, hw, hspec, sub_zero]
  have hzero := mp72a103_t2_taylor_coeff_eq_zero_of_depth v S n
    (fun i => cc i) hsum k hk
  rw [← TaylorCoefficients.taylorChoice_eq_taylorCoefficient v S n w hk, ← hcc_def]
  exact hzero

theorem residueFunctional_approximant_mul (v : Place K F)
    (S : CompletionSection v) (ℓ : v.toValuationSubring) (M : ℕ)
    (hvan : ∀ k, 1 ≤ k → k ≤ M →
      aCoeff v S k (algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ) = 0)
    (g : F) (hg : g ∈ v.poleSubmodule (M + 1)) :
    resStar v S ((ℓ : F) * g) = IsLocalRing.residue _ ℓ * resStar v S g := by
  set a := IsLocalRing.residue _ ℓ with ha

  have hgN : (-v.ord g).toNat ≤ M + 1 := by
    rcases eq_or_ne g 0 with rfl | hg0
    · rw [v.ord_zero]; simp
    · have := (v.mem_poleSubmodule_iff_ord hg0).mp hg
      omega
  have hlgN : (-v.ord ((ℓ : F) * g)).toNat ≤ M + 1 := by
    rcases eq_or_ne ((ℓ : F) * g) 0 with h0 | hlg0
    · rw [h0, v.ord_zero]; simp
    · have hg0 : g ≠ 0 := right_ne_zero_of_mul hlg0
      have hl0 : (ℓ : F) ≠ 0 := left_ne_zero_of_mul hlg0
      have hge := (v.mem_poleSubmodule_iff_ord hg0).mp hg
      have hlge : (0 : ℤ) ≤ v.ord (ℓ : F) := (v.mem_iff_ord_nonneg hl0).mp ℓ.2
      rw [v.ord_mul hl0 hg0]
      omega

  rw [← aCoeff_clearedHat_of_le v S ((ℓ : F) * g) hlgN,
    ← aCoeff_clearedHat_of_le v S g hgN]
  set x := clearedHat v g hgN with hx_def
  have hιℓx : clearedHat v ((ℓ : F) * g) hlgN
      = algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ * x := by
    rw [hx_def]
    unfold clearedHat
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    push_cast
    ring
  rw [hιℓx]

  have hsplit : algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ * x
      = S.lift a * x
        + (algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ - S.lift a) * x := by
    ring
  rw [hsplit, aCoeff_add]

  rw [taylorCoefficient_section_lift_mul v S (M + 1) a x]

  suffices hsnd : aCoeff v S (M + 1)
      ((algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ - S.lift a) * x)
      = 0 by rw [hsnd, add_zero]

  set x' := algebraMap v.toValuationSubring (ValuationRingCompletion v)
    ⟨v.uniformizer ^ (M + 1) * g, (v.mem_poleSubmodule).mp hg⟩ with hx'_def
  have hxfac : x = algebraMap v.toValuationSubring (ValuationRingCompletion v)
      v.uniformizerSubring * x' := by
    rw [hx_def, hx'_def]
    unfold clearedHat
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    push_cast [v.coe_uniformizerSubring]
    ring
  rw [hxfac, show
    (algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ - S.lift a)
        * (algebraMap v.toValuationSubring (ValuationRingCompletion v)
            v.uniformizerSubring * x')
      = algebraMap v.toValuationSubring (ValuationRingCompletion v) v.uniformizerSubring
        * ((algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ - S.lift a)
          * x') from by ring,
    aCoeff_shift]

  have hev : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (M + 1)
      (algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ - S.lift a) = 0 := by
    have hspec := Classical.choose_spec
      (mp72a102_t3_sigma_taylor_expansion v S (M + 1)
        (algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ))
    set cc := Classical.choose (mp72a102_t3_sigma_taylor_expansion v S (M + 1)
        (algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ)) with hcc_def
    have hcc : ∀ k, k < M + 1 → cc k
        = aCoeff v S k (algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ) :=
      fun k hk => hcc_def ▸ TaylorCoefficients.taylorChoice_eq_taylorCoefficient v S (M + 1) _ hk
    suffices hsum : (∑ i ∈ Finset.range (M + 1), S.lift (cc i)
        * algebraMap v.toValuationSubring (ValuationRingCompletion v)
            v.uniformizerSubring ^ i) = S.lift a by
      rw [← hsum]; exact hspec
    rw [Finset.sum_eq_single 0
      (fun i hi hi0 => by
        rw [hcc i (Finset.mem_range.mp hi),
          hvan i (Nat.one_le_iff_ne_zero.mpr hi0)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
          _root_.map_zero, zero_mul])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      pow_zero, mul_one, hcc 0 (by omega), aCoeff_zero,
      lg37_residueHat_algebraMap, ← ha]

  exact taylorCoefficient_eq_zero_of_evalDepth_zero v S
    ((algebraMap v.toValuationSubring (ValuationRingCompletion v) ℓ - S.lift a) * x')
    (by rw [map_mul, hev, zero_mul]) (Nat.lt_succ_self M)

end CoefficientProperties

end ModularCurve

end

end

end

end

section
section

noncomputable section

namespace ModularCurve

section Approximant

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem approximant_evalₐ_sub_lift_eq_zero (u : Place K L) (S : CompletionSection u)
    {ℓ : u.toValuationSubring} {M : ℕ}
    (hvan : ∀ k, 1 ≤ k → k ≤ M →
      aCoeff u S k (algebraMap u.toValuationSubring (ValuationRingCompletion u) ℓ) = 0) :
    AdicCompletion.evalₐ (maximalIdeal u.toValuationSubring) (M + 1)
      (algebraMap u.toValuationSubring (ValuationRingCompletion u) ℓ
        - S.lift (IsLocalRing.residue _ ℓ)) = 0 := by
  set a := IsLocalRing.residue _ ℓ with ha
  have hspec := Classical.choose_spec
    (mp72a102_t3_sigma_taylor_expansion u S (M + 1)
      (algebraMap u.toValuationSubring (ValuationRingCompletion u) ℓ))
  set cc := Classical.choose (mp72a102_t3_sigma_taylor_expansion u S (M + 1)
      (algebraMap u.toValuationSubring (ValuationRingCompletion u) ℓ)) with hcc_def
  have hcc : ∀ k, k < M + 1 → cc k
      = aCoeff u S k (algebraMap u.toValuationSubring (ValuationRingCompletion u) ℓ) :=
    fun k hk => hcc_def ▸ TaylorCoefficients.taylorChoice_eq_taylorCoefficient u S (M + 1) _ hk
  suffices hsum : (∑ i ∈ Finset.range (M + 1), S.lift (cc i)
      * algebraMap u.toValuationSubring (ValuationRingCompletion u)
          u.uniformizerSubring ^ i) = S.lift a by
    rw [← hsum]; exact hspec
  rw [Finset.sum_eq_single 0
    (fun i hi hi0 => by
      rw [hcc i (Finset.mem_range.mp hi),
        hvan i (Nat.one_le_iff_ne_zero.mpr hi0)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
        _root_.map_zero, zero_mul])
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
    pow_zero, mul_one, hcc 0 (by omega), aCoeff_zero,
    lg37_residueHat_algebraMap, ← ha]

end Approximant

section CompletionIdealBridge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

theorem mem_completionIdeal_pow_of_evalₐ_eq_zero (n : ℕ)
    (z : ValuationRingCompletion u)
    (hz : AdicCompletion.evalₐ (maximalIdeal u.toValuationSubring) n z = 0) :
    ringEquiv u z ∈ (u.heightOneSpectrum.completionIdeal L) ^ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ringEquiv_apply,
    mk_forward u n z, hz, _root_.map_zero]

theorem valued_algebraMap_uniformizer :
    Valued.v (algebraMap L u.adicCompletion u.uniformizer) = WithZero.exp (-1 : ℤ) := by
  rw [show algebraMap L u.adicCompletion u.uniformizer
      = ((u.uniformizer : L) : u.adicCompletion) from rfl,
    valuedAdicCompletion_eq_valuation' (K := L) u.heightOneSpectrum,
    show u.heightOneSpectrum.valuation L u.uniformizer = u.adicValuation u.uniformizer
      from rfl,
    show u.adicValuation u.uniformizer = WithZero.exp (-(u.ord u.uniformizer)) from by
      rw [Place.ord, neg_neg,
        WithZero.exp_log (u.adicValuation_ne_zero u.uniformizer_ne_zero)],
    u.ord_uniformizer]

theorem evalDepth_mul_mem_integers (n : ℕ) (z : ValuationRingCompletion u)
    (hz : AdicCompletion.evalₐ (maximalIdeal u.toValuationSubring) n z = 0)
    (fHat : u.adicCompletion)
    (hfHat : (algebraMap L u.adicCompletion u.uniformizer)^n * fHat ∈ u.adicCompletionIntegers) :
    ((ringEquiv u z : u.adicCompletionIntegers) : u.adicCompletion) * fHat
      ∈ u.adicCompletionIntegers := by
  rw [mem_adicCompletionIntegers, map_mul]

  have hzmem := mem_completionIdeal_pow_of_evalₐ_eq_zero u n z hz
  have hzval : Valued.v
      ((ringEquiv u z : u.adicCompletionIntegers) : u.adicCompletion)
      ≤ WithZero.exp (-(n : ℤ)) := by
    rw [WithZero.exp_eq_coe_ofAdd]
    exact (mem_completionIdeal_pow L u.heightOneSpectrum
      (ringEquiv u z)).mp hzmem

  have hπval : Valued.v ((algebraMap L u.adicCompletion u.uniformizer)^n)
      = WithZero.exp (-(n : ℤ)) := by
    rw [map_pow, valued_algebraMap_uniformizer u, ← WithZero.exp_nsmul]
    congr 1; ring
  have hfhval : Valued.v fHat ≤ WithZero.exp (n : ℤ) := by
    have h1 : Valued.v ((algebraMap L u.adicCompletion u.uniformizer)^n * fHat) ≤ 1 := hfHat
    rw [map_mul, hπval] at h1
    calc Valued.v fHat
        = WithZero.exp (n : ℤ) * (WithZero.exp (-(n : ℤ)) * Valued.v fHat) := by
          rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (n : ℤ) * 1 := mul_le_mul_of_nonneg_left h1 (zero_le)
      _ = WithZero.exp (n : ℤ) := mul_one _

  calc Valued.v ((ringEquiv u z : u.adicCompletionIntegers)
          : u.adicCompletion) * Valued.v fHat
      ≤ WithZero.exp (-(n : ℤ)) * WithZero.exp (n : ℤ) := mul_le_mul' hzval hfhval
    _ = WithZero.exp ((-(n : ℤ)) + (n : ℤ)) := (WithZero.exp_add _ _).symm
    _ = 1 := by rw [_root_.neg_add_cancel, WithZero.exp_zero]

end CompletionIdealBridge

section ResidueCompletionProperties

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [IsCurveOver K L] [PerfectField K]

theorem localResidueCompletion_sub (u : Place K L) (xHat yHat : u.adicCompletion) :
    localResidueCompletion u (xHat - yHat)
      = localResidueCompletion u xHat
        - localResidueCompletion u yHat := by
  rw [eq_sub_iff_add_eq, ← localResidueCompletion_add, sub_add_cancel]

omit [IsCurveOver K L] [PerfectField K] in
theorem algebraMap_sub_cohenSectionHat_eq_completionIntegers (u : Place K L)
    (S : CompletionSection u) (ℓ : u.toValuationSubring) :
    algebraMap L u.adicCompletion (ℓ : L)
        - cohenSectionHat u S (IsLocalRing.residue _ ℓ)
      = ((ringEquiv u
            (algebraMap u.toValuationSubring (ValuationRingCompletion u) ℓ
              - S.lift (IsLocalRing.residue _ ℓ))
          : u.adicCompletionIntegers) : u.adicCompletion) := by
  have hℓ : algebraMap L u.adicCompletion (ℓ : L)
      = ((ringEquiv u
            (algebraMap u.toValuationSubring (ValuationRingCompletion u) ℓ)
          : u.adicCompletionIntegers) : u.adicCompletion) := by
    rw [ringEquiv_of u ℓ]; rfl
  rw [hℓ, cohenSectionHat_apply, map_sub]
  exact (AddSubgroupClass.coe_sub _ _).symm

theorem localResidueCompletion_mul_cohenSectionHat
    (u : Place K L) (S : CompletionSection u)
    (fHat : u.adicCompletion) (c : u.ResidueField) :
    localResidueCompletion u (fHat * cohenSectionHat u S c)
      = localResidueCompletion u fHat * c := by

  obtain ⟨f, hf⟩ := exists_sub_mem_adicCompletionIntegers u fHat

  rcases (em (f ∈ u.toValuationSubring)) with hfmem | hfnmem
  · have hfh_mem : fHat ∈ u.adicCompletionIntegers := by
      have hfhat : algebraMap L u.adicCompletion f ∈ u.adicCompletionIntegers :=
        (algebraMap_mem_adicCompletionIntegers_iff u f).mpr hfmem
      have hsub : algebraMap L u.adicCompletion f
          - (algebraMap L u.adicCompletion f - fHat) = fHat := by ring
      exact hsub ▸ sub_mem hfhat hf
    rw [localResidueCompletion_eq_zero_of_mem_integers u hfh_mem, zero_mul,
      localResidueCompletion_eq_zero_of_mem_integers u
        (mul_mem hfh_mem (cohenSectionHat_mem_integers u S c))]

  have hf0 : f ≠ 0 := fun h => hfnmem (h ▸ zero_mem _)
  have hord_neg : u.ord f < 0 :=
    not_le.mp (fun h => hfnmem ((u.mem_iff_ord_nonneg hf0).mpr h))
  set M := (-u.ord f).toNat with hM_def
  have hM_eq : (M : ℤ) = -u.ord f := Int.toNat_of_nonneg (by omega)

  have hfpole : f ∈ u.poleSubmodule (M + 1) := by
    rw [u.mem_poleSubmodule_iff_ord hf0]; omega

  obtain ⟨ℓ, hℓres, hℓvan⟩ := TaylorCoefficients.exists_approximant u S c M

  have hResidueMul : resStar u S ((ℓ : L) * f) = c * resStar u S f := by
    rw [← hℓres]
    exact residueFunctional_approximant_mul u S ℓ M hℓvan f hfpole

  have hLocalResidue : localResidueCompletion u fHat = resStar u S f := by
    rw [AlgebraicCurve.localResidueCompletion_spec u fHat hf, localResidue_eq_resStar u S f]

  have hgap : algebraMap L u.adicCompletion ((ℓ : L) * f) - fHat * cohenSectionHat u S c
      ∈ u.adicCompletionIntegers := by
    have hℓhat_mem : algebraMap L u.adicCompletion (ℓ : L) ∈ u.adicCompletionIntegers :=
      (algebraMap_mem_adicCompletionIntegers_iff u _).mpr ℓ.2

    have hfirst : algebraMap L u.adicCompletion (ℓ : L)
        * (algebraMap L u.adicCompletion f - fHat) ∈ u.adicCompletionIntegers :=
      mul_mem hℓhat_mem hf

    have hsecond : (algebraMap L u.adicCompletion (ℓ : L)
        - cohenSectionHat u S c) * fHat ∈ u.adicCompletionIntegers := by
      rw [← hℓres, algebraMap_sub_cohenSectionHat_eq_completionIntegers u S ℓ]
      refine evalDepth_mul_mem_integers u (M + 1) _
        (approximant_evalₐ_sub_lift_eq_zero u S hℓvan) fHat ?_

      have hπmem : algebraMap L u.adicCompletion u.uniformizer ^ (M + 1)
          ∈ u.adicCompletionIntegers := pow_mem
        ((algebraMap_mem_adicCompletionIntegers_iff u _).mpr
          u.uniformizer_mem) _
      have hπf : algebraMap L u.adicCompletion u.uniformizer ^ (M + 1)
          * algebraMap L u.adicCompletion f ∈ u.adicCompletionIntegers := by
        rw [← map_pow, ← map_mul]
        exact (algebraMap_mem_adicCompletionIntegers_iff u _).mpr
          ((u.mem_poleSubmodule).mp hfpole)
      have hdecomp : algebraMap L u.adicCompletion u.uniformizer ^ (M + 1) * fHat
          = algebraMap L u.adicCompletion u.uniformizer ^ (M + 1)
              * algebraMap L u.adicCompletion f
            - algebraMap L u.adicCompletion u.uniformizer ^ (M + 1)
              * (algebraMap L u.adicCompletion f - fHat) := by ring
      rw [hdecomp]; exact sub_mem hπf (mul_mem hπmem hf)

    have hdecomp : algebraMap L u.adicCompletion ((ℓ : L) * f)
          - fHat * cohenSectionHat u S c
        = algebraMap L u.adicCompletion (ℓ : L)
            * (algebraMap L u.adicCompletion f - fHat)
          + (algebraMap L u.adicCompletion (ℓ : L)
              - cohenSectionHat u S c) * fHat := by
      rw [map_mul]; ring
    rw [hdecomp]; exact add_mem hfirst hsecond

  rw [AlgebraicCurve.localResidueCompletion_spec u _ hgap,
    localResidue_eq_resStar u S ((ℓ : L) * f), hResidueMul, hLocalResidue, mul_comm]

end ResidueCompletionProperties

section CompletionExistence

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]

structure CohenLaurentCompletion (u : Place K L) [u.FiniteResidue] where

  S : CompletionSection u

  B : Submodule K u.adicCompletion

  hcompl : IsCompl (adicIntegersKSubmod u) B

  shift_sub_mem : ∀ z : B,
    algebraMap L u.adicCompletion u.uniformizer * (z : u.adicCompletion)
      - cohenSectionHat u S (localResidueCompletion u (z : u.adicCompletion)) ∈ B

variable (K L) in

def CohenLaurentCompletionExists : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue], Nonempty (CohenLaurentCompletion u)

end CompletionExistence

section Construction

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [IsCurveOver K L] [PerfectField K]
variable {u : Place K L} [u.FiniteResidue]

def localResidueCompletionₗ (u : Place K L) : u.adicCompletion →ₗ[K] u.ResidueField where
  toFun := localResidueCompletion u
  map_add' := localResidueCompletion_add u
  map_smul' c x := by
    rw [RingHom.id_apply]; exact localResidueCompletion_smul u c x

def cohenLaurentDataOfCompletion (C : CohenLaurentCompletion u) :
    CohenLaurentData u where
  S := C.S
  B := C.B
  hcompl := C.hcompl
  ε := (localResidueCompletionₗ u).comp C.B.subtype
  shift_sub_mem z := C.shift_sub_mem z
  ε_principalPart_mul_sectionHat fHat c := by

    show localResidueCompletion u
        (fHat * cohenSectionHat u C.S c
          - cohenProjection u C.B C.hcompl (fHat * cohenSectionHat u C.S c))
      = localResidueCompletion u fHat * c
    rw [localResidueCompletion_sub u,
      localResidueCompletion_eq_zero_of_mem_integers u
        (cohenProjection_mem_integers u C.B C.hcompl _),
      sub_zero, localResidueCompletion_mul_cohenSectionHat u C.S fHat c]

end Construction

section MainTheorem

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [IsCurveOver K L] [PerfectField K]

theorem cohenLaurentDataExistsOfCompletionExists
    (hCompletion : CohenLaurentCompletionExists K L) :
    CohenLaurentDataExists K L := fun u _ =>
  (hCompletion u).map cohenLaurentDataOfCompletion

theorem cohenKernelDataExistsOfCompletionExists
    (hCompletion : CohenLaurentCompletionExists K L) :
    TateCohenKernelDataExists K L :=
  cohenKernelDataExistsOfCohenLaurentData
    (cohenLaurentDataExistsOfCompletionExists hCompletion)

end MainTheorem

end ModularCurve

end
end

end

section
section

noncomputable section

namespace ModularCurve

section Uniformizer

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

abbrev uniformizerHat : u.adicCompletion := algebraMap L u.adicCompletion u.uniformizer

theorem uniformizerHat_ne_zero : uniformizerHat u ≠ 0 :=
  fun h => u.uniformizer_ne_zero
    ((map_eq_zero_iff _ (algebraMap L u.adicCompletion).injective).mp h)

theorem uniformizerHat_mem_integers : uniformizerHat u ∈ u.adicCompletionIntegers :=
  (algebraMap_mem_adicCompletionIntegers_iff u _).mpr u.uniformizer_mem

theorem irreducible_uniformizerHat :
    Irreducible (⟨uniformizerHat u, uniformizerHat_mem_integers u⟩
      : u.adicCompletionIntegers) := by
  refine (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (adicCompletion.maximalIdeal_eq_span_uniformizer L u.heightOneSpectrum ?_)
  rw [valued_algebraMap_uniformizer u, WithZero.exp_eq_coe_ofAdd]

end Uniformizer

section CohenPhi

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (S : CompletionSection u)

def cohenΦ : (ℕ →₀ u.ResidueField) →ₗ[K] u.adicCompletion :=
  Finsupp.lsum K fun j =>
    lmulK u ((uniformizerHat u)⁻¹ ^ (j + 1)) ∘ₗ (cohenSectionHat u S).toLinearMap

theorem cohenΦ_apply (δ : ℕ →₀ u.ResidueField) :
    cohenΦ u S δ = δ.sum fun j c => (uniformizerHat u)⁻¹ ^ (j + 1) * cohenSectionHat u S c := by
  rw [cohenΦ, Finsupp.coe_lsum]; rfl

theorem cohenΦ_single (j : ℕ) (c : u.ResidueField) :
    cohenΦ u S (Finsupp.single j c)
      = (uniformizerHat u)⁻¹ ^ (j + 1) * cohenSectionHat u S c := by
  rw [cohenΦ_apply, Finsupp.sum_single_index]
  rw [_root_.map_zero, mul_zero]

def cohenB : Submodule K u.adicCompletion := LinearMap.range (cohenΦ u S)

theorem monomial_mem_cohenB (j : ℕ) (c : u.ResidueField) :
    (uniformizerHat u)⁻¹ ^ (j + 1) * cohenSectionHat u S c ∈ cohenB u S :=
  ⟨Finsupp.single j c, cohenΦ_single u S j c⟩

end CohenPhi

section LocalResidueMonomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [IsCurveOver K L] [PerfectField K] (u : Place K L)

theorem localResidueCompletion_uniformizerHat_inv (S : CompletionSection u) :
    localResidueCompletion u ((uniformizerHat u)⁻¹) = 1 := by
  rw [show (uniformizerHat u)⁻¹ = algebraMap L u.adicCompletion (u.uniformizer)⁻¹ from
      (map_inv₀ (algebraMap L u.adicCompletion) _).symm,
    AlgebraicCurve.localResidueCompletion_algebraMap u, localResidue_eq_resStar u S,
    resStar_simplePole u S _
      (by rw [mul_inv_cancel₀ u.uniformizer_ne_zero]; exact one_mem _)]
  exact congrArg (IsLocalRing.residue _)
    (Subtype.ext (mul_inv_cancel₀ u.uniformizer_ne_zero)) |>.trans (map_one _)

theorem localResidueCompletion_uniformizerHat_inv_pow_succ (S : CompletionSection u)
    {j : ℕ} (hj : 1 ≤ j) :
    localResidueCompletion u ((uniformizerHat u)⁻¹ ^ (j + 1)) = 0 := by
  rw [show (uniformizerHat u)⁻¹ ^ (j + 1)
        = algebraMap L u.adicCompletion (u.uniformizer ^ (j + 1))⁻¹ by
      rw [map_inv₀ (algebraMap L u.adicCompletion), map_pow, inv_pow],
    AlgebraicCurve.localResidueCompletion_algebraMap u, localResidue_eq_resStar u S,
    resStar_higherPoleMonomial u S hj]

end LocalResidueMonomial

section LocalResidueCohenPhi

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [IsCurveOver K L] [PerfectField K] (u : Place K L)
variable (S : CompletionSection u)

theorem localResidueCompletion_cohenΦ (δ : ℕ →₀ u.ResidueField) :
    localResidueCompletion u (cohenΦ u S δ) = δ 0 := by
  rw [show localResidueCompletion u (cohenΦ u S δ)
      = localResidueCompletionₗ u (cohenΦ u S δ) from rfl,
    cohenΦ_apply, map_finsuppSum]
  refine (Finsupp.sum_eq_single 0 (fun j _ hj0 => ?_) (fun _ => ?_)).trans ?_
  · show localResidueCompletion u _ = 0
    rw [localResidueCompletion_mul_cohenSectionHat u S,
      localResidueCompletion_uniformizerHat_inv_pow_succ u S (Nat.one_le_iff_ne_zero.mpr hj0), zero_mul]
  · show localResidueCompletion u _ = 0
    rw [_root_.map_zero, mul_zero]
    exact _root_.map_zero (localResidueCompletionₗ u)
  · show localResidueCompletion u _ = _
    rw [zero_add, pow_one, localResidueCompletion_mul_cohenSectionHat u S,
      localResidueCompletion_uniformizerHat_inv u S, one_mul]

end LocalResidueCohenPhi

section ShiftCore

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (S : CompletionSection u)

theorem uniformizerHat_mul_cohenΦ (δ : ℕ →₀ u.ResidueField) :
    uniformizerHat u * cohenΦ u S δ
      = δ.sum fun j c => (uniformizerHat u)⁻¹ ^ j * cohenSectionHat u S c := by
  rw [cohenΦ_apply, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [pow_succ', ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (uniformizerHat_ne_zero u), one_mul]

theorem uniformizerHat_mul_cohenΦ_sub_mem (δ : ℕ →₀ u.ResidueField) :
    uniformizerHat u * cohenΦ u S δ - cohenSectionHat u S (δ 0) ∈ cohenB u S := by
  rw [uniformizerHat_mul_cohenΦ u S δ, Finsupp.sum,
    show cohenSectionHat u S (δ 0)
        = (uniformizerHat u)⁻¹ ^ 0 * cohenSectionHat u S (δ 0) by rw [pow_zero, one_mul]]

  have hterm : ∀ j ∈ δ.support, j ≠ 0 →
      (uniformizerHat u)⁻¹ ^ j * cohenSectionHat u S (δ j) ∈ cohenB u S := fun j _ hj0 => by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    exact monomial_mem_cohenB u S j' (δ (j' + 1))
  rcases em ((0 : ℕ) ∈ δ.support) with h0 | h0
  · rw [← Finset.sum_erase_add _ _ h0, add_sub_cancel_right]
    exact sum_mem fun j hj => hterm j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  · rw [Finsupp.notMem_support_iff.mp h0, _root_.map_zero, mul_zero, sub_zero]
    exact sum_mem fun j hj => hterm j hj fun hj0 => h0 (hj0 ▸ hj)

end ShiftCore

section Disjoint

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (S : CompletionSection u)

theorem valued_cohenSectionHat_of_ne_zero {c : u.ResidueField} (hc : c ≠ 0) :
    Valued.v (cohenSectionHat u S c) = 1 := by
  refine le_antisymm (cohenSectionHat_mem_integers u S c) ?_
  have hprod : Valued.v (cohenSectionHat u S c) * Valued.v (cohenSectionHat u S c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  calc (1 : ℤᵐ⁰)
      = Valued.v (cohenSectionHat u S c) * Valued.v (cohenSectionHat u S c⁻¹) := hprod.symm
    _ ≤ Valued.v (cohenSectionHat u S c) * 1 :=
        mul_le_mul_right (cohenSectionHat_mem_integers u S c⁻¹) _
    _ = Valued.v (cohenSectionHat u S c) := mul_one _

theorem uniformizerHat_pow_mul_cohenΦ_sub_top (δ : ℕ →₀ u.ResidueField)
    (hδ : δ.support.Nonempty) :
    let J := δ.support.max' hδ
    (uniformizerHat u) ^ (J + 1) * cohenΦ u S δ - cohenSectionHat u S (δ J)
      = ∑ j ∈ δ.support.erase J,
          (uniformizerHat u) ^ (J - j) * cohenSectionHat u S (δ j) := by
  intro J
  have hJmem : J ∈ δ.support := δ.support.max'_mem hδ
  rw [cohenΦ_apply, Finsupp.mul_sum, Finsupp.sum,
    ← Finset.sum_erase_add _ _ hJmem,
    show (uniformizerHat u) ^ (J + 1) * ((uniformizerHat u)⁻¹ ^ (J + 1)
            * cohenSectionHat u S (δ J))
        = cohenSectionHat u S (δ J) by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (uniformizerHat_ne_zero u), one_pow, one_mul],
    add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjJ : j < J := lt_of_le_of_ne
    (δ.support.le_max' j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
  rw [← mul_assoc]
  congr 1

  rw [show J + 1 = (J - j) + (j + 1) by omega, pow_add, mul_assoc,
    ← mul_pow, mul_inv_cancel₀ (uniformizerHat_ne_zero u), one_pow, mul_one]

theorem cohenΦ_mem_integers_iff_zero (δ : ℕ →₀ u.ResidueField) :
    cohenΦ u S δ ∈ u.adicCompletionIntegers → δ = 0 := by
  intro hmem
  by_contra hδ0
  have hδne : δ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hδ0
  set J := δ.support.max' hδne with hJ
  have hδJ : δ J ≠ 0 := Finsupp.mem_support_iff.mp (δ.support.max'_mem hδne)

  have hi : Valued.v ((uniformizerHat u) ^ (J + 1) * cohenΦ u S δ)
      ≤ WithZero.exp (-1 : ℤ) := by
    rw [map_mul, map_pow, valued_algebraMap_uniformizer u, ← WithZero.exp_nsmul]
    calc WithZero.exp ((J + 1) • (-1 : ℤ)) * Valued.v (cohenΦ u S δ)
        ≤ WithZero.exp ((J + 1) • (-1 : ℤ)) * 1 := mul_le_mul_right hmem _
      _ = WithZero.exp (-((J : ℤ) + 1)) := by rw [mul_one]; congr 1; ring
      _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr (by omega)

  have hii : Valued.v
      ((uniformizerHat u) ^ (J + 1) * cohenΦ u S δ - cohenSectionHat u S (δ J))
      ≤ WithZero.exp (-1 : ℤ) := by
    rw [uniformizerHat_pow_mul_cohenΦ_sub_top u S δ hδne]
    refine Finset.sum_induction _ (fun x => Valued.v x ≤ WithZero.exp (-1 : ℤ))
      (fun a b ha hb => (Valued.v.map_add a b).trans (max_le ha hb))
      ?_ fun j hj => ?_
    · show Valued.v (0 : u.adicCompletion) ≤ _
      rw [_root_.map_zero]; exact zero_le
    · have hjJ : j < J := lt_of_le_of_ne
        (δ.support.le_max' j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
      show Valued.v (_ * _) ≤ _
      rw [map_mul, map_pow, valued_algebraMap_uniformizer u, ← WithZero.exp_nsmul]
      calc WithZero.exp ((J - j) • (-1 : ℤ)) * Valued.v (cohenSectionHat u S (δ j))
          ≤ WithZero.exp ((J - j) • (-1 : ℤ)) * 1 :=
            mul_le_mul_right (cohenSectionHat_mem_integers u S _) _
        _ = WithZero.exp (-((J - j : ℕ) : ℤ)) := by rw [mul_one]; congr 1; ring
        _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr (by omega)

  have hiii : Valued.v (cohenSectionHat u S (δ J)) ≤ WithZero.exp (-1 : ℤ) := by
    have hdecomp : cohenSectionHat u S (δ J)
        = (uniformizerHat u) ^ (J + 1) * cohenΦ u S δ
          - ((uniformizerHat u) ^ (J + 1) * cohenΦ u S δ - cohenSectionHat u S (δ J)) := by ring
    rw [hdecomp, sub_eq_add_neg]
    exact (Valued.v.map_add _ _).trans (max_le hi (by rwa [Valuation.map_neg]))

  rw [valued_cohenSectionHat_of_ne_zero u S hδJ] at hiii
  exact absurd hiii (not_le.mpr (by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num)))

theorem disjoint_adicIntegersKSubmod_cohenB :
    _root_.Disjoint (adicIntegersKSubmod u) (cohenB u S) := by
  rw [Submodule.disjoint_def]
  rintro x hxO ⟨δ, rfl⟩
  rw [cohenΦ_mem_integers_iff_zero u S δ hxO, _root_.map_zero]

end Disjoint

section Codisjoint

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [IsCurveOver K L] [PerfectField K] (u : Place K L)
variable (S : CompletionSection u)

omit [IsCurveOver K L] [PerfectField K] in
theorem uniformizerHat_inv_mul_mem_integers_of_valued_le
    {y : u.adicCompletion} (hy : Valued.v y ≤ WithZero.exp (-1 : ℤ)) :
    (uniformizerHat u)⁻¹ * y ∈ u.adicCompletionIntegers := by
  show Valued.v ((uniformizerHat u)⁻¹ * y) ≤ 1
  rw [map_mul, map_inv₀, valued_algebraMap_uniformizer u, ← WithZero.exp_neg, neg_neg]
  calc WithZero.exp (1 : ℤ) * Valued.v y
      ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) := mul_le_mul_right hy _
    _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]

omit [IsCurveOver K L] [PerfectField K] in
theorem valued_le_of_mem_completionIdeal {y : u.adicCompletionIntegers}
    (hy : y ∈ u.heightOneSpectrum.completionIdeal L) :
    Valued.v (y : u.adicCompletion) ≤ WithZero.exp (-1 : ℤ) := by
  have := (mem_completionIdeal_pow L u.heightOneSpectrum y).mp
    (by rw [pow_one]; exact hy)
  rwa [← WithZero.exp_eq_coe_ofAdd, show (-((1 : ℕ) : ℤ)) = (-1 : ℤ) by norm_num] at this

omit [IsCurveOver K L] [PerfectField K] in
theorem exists_residue_peel (ŷ : u.adicCompletionIntegers) :
    ∃ c : u.ResidueField,
      (uniformizerHat u)⁻¹ * ((ŷ : u.adicCompletion) - cohenSectionHat u S c)
        ∈ u.adicCompletionIntegers := by
  obtain ⟨ℓ, hℓ⟩ := exists_sub_mem_completionIdeal_pow u 1 ŷ
  refine ⟨IsLocalRing.residue _ ℓ, uniformizerHat_inv_mul_mem_integers_of_valued_le u ?_⟩

  have hcoe : ((algebraMap u.toValuationSubring u.adicCompletionIntegers ℓ
        : u.adicCompletionIntegers) : u.adicCompletion)
      = algebraMap L u.adicCompletion (ℓ : L) := rfl
  have hdecomp : (ŷ : u.adicCompletion) - cohenSectionHat u S (IsLocalRing.residue _ ℓ)
      = ((ŷ - algebraMap u.toValuationSubring u.adicCompletionIntegers ℓ
            : u.adicCompletionIntegers) : u.adicCompletion)
        + (algebraMap L u.adicCompletion (ℓ : L)
            - cohenSectionHat u S (IsLocalRing.residue _ ℓ)) := by
    push_cast [hcoe]; ring
  rw [hdecomp]
  refine (Valued.v.map_add _ _).trans (max_le ?_ ?_)
  ·
    refine valued_le_of_mem_completionIdeal u ?_
    rw [← pow_one (u.heightOneSpectrum.completionIdeal L)]; exact hℓ
  ·
    rw [algebraMap_sub_cohenSectionHat_eq_completionIntegers u S ℓ]
    refine valued_le_of_mem_completionIdeal u ?_
    rw [← pow_one (u.heightOneSpectrum.completionIdeal L)]
    exact mem_completionIdeal_pow_of_evalₐ_eq_zero u 1 _
      (approximant_evalₐ_sub_lift_eq_zero u S (M := 0) (ℓ := ℓ)
        (fun k hk1 hk0 => absurd hk0 (by omega)))

omit [IsCurveOver K L] [PerfectField K] in
theorem mem_sup_of_uniformizerHat_pow_mul_mem_integers (M : ℕ) :
    ∀ x : u.adicCompletion, (uniformizerHat u) ^ M * x ∈ u.adicCompletionIntegers →
      x ∈ adicIntegersKSubmod u ⊔ cohenB u S := by
  induction M with
  | zero => intro x hx; rw [pow_zero, one_mul] at hx; exact Submodule.mem_sup_left hx
  | succ M IH =>
    intro x hx
    obtain ⟨c, hc⟩ := exists_residue_peel u S ⟨_, hx⟩

    have hne := uniformizerHat_ne_zero u
    have hstep : (uniformizerHat u) ^ M * (x
        - (uniformizerHat u)⁻¹ ^ (M + 1) * cohenSectionHat u S c)
        ∈ u.adicCompletionIntegers := by
      have heq : (uniformizerHat u) ^ M * (x
            - (uniformizerHat u)⁻¹ ^ (M + 1) * cohenSectionHat u S c)
          = (uniformizerHat u)⁻¹ * ((uniformizerHat u)^(M+1)*x - cohenSectionHat u S c) := by
        rw [mul_sub, mul_sub,
          show (uniformizerHat u)⁻¹ * ((uniformizerHat u)^(M+1) * x)
              = (uniformizerHat u)^M * x by
            rw [← mul_assoc, pow_succ', ← mul_assoc, inv_mul_cancel₀ hne, one_mul],
          show (uniformizerHat u)^M * ((uniformizerHat u)⁻¹^(M+1) * cohenSectionHat u S c)
              = (uniformizerHat u)⁻¹ * cohenSectionHat u S c by
            rw [← mul_assoc, pow_succ, ← mul_assoc, ← mul_pow,
              mul_inv_cancel₀ hne, one_pow, one_mul]]
      rw [heq]; exact hc
    have hx' := IH _ hstep
    have hb : (uniformizerHat u)⁻¹ ^ (M + 1) * cohenSectionHat u S c ∈ cohenB u S :=
      monomial_mem_cohenB u S M c
    have hx_eq : x = (x - (uniformizerHat u)⁻¹ ^ (M + 1) * cohenSectionHat u S c)
        + (uniformizerHat u)⁻¹ ^ (M + 1) * cohenSectionHat u S c := by ring
    rw [hx_eq]
    exact add_mem hx' (Submodule.mem_sup_right hb)

omit [IsCurveOver K L] [PerfectField K] in
theorem codisjoint_adicIntegersKSubmod_cohenB :
    Codisjoint (adicIntegersKSubmod u) (cohenB u S) := by
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  obtain ⟨M, hM⟩ := clearPole u
    ⟨uniformizerHat u, uniformizerHat_mem_integers u⟩ (irreducible_uniformizerHat u) x
  exact mem_sup_of_uniformizerHat_pow_mul_mem_integers u S M x hM

end Codisjoint

section Assembly

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [IsCurveOver K L] [PerfectField K]

def cohenLaurentCompletionOfSection (u : Place K L) [u.FiniteResidue]
    (S : CompletionSection u) : CohenLaurentCompletion u where
  S := S
  B := cohenB u S
  hcompl := ⟨disjoint_adicIntegersKSubmod_cohenB u S,
    codisjoint_adicIntegersKSubmod_cohenB u S⟩
  shift_sub_mem z := by
    obtain ⟨δ, hδ⟩ := z.2
    rw [← hδ, localResidueCompletion_cohenΦ u S δ]
    exact uniformizerHat_mul_cohenΦ_sub_mem u S δ

end Assembly

section MainTheorem

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [IsCurveOver K L] [PerfectField K]

theorem cohenLaurentCompletionExists :
    CohenLaurentCompletionExists K L := fun u _ => by
  have : FiniteDimensional K u.ResidueField := Place.FiniteResidue.finite
  have : Algebra.IsSeparable K u.ResidueField :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact (completionSection_nonempty_generic u).map (cohenLaurentCompletionOfSection u)

theorem cohenKernelDataExists :
    TateCohenKernelDataExists K L :=
  cohenKernelDataExistsOfCompletionExists cohenLaurentCompletionExists

end MainTheorem

end ModularCurve

end
end

end

namespace AlgebraicCurve

/-- The Tate agreement: the Cohen–Tate kernel data exists, so the
`TateAgreement` atom holds. -/
theorem tateAgreement
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [AlgebraicCurve.IsCurveOver K L] [PerfectField K]
    [∀ u : AlgebraicCurve.Place K L, u.FiniteResidue]
    (hFinite : ModularCurve.Tate.TateCommFinite K L) :
    ModularCurve.Tate.TateAgreement K L hFinite :=
  ModularCurve.Tate.agreementOfKernelData hFinite
    ModularCurve.cohenKernelDataExists

end AlgebraicCurve

