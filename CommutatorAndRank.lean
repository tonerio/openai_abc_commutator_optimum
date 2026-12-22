module

public import Formulas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Local bounds in Families 383, 384 and 386

Four independent developments: tensor-rank amplification (Tate), a positive
commutator (abc), a fourth-order radial defect (ERH), and a discriminant loss
for normalized symmetric powers (Sym). File and line citations use the pinned
build/main.tex in each preprint directory.

## Tensor amplification with a common kernel: the finite rank engine in Family 386

"The Tate conjecture for divisors in positive characteristic", build/main.tex,
25d68c071b4859f800ddbe07a3d51f37830104d2, lines 739–755, 980–1051 and 1132–1169.
We work with actual linear operators on multiple tensor products, over any field.
There is no assumption on Zariski closures and no appeal to the global theorem.
-/

@[expose] public section
noncomputable section

open Module LinearMap TensorProduct
namespace SignCommutator
namespace Tate

section Tensor
variable {ι : Type*} {K : Type*} [Field K]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- Splittings tensor, without a choice of bases. -/
theorem tensor_injective (f : ∀ i, V i →ₗ[K] W i) (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (PiTensorProduct.map f) := by
  choose g hg using fun i => (f i).exists_leftInverse_of_injective (ker_eq_bot.mpr (hf i))
  have h : PiTensorProduct.map g ∘ₗ PiTensorProduct.map f = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    simp_rw [hg]
    exact PiTensorProduct.map_id
  exact Function.LeftInverse.injective (g := PiTensorProduct.map g)
    (fun x => DFunLike.congr_fun h x)

theorem tensor_onto (f : ∀ i, V i →ₗ[K] W i) (hf : ∀ i, range (f i) = ⊤) :
    range (PiTensorProduct.map f) = ⊤ := by
  choose g hg using fun i => (f i).exists_rightInverse_of_surjective (hf i)
  have h : PiTensorProduct.map f ∘ₗ PiTensorProduct.map g = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    simp_rw [hg]
    exact PiTensorProduct.map_id
  exact range_eq_top.mpr fun x => ⟨PiTensorProduct.map g x, DFunLike.congr_fun h x⟩

variable [Fintype ι] [∀ i, FiniteDimensional K (V i)]

theorem tensor_dimension (K : Type*) [Field K] (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)] :
    finrank K (⨂[K] i, V i) = ∏ i, finrank K (V i) := by
  classical
  rw [finrank_eq_card_basis (Basis.piTensorProduct fun i => finBasis K (V i))]
  simp only [Fintype.card_pi, Fintype.card_fin]

/-- The exact rank factorization for an arbitrary finite family, including zero maps. -/
theorem tensor_rank (f : ∀ i, V i →ₗ[K] W i) :
    finrank K (range (PiTensorProduct.map f)) = ∏ i, finrank K (range (f i)) := by
  let inc := fun i => (range (f i)).subtype
  let sur := fun i => (f i).rangeRestrict
  have eq : PiTensorProduct.map f = PiTensorProduct.map inc ∘ₗ PiTensorProduct.map sur := by
    rw [← PiTensorProduct.map_comp]
    rfl
  rw [eq, range_comp_of_range_eq_top _ (tensor_onto sur fun i => range_rangeRestrict _),
    finrank_range_of_inj (tensor_injective inc fun i => Submodule.subtype_injective _),
    tensor_dimension]

/-- The subspace on which two encodings agree need not be invariant. -/
theorem common_kernel (S : ∀ i, Submodule K (V i)) {E : Type*} [AddCommGroup E] [Module K E]
    (F G : (⨂[K] i, V i) →ₗ[K] E)
    (agree : F ∘ₗ PiTensorProduct.map (fun i => (S i).subtype) =
      G ∘ₗ PiTensorProduct.map (fun i => (S i).subtype)) :
    finrank K (range (F - G)) + ∏ i, finrank K (S i) ≤ ∏ i, finrank K (V i) := by
  let j := PiTensorProduct.map (fun i => (S i).subtype)
  have h : range j ≤ ker (F - G) := range_le_ker_iff.mpr (by
    rw [sub_comp, show F ∘ₗ j = G ∘ₗ j from agree, sub_self])
  have le := Submodule.finrank_mono h
  have hinj := tensor_injective (fun i => (S i).subtype) fun i => (S i).subtype_injective
  rw [finrank_range_of_inj (show Function.Injective j from hinj), tensor_dimension] at le
  exact (Nat.add_le_add_left le _).trans_eq
    ((F-G).finrank_range_add_finrank_ker.trans (tensor_dimension K V))

/-- Arbitrarily many guesses can be summed with no multiplier for the number of guesses.
Each summand may use its own postprocessing map; each cell is read once. -/
theorem common_kernel_sum {α E : Type*} [AddCommGroup E] [Module K E]
    (A : Finset α) (S : ∀ i, Submodule K (V i))
    (f g : α → ∀ i, V i →ₗ[K] W i) (H : α → (⨂[K] i, W i) →ₗ[K] E)
    (agree : ∀ a ∈ A, ∀ i, ∀ x ∈ S i, f a i x = g a i x) :
    finrank K (range ((∑ a ∈ A, H a ∘ₗ PiTensorProduct.map (f a)) -
      (∑ a ∈ A, H a ∘ₗ PiTensorProduct.map (g a)))) +
      ∏ i, finrank K (S i) ≤ ∏ i, finrank K (V i) := by
  apply common_kernel S
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  have eq : (fun i => f a i ∘ₗ (S i).subtype) = fun i => g a i ∘ₗ (S i).subtype := by
    funext i
    exact LinearMap.ext fun x => agree a ha i x x.property
  have h : PiTensorProduct.map (f a) ∘ₗ PiTensorProduct.map (fun i => (S i).subtype) =
      PiTensorProduct.map (g a) ∘ₗ PiTensorProduct.map (fun i => (S i).subtype) := by
    rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp, eq]
  exact congrArg (H a) (DFunLike.congr_fun h y)

/-- Optimality for *every* list of common subspaces, not just a scalar numerical
example. Compare the identity with a tensor of projections onto the subspaces. -/
theorem common_kernel_attained (S : ∀ i, Submodule K (V i)) :
    ∃ P : ∀ i, Module.End K (V i),
      (∀ i, ∀ x ∈ S i, P i x = x) ∧
      (∀ i, range (P i) = S i) ∧
      finrank K (range (LinearMap.id - PiTensorProduct.map P)) +
        ∏ i, finrank K (S i) = ∏ i, finrank K (V i) := by
  choose r hr using fun i => (S i).subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (S i).subtype_injective)
  let P := fun i => (S i).subtype ∘ₗ r i
  have hfix (i : ι) (x : V i) (hx : x ∈ S i) : P i x = x := by
    exact congrArg (S i).subtype (DFunLike.congr_fun (hr i) ⟨x, hx⟩)
  have him (i : ι) : range (P i) = S i := by
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      exact (r i y).property
    · exact fun x hx => ⟨x, hfix i x hx⟩
  refine ⟨P,hfix,him,?_⟩
  let D := PiTensorProduct.map P
  have idem : D ∘ₗ D = D := by
    have e : (fun i => P i ∘ₗ P i) = P := by
      funext i
      exact LinearMap.ext fun x => hfix i _ (r i x).property
    unfold D
    rw [← PiTensorProduct.map_comp,e]
  have hker : ker (LinearMap.id - D) = range D := by
    ext x
    rw [mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    constructor
    · exact fun h => ⟨x,h.symm⟩
    · rintro ⟨y,rfl⟩
      exact (DFunLike.congr_fun idem y).symm
  have h := (LinearMap.id - D).finrank_range_add_finrank_ker
  rw [hker, tensor_dimension] at h
  unfold D at h
  have eq : (∏ i, finrank K (range (P i))) = ∏ i, finrank K (S i) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [him i]
  rw [tensor_rank P, eq] at h
  exact h

/-- Tensor powers of possibly different tests: a multiplicative rank fraction,
rather than the weaker union bound for the corank. -/
theorem rank_fraction (f : ∀ i, Module.End K (V i)) :
    (finrank K (range (PiTensorProduct.map f)) : ℝ) / finrank K (⨂[K] i, V i) =
      ∏ i, (finrank K (range (f i)) : ℝ) / finrank K (V i) := by
  rw [tensor_rank, tensor_dimension, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

/-- Exact finite defect bound before telescoping. The bound does not grow with
the number of terms in the common-kernel sum. -/
theorem common_fraction {E : Type*} [AddCommGroup E] [Module K E]
    (S : ∀ i, Submodule K (V i)) (hpos : ∀ i, 0 < finrank K (V i))
    (F G : (⨂[K] i, V i) →ₗ[K] E)
    (agree : F ∘ₗ PiTensorProduct.map (fun i => (S i).subtype) =
      G ∘ₗ PiTensorProduct.map (fun i => (S i).subtype)) :
    (finrank K (range (F-G)) : ℝ) / finrank K (⨂[K] i, V i) ≤
      1 - ∏ i, (finrank K (S i) : ℝ) / finrank K (V i) := by
  rw [tensor_dimension, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    le_sub_iff_add_le, ← add_div, div_le_one]
  · exact_mod_cast common_kernel S F G agree
  · exact_mod_cast Finset.prod_pos fun i _ => hpos i

end Tensor

section Amplification
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In the paper a = ⌊(s+1)/h⌋; the inequalities hold for any a, even zero.
The spaces at the a copies need not have equal dimensions. -/
theorem amplify {a : ℕ} {X : Fin a → Type*} [∀ i, AddCommGroup (X i)]
    [∀ i, Module K (X i)] [∀ i, FiniteDimensional K (X i)]
    (good bad : ∀ i, Module.End K (X i)) {f δ : ℝ} (hf : f ≤ 1)
    (hg : ∀ i, 1 - f ≤ (finrank K (range (good i)) : ℝ) / finrank K (X i))
    (hb : ∀ i, (finrank K (range (bad i)) : ℝ) / finrank K (X i) ≤ 1 - δ) :
    (1-f)^a ≤ (finrank K (range (PiTensorProduct.map good)) : ℝ) /
        finrank K (⨂[K] i, X i) ∧
    (finrank K (range (PiTensorProduct.map bad)) : ℝ) /
        finrank K (⨂[K] i, X i) ≤ (1-δ)^a := by
  rw [rank_fraction, rank_fraction]
  constructor
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin a => 1 - f) (fun _ _ => sub_nonneg.mpr hf) (fun i _ => hg i)
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin a => 1 - δ)
        (f := fun i => (finrank K (range (bad i)) : ℝ) / finrank K (X i))
        (fun i _ => by positivity) (fun i _ => hb i)

theorem loss_le {x : ℝ} (hx : x ≤ 1) (n : ℕ) : loss n x ≤ n*x := by
  have h := one_add_mul_le_pow (a := -x) (by linarith) n
  unfold loss
  rw [sub_eq_add_neg 1 x]
  linarith

/-- At least a square is saved as soon as there are two cells. The saving is
exactly x² for two cells; no larger uniform coefficient is possible. -/
theorem loss_saving {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) (n : ℕ) :
    loss (n+2) x + x^2 ≤ ((n:ℝ)+2)*x := by
  have lt := loss_le h n
  have sq : (1-x)^2 ≤ 1 := by nlinarith
  unfold loss at lt ⊢
  rw [pow_add]
  nlinarith [mul_le_mul_of_nonneg_right lt (sq_nonneg (1-x)),
    mul_le_mul_of_nonneg_left sq (show 0 ≤ (n:ℝ)*x by positivity)]

theorem loss_two (x : ℝ) : loss 2 x + x^2 = 2*x := by unfold loss; ring

theorem rank_add (X Y : Module.End K V) :
    finrank K (range (X+Y)) ≤ finrank K (range X) + finrank K (range Y) := by
  refine (Submodule.finrank_mono ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank (range X) (range Y))
  rintro _ ⟨z,rfl⟩
  exact Submodule.mem_sup.mpr ⟨X z, ⟨z,rfl⟩, Y z, ⟨z,rfl⟩, rfl⟩

theorem rho_add (X Y : Module.End K V) : ρ (X+Y) ≤ ρ X + ρ Y := by
  unfold ρ
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast rank_add X Y) (by positivity)

theorem rho_triangle (X Y Z : Module.End K V) : ρ (X-Z) ≤ ρ (X-Y) + ρ (Y-Z) := by
  exact (sub_add_sub_cancel X Y Z) ▸ rho_add (X-Y) (Y-Z)

theorem rho_mul_left (X Y : Module.End K V) : ρ (X*Y) ≤ ρ X := by
  unfold ρ
  rw [Module.End.mul_eq_comp]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Submodule.finrank_mono (range_comp_le_range Y X))) (by positivity)

theorem rho_mul_right (X Y : Module.End K V) : ρ (X*Y) ≤ ρ Y := by
  unfold ρ
  rw [Module.End.mul_eq_comp, range_comp]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_map_le X _))
    (by positivity)

theorem rho_telescope (X Y U Z : Module.End K V) :
    ρ (X*Y-U*Z) ≤ ρ (X-U) + ρ (Y-Z) := by
  refine (rho_triangle _ (U*Y) _).trans ?_
  rw [← sub_mul, ← mul_sub]
  exact add_le_add (rho_mul_left _ _) (rho_mul_right _ _)

/-- A nearest invertible map. Extend the inverse of a section of the range.
This works over finite fields too and does not use a generic perturbation. -/
theorem completion (D : Module.End K V) :
    ∃ e : V ≃ₗ[K] V, finrank K (range (D - e.toLinearMap)) + finrank K (range D) =
      finrank K V := by
  obtain ⟨s,hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have left : Function.LeftInverse D.rangeRestrict s := fun x => DFunLike.congr_fun hs x
  let t := LinearEquiv.ofInjective s left.injective
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq t
  refine ⟨e.symm, le_antisymm ?_ ?_⟩
  · have hker : range s ≤ ker (D - e.symm.toLinearMap) := by
      rintro _ ⟨x,rfl⟩
      rw [mem_ker, LinearMap.sub_apply, sub_eq_zero]
      have ex : s x = e x := he x
      change D (s x) = e.symm (s x)
      rw [show D (s x) = ↑x from congrArg (range D).subtype (left x), ex, e.symm_apply_apply]
    have le := Submodule.finrank_mono hker
    rw [finrank_range_of_inj left.injective] at le
    exact (Nat.add_le_add_left le _).trans_eq (finrank_range_add_finrank_ker _)
  · have h : finrank K (range (D - e.symm.toLinearMap)) =
        finrank K (range (e.symm.toLinearMap - D)) := by
      rw [← neg_sub, range_neg]
    rw [h]
    have lower := rank_add (e.symm.toLinearMap - D) D
    rw [sub_add_cancel, finrank_range_of_inj e.symm.injective] at lower
    exact lower

theorem rho_completion (hd : 0 < finrank K V) (D : Module.End K V) :
    ∃ e : V ≃ₗ[K] V, ρ (D - e.toLinearMap) = 1 - ρ D := by
  obtain ⟨e,he⟩ := completion D
  refine ⟨e, ?_⟩
  unfold ρ
  rw [eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, he, div_self]
  exact_mod_cast hd.ne'

omit [FiniteDimensional K V] in
@[simp] theorem rho_zero : ρ (0 : Module.End K V) = 0 := by
  unfold ρ
  rw [show range (0 : Module.End K V) = ⊥ from LinearMap.range_zero]
  simp

theorem rho_sum {α : Type*} (A : Finset α) (F : α → Module.End K V) :
    ρ (∑ i ∈ A, F i) ≤ ∑ i ∈ A, ρ (F i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rho_add _ _).trans (add_le_add le_rfl ih)

/-- One completion, chosen independently of all future template replacements.
Products are in the given order; the factors need not commute. -/
theorem ordered_packet {α : Type*} (positions : List α)
    (hd : 0 < finrank K V) (a C q : ℕ) (f η δ : ℝ)
    (D : α → Module.End K V) (W : α → Fin q → Module.End K V)
    (hit : ∀ i, (1-f)^a ≤ ρ (D i))
    (miss : ∀ i j, ρ (W i j) ≤ (1-δ)^a) :
    ∃ e : V ≃ₗ[K] V, ∀ X : α → Module.End K V,
      (∀ i, ρ (X i - (D i + ∑ j, W i j)) ≤ loss C η) →
      ρ ((positions.map X).prod - e.toLinearMap) ≤
        positions.length * (loss C η + q * (1-δ)^a + loss a f) := by
  choose E hE using fun i => rho_completion hd (D i)
  induction positions with
  | nil =>
    refine ⟨LinearEquiv.refl K V, fun X _ => ?_⟩
    change ρ ((1 : Module.End K V) - 1) ≤ _
    rw [sub_self, rho_zero]
    simp
  | cons i tail ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.trans (E i), fun X hx => ?_⟩
    have w : ρ (∑ j, W i j) ≤ q * (1-δ)^a := by
      apply (rho_sum _ _).trans
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => miss i j)
    have localBound : ρ (X i - (E i).toLinearMap) ≤ loss C η + q * (1-δ)^a + loss a f := by
      refine (rho_triangle _ (D i) _).trans (add_le_add ?_ ?_)
      · apply (rho_triangle _ (D i + ∑ j, W i j) _).trans
        rw [add_sub_cancel_left]
        exact add_le_add (hx i) w
      · rw [hE i]
        exact sub_le_sub_left (hit i) _
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm ((tail.length : ℝ) * _)]
    exact (rho_telescope _ _ (E i).toLinearMap e.toLinearMap).trans
      (add_le_add localBound (he X hx))

/-- Apply the common-kernel estimate on C cells. -/
theorem template_cost {C : ℕ} {M : Fin C → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)] (hpos : ∀ i, 0 < finrank K (M i))
    (S : ∀ i, Submodule K (M i)) {η : ℝ} (hη : η ≤ 1)
    (bound : ∀ i, 1-η ≤ (finrank K (S i) : ℝ) / finrank K (M i))
    (F G : Module.End K (⨂[K] i, M i))
    (agree : F ∘ₗ PiTensorProduct.map (fun i => (S i).subtype) =
      G ∘ₗ PiTensorProduct.map (fun i => (S i).subtype)) :
    ρ (F-G) ≤ loss C η := by
  apply (common_fraction S hpos F G agree).trans
  apply sub_le_sub_left
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin C => 1 - η)
      (fun _ _ => sub_nonneg.mpr hη) (fun i _ => bound i)

end Amplification

section Inverse
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem joint_le (R S : Module.End K V) :
    joint R S ≤ finrank K (range R) + finrank K (range S) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ker R) (ker S)
  have a := R.finrank_range_add_finrank_ker
  have b := S.finrank_range_add_finrank_ker
  have c := Submodule.finrank_le (ker R ⊔ ker S : Submodule K V)
  unfold joint
  omega

/-- In the quantitative corollary, use the common good subspace before
inverting. Any minimum-rank invertible completion works. No commutativity
or invariance is required. A and B stand for U+R and the completion of U. -/
theorem joint_inverse (U V₀ R S : Module.End K V) (A B : V ≃ₗ[K] V)
    (hA : A.toLinearMap = U + R)
    (hB : finrank K (range (U - B.toLinearMap)) + finrank K (range U) = finrank K V) :
    finrank K (range ((V₀ + S) * A.symm.toLinearMap - V₀ * B.symm.toLinearMap)) ≤
      joint R S + finrank K (ker U) := by
  let J := V₀ * B.symm.toLinearMap
  let T := (V₀ + S) * A.symm.toLinearMap - J
  have hT : T * A.toLinearMap = (S - J * R) + J * (B.toLinearMap - U) := by
    have canc (E : V ≃ₗ[K] V) : E.symm.toLinearMap * E.toLinearMap = (1 : Module.End K V) :=
      LinearMap.ext fun x => E.symm_apply_apply x
    have hJ : J * B.toLinearMap = V₀ := by unfold J; rw [mul_assoc,canc,mul_one]
    unfold T
    rw [sub_mul, mul_assoc, canc, mul_one, hA, mul_add, mul_sub, hJ]
    abel
  have hker : ker R ⊓ ker S ≤ ker (S - J * R) := by
    intro x hx
    rw [mem_ker, LinearMap.sub_apply, mul_apply_eq_comp, mem_ker.mp hx.1,
      mem_ker.mp hx.2, map_zero, sub_zero]
  have h₁ : finrank K (range (S - J * R)) ≤ joint R S := by
    have := Submodule.finrank_mono hker
    have h := (S - J * R).finrank_range_add_finrank_ker
    unfold joint
    omega
  have h₂ : finrank K (range (J * (B.toLinearMap - U))) ≤ finrank K (ker U) := by
    rw [Module.End.mul_eq_comp, range_comp]
    apply (Submodule.finrank_map_le _ _).trans
    rw [← neg_sub, range_neg]
    have := U.finrank_range_add_finrank_ker
    omega
  have he : range (T * A.toLinearMap) = range T := by
    rw [Module.End.mul_eq_comp, range_comp_of_range_eq_top _ A.range]
  change finrank K (range T) ≤ _
  rw [← he,hT]
  exact (rank_add _ _).trans (Nat.add_le_add h₁ h₂)

/-- The joint estimate recovers the paper's 2 rank(R) + rank(S) bound,
strictly refining it whenever there are redundant error directions. -/
theorem manuscript_bound (U V₀ R S : Module.End K V) (A B : V ≃ₗ[K] V)
    (hA : A.toLinearMap = U + R)
    (hB : finrank K (range (U - B.toLinearMap)) + finrank K (range U) = finrank K V) :
    finrank K (range ((V₀ + S) * A.symm.toLinearMap - V₀ * B.symm.toLinearMap)) ≤
      2 * finrank K (range R) + finrank K (range S) := by
  have hr := rank_add U R
  rw [← hA, finrank_range_of_inj A.injective] at hr
  have hn := U.finrank_range_add_finrank_ker
  have hj := joint_le R S
  exact (joint_inverse U V₀ R S A B hA hB).trans (by omega)

end Inverse

/-- The factor two cannot be reduced for arbitrary *prescribed* minimum-rank
completions. In block notation U = diag(0,1), R has all blocks equal to 1,
A = U+R, B = V₀ = 1 and S = 0. This works also in characteristic two. -/
theorem factor_two_sharp (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] :
    ∃ (U R : Module.End K (W × W)) (A : (W × W) ≃ₗ[K] (W × W)),
      A.toLinearMap = U+R ∧ finrank K (range U) = finrank K W ∧
      finrank K (range R) = finrank K W ∧
      finrank K (range (U - LinearMap.id)) + finrank K (range U) = finrank K (W × W) ∧
      finrank K (range (A.symm.toLinearMap - LinearMap.id)) = 2 * finrank K (range R) := by
  let U := (LinearMap.inr K W W) ∘ₗ (LinearMap.snd K W W)
  let R := (LinearMap.id.prod (LinearMap.id : W →ₗ[K] W)) ∘ₗ
    (LinearMap.fst K W W + LinearMap.snd K W W)
  let A : (W × W) ≃ₗ[K] (W × W) :=
    { U + R with
      invFun := fun ⟨a,b⟩ => (a-(b-a),b-a)
      left_inv := by
        rintro ⟨a,b⟩
        change ((0+(a+b))-((b+(a+b))-(0+(a+b))), (b+(a+b))-(0+(a+b))) = (a,b)
        simp
      right_inv := by
        rintro ⟨a,b⟩
        change (0+((a-(b-a))+(b-a)), (b-a)+((a-(b-a))+(b-a))) = (a,b)
        simp }
  have factor (g : W →ₗ[K] W × W) (f : W × W →ₗ[K] W) :
      finrank K (range (g ∘ₗ f)) ≤ finrank K W :=
    (Submodule.finrank_mono (range_comp_le_range f g)).trans g.finrank_range_le
  have hu : finrank K (range U) ≤ finrank K W := factor _ _
  have hr : finrank K (range R) ≤ finrank K W := factor _ _
  have he : finrank K (range (U - LinearMap.id)) ≤ finrank K W := by
    have eq : U - LinearMap.id = (-LinearMap.inl K W W) ∘ₗ (LinearMap.fst K W W) := by
      ext x <;> simp [U]
    rw [eq]
    exact factor _ _
  have total := rank_add U R
  rw [finrank_range_of_inj (show Function.Injective (U+R) from A.injective),
    Module.finrank_prod] at total
  have bot := rank_add (LinearMap.id - U) U
  rw [sub_add_cancel, finrank_range_of_inj (show Function.Injective
      (LinearMap.id : W × W →ₗ[K] W × W) from Function.injective_id), Module.finrank_prod,
      ← neg_sub, range_neg] at bot
  have ht : ker (A.symm.toLinearMap - LinearMap.id) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨a,b⟩ h
    rw [mem_ker,LinearMap.sub_apply,sub_eq_zero] at h
    change (a-(b-a),b-a) = (a,b) at h
    have eq := congrArg Prod.snd h
    change b-a = b at eq
    have a0 : a = 0 := sub_eq_self.mp eq
    have eq' := congrArg Prod.fst h
    change a - (b-a) = a at eq'
    have b0 : b = 0 := by simpa [a0] using eq'
    simp [a0,b0]
  refine ⟨U,R,A,rfl,by omega,by omega,?_,?_⟩
  · rw [Module.finrank_prod]; omega
  · rw [finrank_range_of_inj (ker_eq_bot.mp ht), Module.finrank_prod]; omega

end Tate

/-!
## The abc paper: a joint square in place of two deletion estimates

Family 383, The abc conjecture, build/main.tex:1902–1909, 1949–1957,
1976–1986, 2211–2219 and 2261–2272. Write p=q−1, M=‖v‖² and yᵢ=(aᵢv)².
Use the loss weights 1 on omitted rows, 2dᵢ/p on retained rows. The
single square (2yᵢ−M−5wᵢM)² captures both costs at once. No square roots
or matrix estimates are assumed beyond the displayed moment hypotheses.
-/
namespace ABC

private theorem kept {p d : ℝ} (hp : 0 < p) (hd : 0 ≤ d) (h : d ≤ p) (M y : ℝ) :
    24*p*M*y - 4*p*y^2 - p*M^2 ≤ 20*M*((p-2*d)*y) + 120*d*M^2 := by
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [sq_nonneg (2*p*y-p*M-10*d*M),
    mul_nonneg (mul_nonneg hd (sub_nonneg.mpr h)) (sq_nonneg M)]

private theorem gone {p : ℝ} (hp : 0 < p) (M y : ℝ) :
    24*p*M*y - 4*p*y^2 - p*M^2 ≤ 35*p*M^2 := by
  nlinarith only [mul_nonneg hp.le (sq_nonneg (y-3*M))]

variable {n : ℕ}

/-- Exact moment lower bound with separate deletion and degree budgets.
The last term preserves the fourth-moment slack instead of discarding it. -/
theorem joint_square (I : Finset (Fin n)) (d : Fin n → ℕ) (y : Fin n → ℝ)
    {p M : ℝ} (hp : 0 < p) (hd : ∀ i ∈ I, (d i : ℝ) ≤ p)
    (moment : ∑ i, y i = n*M) :
    (11*p*n - 35*p*Iᶜ.card - 120*(∑ i ∈ I, (d i : ℝ)))*M^2 +
      4*p*(3*n*M^2 - ∑ i, (y i)^2) ≤
    20*M*(∑ i ∈ I, (p-2*d i)*y i) := by
  let term := fun i => 24*p*M*y i - 4*p*(y i)^2 - p*M^2
  have left : (∑ i ∈ I, term i) ≤
      20*M*(∑ i ∈ I, (p-2*d i)*y i) + 120*(∑ i ∈ I, (d i : ℝ))*M^2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => kept hp (Nat.cast_nonneg _) (hd i hi) M (y i)
  have right : (∑ i ∈ Iᶜ, term i) ≤ (Iᶜ.card:ℝ)*(35*p*M^2) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Iᶜ) (fun i _ => gone hp M (y i)))
  have tot := add_le_add left right
  rw [Finset.sum_add_sum_compl] at tot
  unfold term at tot
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    moment, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at tot
  linarith only [tot]

/-- With the paper's two *independent* budgets the loss coefficient is at most
275c, uniformly in q ≥ 2. The actual coefficient before rounding is 35+120q/(q−1). -/
theorem budget (I : Finset (Fin n)) (d : Fin n → ℕ) (y : Fin n → ℝ) {q : ℕ} (hq : 2 ≤ q)
    {M c : ℝ} (hc : 0 ≤ c)
    (omitBound : (Iᶜ.card : ℝ) ≤ c*n) (degree : (∑ i ∈ I, (d i : ℝ)) ≤ c*n*q)
    (hd : ∀ i ∈ I, d i < q) (moment : ∑ i, y i = n*M) :
    (11-275*c)*(q-1:ℝ)*n*M^2 + 4*(q-1:ℝ)*(3*n*M^2 - ∑ i, (y i)^2) ≤
      20*M*(∑ i ∈ I, ((q-1:ℝ)-2*d i)*y i) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q-1 := by linarith
  have hdi (i) (hi : i ∈ I) : (d i:ℝ) ≤ q-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hd i hi
  apply le_trans _ (joint_square I d y hp hdi moment)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg M)
  linarith only [mul_le_mul_of_nonneg_left omitBound hp.le, degree,
    mul_nonneg (mul_nonneg hc (Nat.cast_nonneg (α := ℝ) n)) (sub_nonneg.mpr hq')]

theorem positive {f q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (A : Fin n → Fin f → ℝ) (I : Finset (Fin n)) (d : Fin n → ℕ)
    {c : ℝ} (hc : 0 ≤ c) (omitBound : (Iᶜ.card : ℝ) ≤ c*n)
    (degree : (∑ i ∈ I, (d i : ℝ)) ≤ c*n*q) (hd : ∀ i ∈ I, d i < q)
    (v : Fin f → ℝ) (hv : v ≠ 0)
    (m2 : ∑ i, (∑ j, A i j * v j)^2 = n * ∑ j, (v j)^2)
    (m4 : ∑ i, (∑ j, A i j * v j)^4 ≤ 3*n*(∑ j, (v j)^2)^2)
    (h : c < 1/25 ∨ (c = 1/25 ∧
      ∑ i, (∑ j, A i j * v j)^4 < 3*n*(∑ j, (v j)^2)^2)) :
    0 < form A I q d v := by
  have hM : 0 < ∑ j, (v j)^2 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have H := budget I d (fun i => (∑ j, A i j*v j)^2) hq hc omitBound degree hd m2
  simp only [← pow_mul, show 2*2 = (4:ℕ) by decide] at H
  have hp : 0 < (q:ℝ)-1 := sub_pos.mpr hq'
  apply pos_of_mul_pos_right _ (show 0 ≤ 20*(∑ j, (v j)^2) by positivity)
  apply lt_of_lt_of_le _ H
  rcases h with hlt | ⟨he,hlt⟩
  · have h₀ : 0 < 11 - 275*c := by linarith
    have h₁ := sub_nonneg.mpr m4
    positivity
  · have h₀ : 0 ≤ 11 - 275*c := by linarith
    have h₁ := sub_pos.mpr hlt
    positivity

/-- Equality analysis at the endpoint. Every omitted row has y = 3M, every
retained row of degree zero has y = M/2. No sign assumption is used yet. -/
private theorem rigid {q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (I : Finset (Fin n)) (d : Fin n → ℕ)
    (om : (Iᶜ.card : ℝ) ≤ n/25) (dg : (∑ i ∈ I, (d i : ℝ)) ≤ (n:ℝ)*q/25)
    (hd : ∀ i ∈ I, d i < q) {M : ℝ} (hpM : 0 < M) (y : Fin n → ℝ)
    (m2 : ∑ i, y i = n*M) (m4 : ∑ i, y i ^ 2 ≤ 3*n*M^2)
    (bad : ∑ i ∈ I, ((q-1:ℝ)-2*d i)*y i ≤ 0) :
    q = 2 ∧ (∃ j, y j = 3*M) ∧
    (∃ i ∈ I, d i = 0) ∧ ∀ i ∈ I, d i = 0 → 2*y i = M := by
  let p : ℝ := q-1
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < p := by unfold p; linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let z := fun i => 24*p*M*y i - 4*p*y i^2 - p*M^2
  let L := fun i => 20*M*((p-2*d i)*y i) + 120*d i*M^2
  let R := fun _ : Fin n => 35*p*M^2
  have l (i) (hi : i ∈ I) : z i ≤ L i :=
    kept hp (Nat.cast_nonneg (d i)) (by unfold p; rw [le_sub_iff_add_le]; exact_mod_cast hd i hi) M (y i)
  have r (i) (_ : i ∈ Iᶜ) : z i ≤ R i := gone hp M (y i)
  have lb : 11*p*n*M^2 ≤ ∑ i ∈ I, z i + ∑ i ∈ Iᶜ, z i := by
    rw [Finset.sum_add_sum_compl]
    unfold z
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      m2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left m4 hp.le]
  have ub : (∑ i ∈ I, L i) + ∑ i ∈ Iᶜ, R i ≤
      (120*((n:ℝ)*q/25)+35*p*Iᶜ.card)*M^2 := by
    unfold L R
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    change ∑ i ∈ I, (p-2*d i)*y i ≤ 0 at bad
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 20*M by positivity) bad,
      mul_le_mul_of_nonneg_right dg (sq_nonneg M)]
  have a := Finset.sum_le_sum l
  have b := Finset.sum_le_sum r
  have ge := lb.trans ((add_le_add a b).trans ub)
  have t := le_of_mul_le_mul_right ge (sq_pos_of_pos hpM)
  have t' := mul_le_mul_of_nonneg_left om hp.le
  have q2 : q = 2 := by
    by_contra he
    have hq3 : (3:ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    unfold p at t t'
    nlinarith only [t,t',hn',mul_le_mul_of_nonneg_left hq3 hn'.le]
  have hp1 : p = 1 := by unfold p; rw [q2]; norm_num
  have m : (Iᶜ.card:ℝ) = n/25 := by
    rw [hp1,q2] at t
    push_cast at t
    linarith
  have eq : (120*((n:ℝ)*q/25)+35*p*Iᶜ.card)*M^2 = 11*p*n*M^2 := by
    rw [hp1, q2, m]; push_cast; ring
  rw [eq] at ub
  have left := (Finset.sum_eq_sum_iff_of_le l).mp (by linarith only [lb,ub,a,b])
  have right := (Finset.sum_eq_sum_iff_of_le r).mp (by linarith only [lb,ub,a,b])
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < Iᶜ.card by
    exact_mod_cast (show (0:ℝ) < Iᶜ.card by rw [m]; positivity))
  refine ⟨q2, ⟨j, ?_⟩, ?_, ?_⟩
  · have h := right j hj
    unfold z R at h
    rw [hp1] at h
    nlinarith only [h,sq_nonneg (y j - 3*M)]
  · by_contra! h
    have hj' : (I.card:ℝ) ≤ ∑ i ∈ I, (d i : ℝ) := by
      simpa using Finset.sum_le_sum (s := I) (fun i hi => (show (1:ℝ) ≤ d i by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (h i hi)))
    have tot : (I.card:ℝ) + Iᶜ.card = n := by
      exact_mod_cast ((Finset.card_add_card_compl I).trans (Fintype.card_fin _))
    rw [q2] at dg
    push_cast at dg
    linarith
  · intro i hi di
    have h := left i hi
    unfold z L at h
    rw [hp1,di,Nat.cast_zero] at h
    nlinarith only [h,sq_nonneg (2*y i-M)]

/-- Separate the deleted level from the low level by a rational-linear map.
The ratio would have to be a rational square root of six. -/
private theorem separator {M b : ℝ} (hM : 0 < M) (hb : b^2 = 3*M) :
    ∃ F : ℝ →ₗ[ℚ] ℝ, F b ≠ 0 ∧ ∀ x : ℝ, 2*x^2 = M → F x = 0 := by
  let a := Real.sqrt (M/2)
  have ha : a^2 = M/2 := Real.sq_sqrt (by positivity)
  let S := Submodule.span ℚ ({a} : Set ℝ)
  obtain ⟨r,hr⟩ := S.subtype.exists_leftInverse_of_injective (ker_eq_bot.mpr S.subtype_injective)
  let F : ℝ →ₗ[ℚ] ℝ := LinearMap.id - S.subtype ∘ₗ r
  have hz (x : ℝ) (hx : x ∈ S) : F x = 0 :=
    sub_eq_zero.mpr (congrArg S.subtype (DFunLike.congr_fun hr ⟨x,hx⟩)).symm
  refine ⟨F, ?_, fun x hx => ?_⟩
  · intro he
    have hm : b ∈ S := by
      have he' : b = (r b : ℝ) := sub_eq_zero.mp he
      exact he'.symm ▸ (r b).property
    obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp hm
    rw [Rat.smul_def] at hu
    have h : (u:ℝ)^2 = 6 := by
      apply mul_right_cancel₀ hM.ne'
      rw [← hu,mul_pow,ha] at hb
      linarith
    have h6 : IsSquare ((6:ℕ):ℚ) := ⟨u, by
      have h' : u^2 = (6:ℚ) := by exact_mod_cast h
      rw [← sq,h']; norm_num⟩
    obtain ⟨z,hz'⟩ := Rat.isSquare_natCast_iff.mp h6
    rcases le_or_gt z 2 with h2 | h2
    · nlinarith
    · have : 3 ≤ z := h2
      nlinarith
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x^2 = a^2 by linarith) with rfl | he
    · exact hz _ (Submodule.mem_span_singleton_self _)
    · rw [he,map_neg,hz _ (Submodule.mem_span_singleton_self _),neg_zero]

/-- At exactly c=1/25 the scalar relaxation is only semidefinite. Rational
entries and the two moment assumptions in *every* direction suffice for strict
positivity. Project a hypothetical equality vector away from its low level,
then reapply rigidity to the projected vector. -/
theorem rational_endpoint {f q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (A : Fin n → Fin f → ℝ) (rat : ∀ i j, ∃ r : ℚ, A i j = r)
    (I : Finset (Fin n)) (d : Fin n → ℕ)
    (om : (Iᶜ.card : ℝ) ≤ n/25) (dg : (∑ i ∈ I, (d i : ℝ)) ≤ (n:ℝ)*q/25)
    (hd : ∀ i ∈ I, d i < q)
    (m2 : ∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^2 = n * ∑ j, (v j)^2)
    (m4 : ∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^4 ≤ 3*n*(∑ j, (v j)^2)^2)
    (v : Fin f → ℝ) (hv : v ≠ 0) : 0 < form A I q d v := by
  let M := fun w : Fin f → ℝ => ∑ j, (w j)^2
  let L := fun (w : Fin f → ℝ) (i : Fin n) => ∑ j, A i j * w j
  have mp (w : Fin f → ℝ) (hw : w ≠ 0) : 0 < M w := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  have rigidAt (w : Fin f → ℝ) (hw : w ≠ 0) (h : form A I q d w ≤ 0) :=
    rigid hn hq I d om dg hd (mp w hw) (fun i => (L w i)^2) (m2 w)
      (by simpa only [← pow_mul, show 2*2 = (4:ℕ) by decide] using m4 w) h
  by_contra! h
  obtain ⟨h2, ⟨b,hb⟩, ⟨i,hi,hdi⟩, low⟩ := rigidAt v hv h
  obtain ⟨F,hF,kill⟩ := separator (mp v hv) (b := L v b) hb
  let w := fun j => F (v j)
  have mapL (k : Fin n) : L w k = F (L v k) := by
    unfold L w
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨r,hr⟩ := rat k j
    rw [hr, ← Rat.smul_def, ← Rat.smul_def, map_smul]
  have hw : w ≠ 0 := by
    intro hw
    apply hF
    rw [← mapL,hw]
    simp [L]
  have vanish (k) (hk : k ∈ I) (dk : d k = 0) : L w k = 0 := by
    rw [mapL]
    exact kill _ (low k hk dk)
  have bad : form A I q d w ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    change ((q-1:ℝ)-2*d k)*(L w k)^2 ≤ 0
    by_cases dk : d k = 0
    · rw [vanish k hk dk]; simp
    · have : d k = 1 := by have := hd k hk; omega
      rw [this,h2]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have e : 2 * (L w i)^2 = M w := (rigidAt w hw bad).2.2.2 i hi hdi
  rw [vanish i hi hdi] at e
  linarith [mp w hw]

/-- Same hypotheses on signs, second and fourth moments as polar:moments.
The deletion and the polynomial degree budgets are each multiplied by 400. -/
theorem sign_commutator {f q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (A : Fin n → Fin f → ℝ) (sign : ∀ i j, A i j = 1 ∨ A i j = -1)
    (I : Finset (Fin n)) (d : Fin n → ℕ)
    (om : 25 * Iᶜ.card ≤ n) (dg : 25 * (∑ i ∈ I, d i) ≤ n*q)
    (hd : ∀ i ∈ I, d i < q)
    (m2 : ∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^2 = n * ∑ j, (v j)^2)
    (m4 : ∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^4 ≤ 3*n*(∑ j, (v j)^2)^2)
    (v : Fin f → ℝ) (hv : v ≠ 0) : 0 < form A I q d v := by
  apply rational_endpoint hn hq A _ I d _ _ hd m2 m4 v hv
  · intro i j
    rcases sign i j with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast om
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast dg

/-- A genuine obstruction to replacing nonnegativity by positivity based on
the two moments for a *single* direction alone. The y's are squared scores,
not claimed to come from a sign matrix satisfying the assumptions for all v. -/
theorem scalar_endpoint :
    ∃ (I : Finset (Fin 25)) (d : Fin 25 → ℕ) (y : Fin 25 → ℚ),
      25 * Iᶜ.card = 25 ∧ 25 * (∑ i ∈ I, d i) = 25*2 ∧ (∀ i ∈ I, d i < 2) ∧
      (∀ i, 0 < y i) ∧ ∑ i, y i = 25 ∧ ∑ i, (y i)^2 = 3*25 ∧
      (∑ i ∈ I, (1-2*(d i:ℚ))*y i) = 0 := by
  refine ⟨Finset.univ.erase 0, fun i => if 1 ≤ i.val ∧ i.val ≤ 2 then 1 else 0,
    fun i => if i.val = 0 then 3 else if i.val ≤ 2 then 11/2 else 1/2, ?_⟩
  decide +kernel

end ABC

/-!
## Family 384: a sharp fourth-order radial error
ERH, build/main.tex:4044–4081, Lemma r:rescale. The kernel is the
Riemann-sum to integral ratio for a single exponential. We quantify
the monotonicity argument before integrating in the angular parameter.
-/
namespace ERH
open Real Set Filter Topology

private def gap (x : ℝ) := x * cosh x - sinh x
private def aux (x : ℝ) := x*(3+2*sinh x^2) - 3*sinh x*cosh x

private theorem nonneg {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hd : ∀ t : ℝ, 0 ≤ t → ∃ a, HasDerivAt f a t ∧ 0 ≤ a) : 0 ≤ f x := by
  have m : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (hd t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨a,ha,h⟩ := hd t (interior_subset ht)
      rwa [ha.deriv]
  exact h0.symm.le.trans (m (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx)

private theorem gap_deriv (t : ℝ) : HasDerivAt gap (t*sinh t) t := by
  unfold gap
  convert! ((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
  ring

private theorem gap_lower {x : ℝ} (hx : 0 ≤ x) : 1/3*x^3 ≤ gap x := by
  apply sub_nonneg.mp
  apply nonneg hx (fun t => gap t - 1/3*t^3) (by simp [gap])
  intro t ht
  refine ⟨_, (gap_deriv t).sub (((hasDerivAt_id' t).fun_pow 3).const_mul (1/3)), ?_⟩
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr ht) ht]

private theorem gap_upper {x : ℝ} (hx : 0 ≤ x) : gap x ≤ 1/3*sinh x^3 := by
  apply sub_nonneg.mp
  apply nonneg hx (fun t => 1/3*sinh t^3 - gap t) (by simp [gap])
  intro t ht
  refine ⟨_, (((hasDerivAt_sinh t).fun_pow 3).const_mul (1/3)).sub (gap_deriv t), ?_⟩
  norm_num
  have hs := sinh_nonneg_iff.mpr ht
  nlinarith only [mul_le_mul_of_nonneg_right (self_le_sinh_iff.mpr ht) hs,
    mul_le_mul_of_nonneg_left (one_le_cosh t) (sq_nonneg (sinh t))]

private theorem aux_deriv (t : ℝ) : HasDerivAt aux (4*sinh t*gap t) t := by
  unfold aux gap
  convert! ((hasDerivAt_id' t).fun_mul ((((hasDerivAt_sinh t).fun_pow 2).const_mul 2).const_add 3)).sub
    (((hasDerivAt_sinh t).const_mul 3).fun_mul (hasDerivAt_cosh t)) using 1
  norm_num
  nlinarith [cosh_sq t]

private theorem aux_lower {x : ℝ} (hx : 0 ≤ x) : 4/15*x^5 ≤ aux x := by
  apply sub_nonneg.mp
  apply nonneg hx (fun t => aux t - 4/15*t^5) (by simp [aux])
  intro t ht
  refine ⟨_, (aux_deriv t).sub (((hasDerivAt_id' t).fun_pow 5).const_mul (4/15)), ?_⟩
  norm_num
  nlinarith only [mul_le_mul (self_le_sinh_iff.mpr ht) (gap_lower ht)
    (by positivity) (sinh_nonneg_iff.mpr ht)]

private theorem aux_upper {x : ℝ} (hx : 0 ≤ x) : aux x ≤ 4/15*x*sinh x^4 := by
  apply sub_nonneg.mp
  apply nonneg hx (fun t => 4/15*t*sinh t^4 - aux t) (by simp [aux])
  intro t ht
  refine ⟨_, ((((hasDerivAt_id' t).const_mul (4/15)).fun_mul
    ((hasDerivAt_sinh t).fun_pow 4))).sub (aux_deriv t), ?_⟩
  norm_num
  have hs := sinh_nonneg_iff.mpr ht
  have h : sinh t ≤ t*cosh t := sub_nonneg.mp (show 0 ≤ gap t from
    (show (0:ℝ) ≤ 1/3*t^3 by positivity).trans (gap_lower ht))
  nlinarith only [mul_le_mul_of_nonneg_left (gap_upper ht) hs,
    mul_le_mul_of_nonneg_left h (show 0 ≤ sinh t^3 by positivity)]

private theorem radial_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt radial (-(x^2*aux x)/sinh x^4) x := by
  have hs := (sinh_pos_iff.mpr hx).ne'
  unfold radial aux
  convert! (((hasDerivAt_id' x).fun_pow 3).fun_mul (hasDerivAt_cosh x)).fun_div
    ((hasDerivAt_sinh x).fun_pow 3) (pow_ne_zero _ hs) using 1
  norm_num
  field_simp
  nlinarith only [congrArg (fun z => x*z) (cosh_sq x)]

theorem radial_antitone : StrictAntiOn radial (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ hx => (radial_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    have ha : 0 < aux x := (show (0:ℝ) < 4/15*x^5 by positivity).trans_le (aux_lower hx'.le)
    rw [(radial_deriv hx').deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (pow_pos (sinh_pos_iff.mpr hx') _)

theorem radial_limit : Tendsto radial (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => sinh x/x) (𝓝[>] 0) (𝓝 1) := by
    have hs : slope sinh 0 = fun x : ℝ => sinh x / x := by ext x; simp [slope_def_field]
    simpa only [hs, cosh_zero] using
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sinh 0)).mono_left (nhdsGT_le_nhdsNE 0)
  have hc := continuous_cosh.continuousAt.tendsto (x := (0:ℝ))
  have ht := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) hc).div (h.pow 3) (by norm_num)
  have hrad : (cosh / (fun x => (sinh x/x)^3)) = radial := by
    funext t
    simp only [radial, Pi.div_apply, div_pow, div_div_eq_mul_div, mul_comm]
  rw [hrad,cosh_zero,one_pow,div_one] at ht
  exact ht

private theorem from_right {x : ℝ} (hx : 0 < x) (f : ℝ → ℝ)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ t : ℝ, 0 < t → t ≤ x → ∃ a, HasDerivAt f a t ∧ 0 ≤ a) :
    0 ≤ f x := by
  have h (t) (ht : t ∈ Ioc 0 x) := hd t ht.1 ht.2
  have m : MonotoneOn f (Ioc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨a,ha,ha'⟩ := h t (interior_subset ht)
      rwa [ha.deriv]
  apply le_of_tendsto h0
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with t ht htx
  exact m ⟨ht, le_of_lt htx⟩ ⟨hx,le_rfl⟩ (le_of_lt htx)

private theorem upper_error {x : ℝ} (hx : 0 < x) :
    1-radial x ≤ 1/15*x^4 := by
  apply sub_nonneg.mp
  apply from_right hx (fun t => 1/15*t^4 - (1-radial t))
  · have h : Tendsto (fun t : ℝ => 1/15*t^4) (𝓝[>] 0) (𝓝 0) :=
      by simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
           (show ContinuousAt (fun t : ℝ => 1/15*t^4) 0 by fun_prop).tendsto
    simpa using h.sub (tendsto_const_nhds (x := 1) |>.sub radial_limit)
  intro t ht _
  refine ⟨_, (((hasDerivAt_id' t).fun_pow 4).const_mul (1/15)).sub
    ((radial_deriv ht).const_sub 1), ?_⟩
  norm_num
  have hs := sinh_pos_iff.mpr ht
  field_simp
  nlinarith only [aux_upper ht.le, mul_le_mul_of_nonneg_left (aux_upper ht.le) (sq_nonneg t)]

private theorem lower_error {x : ℝ} (hx : 0 < x) :
    (1/(15*cosh x^4))*x^4 ≤ 1-radial x := by
  let b := 1/(15*cosh x^4)
  apply sub_nonneg.mp
  apply from_right hx (fun t => 1-radial t - b*t^4)
  · have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (show ContinuousAt (fun t : ℝ => b*t^4) 0 by fun_prop).tendsto
    simpa using (tendsto_const_nhds (x := 1) |>.sub radial_limit).sub h
  intro t ht htx
  refine ⟨_, ((radial_deriv ht).const_sub 1).sub
    (((hasDerivAt_id' t).fun_pow 4).const_mul b), ?_⟩
  have hs := sinh_pos_iff.mpr ht
  have hc := cosh_pos x
  have hcs : sinh t ≤ t * cosh x := by
    have h₁ : 0 ≤ gap t := (show (0:ℝ) ≤ 1/3*t^3 by positivity).trans (gap_lower ht.le)
    have h₂ : cosh t ≤ cosh x := cosh_strictMonoOn.monotoneOn ht.le hx.le htx
    exact (sub_nonneg.mp h₁).trans (mul_le_mul_of_nonneg_left h₂ ht.le)
  have h4 := pow_le_pow_left₀ hs.le hcs 4
  unfold b
  norm_num
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h4 ht.le,
    mul_le_mul_of_nonneg_right (aux_lower ht.le) (show 0 ≤ cosh x ^ 4 by positivity)]

/-- Global two-sided defect, with no unspecified constant. -/
theorem radial_quartic {x : ℝ} (hx : 0 < x) :
    1/(15*cosh x^4) ≤ (1-radial x)/x^4 ∧ (1-radial x)/x^4 ≤ 1/15 :=
  ⟨(le_div_iff₀ (by positivity)).mpr (lower_error hx),
   (div_le_iff₀ (by positivity)).mpr (upper_error hx)⟩

/-- In particular 1/15 cannot be reduced in the global upper estimate. -/
theorem radial_sharp :
    Tendsto (fun x => (1-radial x)/x^4) (𝓝[>] 0) (𝓝 (1/15)) := by
  have h : Tendsto (fun x : ℝ => 1/(15*cosh x^4)) (𝓝[>] 0) (𝓝 (1/15)) := by
    have hc : ContinuousAt (fun x : ℝ => 1/(15*cosh x^4)) 0 := by
      fun_prop (disch := positivity)
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) hc.tendsto)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun _ h => (radial_quartic h).1)
    (eventually_mem_nhdsWithin.mono fun _ h => (radial_quartic h).2)

/-- The smallest possible absolute constant for this fourth-order bound. -/
theorem radial_best : IsLeast {c : ℝ | ∀ x : ℝ, 0 < x → 1-radial x ≤ c*x^4} (1/15) := by
  refine ⟨fun _ h => upper_error h, ?_⟩
  intro c hc
  apply le_of_tendsto radial_sharp
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (div_le_iff₀ (pow_pos (show 0 < x from hx) _)).mpr (hc x hx)

end ERH

/-!
## Family 386: higher symmetric powers

Theorem 11.6, "Bounds for the local roots" and "The trace after removing
invariants", build/main.tex:47298–47325. At a good prime write z for either
unitary root. This section concerns finite local factors, not analytic continuation.
-/
namespace Sym
open Complex
open scoped ComplexConjugate

/-- Exact loss in the squared triangle inequality for a unit-modulus packet. -/
theorem spread (S : Finset ℕ) (u : ℕ → ℂ) (hu : ∀ i ∈ S, normSq (u i) = 1) :
    normSq (∑ i ∈ S, u i) +
      (∑ i ∈ S, ∑ j ∈ S with i < j, normSq (u i - u j)) = (S.card : ℝ)^2 := by
  let F := fun i j => normSq (u i - u j)
  have cross : (∑ i ∈ S, ∑ j ∈ S, (u i * conj (u j)).re) = normSq (∑ i ∈ S, u i) := by
    change (∑ i ∈ S, ∑ j ∈ S, reAddGroupHom (u i * conj (u j))) = _
    simp_rw [← map_sum reAddGroupHom, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← map_sum, mul_conj]
    rfl
  have double : (∑ i ∈ S, ∑ j ∈ S, F i j) =
      2*(S.card : ℝ)^2 - 2*normSq (∑ i ∈ S, u i) := by
    rw [← cross]
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, ((2:ℝ) - 2*(u i * conj (u j)).re) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        unfold F
        rw [normSq_sub, hu i hi, hu j hj]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
  let G := fun i j => if i < j then F i j else 0
  have split (i j) : F i j = G i j + G j i := by
    have symm : F i j = F j i := by unfold F; rw [← neg_sub, normSq_neg]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [G,h,h.not_gt]
    · simp [F,G]
    · simp only [G,h,h.not_gt, ite_true, ite_false, zero_add]; exact symm
  have eq : (∑ i ∈ S, ∑ j ∈ S, F i j) = 2 * ∑ i ∈ S, ∑ j ∈ S, G i j := by
    simp_rw [split, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => G j i), two_mul]
  simp_rw [Finset.sum_filter]
  change normSq (∑ i ∈ S, u i) + (∑ i ∈ S, ∑ j ∈ S, G i j) = _
  linarith only [double,eq]

theorem unit_root (m i : ℕ) {z : ℂ} (h : normSq z = 1) : normSq (root m z i) = 1 := by
  simp only [root, normSq_mul, map_pow, normSq_conj, h, one_pow, one_mul]

/-- Removing a weight-zero line subtracts one at *every* prime-power lag. -/
theorem middle {m : ℕ} (hm : Even m) (j : ℕ) {z : ℂ} (h : normSq z = 1) :
    (∑ i ∈ (Finset.range (m+1)).erase (m/2), root m (z^j) i) = powerSum m j z - 1 := by
  have hh : m - m/2 = m/2 := by obtain ⟨k,hk⟩ := hm; omega
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega : m/2 < m+1))]
  unfold powerSum
  congr 1
  rw [root,hh, ← mul_pow, mul_conj, map_pow,h,one_pow,ofReal_one,one_pow]

theorem paper_bound (m j : ℕ) {z : ℂ} (h : normSq z = 1) :
    normSq (powerSum m j z) ≤ ((m:ℝ)+1)^2 := by
  have hi : normSq (z^j) = 1 := by rw [map_pow,h,one_pow]
  have hs := spread (Finset.range (m+1)) (root m (z^j)) (fun i _ => unit_root m i hi)
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hs
  unfold powerSum
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => normSq_nonneg _)).trans_eq hs

private theorem adjacent {m i : ℕ} (hi : i < m) {z : ℂ} (h : normSq z = 1) :
    normSq (root m z i - root m z (i+1)) = 4 - (2*z.re)^2 := by
  have step : root m z i - root m z (i+1) = (z^(m-(i+1)) * conj z^i) * (z-conj z) := by
    unfold root
    rw [show m-i = m-(i+1)+1 by omega,pow_succ,pow_succ (conj z)]
    ring
  rw [step, normSq_mul, normSq_mul, map_pow, map_pow, normSq_conj,h,one_pow,one_pow,one_mul,one_mul]
  simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
  rw [normSq_apply] at h
  nlinarith

/-- Integrality gives three units of discriminant slack. -/
theorem integer_gap {p : ℕ} (hp : p.Prime) (a : ℤ) (h : a^2 ≤ 4*(p:ℤ)) :
    a^2 + 3 ≤ 4*(p:ℤ) := by
  rcases Int.even_or_odd a with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · have hk : k^2 ≠ (p:ℤ) := by
      intro he
      exact hp.not_isSquare (Int.isSquare_natCast_iff.mp ⟨k,by rw [← sq,he]⟩)
    rw [show (k+k)^2 = 4*k^2 by ring] at h ⊢
    omega
  · rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring] at h ⊢
    omega

/-- Any retained adjacent pair contributes its own share, even in a punctured
packet. No reduction type, modularity or global parameter is postulated. -/
theorem discriminant_deficit {m p : ℕ} (hp : p.Prime) (a : ℤ) (z : ℂ)
    (hz : normSq z = 1) (trace : (p:ℝ)*(2*z.re)^2 = (a:ℝ)^2)
    (S J : Finset ℕ) (links : ∀ i ∈ J, i < m ∧ i ∈ S ∧ i+1 ∈ S) :
    (p:ℝ)*normSq (∑ i ∈ S, root m z i) + 3*J.card ≤ p*(S.card:ℝ)^2 := by
  have hss : (2*z.re)^2 ≤ 4 := by rw [normSq_apply] at hz; nlinarith [sq_nonneg z.im]
  have gap : (a:ℝ)^2 + 3 ≤ 4*p := by
    have h : (a:ℝ)^2 ≤ 4*p := by rw [← trace, mul_comm]; gcongr
    exact_mod_cast integer_gap hp a (by exact_mod_cast h)
  have h₀ : 3 ≤ p*(4 - (2*z.re)^2) := by linarith
  let T := fun i => ∑ j ∈ S with i < j, normSq (root m z i - root m z j)
  have le : (∑ _i ∈ J, (3:ℝ)) ≤ ∑ i ∈ S, p*T i := by
    refine (Finset.sum_le_sum (s := J) (g := fun i => p*T i) ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (links i hi).2.1) ?_)
    · intro i hi
      obtain ⟨hlt,_,hs⟩ := links i hi
      apply h₀.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← adjacent hlt hz]
      exact Finset.single_le_sum (s := S.filter (fun j => i < j))
        (f := fun j => normSq (root m z i - root m z j)) (fun j _ => normSq_nonneg _)
        (Finset.mem_filter.mpr ⟨hs,by omega⟩)
    · intro i _ _
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => normSq_nonneg _)
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at le
  have total := spread S (root m z) (fun i _ => unit_root m i hz)
  unfold T at le
  rw [← total,mul_add]
  linarith

/-- Good-prime strengthening at the first lag, for every symmetric power. -/
theorem good_prime (m : ℕ) {p : ℕ} (hp : p.Prime) (a : ℤ) (z : ℂ)
    (hz : normSq z = 1) (trace : (p:ℝ)*(2*z.re)^2 = (a:ℝ)^2) :
    (p:ℝ)*normSq (powerSum m 1 z) + 3*m ≤ p*((m:ℝ)+1)^2 := by
  have h := discriminant_deficit (m := m) hp a z hz trace
    (Finset.range (m+1)) (Finset.range m) (by
      intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega)
  simpa only [powerSum, pow_one, Finset.card_range, Nat.cast_add, Nat.cast_one] using h

/-- Removing the middle invariant costs at most two adjacent links. For the CM
quotient apply this with 4 ∣ m. No global automorphy assumption is needed. -/
theorem punctured {m : ℕ} (hm : Even m) {p : ℕ} (hp : p.Prime) (a : ℤ) (z : ℂ)
    (hz : normSq z = 1) (trace : (p:ℝ)*(2*z.re)^2 = (a:ℝ)^2) :
    (p:ℝ)*normSq (powerSum m 1 z - 1) + 3*↑(m-2) ≤ p*(m:ℝ)^2 := by
  let S := (Finset.range (m+1)).erase (m/2)
  let J := Finset.range m \ {m/2-1, m/2}
  have links (i) (hi : i ∈ J) : i < m ∧ i ∈ S ∧ i+1 ∈ S := by
    simp only [S,J,Finset.mem_sdiff,Finset.mem_range,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_erase] at hi ⊢
    omega
  have h := discriminant_deficit hp a z hz trace S J links
  have hs : S.card = m := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : m/2 < m+1)),
      Finset.card_range, Nat.add_sub_cancel]
  have hj : m-2 ≤ J.card := by
    have le := Finset.card_le_card (show (Finset.range m ∩ {m/2-1,m/2}) ⊆
      ({m/2-1,m/2} : Finset ℕ) from Finset.inter_subset_right)
    have ub : ({m/2-1,m/2} : Finset ℕ).card ≤ 2 := by
      simpa using Finset.card_insert_le (m/2-1) ({m/2} : Finset ℕ)
    have he := Finset.card_sdiff_add_card_inter (Finset.range m) {m/2-1,m/2}
    rw [Finset.card_range] at he
    unfold J
    omega
  have eq : (∑ i ∈ S, root m z i) = powerSum m 1 z - 1 := by
    simpa only [pow_one] using middle hm 1 hz
  rw [hs,eq] at h
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by norm_num))) h

/-- The uniform coefficient three cannot be increased, even for p=3. -/
theorem sharp :
    ∃ z : ℂ, normSq z = 1 ∧ (3:ℝ)*(2*z.re)^2 = (3:ℝ)^2 ∧
      (3:ℝ)*normSq (powerSum 1 1 z) + 3 = 3*((1:ℝ)+1)^2 := by
  let z : ℂ := ⟨Real.sqrt 3 / 2, 1/2⟩
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have e : powerSum 1 1 z = z + conj z := by
    norm_num [powerSum,Finset.sum_range_succ,root]
  refine ⟨z, ?_, ?_, ?_⟩
  · simp only [z,normSq_apply]; nlinarith
  · simp only [z]; nlinarith
  · rw [e]
    simp only [z,normSq_apply,add_re,add_im,conj_re,conj_im]
    nlinarith

end Sym
end SignCommutator
