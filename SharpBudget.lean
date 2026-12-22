module

public import CommutatorAndRank
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Sharpness of the simultaneous commutator threshold

Continuation of SignCommutator.ABC.sign_commutator. The obstruction here concerns
a possible *strengthening*, never the 10⁻⁴ claim of the source manuscript.
-/

@[expose] public section
noncomputable section
namespace SignCommutator.ABC.Sharp

section Moments
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

private lemma uniform_error {β : Type} [Fintype β] (F G : β → ℝ)
    (h : ∑ i, F i = ∑ i, G i)
    (he : ∀ i j, F i ≠ G i → F j ≠ G j → F i - G i = F j - G j) :
    ∀ i, F i = G i := by
  intro i
  rcases lt_trichotomy (F i) (G i) with hi | hi | hi
  · have le (j) (_ : j ∈ Finset.univ) : F j ≤ G j := by
      by_cases hj : F j = G j
      · exact hj.le
      linarith only [he i j hi.ne hj,hi]
    exact (Finset.sum_eq_sum_iff_of_le le).mp h i (Finset.mem_univ _)
  · exact hi
  · have le (j) (_ : j ∈ Finset.univ) : G j ≤ F j := by
      by_cases hj : F j = G j
      · exact hj.ge
      linarith only [he i j hi.ne' hj,hi]
    exact ((Finset.sum_eq_sum_iff_of_le le).mp h.symm i (Finset.mem_univ _)).symm

private def pair (A : α → ι → ℝ) (x : ι × ι) := ∑ r, A r x.1 * A r x.2
private def quad (A : α → ι → ℝ) (x : ι × ι × ι × ι) :=
  ∑ r, A r x.1 * A r x.2.1 * A r x.2.2.1 * A r x.2.2.2

private def twoDelta (i j : ι) : ℝ := if i = j then 1 else 0

private def fourDelta (i j k l : ι) : ℝ :=
  (if k = l then twoDelta i j else 0) + (if j = l then twoDelta i k else 0) +
  (if i = l then twoDelta j k else 0) -
  (if k = l then if j = k then 2 * twoDelta i j else 0 else 0)

omit [DecidableEq ι] in
private theorem eval_pair (A : α → ι → ℝ) (v : ι → ℝ) :
    ∑ x : ι × ι, pair A x * (v x.1 * v x.2) =
      ∑ r, (∑ i, A r i * v i)^2 := by
  simp only [pair, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] in
private theorem eval_quad (A : α → ι → ℝ) (v : ι → ℝ) :
    ∑ x : ι × ι × ι × ι, quad A x * (v x.1 * v x.2.1 * v x.2.2.1 * v x.2.2.2) =
      ∑ r, (∑ i, A r i * v i)^4 := by
  simp only [quad, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [show (∑ i, A r i * v i)^4 =
    (∑ i, A r i * v i)*(∑ i, A r i * v i)*(∑ i, A r i * v i)*(∑ i, A r i * v i) by ring]
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem wick (v : ι → ℝ) :
    (∑ x : ι × ι × ι × ι, fourDelta x.1 x.2.1 x.2.2.1 x.2.2.2 *
        (v x.1 * v x.2.1 * v x.2.2.1 * v x.2.2.2)) =
      3*(∑ j, (v j)^2)^2 - 2*∑ j, (v j)^4 := by
  simp only [Fintype.sum_prod_type, fourDelta, twoDelta, add_mul, sub_mul,
    ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  ring_nf
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

private def Exchangeable (A : α → ι → ℝ) :=
  ∀ σ : Equiv.Perm ι, ∃ e : Equiv.Perm α, ∀ r i, A r (σ i) = A (e r) i

private theorem pair_orthogonal (A : α → ι → ℝ) (sign : ∀ r i, A r i * A r i = 1)
    (symm : Exchangeable A)
    (m : ∑ r, (∑ i, A r i)^2 = (Fintype.card α : ℝ) * Fintype.card ι) :
    ∀ x : ι × ι, pair A x = Fintype.card α * twoDelta x.1 x.2 := by
  have diag (i) : pair A (i,i) = Fintype.card α * twoDelta i i := by
    simp [pair,sign,twoDelta]
  apply uniform_error
  · simpa [Fintype.sum_prod_type, twoDelta, mul_ite, m, mul_comm] using eval_pair A (fun _ => 1)
  rintro ⟨i,j⟩ ⟨k,l⟩ hij hkl
  have h : i ≠ j := by rintro rfl; exact hij (diag _)
  have h' : k ≠ l := by rintro rfl; exact hkl (diag _)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair ![i,j] ![k,l]
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [h,h.symm])
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [h',h'.symm])
  obtain ⟨e,he⟩ := symm σ
  have eq : pair A (k,l) = pair A (i,j) := by
    unfold pair
    simp only [← show σ i = k from hσ 0, ← show σ j = l from hσ 1, he]
    exact Equiv.sum_comp e (fun r => A r i * A r j)
  simp [eq,twoDelta,h,h']

private def diff (i j k l : ι) := i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

omit [Fintype ι] [DecidableEq ι] in
private theorem diff_inj (i j k l : ι) (h : diff i j k l) : Function.Injective ![i,j,k,l] := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  intro x y
  fin_cases x <;> fin_cases y <;>
    simp [a,b,c,d,e,f,a.symm,b.symm,c.symm,d.symm,e.symm,f.symm]

omit [Fintype ι] in
private theorem delta_zero {i j k l : ι} (h : diff i j k l) : fourDelta i j k l = 0 := by
  obtain ⟨_,_,c,_,e,f⟩ := h
  simp [fourDelta,c,e,f]

omit [Fintype ι] in
private theorem quad_repetition (A : α → ι → ℝ) (sign : ∀ r i, A r i * A r i = 1)
    (pair_ok : ∀ x : ι × ι, pair A x = Fintype.card α * twoDelta x.1 x.2)
    (i j k l : ι) (h : quad A (i,j,k,l) ≠ Fintype.card α * fourDelta i j k l) :
    diff i j k l := by
  have reduce (a b t : ι) (p : ∀ v : ι → ℝ, v i * v j * v k * v l = v t * v t * (v a * v b))
      (d : fourDelta i j k l = twoDelta a b) : False := by
    apply h
    rw [d, ← show pair A (a,b) = _ from pair_ok (a,b)]
    apply Finset.sum_congr rfl
    intro r _
    change A r i * A r j * A r k * A r l = A r a * A r b
    rw [p (A r), sign, one_mul]
  unfold diff
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩
  · apply reduce k l i
    · intro v; rw [e]; ring
    · unfold fourDelta twoDelta; split_ifs <;> grind
  · apply reduce j l i
    · intro v; rw [e]; ring
    · unfold fourDelta twoDelta; split_ifs <;> grind
  · apply reduce j k i
    · intro v; rw [e]; ring
    · unfold fourDelta twoDelta; split_ifs <;> grind
  · apply reduce i l j
    · intro v; rw [e]; ring
    · unfold fourDelta twoDelta; split_ifs <;> grind
  · apply reduce i k j
    · intro v; rw [e]; ring
    · unfold fourDelta twoDelta; split_ifs <;> grind
  · apply reduce i j k
    · intro v; rw [e]; ring
    · unfold fourDelta twoDelta; split_ifs <;> grind

private theorem quad_orthogonal (A : α → ι → ℝ) (sign : ∀ r i, A r i * A r i = 1)
    (symm : Exchangeable A)
    (pair_ok : ∀ x : ι × ι, pair A x = Fintype.card α * twoDelta x.1 x.2)
    (m : ∑ r, (∑ i, A r i)^4 =
      (Fintype.card α:ℝ) * (3*(Fintype.card ι:ℝ)^2 - 2*Fintype.card ι)) :
    ∀ x : ι × ι × ι × ι, quad A x =
      Fintype.card α * fourDelta x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  apply uniform_error
  · rw [← Finset.mul_sum]
    have h := eval_quad A (fun _ => 1)
    have hw := wick (ι := ι) (fun _ => 1)
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h hw
    rw [h,hw,m]
  rintro ⟨i,j,k,l⟩ ⟨a,b,c,d⟩ hij hab
  have h := quad_repetition A sign pair_ok i j k l hij
  have h' := quad_repetition A sign pair_ok a b c d hab
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (diff_inj _ _ _ _ h) (diff_inj _ _ _ _ h')
  obtain ⟨e,he⟩ := symm σ
  have eq : quad A (a,b,c,d) = quad A (i,j,k,l) := by
    unfold quad
    simp only [← show σ i = a from hσ 0, ← show σ j = b from hσ 1,
      ← show σ k = c from hσ 2, ← show σ l = d from hσ 3, he]
    exact Equiv.sum_comp e (fun r => A r i * A r j * A r k * A r l)
  simp [delta_zero h, delta_zero h',eq]

omit [DecidableEq ι] in
/-- Checking two scalar identities in the all-ones direction suffices for a
permutation-invariant list of signs. No independence assumption is needed. -/
theorem moments (A : α → ι → ℝ) (sign : ∀ r i, A r i = 1 ∨ A r i = -1)
    (symm : ∀ σ : Equiv.Perm ι, ∃ e : Equiv.Perm α, ∀ r i, A r (σ i) = A (e r) i)
    (m₂ : ∑ r, (∑ i, A r i)^2 = (Fintype.card α : ℝ) * Fintype.card ι)
    (m₄ : ∑ r, (∑ i, A r i)^4 =
      (Fintype.card α:ℝ) * (3*(Fintype.card ι:ℝ)^2 - 2*Fintype.card ι))
    (v : ι → ℝ) :
    (∑ r, (∑ i, A r i * v i)^2 = (Fintype.card α : ℝ) * ∑ i, (v i)^2) ∧
    (∑ r, (∑ i, A r i * v i)^4 = (Fintype.card α:ℝ) *
      (3*(∑ i, (v i)^2)^2 - 2*∑ i, (v i)^4)) := by
  classical
  have h (r i) : A r i * A r i = 1 := by
    rcases sign r i with h|h <;> rw [h] <;> norm_num
  have p := pair_orthogonal A h symm m₂
  have t := quad_orthogonal A h symm p m₄
  rw [← eval_pair, ← eval_quad]
  constructor
  · simp [Fintype.sum_prod_type,p,twoDelta,ite_mul,mul_ite,Finset.mul_sum,sq]
  · simp_rw [t, mul_assoc (Fintype.card α:ℝ)]
    rw [← Finset.mul_sum,wick]

end Moments

private theorem row {f s : ℕ} (h : s ≤ f) (e : s % 2 = f % 2) :
    ∃ r : Fin f → ℝ, (∀ i, r i = 1 ∨ r i = -1) ∧ ∑ i, r i = s := by
  let a := (f+s)/2
  refine ⟨fun i => 2 * (if i.val < a then 1 else 0) - 1, ?_, ?_⟩
  · intro i; by_cases hh : i.val < a <;> norm_num [hh]
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Fin.card_filter_val_lt,
      min_eq_right (show a ≤ f by unfold a; omega)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show 2*a = s+f by unfold a; omega)

/-- Replicate three sign rows with prescribed *integral* multiplicities and
average over all permutations. Erase the middle class and charge the high class. -/
theorem three_orbits {c : ℝ} {f a b z l m h : ℕ}
    (hf : 0 < f) (hn : 0 < l+m+h)
    (ha : a ≤ f) (hb : b ≤ f) (hz : z ≤ f)
    (pa : a%2 = f%2) (pb : b%2 = f%2) (pz : z%2 = f%2)
    (h₂ : (l:ℝ)*a^2 + m*b^2 + h*z^2 = ((l:ℝ)+m+h)*f)
    (h₄ : (l:ℝ)*a^4 + m*b^4 + h*z^4 = ((l:ℝ)+m+h)*(3*(f:ℝ)^2 - 2*f))
    (del : (m:ℝ) ≤ c*(l+m+h:ℝ)) (deg : (h:ℝ) ≤ c*(l+m+h:ℝ)*2)
    (kill : (l:ℝ)*a^2 = (h:ℝ)*z^2) : Obstruction c := by
  obtain ⟨A,hA,eA⟩ := row ha pa
  obtain ⟨B,hB,eB⟩ := row hb pb
  obtain ⟨C,hC,eC⟩ := row hz pz
  let X := Fin l ⊕ Fin m ⊕ Fin h
  let G := Equiv.Perm (Fin f)
  let n := Fintype.card (X × G)
  let e : Fin n ≃ X × G := (Fintype.equivFin _).symm
  let tag : X → Fin 3 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
  let k (r : Fin n) := tag (e r).1
  let M (r : Fin n) (i : Fin f) := ![A,B,C] (k r) ((e r).2 i)
  let I := Finset.univ.filter (fun r => k r ≠ 1)
  let d (r : Fin n) := if k r = 2 then 1 else 0
  let u : Fin 3 → ℝ := ![a,b,z]
  have nn : (n:ℝ) = ((l:ℝ) + m + h) * Fintype.card G := by
    simp [n,X,Fintype.card_prod,add_assoc]
  have pos : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hn' : 0 < n := by
    have pn : (0:ℝ) < l+m+h := by exact_mod_cast hn
    exact_mod_cast (show (0:ℝ) < n by rw [nn]; exact mul_pos pn pos)
  have total (t : Fin 3 → ℝ) : ∑ r, t (k r) =
      (l*t 0 + m*t 1 + h*t 2) * Fintype.card G := by
    refine (Equiv.sum_comp e (fun x : X × G => t (tag x.1))).trans ?_
    unfold tag X
    simp [Fintype.sum_prod_type,Fintype.sum_sum_type]
    ring
  have sign (r i) : M r i = 1 ∨ M r i = -1 := by
    unfold M
    generalize k r = j
    fin_cases j
    · exact hA _
    · exact hB _
    · exact hC _
  have sums (r) : ∑ i, M r i = u (k r) := by
    unfold M
    rw [Equiv.sum_comp]
    generalize k r = j
    fin_cases j
    · exact eA
    · exact eB
    · exact eC
  have inv (σ : Equiv.Perm (Fin f)) :
      ∃ τ : Equiv.Perm (Fin n), ∀ r i, M r (σ i) = M (τ r) i := by
    let τ := (e.trans (Equiv.prodCongr (Equiv.refl X) (Equiv.mulRight σ))).trans e.symm
    refine ⟨τ, fun r i => ?_⟩
    simp [M,k,τ]
    rfl
  have m2 : ∑ r, (∑ i, M r i)^2 = (n:ℝ)*f := by
    simp_rw [sums]
    rw [total (fun i => u i ^ 2),nn]
    change ((l:ℝ)*a^2 + m*b^2 + h*z^2) * _ = _
    rw [h₂]; ring
  have m4 : ∑ r, (∑ i, M r i)^4 = (n:ℝ)*(3*(f:ℝ)^2-2*f) := by
    simp_rw [sums]
    rw [total (fun i => u i ^ 4),nn]
    change ((l:ℝ)*a^4 + m*b^4 + h*z^4) * _ = _
    rw [h₄]; ring
  have eq := moments M sign inv (by simpa using m2) (by simpa using m4)
  refine ⟨n,f,hn',hf,M,I,d,sign,?_,?_,?_,?_,?_,?_⟩
  · have z1 := total (fun i => if i = 1 then 1 else 0)
    simp only [Finset.sum_boole] at z1
    have z2 : (Iᶜ.card:ℝ) = (m:ℝ)*Fintype.card G := by
      simpa [I,Finset.compl_filter] using z1
    rw [z2,nn]
    linarith only [mul_le_mul_of_nonneg_right del pos.le]
  · unfold I
    rw [Finset.sum_filter]
    have ht := total (fun i => if i ≠ 1 then (↑(if i = 2 then 1 else 0 : ℕ) : ℝ) else 0)
    unfold d
    rw [ht,nn]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right deg pos.le]
  · intro i _
    unfold d
    split <;> decide
  · intro v
    simpa using (eq v).1
  · intro v
    rw [(eq v).2,Fintype.card_fin]
    have t : 0 ≤ (n:ℝ) * ∑ i, (v i)^4 := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg
      (fun _ _ => by positivity))
    linarith only [t]
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro he
      have he' : (1:ℝ) = 0 := congrFun he ⟨0,hf⟩
      exact one_ne_zero he'
    unfold form I
    simp only [mul_one,sums,Finset.sum_filter]
    unfold d
    rw [total (fun i => if i ≠ 1 then
      (((2:ℕ):ℝ)-1-2*↑(if i = 2 then 1 else 0 : ℕ))*u i^2 else 0)]
    norm_num [u]
    nlinarith


/-- A finite 97-column certificate. Row sums 7,17,23 have squares in
arithmetic progression; multiplicities are before expanding the orbits. -/
theorem concrete : Obstruction (49/1200) := by
  apply three_orbits (f := 97) (a := 7) (b := 17) (z := 23) (l := 529) (m := 22) (h := 49)
    <;> norm_num

-- r = a²/b², t = 1/b². Divide all multiplicities by b⁴.
private def Feasible (c r t : ℝ) :=
  2*(1-t) < 3*(1-r)^2 ∧
  3*(1-r)^2 - 2*(1-t) < c*(3*(1-r)^2) ∧
  r*(1-t) < c*(3*(1-r)^2)*2

private theorem lift_feasible {c : ℝ} {a b : ℕ} (ha : a ≤ b) (hb : 1 < b)
    (h : Feasible c (((a:ℝ)/b)^2) (1/(b:ℝ)^2)) :
    let N : ℕ := 3*(b^2-a^2)^2
    let X : ℕ := 2*b^2*(b^2-1)
    X < N ∧ ((N:ℝ)-X < c*N) ∧ ((a:ℝ)^2*((b:ℝ)^2-1) < c*N*2) := by
  have hpos : (0:ℝ) < b := by positivity
  have h₁ : 1 ≤ b^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h₂ := Nat.pow_le_pow_left ha 2
  have e : (↑(3*(b^2-a^2)^2:ℕ) : ℝ) = (3*(1-((a:ℝ)/b)^2)^2)*(b:ℝ)^4 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h₂, Nat.cast_pow,Nat.cast_pow]
    push_cast
    field_simp
  have e' : (↑(2*b^2*(b^2-1):ℕ) : ℝ) = 2*(1-1/(b:ℝ)^2)*(b:ℝ)^4 := by
    rw [Nat.cast_mul, Nat.cast_sub h₁]
    push_cast
    field_simp
  have e'' : (a:ℝ)^2*((b:ℝ)^2-1) = ((a:ℝ)/b)^2*(1-1/(b:ℝ)^2)*(b:ℝ)^4 := by
    field_simp
  obtain ⟨h₀,h₃,h₄⟩ := h
  have bp : 0 < (b:ℝ)^4 := by positivity
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply Nat.cast_lt (α := ℝ) |>.mp
    rw [e,e']
    exact mul_lt_mul_of_pos_right h₀ bp
  · rw [e,e']
    linarith only [mul_lt_mul_of_pos_right h₃ bp]
  · rw [e,e'']
    linarith only [mul_lt_mul_of_pos_right h₄ bp]

/-- Three squares a²,b²,z² in arithmetic progression. The shell multiplicities
are z²(b²−1), N−2b²(b²−1), a²(b²−1), where N = 3(b²−a²)². -/
private theorem produce {c : ℝ} {a b z : ℕ}
    (hb : 6 ≤ b) (ha : a ≤ b) (hz : z ≤ 2*b)
    (pa : a%2 = 1) (pb : b%6 = 1) (pz : z%2 = 1)
    (ap : a^2 + z^2 = 2*b^2)
    (hf : Feasible c (((a:ℝ)/b)^2) (1/(b:ℝ)^2)) : Obstruction c := by
  let N := 3*(b^2-a^2)^2
  let X := 2*b^2*(b^2-1)
  let l := z^2*(b^2-1)
  let m := N-X
  let h := a^2*(b^2-1)
  let f := (b^2+2)/3
  have bb : b^2 = 6*(6*(b/6)^2+2*(b/6))+1 := by
    have e : b = 6*(b/6)+1 := by omega
    calc
      b^2 = (6*(b/6)+1)^2 := congrArg (·^2) e
      _ = _ := by ring
  have hf₀ : 2*b ≤ f := by
    unfold f
    have : 6*b ≤ b^2 := by nlinarith
    omega
  have odd : f%2 = 1 := by unfold f; omega
  obtain ⟨lt,del,deg⟩ := lift_feasible ha (by omega : 1 < b) hf
  change X < N at lt
  have total : l + m + h = N := by
    have s : l + h = X := by unfold l h X; rw [← add_mul,add_comm (z^2),ap]
    unfold m; omega
  have e : (l:ℝ)+m+h = N := by exact_mod_cast total
  have ef : (f:ℝ) = ((b:ℝ)^2+2)/3 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast (show f*3=b^2+2 by unfold f; omega)
  have ap' : (z:ℝ)^2 = 2*(b:ℝ)^2-(a:ℝ)^2 := by
    rw [eq_sub_iff_add_eq,add_comm]; exact_mod_cast ap
  have nb : 1 ≤ b^2 := by nlinarith
  have el : (l:ℝ) = (z:ℝ)^2*((b:ℝ)^2-1) := by
    unfold l; rw [Nat.cast_mul,Nat.cast_sub nb]; push_cast; rfl
  have eh : (h:ℝ) = (a:ℝ)^2*((b:ℝ)^2-1) := by
    unfold h; rw [Nat.cast_mul,Nat.cast_sub nb]; push_cast; rfl
  have em : (m:ℝ) = (N:ℝ)-X := Nat.cast_sub lt.le
  have N' : (N:ℝ) = 3*((b:ℝ)^2-(a:ℝ)^2)^2 := by
    unfold N
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.pow_le_pow_left ha 2)]
    push_cast; rfl
  have em' : (m:ℝ) = (N:ℝ)-l-h := by linarith
  refine three_orbits (f := f) (a := a) (b := b) (z := z) (l := l) (m := m) (h := h)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
  · rw [e,em',el,eh,ap',ef,N']
    ring
  · rw [e,em',el,eh,show (z:ℝ)^4 = ((z:ℝ)^2)^2 by ring,ap',ef,N']
    ring
  · rw [e,em]; exact del.le
  · rw [e,eh]; exact deg.le
  · rw [el,eh]; ring

open Filter Topology

private def ratio (x : ℝ) := ((1-x^2-2*x)/(1+x^2))^2

private theorem parameter {c : ℝ} {u v : ℕ} (hu : 6 ≤ u) (hv : 3*v ≤ u)
    (ru : u % 6 = 1) (rv : v % 6 = 0)
    (ok : Feasible c (ratio ((v:ℝ)/u)) (1 / ((u:ℝ)^2 + (v:ℝ)^2)^2)) :
    Obstruction c := by
  let a := u^2 - v^2 - 2*u*v
  let b := u^2 + v^2
  let z := u^2 - v^2 + 2*u*v
  have hb : 6 ≤ b := by unfold b; nlinarith
  have h₁ : v^2 + 2*u*v ≤ u^2 := by
    nlinarith [Nat.mul_le_mul_left u hv, Nat.mul_le_mul_right v (show v ≤ u by omega)]
  have h₂ : v^2 ≤ u^2 := by omega
  have e : b = 6*(6*(u/6)^2+2*(u/6)+6*(v/6)^2)+1 := by
    have uu : u = 6*(u/6)+1 := by omega
    have vv : v = 6*(v/6) := by omega
    calc
      b = (6*(u/6)+1)^2 + (6*(v/6))^2 := congrArg₂ (fun a b : ℕ => a^2+b^2) uu vv
      _ = _ := by ring
  have ea : a + 2*(v^2+u*v) = b := by
    unfold a b
    rw [mul_add,← mul_assoc]
    omega
  have ez : z = a + 2*(2*u*v) := by unfold a z; omega
  have hz : z ≤ 2*b := by
    unfold z b
    nlinarith [sq_nonneg ((u:ℤ)-v),Nat.sub_le (u^2) (v^2)]
  have hap : a^2 + z^2 = 2*b^2 := by
    have el : a + v^2 + 2*u*v = u^2 := by unfold a; omega
    have ez' : z + v^2 = u^2 + 2*u*v := by unfold z; omega
    have aa : (a:ℝ) = (u:ℝ)^2 - v^2 - 2*u*v := by
      have := congrArg (fun n : ℕ => (n:ℝ)) el
      push_cast at this; linarith
    have zz : (z:ℝ) = (u:ℝ)^2 - v^2 + 2*u*v := by
      have := congrArg (fun n : ℕ => (n:ℝ)) ez'
      push_cast at this; linarith
    unfold b
    exact_mod_cast (show (a:ℝ)^2+z^2=2*((u:ℝ)^2+v^2)^2 by rw [aa,zz]; ring)
  refine produce hb (a := a) (by omega) hz (by omega) (by omega) (by omega) hap ?_
  have ee : (((a:ℝ)/b)^2) = ratio ((v:ℝ)/u) := by
    have hu' : (0:ℝ) < u := by positivity
    unfold a b ratio
    rw [Nat.cast_sub (show 2*u*v ≤ u^2-v^2 by omega),Nat.cast_sub h₂]
    push_cast
    congr 1
    field_simp
  rw [ee]
  unfold b
  push_cast
  exact ok

private theorem approach {c : ℝ} (hc : 1/25 < c) {r t : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 (1/6))) (ht : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ k in atTop, Feasible c (r k) (t k) := by
  have hx := tendsto_const_nhds (x := (1:ℝ)) |>.sub ht
  have hy := tendsto_const_nhds (x := (1:ℝ)) |>.sub hr
  have hN := (hy.pow 2).const_mul 3
  have hX := hx.const_mul 2
  have hI := hN.const_mul c
  have g₁ := hX.eventually_lt hN (by norm_num)
  have g₂ := (hN.sub hX).eventually_lt hI (by linarith)
  have g₃ := (hr.mul hx).eventually_lt (hI.mul_const 2) (by linarith)
  exact g₁.and (g₂.and g₃)

/-- For every c>1/25 there is an ordinary finite sign matrix, not merely a
weighted moment profile, on which the commutator at q=2 is not positive. -/
theorem above {c : ℝ} (hc : 1/25 < c) : Obstruction c := by
  have cont : Continuous ratio := by unfold ratio; fun_prop (disch := intro x; positivity)
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1/3 by norm_num)
    cont.continuousOn (show 1/6 ∈ Set.Icc (ratio (1/3)) (ratio 0) by
      constructor <;> norm_num [ratio])
  let u (k : ℕ) := 6*k+1
  let v (k : ℕ) := 6*⌊(x/6)*(u k:ℝ)⌋₊
  have hu : Tendsto (fun k => (u k:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by unfold u; omega) tendsto_id
  have ht : Tendsto (fun k => (v k:ℝ)/u k) atTop (𝓝 x) := by
    have h := ((tendsto_nat_floor_mul_div_atTop (show 0 ≤ x/6 by linarith [hx.1])).comp hu).const_mul 6
    rw [show 6*(x/6) = x by ring] at h
    simpa only [v,Nat.cast_mul,Nat.cast_ofNat,Function.comp_def,mul_div_assoc] using h
  have hratio := (cont.tendsto x).comp ht
  rw [ex] at hratio
  have high : Tendsto (fun k => ((u k:ℝ)^2 + (v k:ℝ)^2)^2) atTop atTop := by
    apply tendsto_atTop_mono _ hu
    intro k
    have h1 : (1:ℝ) ≤ u k := by exact_mod_cast (by unfold u; omega : 1 ≤ u k)
    have le : (u k:ℝ) ≤ (u k:ℝ)^2 + (v k:ℝ)^2 := by nlinarith [sq_nonneg (v k:ℝ)]
    nlinarith
  have hs := approach hc hratio ((tendsto_const_nhds (x := (1:ℝ))).div_atTop high)
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop 1).and hs).exists
  refine parameter (u := u k) (v := v k) (by unfold u; omega) ?_
    (by unfold u; omega) (by unfold v; omega) h
  have h0 : 0 ≤ (x/6)*(u k:ℝ) :=
    mul_nonneg (by linarith [hx.1]) (Nat.cast_nonneg _)
  have le : (3:ℝ)*(v k:ℝ) ≤ u k := by
    unfold v
    push_cast
    linarith only [Nat.floor_le h0, mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) (u k))]
  exact_mod_cast le

/-- Sharpness including the endpoint: the exact failure set is the open ray. -/
theorem threshold (c : ℝ) : Obstruction c ↔ 1/25 < c := by
  refine ⟨?_,above⟩
  rintro ⟨n,f,hn,_,A,I,d,hA,ho,hg,hd,m₂,m₄,v,hv,hv'⟩
  by_contra! h
  have hlo : 25 * Iᶜ.card ≤ n := by
    exact_mod_cast (show (25:ℝ)*Iᶜ.card ≤ n by
      linarith only [ho,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)])
  have hlg : 25 * (∑ i ∈ I, d i) ≤ n*2 := by
    exact_mod_cast (show (25:ℝ)*(∑ i ∈ I, (d i:ℝ)) ≤ n*2 by
      linarith only [hg,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)])
  exact (sign_commutator hn (by decide) A hA I d hlo hlg hd m₂ m₄ v hv).ne' hv'

/-- The largest common budget is attained, and is exactly 400 times the
manuscript's 10⁻⁴. This concerns only its positive commutator estimate. -/
theorem optimal : IsGreatest {c : ℝ | PositiveBudget c} (1/25) := by
  constructor
  · intro n f q hn _ hq A I d sign ho hg hd m₂ m₄ v hv
    have hlo : 25 * Iᶜ.card ≤ n := by
      exact_mod_cast (show (25:ℝ)*Iᶜ.card ≤ n by linarith only [ho])
    have hlg : 25 * (∑ i ∈ I, d i) ≤ n*q := by
      exact_mod_cast (show (25:ℝ)*(∑ i ∈ I, (d i:ℝ)) ≤ (n:ℝ)*q by linarith only [hg])
    exact sign_commutator hn hq A sign I d hlo hlg hd m₂ m₄ v hv
  · intro c hc
    by_contra! h
    obtain ⟨n,f,hn,hf,A,I,d,sign,ho,hg,hd,m₂,m₄,v,hv,hzero⟩ := above h
    have hg' : ∑ i ∈ I, (d i : ℝ) ≤ c*n*↑(2:ℕ) := by simpa using hg
    exact (hc n f 2 hn hf (by decide) A I d sign ho hg' hd m₂ m₄ v hv).ne' hzero

end SignCommutator.ABC.Sharp
