module
public import Formulas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The finite moment calculation in the abc paper (wit:fourth)

build/main.tex:1087–1123. No probability integral is assumed in the algebraic
identities. The last two results bound the normalized continuous fourth moment
formula and the scalar enlargement step, respectively.
-/
@[expose] public section
noncomputable section

namespace SignCommutator.Moment

private theorem identities (a : ℕ → ℝ) (n : ℕ) :
    h₂ a n = ((p a 1 n)^2+p a 2 n)/2 ∧
    h₃ a n = ((p a 1 n)^3+3*p a 1 n*p a 2 n+2*p a 3 n)/6 ∧
    24*h₄ a n = (p a 1 n)^4 + 6*(p a 1 n)^2*p a 2 n +
      3*(p a 2 n)^2 + 8*p a 1 n*p a 3 n + 6*p a 4 n := by
  induction n with
  | zero => simp [h₂,h₃,h₄,p]
  | succ n ih =>
    obtain ⟨h2,h3,h4⟩ := ih
    have add (k : ℕ) : p a k (n+1) = p a k n+(a n)^k := Finset.sum_range_succ _ _
    rw [h₄,h₃,h₂,h2,h3,mul_add (24:ℝ),h4]
    simp only [add,pow_one]
    constructor
    · ring
    constructor <;> ring

theorem fourth_identity (a : ℕ → ℝ) (n : ℕ) (h : p a 1 n = 0) :
    24*h₄ a n = 3*(p a 2 n)^2 + 6*p a 4 n := by
  simpa [h] using (identities a n).2.2

/-- Centering subtracts at least the constant vector's own fourth moment. -/
theorem centering (a : ℕ → ℝ) (n : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ i, 0 ≤ a i) (h : ∑ i ∈ Finset.range n, a i = n*c) :
    let b := fun i => a i - c
    p b 1 n = 0 ∧ p b 2 n + n*c^2 = p a 2 n ∧ p b 4 n + n*c^4 ≤ p a 4 n := by
  dsimp only
  have hsum : (∑ i ∈ Finset.range n, (a i-c)^4) ≤
      ∑ i ∈ Finset.range n, ((a i)^4-4*c^3*a i+3*c^4) := by
    apply Finset.sum_le_sum
    intro i _
    have hi := ha i
    nlinarith only [show 0 ≤ 2*c*(a i-c)^2*(2*a i+c) by positivity]
  have eq (x : ℝ) : (x-c)^2 = x^2-2*c*x+c^2 := by ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h,
      Finset.sum_const, Finset.card_range,nsmul_eq_mul] at hsum
  unfold p
  refine ⟨?_,?_,?_⟩
  · simp [Finset.sum_sub_distrib,h]
  · simp only [eq, Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum,h,
      Finset.sum_const, Finset.card_range,nsmul_eq_mul]
    ring
  · linarith only [hsum]

private theorem tails (x : ℝ) (hx : 0 ≤ x) :
    (1/(x+1))^2 + 2/(2*(x+1)+1) ≤ 2/(2*x+1) ∧
    (1/(x+1))^4 + 8/(3*(2*(x+1)+1)^3) ≤ 8/(3*(2*x+1)^3) := by
  constructor
  · field_simp
    nlinarith
  · field_simp
    ring_nf
    nlinarith [sq_nonneg x,show 0 ≤ x^3 by positivity,show 0 ≤ x^4 by positivity]

/-- Rational, uniform estimates: just eight terms followed by a telescoping tail. -/
theorem harmonic_bounds (n : ℕ) :
    p inv 2 n ≤ 164508/100000 ∧ p inv 4 n ≤ 108233/100000 := by
  let m := max 8 n
  have h (k : ℕ) (hk : 8 ≤ k) :
      p inv 2 k + 2/(2*k+1:ℝ) ≤ 164508/100000 ∧
      p inv 4 k + 8/(3*(2*k+1:ℝ)^3) ≤ 108233/100000 := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [p,inv,Finset.sum_range_succ]
    | succ k _ ih =>
      have step (d) : p inv d (k+1) = p inv d k + (1/((k:ℝ)+1))^d :=
        Finset.sum_range_succ _ _
      rw [step,step,Nat.cast_add,Nat.cast_one]
      obtain ⟨u,v⟩ := tails k (Nat.cast_nonneg _)
      constructor
      · linarith only [u,ih.1]
      · linarith only [v,ih.2]
  obtain ⟨u,v⟩ := h m (le_max_left _ _)
  have le (k : ℕ) : p inv k n ≤ p inv k m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
      (by intro i _ _; unfold inv; positivity)
  constructor
  · exact (le 2).trans ((le_add_of_nonneg_right (by positivity)).trans u)
  · exact (le 4).trans ((le_add_of_nonneg_right (by positivity)).trans v)

private theorem headsum (m k : ℕ) (hk : 0 < k) : p (coeff m) k (2*m+1) = p inv k m := by
  have he : (Finset.range (2*m+1)).filter (fun i => i < m) = Finset.range m := by
    ext i; simp; omega
  unfold p
  simp only [coeff,ite_pow,zero_pow hk.ne',← Finset.sum_filter,he]

private theorem centered_bounds (m : ℕ) :
    p (center m) 1 (2*m+1) = 0 ∧ p (center m) 2 (2*m+1) ≤ 164508/100000 ∧
    p (center m) 4 (2*m+1) ≤ 108233/100000 := by
  have hc : 0 ≤ harmonic m := Finset.sum_nonneg (by intro i _; unfold inv; positivity)
  have he : ∑ i ∈ Finset.range (2*m+1), coeff m i =
      ((2*m+1:ℕ):ℝ)*(harmonic m/(2*m+1:ℝ)) := by
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
    simpa only [p,harmonic,pow_one] using headsum m 1 (by decide)
  have pos (i) : 0 ≤ coeff m i := by unfold coeff inv; split <;> positivity
  obtain ⟨h,a,b⟩ := centering _ _ _ (by positivity) pos he
  rw [headsum m 2 (by decide)] at a
  rw [headsum m 4 (by decide)] at b
  obtain ⟨u,v⟩ := harmonic_bounds m
  exact ⟨h,(le_add_of_nonneg_right (by positivity)).trans (a.le.trans u),
    (le_add_of_nonneg_right (by positivity)).trans (b.trans v)⟩

/-- The fourth-root constant in the continuous simplex moment formula, after
multiplication by hₘ, is < 611/625 = 0.9776 rather than merely ≤ 2. -/
theorem continuous_bound (m : ℕ) (ν : ℝ) (h0 : 0 ≤ ν) (h1 : ν ≤ 1/2) :
    let d := (2*m+1:ℝ)
    (d*ν)^4 * (24*h₄ (center m) (2*m+1)) <
      (611/625:ℝ)^4 * (d*(d+1)*(d+2)*(d+3)) := by
  intro d
  obtain ⟨z,u,v⟩ := centered_bounds m
  have a : 0 ≤ p (center m) 2 (2*m+1) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : 0 < d := by unfold d; positivity
  have hsq := pow_le_pow_left₀ a u 2
  rw [fourth_identity _ _ z,mul_pow]
  let M := 3*(164508/100000:ℝ)^2+6*(108233/100000)
  calc
    _ ≤ d^4*ν^4*M := mul_le_mul_of_nonneg_left (by unfold M; linarith only [hsq,v]) (by positivity)
    _ ≤ d^4*(1/2:ℝ)^4*M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h0 h1 _) (by positivity)) (by unfold M; positivity)
    _ < d^4*(611/625:ℝ)^4 := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (by unfold M; norm_num) (by positivity)
    _ ≤ _ := by
      nlinarith only [show 0 ≤ d by positivity, sq_nonneg d, show 0 ≤ d^3 by positivity]

private theorem cell_error {m T : ℕ} (hm' : 1 ≤ m) (hT : (m+1)^6 ≤ T) :
    harmonic m * ((m:ℝ)*(m+2)/T) ≤ 3/64 := by
  have h : harmonic m ≤ m := by
    have le (i : ℕ) (_ : i ∈ Finset.range m) : inv i ≤ 1 :=
      (div_le_one (by positivity : 0 < (i:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
    simpa [harmonic] using Finset.sum_le_sum le
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hT' : ((m:ℝ)+1)^6 ≤ T := by exact_mod_cast hT
  have h₀ : (0:ℝ) < T := lt_of_lt_of_le (by positivity) hT'
  have a : 4*(m:ℝ) ≤ (m+1:ℝ)^2 := by nlinarith [sq_nonneg ((m:ℝ)-1)]
  have b : 4*((m:ℝ)+2) ≤ 3*(m+1:ℝ)^2 := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm'
    nlinarith
  rw [← mul_div_assoc,div_le_iff₀ h₀]
  have ha := pow_le_pow_left₀ (by positivity) a 2
  have bound := mul_le_mul ha b (by positivity) (by positivity)
  nlinarith only [bound,hT',mul_le_mul_of_nonneg_right h
    (show 0 ≤ (m:ℝ)*(m+2) by positivity)]

/-- Scalar enlargement step in wit:fourth. Here x is the continuous fourth-root
quantity multiplied by hₘ, and r bounds the volume ratio. -/
theorem grid_step {m T : ℕ} (hm : 1 ≤ m) (hT : (m+1)^6 ≤ T) {x r : ℝ}
    (hx : 0 ≤ x) (hu : x ≤ 611/625) (hr : r ≤ 2) :
    r*(x + harmonic m * ((m:ℝ)*(m+2)/T))^4 < (1219/1000:ℝ)^4 := by
  have hpos : 0 ≤ harmonic m := Finset.sum_nonneg (by intro i _; unfold inv; positivity)
  have bound := add_le_add hu (cell_error hm hT)
  refine lt_of_le_of_lt (mul_le_mul hr (pow_le_pow_left₀ (by positivity) bound 4)
    (by positivity) (by norm_num)) ?_
  norm_num

end SignCommutator.Moment
