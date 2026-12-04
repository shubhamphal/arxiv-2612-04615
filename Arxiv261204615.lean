module

public import Mathlib.FieldTheory.Finite.Trace

@[expose] public section

/-!
# Complete Differential Spectra and Mapping Properties of `x^{2^m - 2} + a x^5`

We resolve the differential spectrum conjecture of Marco Calderini (arXiv:2612.04615, Remark 8.10
and Section 10.1, Open Problem 5, December 2, 2026) for the perturbed inverse function
`f_1(x) = x^{q - 2} + x^5` (and all nonzero scalings `f_a(x) = x^{q - 2} + a x^5`) over every
finite field `K` of cardinality `q = 2^m` with `m ≥ 3` odd, establishing
`ω_2 = 2^{2m - 2}`, `ω_4 = 2^{m - 2} (2^{m - 1} - 1)`,
`ω_0 = 2^{m - 2} (5 * 2^{m - 1} - 3) = (q - 1) q - ω_2 - ω_4`, and `ω_i = 0` for all
`i ∉ {0, 2, 4}`.

Beyond the odd-degree conjecture, we determine the exact closed-form differential spectrum
`(ω_0, ω_2, ω_4, ω_6)` of `f_a(x) = x^{4^k - 2} + a x^5` in every even dimension `m = 2k ≥ 2` and
for every `a ∈ K^*` (both cube and non-cube classes) in terms of the integer Lucas sequence
`U_0 = 2`, `U_1 = -1`, `U_{k + 2} = -U_{k + 1} - 4 U_k` arising from the binary Kloosterman sum
at a primitive cube root of unity `ω ∈ F_4 \ F_2` and the ordinary elliptic curve
`y^2 + x y = x^3 + ω x^2 + ω^2`. We prove Carlitz's second-order binary Kloosterman extension
recurrence from first principles via truncated polynomial Euler products, establish the cubic
trace and Jacobi sum evaluations over `F_{4^k}`, derive the complete differential uniformity
dichotomy across all `m ≥ 2`, prove via the fifth Dickson polynomial `D_5(w) = w^5 + w^3 + w`
that `f_a` is strictly two-to-one with an explicit fixed-point-free involution for all odd
`m ≥ 3`, establish the exact Hermite power-sum identity `∑_{x ∈ K} f_a(x)^{4^k - 7} =
a^{2(4^k - 1)/3 - 1}` resolving the Section 9 non-permutation observation for all `m ≥ 4`, and
compute the exact fourth Walsh-Hadamard moments, universal squared-Walsh peak lower bound, and
second-order zero-derivative counts.
-/

namespace Arxiv261204615

/-- The perturbed inverse function `f_1(x) = x^{2^m - 2} + x^5` on a finite field `K` of
cardinality `q = 2^m`. -/
def invQuintic {K : Type*} [Field K] (m : ℕ) (x : K) : K :=
  x ^ (2 ^ m - 2) + x ^ 5

/-- The general monomial quintic perturbation `f_a(x) = x^{2^m - 2} + a x^5` of the inverse
function on a finite field `K` of cardinality `q = 2^m`. -/
def invQuinticParam {K : Type*} [Field K] (m : ℕ) (a x : K) : K :=
  x ^ (2 ^ m - 2) + a * x ^ 5

/-- The differential multiplicity `δ_f(α, β) = |{x ∈ K : f(x + α) + f(x) = β}|` of `f : K → K`
at a difference pair `(α, β) ∈ K × K`. -/
noncomputable def diffMult {K : Type*} [Add K] (f : K → K) (a b : K) : ℕ :=
  {x : K | f (x + a) + f x = b}.ncard

/-- The `i`-th differential spectrum entry `ω_i(f) = |{(α, β) ∈ K^* × K : δ_f(α, β) = i}|`
counted over all pairs `(α, β) ∈ K × K` with `α ≠ 0`. -/
noncomputable def diffSpectrum {K : Type*} [Field K] (f : K → K) (i : ℕ) : ℕ :=
  {p : K × K | p.1 ≠ 0 ∧ diffMult f p.1 p.2 = i}.ncard

/-- The differential uniformity `δ(f) = sup {δ_f(α, β) : α ∈ K^*, β ∈ K}` of `f : K → K`. -/
noncomputable def diffUniformity {K : Type*} [Field K] (f : K → K) : ℕ :=
  sSup {i : ℕ | ∃ a b : K, a ≠ 0 ∧ diffMult f a b = i}

/-- Predicate stating that `a` is a third power in `K`. -/
def IsCubeElem {K : Type*} [Monoid K] (a : K) : Prop :=
  ∃ y : K, y ^ 3 = a

/-- The fifth Dickson polynomial of the first kind `D_5(w, 1) = w^5 + w^3 + w` in characteristic
two, governing the zero-difference fibers of `f_a`. -/
def dicksonFive {K : Type*} [Semiring K] (w : K) : K :=
  w ^ 5 + w ^ 3 + w

/-- The integer Lucas sequence `U_0 = 2`, `U_1 = -1`, `U_{k + 2} = -U_{k + 1} - 4 U_k` with
characteristic polynomial `T^2 + T + 4`, governing the even-dimension differential spectrum of
`f_a(x) = x^{4^k - 2} + a x^5` and the binary Kloosterman sums over `F_{4^k}` at `F_4 \ F_2`. -/
def kloostermanLucas : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | k + 2 => -kloostermanLucas (k + 1) - 4 * kloostermanLucas k

/-- The canonical additive character `χ(x) = (-1)^{Tr(x)} ∈ {1, -1}` of a finite field `K` of
characteristic two, defined via the kernel of the absolute trace to the prime subfield. -/
noncomputable def traceSign {K : Type*} [Field K] (x : K) : ℤ :=
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  if Algebra.trace (ZMod (ringChar K)) K x = 0 then 1 else -1

/-- The binary Kloosterman sum `k(K; a) = ∑_{x ∈ K^*} (-1)^{Tr(x + a x^{-1})}` over the nonzero
elements of a finite field `K` of characteristic two (subtracting the `x = 0` contribution `1`). -/
noncomputable def binaryKloosterman {K : Type*} [Field K] [Fintype K] (a : K) : ℤ :=
  (∑ x : K, traceSign (x + a * x⁻¹)) - 1

/-- The extended Walsh-Hadamard coefficient `W_f(u, v) = ∑_{x ∈ K} (-1)^{Tr(u x + v f(x))}` of
`f : K → K` at `(u, v) ∈ K × K`. -/
noncomputable def walshCoeff {K : Type*} [Field K] [Fintype K] (f : K → K) (u v : K) : ℤ :=
  ∑ x : K, traceSign (u * x + v * f x)

/-! ### Section 1: The Kloosterman-Lucas Sequence and Norm Bound -/

/-- Exact quadratic norm identity `(2 U_{k + 1} + U_k)^2 + 15 U_k^2 = 60 * 4^k` for the
Kloosterman-Lucas sequence `U_k`, reflecting the discriminant `-15` and Frobenius norm `4` of
`T^2 + T + 4`. -/
theorem kloostermanLucas_norm_identity (k : ℕ) :
    (2 * kloostermanLucas (k + 1) + kloostermanLucas k) ^ 2 + 15 * kloostermanLucas k ^ 2 =
      60 * (4 : ℤ) ^ k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrec : kloostermanLucas (n + 2) = -kloostermanLucas (n + 1) - 4 * kloostermanLucas n :=
      rfl
    rw [hrec, pow_succ]
    linear_combination 4 * ih

/-- Strict Hasse-Weil bound `|U_k| < 2 * 2^k` for all `k ≥ 1`, proved directly from
`kloostermanLucas_norm_identity` without external algebraic-geometry assumptions. -/
theorem kloostermanLucas_abs_lt {k : ℕ} (hk : 1 ≤ k) :
    |kloostermanLucas k| < 2 * (2 : ℤ) ^ k := by
  have hnorm := kloostermanLucas_norm_identity k
  have h4 : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hle : kloostermanLucas k ^ 2 ≤ (2 * (2 : ℤ) ^ k) ^ 2 := by
    have hsq : 0 ≤ (2 * kloostermanLucas (k + 1) + kloostermanLucas k) ^ 2 := sq_nonneg _
    rw [h4] at hnorm
    nlinarith
  have hne : kloostermanLucas k ^ 2 ≠ (2 * (2 : ℤ) ^ k) ^ 2 := by
    intro heq
    have hodd : ∀ j : ℕ, 1 ≤ j → kloostermanLucas j % 2 ≠ 0 := by
      intro j hj
      induction j with
      | zero => omega
      | succ t iht =>
        cases t with
        | zero => norm_num [kloostermanLucas]
        | succ s =>
          have hs : kloostermanLucas (s + 1) % 2 ≠ 0 := iht (by omega)
          have hr : kloostermanLucas (s + 2) =
              -kloostermanLucas (s + 1) - 4 * kloostermanLucas s := rfl
          rw [hr]
          omega
    have h1 : kloostermanLucas k % 2 ≠ 0 := hodd k hk
    have h2 : (2 * (2 : ℤ) ^ k) ^ 2 % 2 = 0 := by
      have : (2 * (2 : ℤ) ^ k) ^ 2 = 2 * (2 * ((2 : ℤ) ^ k) ^ 2) := by ring
      omega
    have h3 : kloostermanLucas k ^ 2 % 2 = 1 := by
      have hmod : kloostermanLucas k % 2 = 1 := by omega
      calc kloostermanLucas k ^ 2 % 2
          = (kloostermanLucas k * kloostermanLucas k) % 2 := by rw [sq]
        _ = ((kloostermanLucas k % 2) * (kloostermanLucas k % 2)) % 2 := Int.mul_emod _ _ _
        _ = 1 := by rw [hmod]; norm_num
    omega
  have hlt : kloostermanLucas k ^ 2 < (2 * (2 : ℤ) ^ k) ^ 2 := lt_of_le_of_ne hle hne
  have hpos : (0 : ℤ) < 2 * (2 : ℤ) ^ k := by
    have hp : (0 : ℤ) < (2 : ℤ) ^ k := pow_pos (by norm_num) k
    linarith
  rw [abs_lt]
  constructor <;> nlinarith

/-! ### Section 2: Characteristic-Two Finite Field and Trace Foundations -/

private def binTr {K : Type*} [Semiring K] (m : ℕ) (x : K) : K :=
  ∑ i ∈ Finset.range m, x ^ (2 ^ i)

private lemma charP_two_of_card {K : Type*} [Field K] [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ m) : CharP K 2 := by
  obtain ⟨p, hcp, n, hp, hpn⟩ := FiniteField.card' K
  have hpdvd : p ∣ 2 ^ m := by
    rw [← hcard, hpn]
    exact dvd_pow_self p n.ne_zero
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdvd)
  rw [← hp2]
  exact hcp

private lemma card_eq_two_pow_of_charP {K : Type*} [Field K] [Fintype K] [CharP K 2] :
    ∃ m : ℕ, 1 ≤ m ∧ Fintype.card K = 2 ^ m := by
  obtain ⟨n, _, hn⟩ := FiniteField.card K 2
  exact ⟨(n : ℕ), n.pos, hn⟩

private lemma add_self_eq_zero {K : Type*} [Semiring K] [CharP K 2] (x : K) : x + x = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma neg_eq_self_char2 {K : Type*} [Ring K] [CharP K 2] (x : K) : -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  exact add_self_eq_zero x

private lemma sub_eq_add_char2 {K : Type*} [Ring K] [CharP K 2] (x y : K) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_char2]

private lemma eq_of_add_eq_zero_char2 {K : Type*} [Ring K] [CharP K 2] {x y : K}
    (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [add_self_eq_zero, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private lemma add_eq_zero_iff_eq_char2 {K : Type*} [Ring K] [CharP K 2] {x y : K} :
    x + y = 0 ↔ x = y :=
  ⟨eq_of_add_eq_zero_char2, fun h => h ▸ add_self_eq_zero x⟩

private lemma two_zero_char2 {K : Type*} [NonAssocSemiring K] [CharP K 2] : (2 : K) = 0 :=
  CharP.cast_eq_zero K 2

private lemma add_sq_char2 {K : Type*} [CommSemiring K] [CharP K 2] (x y : K) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [two_zero_char2 (K := K), zero_mul, add_zero]

private lemma add_pow_two_pow_char2 {K : Type*} [CommSemiring K] [CharP K 2] (n : ℕ) (x y : K) :
    (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, add_sq_char2, ← pow_mul, ← pow_mul]

private lemma sum_pow_two_pow_char2 {K ι : Type*} [CommSemiring K] [CharP K 2] (n : ℕ)
    (s : Finset ι) (f : ι → K) : (∑ i ∈ s, f i) ^ (2 ^ n) = ∑ i ∈ s, f i ^ (2 ^ n) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (Nat.two_pow_pos n).ne']
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_pow_char2, ih, Finset.sum_insert ha]

private lemma sum_sq_char2 {K ι : Type*} [CommSemiring K] [CharP K 2] (s : Finset ι)
    (f : ι → K) : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  simpa only [pow_one] using sum_pow_two_pow_char2 1 s f

private lemma sq_injective_char2 {K : Type*} [Field K] [CharP K 2] :
    Function.Injective (fun x : K => x ^ 2) := by
  intro x y hxy
  dsimp only at hxy
  have h0 : (x + y) ^ 2 = 0 := by
    have hexp : (x + y) ^ 2 = x ^ 2 + y ^ 2 := add_sq_char2 x y
    rw [hexp, hxy, add_self_eq_zero]
  exact eq_of_add_eq_zero_char2 (eq_zero_of_pow_eq_zero h0)

private lemma sq_surjective_char2 {K : Type*} [Field K] [Finite K] [CharP K 2] :
    Function.Surjective (fun x : K => x ^ 2) :=
  Finite.injective_iff_surjective.mp sq_injective_char2

private lemma inv_eq_pow_card_sub_two {K : Type*} [Field K] [Fintype K] {m : ℕ} (hm : 2 ≤ m)
    (hcard : Fintype.card K = 2 ^ m) (x : K) : x ^ (2 ^ m - 2) = x⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    have hpos : 2 ^ m - 2 ≠ 0 := by
      have h4 : 4 ≤ 2 ^ m := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega
    rw [zero_pow hpos, inv_zero]
  · have h1 : x ^ (2 ^ m - 1) = 1 := by
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    have hexp : 2 ^ m - 2 + 1 = 2 ^ m - 1 := by
      have h4 : 4 ≤ 2 ^ m := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega
    apply mul_right_cancel₀ hx
    rw [inv_mul_cancel₀ hx, ← pow_succ, hexp, h1]

private lemma invQuintic_eq_param {K : Type*} [Field K] (m : ℕ) (x : K) :
    invQuintic m x = invQuinticParam m 1 x := by
  simp [invQuintic, invQuinticParam]

private lemma binTr_zero {K : Type*} [Semiring K] (m : ℕ) : binTr m (0 : K) = 0 := by
  unfold binTr
  apply Finset.sum_eq_zero
  intro i _
  exact zero_pow (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos i))

private lemma binTr_add {K : Type*} [CommSemiring K] [CharP K 2] (m : ℕ) (x y : K) :
    binTr m (x + y) = binTr m x + binTr m y := by
  unfold binTr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact add_pow_two_pow_char2 i x y

private lemma binTr_one {K : Type*} [Semiring K] (m : ℕ) : binTr m (1 : K) = (m : K) := by
  simp [binTr]

private lemma binTr_one_odd {K : Type*} [Semiring K] [CharP K 2] {m : ℕ} (hm : Odd m) :
    binTr m (1 : K) = 1 := by
  rw [binTr_one]
  rcases hm with ⟨t, rfl⟩
  push_cast
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [h2, zero_mul, zero_add]

private lemma binTr_one_even {K : Type*} [Semiring K] [CharP K 2] {m : ℕ} (hm : Even m) :
    binTr m (1 : K) = 0 := by
  rw [binTr_one]
  rcases hm with ⟨t, rfl⟩
  push_cast
  exact add_self_eq_zero _

private lemma binTr_sq_add_self {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ m) (x : K) : binTr m (x ^ 2) + binTr m x = 0 := by
  unfold binTr
  have hshift : ∑ i ∈ Finset.range m, (x ^ 2) ^ (2 ^ i) =
      ∑ i ∈ Finset.range m, x ^ (2 ^ (i + 1)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_succ']
  rw [hshift]
  have htel : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, x ^ (2 ^ (i + 1))) + (∑ i ∈ Finset.range k, x ^ (2 ^ i)) =
        x ^ (2 ^ k) + x ^ (2 ^ 0) := by
    intro k
    induction k with
    | zero => simp [add_self_eq_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc (∑ i ∈ Finset.range n, x ^ 2 ^ (i + 1) + x ^ 2 ^ (n + 1)) +
              (∑ i ∈ Finset.range n, x ^ 2 ^ i + x ^ 2 ^ n)
          = ((∑ i ∈ Finset.range n, x ^ 2 ^ (i + 1)) + ∑ i ∈ Finset.range n, x ^ 2 ^ i) +
              (x ^ 2 ^ (n + 1) + x ^ 2 ^ n) := by ring
        _ = (x ^ 2 ^ n + x ^ 2 ^ 0) + (x ^ 2 ^ (n + 1) + x ^ 2 ^ n) := by rw [ih]
        _ = x ^ 2 ^ (n + 1) + x ^ 2 ^ 0 + (x ^ 2 ^ n + x ^ 2 ^ n) := by ring
        _ = x ^ 2 ^ (n + 1) + x ^ 2 ^ 0 := by rw [add_self_eq_zero, add_zero]
  rw [htel m, pow_zero, pow_one, ← hcard, FiniteField.pow_card, add_self_eq_zero]

private lemma binTr_sq {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ m) (x : K) : binTr m (x ^ 2) = binTr m x :=
  eq_of_add_eq_zero_char2 (binTr_sq_add_self hcard x)

private lemma binTr_eq_zero_or_one {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ m) (x : K) : binTr m x = 0 ∨ binTr m x = 1 := by
  have hsq : (binTr m x) ^ 2 = binTr m (x ^ 2) := by
    unfold binTr
    rw [sum_sq_char2]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, mul_comm, pow_mul]
  have hmul : binTr m x * (binTr m x + 1) = 0 := by
    calc binTr m x * (binTr m x + 1) = (binTr m x) ^ 2 + binTr m x := by ring
      _ = binTr m (x ^ 2) + binTr m x := by rw [hsq]
      _ = 0 := binTr_sq_add_self hcard x
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (eq_of_add_eq_zero_char2 h1)

private lemma trace_eq_zero_iff_binTr {K : Type*} [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod (ringChar K)) K] {m : ℕ} (hcard : Fintype.card K = 2 ^ m) (x : K) :
    Algebra.trace (ZMod (ringChar K)) K x = 0 ↔ binTr m x = 0 := by
  have hrc : ringChar K = 2 := ringChar.eq K 2
  have _ : Fact (Nat.Prime (ringChar K)) := ⟨hrc ▸ Nat.prime_two⟩
  rw [← map_eq_zero_iff (algebraMap (ZMod (ringChar K)) K) (RingHom.injective _),
    FiniteField.algebraMap_trace_eq_sum_pow]
  have hnc : Nat.card (ZMod (ringChar K)) = 2 := by rw [hrc, Nat.card_zmod]
  have hfr : Module.finrank (ZMod (ringChar K)) K = m := by
    apply Nat.pow_right_injective (by norm_num : 1 < 2)
    calc 2 ^ Module.finrank (ZMod (ringChar K)) K
        = Nat.card (ZMod (ringChar K)) ^ Module.finrank (ZMod (ringChar K)) K := by rw [hnc]
      _ = Nat.card K := (Module.natCard_eq_pow_finrank (K := ZMod (ringChar K)) (V := K)).symm
      _ = 2 ^ m := by rw [Nat.card_eq_fintype_card, hcard]
  rw [hfr, hnc]
  rfl

private lemma traceSign_eq_of_binTr_zero {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ m) {x : K} (h : binTr m x = 0) : traceSign x = 1 := by
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra' K 2 (ringChar.eq K 2).symm.dvd
  have hiff := trace_eq_zero_iff_binTr hcard x
  unfold traceSign
  dsimp only
  exact if_pos (hiff.mpr h)

private lemma traceSign_eq_of_binTr_ne_zero {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ m) {x : K} (h : binTr m x ≠ 0) : traceSign x = -1 := by
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra' K 2 (ringChar.eq K 2).symm.dvd
  have hiff := trace_eq_zero_iff_binTr hcard x
  unfold traceSign
  dsimp only
  exact if_neg (mt hiff.mp h)

private lemma binTr_surjective {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
    (hcard : Fintype.card K = 2 ^ m) : ∃ y : K, binTr m y = 1 := by
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra' K 2 (ringChar.eq K 2).symm.dvd
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate K (one_ne_zero (α := K))
  rw [one_mul] at hb
  have hne : binTr m b ≠ 0 := fun h0 => hb ((trace_eq_zero_iff_binTr hcard b).mpr h0)
  rcases binTr_eq_zero_or_one hcard b with h0 | h1
  · exact absurd h0 hne
  · exact ⟨b, h1⟩

private lemma card_binTr_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) :
    (Finset.univ.filter (fun x : K => binTr m x = 0)).card = 2 ^ (m - 1) := by
  obtain ⟨y, hy⟩ := binTr_surjective hcard
  let S0 := Finset.univ.filter (fun x : K => binTr m x = 0)
  let S1 := Finset.univ.filter (fun x : K => binTr m x = 1)
  have hbij : S0.card = S1.card := by
    apply Finset.card_bij (fun x _ => x + y)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [binTr_add, hx.2, hy, zero_add]⟩
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨z + y, ?_, by rw [add_assoc, add_self_eq_zero, add_zero]⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [binTr_add, hz.2, hy, add_self_eq_zero]⟩
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro x _ h0 h1
    exact zero_ne_one (h0.symm.trans h1)
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext x
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact binTr_eq_zero_or_one hcard x
  have hsum : S0.card + S1.card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ n => rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  linarith

private lemma card_trace_zero_nz {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) :
    (Finset.univ.filter (fun x : K => x ≠ 0 ∧ binTr m x = 0)).card = 2 ^ (m - 1) - 1 := by
  have hsub : Finset.univ.filter (fun x : K => x ≠ 0 ∧ binTr m x = 0) =
      (Finset.univ.filter (fun x : K => binTr m x = 0)).erase 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
  have hmem : (0 : K) ∈ Finset.univ.filter (fun x : K => binTr m x = 0) := by
    simp [binTr_zero]
  rw [hsub, Finset.card_erase_of_mem hmem, card_binTr_zero hm hcard]

private lemma artin_schreier_card {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) (s : K) :
    (Finset.univ.filter (fun t : K => t ^ 2 + t = s)).card = if binTr m s = 0 then 2 else 0 := by
  have hle2 : ∀ z : K, (Finset.univ.filter (fun t : K => t ^ 2 + t = z)).card ≤ 2 := by
    intro z
    by_cases hne : ∃ t₀ : K, t₀ ^ 2 + t₀ = z
    · obtain ⟨t₀, rfl⟩ := hne
      have hset : Finset.univ.filter (fun t : K => t ^ 2 + t = t₀ ^ 2 + t₀) = {t₀, t₀ + 1} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro ht
          have hfac : (t + t₀) * (t + t₀ + 1) = 0 := by
            calc (t + t₀) * (t + t₀ + 1)
                = (t ^ 2 + t) + (t₀ ^ 2 + t₀) + 2 * (t * t₀) := by ring
              _ = 0 := by
                rw [ht, add_self_eq_zero, two_zero_char2,
                  zero_mul, add_zero]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (eq_of_add_eq_zero_char2 h1)
          · right
            have h3 : t + (t₀ + 1) = 0 := by simpa only [add_assoc] using h2
            exact eq_of_add_eq_zero_char2 h3
        · rintro (rfl | rfl)
          · rfl
          · calc (t₀ + 1) ^ 2 + (t₀ + 1) = t₀ ^ 2 + t₀ + (2 * t₀ + 2 * 1) := by ring
              _ = t₀ ^ 2 + t₀ := by rw [two_zero_char2 (K := K)]; ring
      rw [hset]
      exact Finset.card_insert_le _ _
    · have hemp : Finset.univ.filter (fun t : K => t ^ 2 + t = z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t _ ht
        exact hne ⟨t, ht⟩
      rw [hemp, Finset.card_empty]
      omega
  have htr_im : ∀ t : K, binTr m (t ^ 2 + t) = 0 := fun t => by
    rw [binTr_add, binTr_sq_add_self hcard]
  by_cases hs : binTr m s = 0
  · rw [if_pos hs]
    let S0 := Finset.univ.filter (fun z : K => binTr m z = 0)
    have hsum : ∑ z ∈ S0, (Finset.univ.filter (fun t : K => t ^ 2 + t = z)).card = 2 ^ m := by
      rw [← hcard, ← Finset.card_univ]
      symm
      apply Finset.card_eq_sum_card_fiberwise
      intro t _
      simp [S0, htr_im t]
    have hsum_ub : ∑ z ∈ S0, 2 = 2 ^ m := by
      rw [Finset.sum_const, card_binTr_zero hm hcard, smul_eq_mul]
      cases m with
      | zero => omega
      | succ n => rw [Nat.add_sub_cancel, pow_succ, mul_comm]
    have hs_mem : s ∈ S0 := by simp [S0, hs]
    have hall : ∀ z ∈ S0, (Finset.univ.filter (fun t : K => t ^ 2 + t = z)).card = 2 := by
      by_contra hnot
      have hex : ∃ z ∈ S0, (Finset.univ.filter (fun t : K => t ^ 2 + t = z)).card < 2 := by
        by_contra hno
        apply hnot
        intro z hz
        have h1 := hle2 z
        have h2 : ¬ (Finset.univ.filter (fun t : K => t ^ 2 + t = z)).card < 2 :=
          fun hlt => hno ⟨z, hz, hlt⟩
        omega
      have hlt : ∑ z ∈ S0, (Finset.univ.filter (fun t : K => t ^ 2 + t = z)).card <
          ∑ z ∈ S0, 2 := Finset.sum_lt_sum (fun z _ => hle2 z) hex
      omega
    exact hall s hs_mem
  · rw [if_neg hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    exact hs (ht ▸ htr_im t)

private lemma artin_schreier_iff {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) (s : K) :
    (∃ t : K, t ^ 2 + t = s) ↔ binTr m s = 0 := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  have hc := artin_schreier_card hm hcard s
  constructor
  · rintro ⟨t, rfl⟩
    rw [binTr_add, binTr_sq_add_self hcard]
  · intro hs
    rw [if_pos hs] at hc
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [hc]; norm_num)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩

private lemma traceSign_zero {K : Type*} [Field K] : traceSign (0 : K) = 1 := by
  unfold traceSign
  dsimp only
  rw [map_zero, if_pos rfl]

private lemma traceSign_add {K : Type*} [Field K] [Finite K] [CharP K 2] (x y : K) :
    traceSign (x + y) = traceSign x * traceSign y := by
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨m, _, hcard⟩ := card_eq_two_pow_of_charP (K := K)
  rcases binTr_eq_zero_or_one hcard x with hx0 | hx1 <;>
    rcases binTr_eq_zero_or_one hcard y with hy0 | hy1
  · have hsum : binTr m (x + y) = 0 := by rw [binTr_add, hx0, hy0, add_zero]
    rw [traceSign_eq_of_binTr_zero hcard hsum, traceSign_eq_of_binTr_zero hcard hx0,
      traceSign_eq_of_binTr_zero hcard hy0, mul_one]
  · have hsum : binTr m (x + y) ≠ 0 := by rw [binTr_add, hx0, hy1, zero_add]; exact one_ne_zero
    have hy1' : binTr m y ≠ 0 := by rw [hy1]; exact one_ne_zero
    rw [traceSign_eq_of_binTr_ne_zero hcard hsum, traceSign_eq_of_binTr_zero hcard hx0,
      traceSign_eq_of_binTr_ne_zero hcard hy1', one_mul]
  · have hsum : binTr m (x + y) ≠ 0 := by rw [binTr_add, hx1, hy0, add_zero]; exact one_ne_zero
    have hx1' : binTr m x ≠ 0 := by rw [hx1]; exact one_ne_zero
    rw [traceSign_eq_of_binTr_ne_zero hcard hsum, traceSign_eq_of_binTr_ne_zero hcard hx1',
      traceSign_eq_of_binTr_zero hcard hy0, mul_one]
  · have hsum : binTr m (x + y) = 0 := by rw [binTr_add, hx1, hy1, add_self_eq_zero]
    have hx1' : binTr m x ≠ 0 := by rw [hx1]; exact one_ne_zero
    have hy1' : binTr m y ≠ 0 := by rw [hy1]; exact one_ne_zero
    rw [traceSign_eq_of_binTr_zero hcard hsum, traceSign_eq_of_binTr_ne_zero hcard hx1',
      traceSign_eq_of_binTr_ne_zero hcard hy1']
    norm_num

private lemma traceSign_nsmul {K : Type*} [Field K] [Finite K] [CharP K 2] (n : ℕ) (x : K) :
    traceSign (n • x) = traceSign x ^ n := by
  induction n with
  | zero => simp [traceSign_zero]
  | succ t ih => rw [succ_nsmul, traceSign_add, ih, pow_succ]

private lemma traceSign_sq_val {K : Type*} [Field K] (x : K) : traceSign x ^ 2 = 1 := by
  unfold traceSign
  dsimp only
  split_ifs <;> norm_num

private lemma traceSign_frob {K : Type*} [Field K] [Finite K] [CharP K 2] (x : K) :
    traceSign (x ^ 2) = traceSign x := by
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨m, _, hcard⟩ := card_eq_two_pow_of_charP (K := K)
  by_cases h : binTr m x = 0
  · have h2 : binTr m (x ^ 2) = 0 := by rw [binTr_sq hcard, h]
    rw [traceSign_eq_of_binTr_zero hcard h2, traceSign_eq_of_binTr_zero hcard h]
  · have h2 : binTr m (x ^ 2) ≠ 0 := by rwa [binTr_sq hcard]
    rw [traceSign_eq_of_binTr_ne_zero hcard h2, traceSign_eq_of_binTr_ne_zero hcard h]

private lemma traceSign_one_even {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
    (hm : Even m) (hcard : Fintype.card K = 2 ^ m) : traceSign (1 : K) = 1 := by
  exact traceSign_eq_of_binTr_zero hcard (binTr_one_even hm)

private lemma sum_traceSign_eq_zero {K : Type*} [Field K] [Fintype K] [CharP K 2] :
    (∑ x : K, traceSign x) = 0 := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  obtain ⟨m, hm, hcard⟩ := card_eq_two_pow_of_charP (K := K)
  have hsum : (∑ x : K, traceSign x) =
      ∑ x : K, (if binTr m x = 0 then (1 : ℤ) else -1) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : binTr m x = 0
    · rw [traceSign_eq_of_binTr_zero hcard h, if_pos h]
    · rw [traceSign_eq_of_binTr_ne_zero hcard h, if_neg h]
  rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc0 := card_binTr_zero hm hcard
  have hc1 : (Finset.univ.filter (fun x : K => ¬ binTr m x = 0)).card = 2 ^ (m - 1) := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
      (fun x : K => binTr m x = 0)
    rw [hc0, Finset.card_univ, hcard] at htot
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ n => rw [Nat.add_sub_cancel, pow_succ, mul_comm]
    omega
  rw [hc0, hc1]
  ring

private lemma sum_traceSign_mul {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (c : K) : (∑ x : K, traceSign (c * x)) = if c = 0 then (Fintype.card K : ℤ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [traceSign_zero]
  · rw [if_neg hc, ← sum_traceSign_eq_zero (K := K)]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ (fun _ => rfl)

private lemma indicator_trace_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} (hcard : Fintype.card K = 2 ^ m) (x : K) :
    1 + traceSign x = if binTr m x = 0 then 2 else 0 := by
  by_cases h : binTr m x = 0
  · rw [traceSign_eq_of_binTr_zero hcard h, if_pos h]; norm_num
  · rw [traceSign_eq_of_binTr_ne_zero hcard h, if_neg h]; norm_num

private lemma pow_coprime_bijective {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : d ≠ 0)
    (hcop : Nat.Coprime d (Fintype.card K - 1)) :
    Function.Bijective (fun x : K => x ^ d) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro x y hxy
  dsimp only at hxy
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow hd] at hxy
    exact (eq_zero_of_pow_eq_zero hxy.symm).symm
  · have hy : y ≠ 0 := by
      intro hy0
      rw [hy0, zero_pow hd] at hxy
      exact hx (eq_zero_of_pow_eq_zero hxy)
    let u : Kˣ := Units.mk0 x hx
    let v : Kˣ := Units.mk0 y hy
    have huv : (u * v⁻¹) ^ d = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one,
        mul_pow, inv_pow]
      change x ^ d * (y ^ d)⁻¹ = 1
      rw [hxy]
      exact mul_inv_cancel₀ (pow_ne_zero d hy)
    have hord : (u * v⁻¹) ^ (Fintype.card K - 1) = 1 := by
      apply Units.ext
      simp [FiniteField.pow_card_sub_one_eq_one]
    have hg1 : (u * v⁻¹) ^ Nat.gcd d (Fintype.card K - 1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp
        (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr huv) (orderOf_dvd_iff_pow_eq_one.mpr hord))
    rw [hcop.gcd_eq_one, pow_one] at hg1
    have hueqv : u = v := eq_of_mul_inv_eq_one hg1
    exact congrArg Units.val hueqv

private lemma coprime_three_two_pow_sub_one {m : ℕ} (hm : Odd m) :
    Nat.Coprime 3 (2 ^ m - 1) := by
  have hmod : 2 ^ m % 3 = 2 := by
    rcases hm with ⟨t, rfl⟩
    induction t with
    | zero => norm_num
    | succ s ih =>
      rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
      norm_num
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three, Nat.dvd_iff_mod_eq_zero]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

private lemma coprime_six_two_pow_sub_one {m : ℕ} (hm : Odd m) :
    Nat.Coprime 6 (2 ^ m - 1) := by
  have h2 : Nat.Coprime 2 (2 ^ m - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two, Nat.dvd_iff_mod_eq_zero]
    rcases hm with ⟨t, rfl⟩
    have hpos : 1 ≤ 2 ^ (2 * t) := Nat.one_le_two_pow
    rw [pow_succ]; omega
  exact h2.mul_left (coprime_three_two_pow_sub_one hm)

/-! ### Section 3: Linear Equivalence and Artin-Schreier Cubic Reduction -/

private lemma diffMult_linear_equiv {K : Type*} [Field K] [Fintype K] {m : ℕ} (hm : 2 ≤ m)
    (hcard : Fintype.card K = 2 ^ m) {a c : K} (hc : c ≠ 0) (hac : a * c ^ 6 = 1) (u v : K) :
    diffMult (invQuinticParam m a) (c * u) (c⁻¹ * v) = diffMult (invQuintic m) u v := by
  have hscale : ∀ x : K, c * invQuinticParam m a (c * x) = invQuintic m x := by
    intro x
    unfold invQuinticParam invQuintic
    rw [inv_eq_pow_card_sub_two hm hcard (c * x), inv_eq_pow_card_sub_two hm hcard x,
      mul_inv, mul_add]
    calc c * (c⁻¹ * x⁻¹) + c * (a * (c * x) ^ 5)
        = (c * c⁻¹) * x⁻¹ + (a * c ^ 6) * x ^ 5 := by ring
      _ = x⁻¹ + x ^ 5 := by rw [mul_inv_cancel₀ hc, hac, one_mul, one_mul]
  unfold diffMult
  have himg : {x : K | invQuinticParam m a (x + c * u) + invQuinticParam m a x = c⁻¹ * v} =
      (fun y : K => c * y) '' {y : K | invQuintic m (y + u) + invQuintic m y = v} := by
    ext x
    simp only [Set.mem_image]
    constructor
    · intro hx
      refine ⟨c⁻¹ * x, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]⟩
      change invQuintic m (c⁻¹ * x + u) + invQuintic m (c⁻¹ * x) = v
      rw [← hscale (c⁻¹ * x + u), ← hscale (c⁻¹ * x), mul_add, ← mul_assoc,
        mul_inv_cancel₀ hc, one_mul, ← mul_add]
      rw [hx, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    · rintro ⟨y, hy, rfl⟩
      change invQuinticParam m a (c * y + c * u) + invQuinticParam m a (c * y) = c⁻¹ * v
      apply mul_left_cancel₀ hc
      rw [mul_add, ← mul_add c y u, hscale (y + u), hscale y, ← mul_assoc,
        mul_inv_cancel₀ hc, one_mul]
      exact hy
  rw [himg, Set.ncard_image_of_injective _ (mul_right_injective₀ hc)]

private lemma diffSpectrum_scale_eq {K : Type*} [Field K] [Fintype K] {m : ℕ} (hm : 2 ≤ m)
    (hcard : Fintype.card K = 2 ^ m) {a c : K} (hc : c ≠ 0) (hac : a * c ^ 6 = 1) (i : ℕ) :
    diffSpectrum (invQuinticParam m a) i = diffSpectrum (invQuintic (K := K) m) i := by
  unfold diffSpectrum
  let e : K × K → K × K := fun p => (c * p.1, c⁻¹ * p.2)
  have he_inj : Function.Injective e := by
    intro p₁ p₂ h
    have h1 : p₁.1 = p₂.1 := mul_left_cancel₀ hc (congrArg Prod.fst h)
    have h2 : p₁.2 = p₂.2 := mul_left_cancel₀ (inv_ne_zero hc) (congrArg Prod.snd h)
    exact Prod.ext h1 h2
  have himg : {p : K × K | p.1 ≠ 0 ∧ diffMult (invQuinticParam m a) p.1 p.2 = i} =
      e '' {q : K × K | q.1 ≠ 0 ∧ diffMult (invQuintic m) q.1 q.2 = i} := by
    ext p
    simp only [Set.mem_image, e]
    constructor
    · rintro ⟨hp1, hp2⟩
      refine ⟨(c⁻¹ * p.1, c * p.2), ?_, ?_⟩
      · refine ⟨mul_ne_zero (inv_ne_zero hc) hp1, ?_⟩
        rw [← diffMult_linear_equiv hm hcard hc hac (c⁻¹ * p.1) (c * p.2),
          ← mul_assoc, mul_inv_cancel₀ hc, one_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        exact hp2
      · ext <;> simp [← mul_assoc, mul_inv_cancel₀ hc, inv_mul_cancel₀ hc]
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨mul_ne_zero hc hq1, (diffMult_linear_equiv hm hcard hc hac q.1 q.2).trans hq2⟩
  rw [himg, Set.ncard_image_of_injective _ he_inj]

private lemma diffMult_cubic_reduction {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card K = 2 ^ m) {a d : K}
    (ha : a ≠ 0) (hd : d ≠ 0) (u : K) :
    diffMult (invQuinticParam m a) d (a * d ^ 5 * (u + 1)) =
      2 * (Finset.univ.filter (fun s : K =>
            binTr m s = 0 ∧ s ^ 3 + s ^ 2 + u * s + (a * d ^ 6)⁻¹ = 0)).card +
        if u = (a * d ^ 6)⁻¹ then 2 else 0 := by
  let c : K := (a * d ^ 6)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero ha (pow_ne_zero 6 hd))
  let f : K → K := invQuinticParam m a
  have hf_eq : ∀ x : K, f x = x⁻¹ + a * x ^ 5 := fun x => by
    unfold f invQuinticParam
    rw [inv_eq_pow_card_sub_two hm hcard]
  let b : K := a * d ^ 5 * (u + 1)
  have hncard : diffMult f d b = (Finset.univ.filter (fun x : K => f (x + d) + f x = b)).card := by
    unfold diffMult
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp
  rw [hncard]
  have hbij_t : (Finset.univ.filter (fun x : K => f (x + d) + f x = b)).card =
      (Finset.univ.filter (fun t : K => f (d * (t + 1)) + f (d * t) = b)).card := by
    symm
    apply Finset.card_bij (fun t _ => d * t)
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have : d * t + d = d * (t + 1) := by ring
      rw [this]
      exact ht.2
    · intro t₁ _ t₂ _ h
      exact mul_left_cancel₀ hd h
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨d⁻¹ * x, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : d * (d⁻¹ * x + 1) = x + d := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, mul_one]
      have h2 : d * (d⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      rw [h1, h2]
      exact hx.2
  rw [hbij_t]
  let T := Finset.univ.filter (fun t : K => f (d * (t + 1)) + f (d * t) = b)
  let T0 := T.filter (fun t : K => t = 0 ∨ t = 1)
  let T1 := T.filter (fun t : K => ¬ (t = 0 ∨ t = 1))
  have hsplit : T.card = T1.card + T0.card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := T) _).symm
  change T.card = _
  rw [hsplit]
  have hspecial : f d + f 0 = b ↔ u = c := by
    rw [hf_eq d, hf_eq 0, inv_zero, zero_pow (by norm_num), mul_zero, add_zero, add_zero]
    have had5 : a * d ^ 5 ≠ 0 := mul_ne_zero ha (pow_ne_zero 5 hd)
    have hlhs : d⁻¹ + a * d ^ 5 = a * d ^ 5 * (c + 1) := by
      have hcd : a * d ^ 5 * c = d⁻¹ := by
        simp only [c, mul_inv]
        field_simp
      rw [mul_add, hcd, mul_one]
    rw [hlhs]
    change a * d ^ 5 * (c + 1) = a * d ^ 5 * (u + 1) ↔ u = c
    constructor
    · intro h
      exact (add_right_cancel (mul_left_cancel₀ had5 h)).symm
    · intro h
      rw [h]
  have hT0 : T0.card = if u = c then 2 else 0 := by
    have h0 : (0 : K) ∈ T ↔ u = c := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, zero_add, mul_one, mul_zero]
      exact hspecial
    have h1 : (1 : K) ∈ T ↔ u = c := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, add_self_eq_zero, mul_zero,
        mul_one]
      rw [add_comm]
      exact hspecial
    by_cases huc : u = c
    · rw [if_pos huc]
      have hset : T0 = {0, 1} := by
        ext t
        simp only [T0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨h0.mpr huc, Or.inl rfl⟩
          · exact ⟨h1.mpr huc, Or.inr rfl⟩
      rw [hset, Finset.card_pair zero_ne_one]
    · rw [if_neg huc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht h01
      rcases h01 with rfl | rfl
      · exact huc (h0.mp ht)
      · exact huc (h1.mp ht)
  let R := Finset.univ.filter (fun s : K => binTr m s = 0 ∧ s ^ 3 + s ^ 2 + u * s + c = 0)
  have hT1 : T1.card = 2 * R.card := by
    have hcond : ∀ t : K, t ≠ 0 → t ≠ 1 →
        (f (d * (t + 1)) + f (d * t) = b ↔
          (t ^ 2 + t) ^ 3 + (t ^ 2 + t) ^ 2 + u * (t ^ 2 + t) + c = 0) := by
      intro t ht0 ht1
      have ht1_nz : t + 1 ≠ 0 := fun h => ht1 (eq_of_add_eq_zero_char2 h)
      let s : K := t ^ 2 + t
      have hs_fac : s = t * (t + 1) := by ring
      have hs_nz : s ≠ 0 := by rw [hs_fac]; exact mul_ne_zero ht0 ht1_nz
      have hinv : (d * (t + 1))⁻¹ + (d * t)⁻¹ = d⁻¹ * s⁻¹ := by
        rw [hs_fac]
        field_simp
        calc t + (t + 1) = (t + t) + 1 := by ring
          _ = 1 := by rw [add_self_eq_zero, zero_add]
      have h5 : (t + 1) ^ 5 + t ^ 5 = s ^ 2 + s + 1 := by
        have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc (t + 1) ^ 5 + t ^ 5
            = t ^ 4 + t + 1 + 2 * (t ^ 5 + 2 * t ^ 4 + 5 * t ^ 3 + 5 * t ^ 2 + 2 * t) := by ring
          _ = t ^ 4 + t + 1 := by rw [h2z, zero_mul, add_zero]
          _ = s ^ 2 + s + 1 := by
            simp only [s]
            calc t ^ 4 + t + 1 = (t ^ 2 + t) ^ 2 + (t ^ 2 + t) + 1 -
                  2 * (t ^ 3 + t ^ 2) := by ring
              _ = (t ^ 2 + t) ^ 2 + (t ^ 2 + t) + 1 := by rw [h2z, zero_mul, sub_zero]
      have hderiv : f (d * (t + 1)) + f (d * t) = a * d ^ 5 * (c * s⁻¹ + s ^ 2 + s + 1) := by
        have hcd : a * d ^ 5 * c = d⁻¹ := by
          simp only [c, mul_inv]
          field_simp
        rw [hf_eq, hf_eq]
        calc (d * (t + 1))⁻¹ + a * (d * (t + 1)) ^ 5 + ((d * t)⁻¹ + a * (d * t) ^ 5)
            = ((d * (t + 1))⁻¹ + (d * t)⁻¹) + a * d ^ 5 * ((t + 1) ^ 5 + t ^ 5) := by ring
          _ = d⁻¹ * s⁻¹ + a * d ^ 5 * (s ^ 2 + s + 1) := by rw [hinv, h5]
          _ = a * d ^ 5 * c * s⁻¹ + a * d ^ 5 * (s ^ 2 + s + 1) := by rw [hcd]
          _ = a * d ^ 5 * (c * s⁻¹ + s ^ 2 + s + 1) := by ring
      have had5 : a * d ^ 5 ≠ 0 := mul_ne_zero ha (pow_ne_zero 5 hd)
      rw [hderiv]
      change a * d ^ 5 * (c * s⁻¹ + s ^ 2 + s + 1) = a * d ^ 5 * (u + 1) ↔
        s ^ 3 + s ^ 2 + u * s + c = 0
      constructor
      · intro h
        have h1 : c * s⁻¹ + s ^ 2 + s = u := add_right_cancel (mul_left_cancel₀ had5 h)
        have h2 : (c * s⁻¹ + s ^ 2 + s + u) * s = 0 := by
          rw [h1, add_self_eq_zero, zero_mul]
        calc s ^ 3 + s ^ 2 + u * s + c
            = (c * s⁻¹ + s ^ 2 + s + u) * s := by
              rw [add_mul, add_mul, add_mul, mul_assoc, inv_mul_cancel₀ hs_nz, mul_one]
              ring
          _ = 0 := h2
      · intro h
        congr 1
        congr 1
        apply eq_of_add_eq_zero_char2
        apply mul_right_cancel₀ hs_nz
        rw [zero_mul]
        calc (c * s⁻¹ + s ^ 2 + s + u) * s
            = s ^ 3 + s ^ 2 + u * s + c := by
              rw [add_mul, add_mul, add_mul, mul_assoc, inv_mul_cancel₀ hs_nz, mul_one]
              ring
          _ = 0 := h
    have hfib : T1.card = ∑ s ∈ R, (T1.filter (fun t : K => t ^ 2 + t = s)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro t ht
      have ht1' := Finset.mem_filter.mp ht
      have htT := (Finset.mem_filter.mp ht1'.1).2
      have ht0 : t ≠ 0 := fun h => ht1'.2 (Or.inl h)
      have ht1 : t ≠ 1 := fun h => ht1'.2 (Or.inr h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [binTr_add, binTr_sq_add_self hcard], (hcond t ht0 ht1).mp htT⟩
    have beach : ∀ s ∈ R, (T1.filter (fun t : K => t ^ 2 + t = s)).card = 2 := by
      intro s hs
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hs_nz : s ≠ 0 := by
        intro h0
        have h0c := hs.2
        simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          mul_zero, zero_add] at h0c
        exact hc h0c
      have heq_f : T1.filter (fun t : K => t ^ 2 + t = s) =
          Finset.univ.filter (fun t : K => t ^ 2 + t = s) := by
        ext t
        simp only [T1, T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hts
          have ht0 : t ≠ 0 := by rintro rfl; simp at hts; exact hs_nz hts.symm
          have ht1 : t ≠ 1 := by
            rintro rfl
            rw [one_pow, add_self_eq_zero] at hts
            exact hs_nz hts.symm
          refine ⟨⟨(hcond t ht0 ht1).mpr (hts ▸ hs.2), ?_⟩, hts⟩
          rintro (rfl | rfl)
          · exact ht0 rfl
          · exact ht1 rfl
      rw [heq_f, artin_schreier_card (by omega) hcard s, if_pos hs.1]
    rw [hfib, Finset.sum_congr rfl beach, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hT0, hT1]

private lemma diffSpectrum_eq_card_reparam {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ} {a : K} (ha : a ≠ 0) (i : ℕ) :
    diffSpectrum (invQuinticParam m a) i =
      (Finset.univ.filter (fun p : K × K =>
        p.1 ≠ 0 ∧ diffMult (invQuinticParam m a) p.1 (a * p.1 ^ 5 * (p.2 + 1)) = i)).card := by
  have hnc : diffSpectrum (invQuinticParam m a) i =
      (Finset.univ.filter (fun p : K × K =>
        p.1 ≠ 0 ∧ diffMult (invQuinticParam m a) p.1 p.2 = i)).card := by
    unfold diffSpectrum
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext p
    simp
  rw [hnc]
  symm
  apply Finset.card_bij (fun (p : K × K) _ => (p.1, a * p.1 ^ 5 * (p.2 + 1)))
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_filter] at hp₁
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj h).1
    have h2 : a * p₁.1 ^ 5 * (p₁.2 + 1) = a * p₁.1 ^ 5 * (p₂.2 + 1) := by
      have := congrArg Prod.snd h
      simpa only [← h1] using this
    have had : a * p₁.1 ^ 5 ≠ 0 := mul_ne_zero ha (pow_ne_zero 5 hp₁.2.1)
    exact Prod.ext h1 (add_right_cancel (mul_left_cancel₀ had h2))
  · intro q hq
    rw [Finset.mem_filter] at hq
    have had : a * q.1 ^ 5 ≠ 0 := mul_ne_zero ha (pow_ne_zero 5 hq.2.1)
    refine ⟨(q.1, (a * q.1 ^ 5)⁻¹ * q.2 - 1), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hq.2.1, ?_⟩
      simp only [sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ had, one_mul]
      exact hq.2.2
    · ext
      · rfl
      · dsimp only
        rw [sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ had, one_mul]

private lemma cubic_factor_of_two_roots {K : Type*} [Field K] [CharP K 2] {u c s₁ s₂ : K}
    (hne : s₁ ≠ s₂) (h1 : s₁ ^ 3 + s₁ ^ 2 + u * s₁ + c = 0)
    (h2 : s₂ ^ 3 + s₂ ^ 2 + u * s₂ + c = 0) :
    u = s₁ * s₂ + (s₁ + s₂) * (1 + s₁ + s₂) ∧ c = s₁ * s₂ * (1 + s₁ + s₂) ∧
      ∀ s : K, s ^ 3 + s ^ 2 + u * s + c = (s + s₁) * (s + s₂) * (s + (1 + s₁ + s₂)) := by
  have hdiff_nz : s₁ + s₂ ≠ 0 := fun h => hne (eq_of_add_eq_zero_char2 h)
  have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hu_eq : (s₁ + s₂) * (u + (s₁ * s₂ + (s₁ + s₂) * (1 + s₁ + s₂))) = 0 := by
    calc (s₁ + s₂) * (u + (s₁ * s₂ + (s₁ + s₂) * (1 + s₁ + s₂)))
        = (s₁ ^ 3 + s₁ ^ 2 + u * s₁ + c) + (s₂ ^ 3 + s₂ ^ 2 + u * s₂ + c) +
            2 * (2 * s₁ ^ 2 * s₂ + 2 * s₁ * s₂ ^ 2 + s₁ * s₂ - c) := by ring
      _ = 0 := by rw [h1, h2, h2z]; ring
  have hu : u = s₁ * s₂ + (s₁ + s₂) * (1 + s₁ + s₂) :=
    eq_of_add_eq_zero_char2 ((mul_eq_zero.mp hu_eq).resolve_left hdiff_nz)
  have hc : c = s₁ * s₂ * (1 + s₁ + s₂) := by
    apply eq_of_add_eq_zero_char2
    calc c + s₁ * s₂ * (1 + s₁ + s₂)
        = (s₁ ^ 3 + s₁ ^ 2 + u * s₁ + c) -
            2 * (s₁ ^ 3 + s₁ ^ 2 + s₁ ^ 2 * s₂) := by rw [hu]; ring
      _ = 0 := by rw [h1, h2z]; ring
  refine ⟨hu, hc, fun s => ?_⟩
  rw [hu, hc]
  calc s ^ 3 + s ^ 2 + (s₁ * s₂ + (s₁ + s₂) * (1 + s₁ + s₂)) * s + s₁ * s₂ * (1 + s₁ + s₂)
      = (s + s₁) * (s + s₂) * (s + (1 + s₁ + s₂)) -
          2 * ((s₁ + s₂) * s ^ 2) := by ring
    _ = (s + s₁) * (s + s₂) * (s + (1 + s₁ + s₂)) := by rw [h2z, zero_mul, sub_zero]

private lemma sum_diffSpectrum_all {K : Type*} [Field K] [Fintype K]
    (f : K → K) (S : Finset ℕ) (hsupp : ∀ i : ℕ, i ∉ S → diffSpectrum f i = 0) :
    (∑ i ∈ S, diffSpectrum f i) = (Fintype.card K - 1) * Fintype.card K ∧
      (∑ i ∈ S, i * diffSpectrum f i) = (Fintype.card K - 1) * Fintype.card K := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  let P := Finset.univ.filter (fun p : K × K => p.1 ≠ 0)
  have hP_card : P.card = (Fintype.card K - 1) * Fintype.card K := by
    have hprod : P = (Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset K) := by
      ext p
      simp [P]
    rw [hprod, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ]
  have hspec : ∀ i : ℕ, diffSpectrum f i = (P.filter (fun p => diffMult f p.1 p.2 = i)).card := by
    intro i
    unfold diffSpectrum
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext p
    simp [P]
  have hmem : ∀ p ∈ P, diffMult f p.1 p.2 ∈ S := by
    intro p hp
    by_contra hni
    have h0 := hsupp (diffMult f p.1 p.2) hni
    rw [hspec] at h0
    have hpos : 0 < (P.filter (fun q => diffMult f q.1 q.2 = diffMult f p.1 p.2)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    omega
  constructor
  · calc ∑ i ∈ S, diffSpectrum f i
        = ∑ i ∈ S, (P.filter (fun p => diffMult f p.1 p.2 = i)).card :=
          Finset.sum_congr rfl (fun i _ => hspec i)
      _ = P.card := (Finset.card_eq_sum_card_fiberwise hmem).symm
      _ = (Fintype.card K - 1) * Fintype.card K := hP_card
  · have hmul : ∑ i ∈ S, i * diffSpectrum f i = ∑ p ∈ P, diffMult f p.1 p.2 := by
      calc ∑ i ∈ S, i * diffSpectrum f i
          = ∑ i ∈ S, ∑ p ∈ P.filter (fun q => diffMult f q.1 q.2 = i), diffMult f p.1 p.2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hspec i]
            have : ∑ p ∈ P.filter (fun q => diffMult f q.1 q.2 = i), diffMult f p.1 p.2 =
                ∑ _p ∈ P.filter (fun q => diffMult f q.1 q.2 = i), i :=
              Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2)
            rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ p ∈ P, diffMult f p.1 p.2 := Finset.sum_fiberwise_of_maps_to hmem _
    rw [hmul]
    have hprod : P = (Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset K) := by
      ext p
      simp [P]
    rw [hprod, Finset.sum_product]
    have hrow : ∀ a ∈ Finset.univ.erase (0 : K),
        (∑ b : K, diffMult f a b) = Fintype.card K := by
      intro a _
      have hdm : ∀ b : K, diffMult f a b =
          (Finset.univ.filter (fun x : K => f (x + a) + f x = b)).card := fun b => by
        unfold diffMult
        rw [Set.ncard_eq_toFinset_card']
        congr 1
        ext x
        simp
      calc ∑ b : K, diffMult f a b
          = ∑ b : K, (Finset.univ.filter (fun x : K => f (x + a) + f x = b)).card :=
            Finset.sum_congr rfl (fun b _ => hdm b)
        _ = (Finset.univ : Finset K).card :=
            (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
        _ = Fintype.card K := Finset.card_univ
    rw [Finset.sum_congr rfl hrow, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, smul_eq_mul]

/-! ### Section 4: Odd-Dimension Differential Spectrum (Calderini's Conjecture) -/

/-- Complete differential spectrum of `f_a(x) = x^{2^m - 2} + a x^5` over every finite field `K`
of cardinality `2^m` with `m ≥ 3` odd and every nonzero `a ∈ K`, resolving Remark 8.10 and
Section 10.1, Open Problem 5 of Marco Calderini (arXiv:2612.04615, December 2, 2026). -/
theorem diffSpectrum_odd_param {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {K : Type*} [Field K]
    [Fintype K] (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    diffSpectrum (invQuinticParam m a) 2 = 2 ^ (2 * m - 2) ∧
      diffSpectrum (invQuinticParam m a) 4 = 2 ^ (m - 2) * (2 ^ (m - 1) - 1) ∧
      diffSpectrum (invQuinticParam m a) 0 = 2 ^ (m - 2) * (5 * 2 ^ (m - 1) - 3) ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → diffSpectrum (invQuinticParam m a) i = 0 := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  let _ : CharP K 2 := charP_two_of_card hcard
  have hcop6 : Nat.Coprime 6 (Fintype.card K - 1) := by
    rw [hcard]
    exact coprime_six_two_pow_sub_one hodd
  have hbij6 := pow_coprime_bijective (K := K) (by norm_num) hcop6
  have hcop3 : Nat.Coprime 3 (Fintype.card K - 1) := by
    rw [hcard]
    exact coprime_three_two_pow_sub_one hodd
  have hbij3 := pow_coprime_bijective (K := K) (by norm_num) hcop3
  obtain ⟨c, hc6⟩ := hbij6.2 a⁻¹
  dsimp only at hc6
  have hc_nz : c ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_eq_inv] at hc6
    exact ha hc6.symm
  have hac : a * c ^ 6 = 1 := by
    rw [hc6, mul_inv_cancel₀ ha]
  have hred : ∀ i : ℕ, diffSpectrum (invQuinticParam m a) i =
      diffSpectrum (invQuinticParam m (1 : K)) i := fun i => by
    rw [diffSpectrum_scale_eq (by omega) hcard hc_nz hac i]
    congr 1
    ext x
    exact invQuintic_eq_param m x
  simp_rw [hred]
  have htr1 : binTr m (1 : K) = 1 := binTr_one_odd hodd
  let f1 : K → K := invQuinticParam m (1 : K)
  let Rset (d u : K) : Finset K :=
    Finset.univ.filter (fun s : K => binTr m s = 0 ∧ s ^ 3 + s ^ 2 + u * s + (d ^ 6)⁻¹ = 0)
  have hmult : ∀ d u : K, d ≠ 0 →
      diffMult f1 d (d ^ 5 * (u + 1)) =
        2 * (Rset d u).card + if u = (d ^ 6)⁻¹ then 2 else 0 := by
    intro d u hd
    have h := diffMult_cubic_reduction (by omega) hcard (one_ne_zero (α := K)) hd u
    simpa only [one_mul, f1, Rset] using h
  have hspec_roots : ∀ d : K, d ≠ 0 →
      (Rset d (d ^ 6)⁻¹).card = if binTr m (d ^ 3)⁻¹ = 0 then 1 else 0 := by
    intro d hd
    let e : K := (d ^ 3)⁻¹
    have hfac : ∀ s : K, s ^ 3 + s ^ 2 + (d ^ 6)⁻¹ * s + (d ^ 6)⁻¹ = (s + 1) * (s + e) ^ 2 := by
      intro s
      have he2 : e ^ 2 = (d ^ 6)⁻¹ := by simp only [e, ← inv_pow, ← pow_mul]
      calc s ^ 3 + s ^ 2 + (d ^ 6)⁻¹ * s + (d ^ 6)⁻¹
          = (s + 1) * (s ^ 2 + e ^ 2) := by rw [he2]; ring
        _ = (s + 1) * (s + e) ^ 2 := by rw [add_sq_char2 s e]
    by_cases hte : binTr m e = 0
    · rw [if_pos hte]
      have hset : Rset d (d ^ 6)⁻¹ = {e} := by
        ext s
        simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hfac]
        constructor
        · rintro ⟨hts, hprod⟩
          rcases mul_eq_zero.mp hprod with hs1 | hse
          · have : s = 1 := eq_of_add_eq_zero_char2 hs1
            rw [this, htr1] at hts
            exact absurd hts one_ne_zero
          · exact eq_of_add_eq_zero_char2 (eq_zero_of_pow_eq_zero hse)
        · rintro rfl
          exact ⟨hte, by rw [add_self_eq_zero, zero_pow (by norm_num), mul_zero]⟩
      rw [hset, Finset.card_singleton]
    · rw [if_neg hte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ ⟨hts, hprod⟩
      rw [hfac] at hprod
      rcases mul_eq_zero.mp hprod with hs1 | hse
      · have : s = 1 := eq_of_add_eq_zero_char2 hs1
        rw [this, htr1] at hts
        exact one_ne_zero hts
      · exact hte ((eq_of_add_eq_zero_char2 (eq_zero_of_pow_eq_zero hse)) ▸ hts)
  have hnonspec_le2 : ∀ d u : K, d ≠ 0 → (Rset d u).card ≤ 2 := by
    intro d u _
    by_contra hgt
    have h3 : 2 < (Rset d u).card := by omega
    obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by omega : 0 < (Rset d u).card)
    have h2 : 1 < ((Rset d u).erase s₁).card := by
      rw [Finset.card_erase_of_mem hs₁]
      omega
    obtain ⟨s₂, hs₂, s₃, hs₃, h23⟩ := Finset.one_lt_card.mp h2
    have h12 : s₁ ≠ s₂ := (Finset.mem_erase.mp hs₂).1.symm
    have h13 : s₁ ≠ s₃ := (Finset.mem_erase.mp hs₃).1.symm
    have hm1 := (Finset.mem_filter.mp hs₁).2
    have hm2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hs₂).2).2
    have hm3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hs₃).2).2
    obtain ⟨_, _, hfac⟩ := cubic_factor_of_two_roots h12 hm1.2 hm2.2
    have hprod := (hfac s₃).symm.trans hm3.2
    rcases mul_eq_zero.mp hprod with h12' | hs3_eq
    · rcases mul_eq_zero.mp h12' with h31 | h32
      · exact h13 (eq_of_add_eq_zero_char2 h31).symm
      · exact h23 (eq_of_add_eq_zero_char2 h32).symm
    · have hs3 : s₃ = 1 + s₁ + s₂ := eq_of_add_eq_zero_char2 hs3_eq
      have htr3 : binTr m s₃ = 1 := by
        rw [hs3, binTr_add, binTr_add, htr1, hm1.1, hm2.1, add_zero, add_zero]
      exact one_ne_zero (htr3.symm.trans hm3.1)
  have hsupp : ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → diffSpectrum f1 i = 0 := by
    intro i hi0 hi2 hi4
    rw [diffSpectrum_eq_card_reparam (one_ne_zero (α := K)) i, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro ⟨d, u⟩ _ ⟨hd, hdm⟩
    simp only [one_mul] at hdm
    rw [hmult d u hd] at hdm
    by_cases huc : u = (d ^ 6)⁻¹
    · rw [huc, if_pos rfl, hspec_roots d hd] at hdm
      split_ifs at hdm <;> omega
    · rw [if_neg huc, add_zero] at hdm
      have hle := hnonspec_le2 d u hd
      omega
  have hw4 : diffSpectrum f1 4 = 2 ^ (m - 2) * (2 ^ (m - 1) - 1) := by
    rw [diffSpectrum_eq_card_reparam (one_ne_zero (α := K)) 4]
    let W := Finset.univ.filter
      (fun p : K × K => p.1 ≠ 0 ∧ diffMult f1 p.1 (p.1 ^ 5 * (p.2 + 1)) = 4)
    have hW_eq : (Finset.univ.filter (fun p : K × K =>
        p.1 ≠ 0 ∧ diffMult f1 p.1 (1 * p.1 ^ 5 * (p.2 + 1)) = 4)) = W := by
      ext p
      simp [W]
    rw [hW_eq]
    let Wspec := W.filter (fun p => p.2 = (p.1 ^ 6)⁻¹)
    let Wnon := W.filter (fun p => ¬ p.2 = (p.1 ^ 6)⁻¹)
    have hWsplit : W.card = Wspec.card + Wnon.card :=
      (Finset.card_filter_add_card_filter_not (s := W) _).symm
    rw [hWsplit]
    let H0 := Finset.univ.filter (fun s : K => s ≠ 0 ∧ binTr m s = 0)
    have hH0 : H0.card = 2 ^ (m - 1) - 1 := card_trace_zero_nz (by omega) hcard
    have hWspec : Wspec.card = H0.card := by
      apply Finset.card_bij (fun p _ => (p.1 ^ 3)⁻¹)
      · intro p hp
        simp only [Wspec, W, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hdm := hp.1.2
        rw [hmult p.1 p.2 hp.1.1, hp.2, if_pos rfl, hspec_roots p.1 hp.1.1] at hdm
        have htr : binTr m (p.1 ^ 3)⁻¹ = 0 := by
          by_contra hne
          rw [if_neg hne] at hdm
          omega
        simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨inv_ne_zero (pow_ne_zero 3 hp.1.1), htr⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Wspec, Finset.mem_filter] at hp₁ hp₂
        have hd : p₁.1 = p₂.1 := hbij3.1 (inv_injective h)
        exact Prod.ext hd (hp₁.2.trans (hd ▸ hp₂.2.symm))
      · intro e he
        simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨d, hd3⟩ := hbij3.2 e⁻¹
        dsimp only at hd3
        have hd_nz : d ≠ 0 := by
          rintro rfl
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_eq_inv] at hd3
          exact he.1 hd3.symm
        have hde : (d ^ 3)⁻¹ = e := by rw [hd3, inv_inv]
        refine ⟨(d, (d ^ 6)⁻¹), ?_, hde⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_nz, ?_⟩, rfl⟩
        rw [hmult d (d ^ 6)⁻¹ hd_nz, if_pos rfl, hspec_roots d hd_nz, hde, if_pos he.2]
    let Pairs := (H0 ×ˢ H0).filter (fun q : K × K => q.1 ≠ q.2)
    have hPairs_card : Pairs.card = H0.card * (H0.card - 1) := by
      have hdiag : Pairs = (H0 ×ˢ H0) \ H0.image (fun s => (s, s)) := by
        ext ⟨s₁, s₂⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h1, h2⟩, hne⟩
          exact ⟨⟨h1, h2⟩, by rintro ⟨s, _, rfl, rfl⟩; exact hne rfl⟩
        · rintro ⟨⟨h1, h2⟩, hno⟩
          exact ⟨⟨h1, h2⟩, fun heq => hno ⟨s₁, h1, rfl, heq⟩⟩
      have hsub : H0.image (fun s => (s, s)) ⊆ H0 ×ˢ H0 := by
        intro p hp
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨hs, hs⟩
      have hinj : Function.Injective (fun s : K => (s, s)) := fun _ _ h => congrArg Prod.fst h
      rw [hdiag, Finset.card_sdiff_of_subset hsub, Finset.card_product,
        Finset.card_image_of_injective H0 hinj]
      cases H0.card with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, Nat.mul_add, mul_one, Nat.add_sub_cancel]
    have hPairs_eq : Pairs.card = 2 * Wnon.card := by
      let mapPair : K × K → K × K := fun q =>
        let s₃ := 1 + q.1 + q.2
        let c₀ := q.1 * q.2 * s₃
        let u₀ := q.1 * q.2 + (q.1 + q.2) * s₃
        (Function.surjInv hbij6.2 c₀⁻¹, u₀)
      have hmaps : ∀ q ∈ Pairs, mapPair q ∈ Wnon := by
        rintro ⟨s₁, s₂⟩ hq
        simp only [Pairs, H0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hq
        rcases hq with ⟨⟨⟨hs1_nz, hs1_tr⟩, ⟨hs2_nz, hs2_tr⟩⟩, h12⟩
        let s₃ : K := 1 + s₁ + s₂
        have hs3_tr : binTr m s₃ = 1 := by
          simp only [s₃, binTr_add, htr1, hs1_tr, hs2_tr, add_zero]
        have hs3_nz : s₃ ≠ 0 := by
          intro h0
          rw [h0, binTr_zero] at hs3_tr
          exact one_ne_zero hs3_tr.symm
        let c₀ : K := s₁ * s₂ * s₃
        have hc0_nz : c₀ ≠ 0 := mul_ne_zero (mul_ne_zero hs1_nz hs2_nz) hs3_nz
        let d : K := Function.surjInv hbij6.2 c₀⁻¹
        have hd6 : d ^ 6 = c₀⁻¹ := Function.surjInv_eq hbij6.2 c₀⁻¹
        have hd_nz : d ≠ 0 := by
          intro h0
          simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_eq_inv] at hd6
          exact hc0_nz hd6.symm
        have hd6_inv : (d ^ 6)⁻¹ = c₀ := by rw [hd6, inv_inv]
        let u₀ : K := s₁ * s₂ + (s₁ + s₂) * s₃
        have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have hfac : ∀ s : K, s ^ 3 + s ^ 2 + u₀ * s + c₀ = (s + s₁) * (s + s₂) * (s + s₃) := by
          intro s
          simp only [u₀, c₀, s₃]
          calc s ^ 3 + s ^ 2 + (s₁ * s₂ + (s₁ + s₂) * (1 + s₁ + s₂)) * s +
                s₁ * s₂ * (1 + s₁ + s₂)
              = (s + s₁) * (s + s₂) * (s + (1 + s₁ + s₂)) -
                  2 * ((s₁ + s₂) * s ^ 2) := by ring
            _ = (s + s₁) * (s + s₂) * (s + (1 + s₁ + s₂)) := by rw [h2z, zero_mul, sub_zero]
        have hune : u₀ ≠ c₀ := by
          intro heq
          have hp1 := hfac 1
          have hlhs : (1 : K) ^ 3 + 1 ^ 2 + u₀ * 1 + c₀ = 0 := by
            rw [one_pow, one_pow, add_self_eq_zero, zero_add, mul_one, heq, add_self_eq_zero]
          rw [hlhs] at hp1
          rcases mul_eq_zero.mp hp1.symm with h12p | h3p
          · rcases mul_eq_zero.mp h12p with h1p | h2p
            · have : s₁ = 1 := (eq_of_add_eq_zero_char2 h1p).symm
              rw [this, htr1] at hs1_tr
              exact one_ne_zero hs1_tr
            · have : s₂ = 1 := (eq_of_add_eq_zero_char2 h2p).symm
              rw [this, htr1] at hs2_tr
              exact one_ne_zero hs2_tr
          · have h1s3 : 1 + s₃ = s₁ + s₂ := by
              simp only [s₃]
              rw [← add_assoc, ← add_assoc, add_self_eq_zero, zero_add]
            rw [h1s3] at h3p
            exact h12 (eq_of_add_eq_zero_char2 h3p)
        have hR : Rset d u₀ = {s₁, s₂} := by
          ext s
          simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, hd6_inv, hfac,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hst, hpr⟩
            rcases mul_eq_zero.mp hpr with h12p | h3p
            · rcases mul_eq_zero.mp h12p with h1p | h2p
              · exact Or.inl (eq_of_add_eq_zero_char2 h1p)
              · exact Or.inr (eq_of_add_eq_zero_char2 h2p)
            · have : s = s₃ := eq_of_add_eq_zero_char2 h3p
              rw [this, hs3_tr] at hst
              exact absurd hst one_ne_zero
          · rintro (rfl | rfl)
            · exact ⟨hs1_tr, by simp [add_self_eq_zero]⟩
            · exact ⟨hs2_tr, by simp [add_self_eq_zero]⟩
        simp only [Wnon, W, Finset.mem_filter, Finset.mem_univ, true_and, mapPair]
        change (d ≠ 0 ∧ diffMult f1 d (d ^ 5 * (u₀ + 1)) = 4) ∧ ¬ u₀ = (d ^ 6)⁻¹
        refine ⟨⟨hd_nz, ?_⟩, by rw [hd6_inv]; exact hune⟩
        rw [hmult d u₀ hd_nz, hd6_inv, if_neg hune, add_zero, hR, Finset.card_pair h12]
      have hfib : Pairs.card = ∑ p ∈ Wnon, (Pairs.filter (fun q => mapPair q = p)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      have heach : ∀ p ∈ Wnon, (Pairs.filter (fun q => mapPair q = p)).card = 2 := by
        rintro ⟨d, u⟩ hp
        simp only [Wnon, W, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hd_nz, hdm⟩, hune⟩
        rw [hmult d u hd_nz, if_neg hune, add_zero] at hdm
        have hrc : (Rset d u).card = 2 := by omega
        obtain ⟨s₁, s₂, h12, hR⟩ := Finset.card_eq_two.mp hrc
        have hs1 : s₁ ∈ Rset d u := by rw [hR]; simp
        have hs2 : s₂ ∈ Rset d u := by rw [hR]; simp
        have hm1 := (Finset.mem_filter.mp hs1).2
        have hm2 := (Finset.mem_filter.mp hs2).2
        have hc_nz : (d ^ 6)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 6 hd_nz)
        have hs1_nz : s₁ ≠ 0 := by
          rintro rfl
          have h0 := hm1.2
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero, zero_add] at h0
          exact hc_nz h0
        have hs2_nz : s₂ ≠ 0 := by
          rintro rfl
          have h0 := hm2.2
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero, zero_add] at h0
          exact hc_nz h0
        obtain ⟨hu_eq, hc_eq, hfac⟩ := cubic_factor_of_two_roots h12 hm1.2 hm2.2
        have hmp12 : mapPair (s₁, s₂) = (d, u) := by
          simp only [mapPair]
          ext
          · apply hbij6.1
            change (Function.surjInv hbij6.2 (s₁ * s₂ * (1 + s₁ + s₂))⁻¹) ^ 6 = d ^ 6
            have hsj : (Function.surjInv hbij6.2 (s₁ * s₂ * (1 + s₁ + s₂))⁻¹) ^ 6 =
                (s₁ * s₂ * (1 + s₁ + s₂))⁻¹ := Function.surjInv_eq hbij6.2 _
            rw [hsj, ← hc_eq, inv_inv]
          · exact hu_eq.symm
        have hmp21 : mapPair (s₂, s₁) = (d, u) := by
          have hsym : mapPair (s₂, s₁) = mapPair (s₁, s₂) := by
            simp only [mapPair]
            have hadd : 1 + s₂ + s₁ = 1 + s₁ + s₂ := by ring
            have hmul1 : s₂ * s₁ = s₁ * s₂ := mul_comm s₂ s₁
            have hadd2 : s₂ + s₁ = s₁ + s₂ := add_comm s₂ s₁
            rw [hadd, hmul1, hadd2]
          exact hsym.trans hmp12
        have hset : Pairs.filter (fun q => mapPair q = (d, u)) = {(s₁, s₂), (s₂, s₁)} := by
          ext ⟨r₁, r₂⟩
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hrP, hmp⟩
            simp only [Pairs, H0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and] at hrP
            have hd_eq : Function.surjInv hbij6.2 (r₁ * r₂ * (1 + r₁ + r₂))⁻¹ = d :=
              congrArg Prod.fst hmp
            have hcr : (d ^ 6)⁻¹ = r₁ * r₂ * (1 + r₁ + r₂) := by
              rw [← hd_eq, Function.surjInv_eq hbij6.2, inv_inv]
            have hur : u = r₁ * r₂ + (r₁ + r₂) * (1 + r₁ + r₂) := (congrArg Prod.snd hmp).symm
            have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
            have hr1_in : r₁ ∈ Rset d u := by
              simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, hur, hcr]
              refine ⟨hrP.1.1.2, ?_⟩
              calc r₁ ^ 3 + r₁ ^ 2 + (r₁ * r₂ + (r₁ + r₂) * (1 + r₁ + r₂)) * r₁ +
                    r₁ * r₂ * (1 + r₁ + r₂)
                  = 2 * (r₁ ^ 3 + r₁ ^ 2 + 2 * r₁ ^ 2 * r₂ + r₁ * r₂ ^ 2 + r₁ * r₂) := by ring
                _ = 0 := by rw [h2z, zero_mul]
            have hr2_in : r₂ ∈ Rset d u := by
              simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, hur, hcr]
              refine ⟨hrP.1.2.2, ?_⟩
              calc r₂ ^ 3 + r₂ ^ 2 + (r₁ * r₂ + (r₁ + r₂) * (1 + r₁ + r₂)) * r₂ +
                    r₁ * r₂ * (1 + r₁ + r₂)
                  = 2 * (r₂ ^ 3 + r₂ ^ 2 + 2 * r₁ * r₂ ^ 2 + r₁ ^ 2 * r₂ + r₁ * r₂) := by ring
                _ = 0 := by rw [h2z, zero_mul]
            rw [hR] at hr1_in hr2_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr1_in hr2_in
            rcases hr1_in with rfl | rfl <;> rcases hr2_in with rfl | rfl
            · exact absurd rfl hrP.2
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hrP.2
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · refine ⟨?_, hmp12⟩
              simp [Pairs, H0, hs1_nz, hm1.1, hs2_nz, hm2.1, h12]
            · refine ⟨?_, hmp21⟩
              simp [Pairs, H0, hs1_nz, hm1.1, hs2_nz, hm2.1, h12.symm]
        rw [hset, Finset.card_pair (fun h => h12 (congrArg Prod.fst h))]
      rw [hfib, Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hWspec, hH0]
    have hH0_2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      have : m - 1 = (m - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have hpos2 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
    have hwnon : Wnon.card = (2 ^ (m - 1) - 1) * (2 ^ (m - 2) - 1) := by
      have hp : 2 * Wnon.card = 2 * ((2 ^ (m - 1) - 1) * (2 ^ (m - 2) - 1)) := by
        rw [← hPairs_eq, hPairs_card, hH0,
          show 2 ^ (m - 1) - 1 - 1 = 2 * (2 ^ (m - 2) - 1) by omega]
        ring
      omega
    rw [hwnon]
    zify [hpos2, (by omega : 1 ≤ 2 ^ (m - 1))]
    rw [show (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) by exact_mod_cast hH0_2]
    ring
  obtain ⟨hsum0, hsum1⟩ := sum_diffSpectrum_all f1 {0, 2, 4} (fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact hsupp i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr (Or.inl h)))
      (fun h => hi (Or.inr (Or.inr h))))
  simp only [Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    zero_mul, zero_add, hcard] at hsum0 hsum1
  have hp2 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    have : m = (m - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hp1 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  have hp22 : 2 ^ (2 * m - 2) = 4 * (2 ^ (m - 2)) ^ 2 := by
    have : 2 * m - 2 = (m - 2) * 2 + 2 := by omega
    rw [this, pow_add, pow_mul]
    ring
  have hk_pos : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
  have hw2 : diffSpectrum f1 2 = 2 ^ (2 * m - 2) := by
    rw [hw4, hp2, hp1] at hsum1
    rw [hp22]
    zify [(by omega : 1 ≤ 4 * 2 ^ (m - 2)), (by omega : 1 ≤ 2 * 2 ^ (m - 2))] at hsum1 ⊢
    linarith
  have hw0 : diffSpectrum f1 0 = 2 ^ (m - 2) * (5 * 2 ^ (m - 1) - 3) := by
    rw [hw2, hw4, hp22, hp2, hp1] at hsum0
    rw [hp1]
    zify [(by omega : 1 ≤ 4 * 2 ^ (m - 2)), (by omega : 1 ≤ 2 * 2 ^ (m - 2)),
      (by omega : 3 ≤ 5 * (2 * 2 ^ (m - 2)))] at hsum0 ⊢
    linarith
  exact ⟨hw2, hw4, hw0, hsupp⟩

/-- Exact Remark 8.10 differential spectrum of `f_1(x) = x^{2^m - 2} + x^5` for every odd `m ≥ 3`
and every finite field `K` of cardinality `q = 2^m`, including both the total-complement form
`ω_0 = (2^m - 1) * 2^m - ω_2 - ω_4` and the factored form `ω_0 = 2^{m - 2} (5 * 2^{m - 1} - 3)`. -/
theorem diffSpectrum_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 2 ^ m) :
    diffSpectrum (invQuintic (K := K) m) 2 = 2 ^ (2 * m - 2) ∧
      diffSpectrum (invQuintic (K := K) m) 4 = 2 ^ (m - 2) * (2 ^ (m - 1) - 1) ∧
      diffSpectrum (invQuintic (K := K) m) 0 =
        (2 ^ m - 1) * 2 ^ m - 2 ^ (2 * m - 2) - 2 ^ (m - 2) * (2 ^ (m - 1) - 1) ∧
      diffSpectrum (invQuintic (K := K) m) 0 = 2 ^ (m - 2) * (5 * 2 ^ (m - 1) - 3) ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → diffSpectrum (invQuintic (K := K) m) i = 0 := by
  have hfn : invQuintic (K := K) m = invQuinticParam m (1 : K) :=
    funext (invQuintic_eq_param m)
  rw [hfn]
  obtain ⟨h2, h4, h0, hs⟩ := diffSpectrum_odd_param hm hodd hcard (one_ne_zero (α := K))
  refine ⟨h2, h4, ?_, h0, hs⟩
  rw [h0]
  have hp2 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    have : m = (m - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hp1 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  have hp22 : 2 ^ (2 * m - 2) = 4 * (2 ^ (m - 2)) ^ 2 := by
    have : 2 * m - 2 = (m - 2) * 2 + 2 := by omega
    rw [this, pow_add, pow_mul]
    ring
  have hk : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
  rw [hp22, hp2, hp1]
  have hsub1 : 4 * (2 ^ (m - 2)) ^ 2 ≤ (4 * 2 ^ (m - 2) - 1) * (4 * 2 ^ (m - 2)) := by
    zify [(by omega : 1 ≤ 4 * 2 ^ (m - 2))]; nlinarith
  have hsub2 : 2 ^ (m - 2) * (2 * 2 ^ (m - 2) - 1) ≤
      (4 * 2 ^ (m - 2) - 1) * (4 * 2 ^ (m - 2)) - 4 * (2 ^ (m - 2)) ^ 2 := by
    zify [hsub1, (by omega : 1 ≤ 4 * 2 ^ (m - 2)), (by omega : 1 ≤ 2 * 2 ^ (m - 2))]
    nlinarith
  zify [hsub1, hsub2, (by omega : 1 ≤ 4 * 2 ^ (m - 2)), (by omega : 1 ≤ 2 * 2 ^ (m - 2)),
    (by omega : 3 ≤ 5 * (2 * 2 ^ (m - 2)))]
  ring

/-- Concrete non-vacuity instantiation of `diffSpectrum_odd` on `GaloisField 2 m` for every odd
integer `m ≥ 3`. -/
theorem diffSpectrum_odd_galoisField {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    diffSpectrum (invQuintic (K := GaloisField 2 m) m) 2 = 2 ^ (2 * m - 2) ∧
      diffSpectrum (invQuintic (K := GaloisField 2 m) m) 4 = 2 ^ (m - 2) * (2 ^ (m - 1) - 1) ∧
      diffSpectrum (invQuintic (K := GaloisField 2 m) m) 0 = 2 ^ (m - 2) * (5 * 2 ^ (m - 1) - 3) ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 →
        diffSpectrum (invQuintic (K := GaloisField 2 m) m) i = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m (by omega)
  obtain ⟨h2, h4, _, h0, hs⟩ := diffSpectrum_odd hm hodd hcard
  exact ⟨h2, h4, h0, hs⟩

/-! ### Section 5: Carlitz's Binary Kloosterman Extension Recurrence via Polynomial L-Series -/

private def leadNext {F : Type*} [Semiring F] (p : Polynomial F) : F :=
  if p.natDegree = 0 then 0 else p.coeff (p.natDegree - 1)

private def invNext {F : Type*} [Field F] (p : Polynomial F) : F :=
  p.coeff 1 * (p.coeff 0)⁻¹

private lemma leadNext_mul {F : Type*} [Field F] {p q : Polynomial F}
    (hp : p.Monic) (hq : q.Monic) : leadNext (p * q) = leadNext p + leadNext q := by
  have hdeg : (p * q).natDegree = p.natDegree + q.natDegree := hp.natDegree_mul hq
  by_cases hp0 : p.natDegree = 0
  · have hpeq : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hp0
    simp [leadNext, hpeq]
  · by_cases hq0 : q.natDegree = 0
    · have hqeq : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq hq0
      simp [leadNext, hqeq]
    · unfold leadNext
      rw [hdeg, if_neg (by omega), if_neg hp0, if_neg hq0, Polynomial.coeff_mul]
      let a₁ : ℕ × ℕ := (p.natDegree - 1, q.natDegree)
      let a₂ : ℕ × ℕ := (p.natDegree, q.natDegree - 1)
      have h1 : a₁ ∈ Finset.antidiagonal (p.natDegree + q.natDegree - 1) := by
        simp only [Finset.mem_antidiagonal, a₁]; omega
      have h2 : a₂ ∈ Finset.antidiagonal (p.natDegree + q.natDegree - 1) := by
        simp only [Finset.mem_antidiagonal, a₂]; omega
      have hne : a₁ ≠ a₂ := by
        intro h
        have := congrArg Prod.fst h
        simp only [a₁, a₂] at this
        omega
      have hsub : {a₁, a₂} ⊆ Finset.antidiagonal (p.natDegree + q.natDegree - 1) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h1
        · exact h2
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]
        simp only [a₁, a₂]
        have hpc : p.coeff p.natDegree = 1 := hp.coeff_natDegree
        have hqc : q.coeff q.natDegree = 1 := hq.coeff_natDegree
        rw [hpc, hqc, mul_one, one_mul]
      · rintro ⟨i, j⟩ hij hnot
        simp only [Finset.mem_antidiagonal] at hij
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, a₁, a₂] at hnot
        by_cases hi : p.natDegree < i
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
        · have hj : q.natDegree < j := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero]

private lemma invNext_mul {F : Type*} [Field F] {p q : Polynomial F}
    (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0) : invNext (p * q) = invNext p + invNext q := by
  unfold invNext
  have hc0 : (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := Polynomial.mul_coeff_zero p q
  have hc1 : (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
    rw [Polynomial.coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} from rfl]
    simp
  rw [hc0, hc1]
  field_simp
  ring

private noncomputable def kloostWt {F : Type*} [Field F] (a : F) (p : Polynomial F) : ℤ :=
  traceSign (leadNext p + a * invNext p)

private lemma kloostWt_one {F : Type*} [Field F] (a : F) : kloostWt a 1 = 1 := by
  unfold kloostWt leadNext invNext
  simp only [Polynomial.natDegree_one, ↓reduceIte, Polynomial.coeff_one_zero, inv_one]
  rw [show (1 : Polynomial F).coeff 1 = 0 from Polynomial.coeff_eq_zero_of_natDegree_lt
    (by rw [Polynomial.natDegree_one]; norm_num), zero_mul, mul_zero, add_zero, traceSign_zero]

private lemma kloostWt_mul {F : Type*} [Field F] [Finite F] [CharP F 2] (a : F)
    {p q : Polynomial F} (hp : p.Monic) (hq : q.Monic) (hp0 : p.coeff 0 ≠ 0)
    (hq0 : q.coeff 0 ≠ 0) : kloostWt a (p * q) = kloostWt a p * kloostWt a q := by
  unfold kloostWt
  rw [leadNext_mul hp hq, invNext_mul hp0 hq0, mul_add]
  have hre : leadNext p + leadNext q + (a * invNext p + a * invNext q) =
      (leadNext p + a * invNext p) + (leadNext q + a * invNext q) := by ring
  rw [hre, traceSign_add]

private lemma kloostWt_pow {F : Type*} [Field F] [Finite F] [CharP F 2] (a : F)
    {p : Polynomial F} (hp : p.Monic) (hp0 : p.coeff 0 ≠ 0) (e : ℕ) :
    kloostWt a (p ^ e) = kloostWt a p ^ e := by
  induction e with
  | zero => simp [kloostWt_one]
  | succ n ih =>
    have hpn0 : (p ^ n).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]
      rw [Polynomial.coeff_zero_eq_eval_zero] at hp0
      exact pow_ne_zero n hp0
    rw [pow_succ, kloostWt_mul a (hp.pow n) hp hpn0 hp0, ih, pow_succ]

private lemma monic_nz_finset {F : Type*} [Field F] [Finite F] (d : ℕ) :
    ∃ M : Finset (Polynomial F),
      ∀ p : Polynomial F, p ∈ M ↔ p.Monic ∧ p.natDegree = d ∧ p.coeff 0 ≠ 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.typeDecidableEq F
  cases d with
  | zero =>
    refine ⟨{1}, fun p => ?_⟩
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Polynomial.monic_one, Polynomial.natDegree_one, by simp⟩
    · rintro ⟨hm, hd, _⟩
      exact Polynomial.eq_one_of_monic_natDegree_zero hm hd
  | succ n =>
    let mapFn : (Fin (n + 1) → F) → Polynomial F := fun c =>
      Polynomial.X ^ (n + 1) + ∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    have hdeg_sum : ∀ c : Fin (n + 1) → F,
        (∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree < n + 1 := by
      intro c
      by_cases h0 : (∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
        rw [Finset.fold_max_lt]
        refine ⟨by omega,
          fun i _ => lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) i.isLt⟩
    have hcoeff_map : ∀ (c : Fin (n + 1) → F) (j : Fin (n + 1)),
        (mapFn c).coeff (j : ℕ) = c j := by
      intro c j
      simp only [mapFn, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg j.isLt.ne, zero_add,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [if_neg (Fin.val_ne_of_ne hij.symm), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    let S := (Finset.univ.image mapFn).filter (fun p => p.coeff 0 ≠ 0)
    refine ⟨S, fun p => ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨c, rfl⟩, hc0⟩
      have hlt := hdeg_sum c
      have hmon : (mapFn c).Monic := Polynomial.monic_X_pow_add
        (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt))
      have hnd : (mapFn c).natDegree = n + 1 := by
        simp only [mapFn]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow (n + 1)
        · rwa [Polynomial.natDegree_X_pow]
      exact ⟨hmon, hnd, hc0⟩
    · rintro ⟨hm, hd, hc0⟩
      refine ⟨⟨fun i => p.coeff (i : ℕ), ?_⟩, hc0⟩
      ext k
      by_cases hk : k < n + 1
      · exact hcoeff_map (fun i => p.coeff (i : ℕ)) ⟨k, hk⟩
      · by_cases hke : k = n + 1
        · subst hke
          have hlt := hdeg_sum (fun i : Fin (n + 1) => p.coeff (i : ℕ))
          simp only [mapFn, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, add_zero, ← hd, hm.coeff_natDegree]
        · have hgt : n + 1 < k := by omega
          have hlt := hdeg_sum (fun i : Fin (n + 1) => p.coeff (i : ℕ))
          simp only [mapFn, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hgt.ne']
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_trans hlt hgt), add_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (hd ▸ hgt)]

private lemma sum_kloostWt_deg {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {a : F} (ha : a ≠ 0) (M : Finset (Polynomial F)) (d : ℕ)
    (hM : ∀ p : Polynomial F, p ∈ M ↔ p.Monic ∧ p.natDegree = d ∧ p.coeff 0 ≠ 0) :
    (∑ p ∈ M, kloostWt a p) =
      if d = 0 then 1
      else if d = 1 then binaryKloosterman a
      else if d = 2 then (Fintype.card F : ℤ)
      else 0 := by
  let _ : DecidableEq F := Classical.typeDecidableEq F
  rcases d with _ | _ | _ | n
  · simp only [↓reduceIte]
    have hM1 : M = {1} := by
      ext p
      rw [hM, Finset.mem_singleton]
      exact ⟨fun ⟨hm, hd, _⟩ => Polynomial.eq_one_of_monic_natDegree_zero hm hd,
        fun h => h ▸ ⟨Polynomial.monic_one, Polynomial.natDegree_one, by simp⟩⟩
    rw [hM1, Finset.sum_singleton, kloostWt_one]
  · simp only [↓reduceIte]
    have hbk : binaryKloosterman a = ∑ u ∈ Finset.univ.erase (0 : F), traceSign (u + a * u⁻¹) := by
      unfold binaryKloosterman
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      simp [traceSign_zero]
    rw [hbk]
    symm
    apply Finset.sum_bij (fun u _ => Polynomial.X + Polynomial.C u)
    · intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      rw [hM]
      exact ⟨Polynomial.monic_X_add_C u, Polynomial.natDegree_X_add_C u, by simp [hu0]⟩
    · intro u₁ _ u₂ _ h
      have := congrArg (fun p => p.coeff 0) h
      simpa using this
    · intro p hp
      obtain ⟨hm, hd, hc0⟩ := (hM p).mp hp
      refine ⟨p.coeff 0, Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩, ?_⟩
      ext k
      rcases k with _ | _ | k
      · simp
      · have h1 : p.coeff 1 = 1 := by simpa only [hd] using hm.coeff_natDegree
        simp [h1]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_X_add_C]; omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    · intro u _
      unfold kloostWt leadNext invNext
      rw [Polynomial.natDegree_X_add_C]
      simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    let dom := (Finset.univ : Finset F) ×ˢ (Finset.univ.erase (0 : F))
    let mk2 : F × F → Polynomial F := fun uv =>
      Polynomial.X ^ 2 + Polynomial.C uv.1 * Polynomial.X + Polynomial.C uv.2
    have hdeg2 : ∀ uv : F × F, (mk2 uv).Monic ∧ (mk2 uv).natDegree = 2 := by
      intro uv
      have hlt : (Polynomial.C uv.1 * Polynomial.X + Polynomial.C uv.2).natDegree < 2 := by
        apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        simp only [max_lt_iff, Polynomial.natDegree_C, Nat.ofNat_pos, and_true]
        have h1 := Polynomial.natDegree_C_mul_X_pow_le uv.1 1
        rw [pow_one] at h1
        omega
      refine ⟨?_, ?_⟩
      · simpa only [mk2, add_assoc] using Polynomial.monic_X_pow_add
          (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt))
      · simp only [mk2, add_assoc]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rwa [Polynomial.natDegree_X_pow]), Polynomial.natDegree_X_pow]
    have hbij : (∑ p ∈ M, kloostWt a p) =
        ∑ uv ∈ dom, traceSign ((1 + a * uv.2⁻¹) * uv.1) := by
      symm
      apply Finset.sum_bij (fun uv _ => mk2 uv)
      · intro uv huv
        have hv : uv.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp huv).2).1
        rw [hM]
        refine ⟨(hdeg2 uv).1, (hdeg2 uv).2, ?_⟩
        simp [mk2, hv]
      · intro uv₁ _ uv₂ _ h
        have h0 : uv₁.2 = uv₂.2 := by simpa [mk2] using congrArg (fun p => p.coeff 0) h
        have h1 : uv₁.1 = uv₂.1 := by simpa [mk2] using congrArg (fun p => p.coeff 1) h
        exact Prod.ext h1 h0
      · intro p hp
        obtain ⟨hm, hd, hc0⟩ := (hM p).mp hp
        refine ⟨(p.coeff 1, p.coeff 0),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩⟩,
          ?_⟩
        ext k
        rcases k with _ | _ | _ | k
        · simp [mk2]
        · simp [mk2]
        · have h2 : p.coeff 2 = 1 := by simpa only [hd] using hm.coeff_natDegree
          simp [mk2, h2]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hdeg2 _).2]; omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro uv _
        unfold kloostWt leadNext invNext
        rw [(hdeg2 uv).2]
        have hc1 : (mk2 uv).coeff 1 = uv.1 := by simp [mk2]
        have hc0 : (mk2 uv).coeff 0 = uv.2 := by simp [mk2]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.add_one_sub_one, hc1, hc0]
        congr 1
        ring
    rw [hbij, Finset.sum_product, Finset.sum_comm]
    have hinner : ∀ v ∈ Finset.univ.erase (0 : F),
        (∑ u : F, traceSign ((1 + a * v⁻¹) * u)) =
          if v = a then (Fintype.card F : ℤ) else 0 := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      rw [sum_traceSign_mul]
      have hiff : 1 + a * v⁻¹ = 0 ↔ v = a := by
        rw [add_eq_zero_iff_eq_char2]
        constructor
        · intro h
          have hv1 := congrArg (· * v) h
          rw [one_mul, mul_assoc, inv_mul_cancel₀ hv0, mul_one] at hv1
          exact hv1
        · rintro rfl
          rw [mul_inv_cancel₀ ha]
      by_cases hva : v = a
      · rw [if_pos (hiff.mpr hva), if_pos hva]
      · rw [if_neg (mt hiff.mp hva), if_neg hva]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
      if_pos (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.reduceEqDiff]
    let dom := (Finset.univ.filter (fun c : Fin (n + 2) → F => c 0 ≠ 0)) ×ˢ (Finset.univ : Finset F)
    let mkd : ((Fin (n + 2) → F) × F) → Polynomial F := fun cu =>
      Polynomial.X ^ (n + 3) + Polynomial.C cu.2 * Polynomial.X ^ (n + 2) +
        ∑ i : Fin (n + 2), Polynomial.C (cu.1 i) * Polynomial.X ^ (i : ℕ)
    have htail : ∀ c : Fin (n + 2) → F,
        (∑ i : Fin (n + 2), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree < n + 2 := by
      intro c
      by_cases h0 : (∑ i : Fin (n + 2), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
        rw [Finset.fold_max_lt]
        exact ⟨by omega,
          fun i _ => lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) i.isLt⟩
    have hcoeff_lt : ∀ (cu : (Fin (n + 2) → F) × F) (j : Fin (n + 2)),
        (mkd cu).coeff (j : ℕ) = cu.1 j := by
      intro cu j
      have hj1 : (j : ℕ) ≠ n + 3 := by omega
      have hj2 : (j : ℕ) ≠ n + 2 := by omega
      simp only [mkd, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        if_neg hj1, if_neg hj2, mul_zero, add_zero, zero_add, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [if_neg (Fin.val_ne_of_ne hij.symm), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hcoeff_top : ∀ cu : (Fin (n + 2) → F) × F, (mkd cu).coeff (n + 2) = cu.2 := by
      intro cu
      simp only [mkd, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        if_neg (by omega : n + 2 ≠ n + 3), ↓reduceIte, mul_one, zero_add]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (htail cu.1), add_zero]
    have hdegd : ∀ cu : (Fin (n + 2) → F) × F, (mkd cu).Monic ∧ (mkd cu).natDegree = n + 3 := by
      intro cu
      have hlow : (Polynomial.C cu.2 * Polynomial.X ^ (n + 2) +
          ∑ i : Fin (n + 2), Polynomial.C (cu.1 i) * Polynomial.X ^ (i : ℕ)).natDegree < n + 3 := by
        apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        rw [max_lt_iff]
        exact ⟨lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega),
          lt_trans (htail cu.1) (by omega)⟩
      refine ⟨?_, ?_⟩
      · simpa only [mkd, add_assoc] using Polynomial.monic_X_pow_add
          (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlow))
      · simp only [mkd, add_assoc]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rwa [Polynomial.natDegree_X_pow]), Polynomial.natDegree_X_pow]
    have hbij : (∑ p ∈ M, kloostWt a p) = ∑ cu ∈ dom,
        traceSign cu.2 * traceSign (a * (cu.1 ⟨1, by omega⟩ * (cu.1 0)⁻¹)) := by
      symm
      apply Finset.sum_bij (fun cu _ => mkd cu)
      · intro cu hcu
        have hc0 : cu.1 0 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hcu).1).2
        rw [hM]
        refine ⟨(hdegd cu).1, (hdegd cu).2, ?_⟩
        have := hcoeff_lt cu 0
        simpa using this.symm ▸ hc0
      · intro cu₁ _ cu₂ _ h
        have h1 : cu₁.1 = cu₂.1 := by
          ext j
          rw [← hcoeff_lt cu₁ j, ← hcoeff_lt cu₂ j, h]
        have h2 : cu₁.2 = cu₂.2 := by
          rw [← hcoeff_top cu₁, ← hcoeff_top cu₂, h]
        exact Prod.ext h1 h2
      · intro p hp
        obtain ⟨hm, hd, hc0⟩ := (hM p).mp hp
        let cu : (Fin (n + 2) → F) × F := (fun j => p.coeff (j : ℕ), p.coeff (n + 2))
        refine ⟨cu, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩,
          Finset.mem_univ _⟩, ?_⟩
        ext k
        by_cases hk : k < n + 2
        · exact hcoeff_lt cu ⟨k, hk⟩
        · by_cases hk2 : k = n + 2
          · subst hk2; exact hcoeff_top cu
          · by_cases hk3 : k = n + 3
            · subst hk3
              have h1 : (mkd cu).coeff (n + 3) = 1 := by
                rw [← (hdegd cu).2]; exact (hdegd cu).1.coeff_natDegree
              have h2 : p.coeff (n + 3) = 1 := by
                rw [← hd]; exact hm.coeff_natDegree
              rw [h1, h2]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hdegd cu).2]; omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro cu _
        unfold kloostWt leadNext invNext
        rw [(hdegd cu).2, if_neg (by omega), show n + 3 - 1 = n + 2 by omega, hcoeff_top cu]
        have hc1 : (mkd cu).coeff 1 = cu.1 ⟨1, by omega⟩ := hcoeff_lt cu ⟨1, by omega⟩
        have hc0 : (mkd cu).coeff 0 = cu.1 0 := hcoeff_lt cu 0
        rw [hc1, hc0, traceSign_add]
    rw [hbij, Finset.sum_product]
    apply Finset.sum_eq_zero
    intro c _
    dsimp only
    rw [← Finset.sum_mul, sum_traceSign_eq_zero, zero_mul]

private lemma monic_unique_factorization {F : Type*} [Field F]
    (P : Finset (Polynomial F)) (N : ℕ)
    (hP : ∀ p : Polynomial F, p ∈ P ↔
      p.Monic ∧ Irreducible p ∧ p.natDegree ≤ N ∧ p.coeff 0 ≠ 0) :
    (∀ f : Polynomial F, f.Monic → f.natDegree ≤ N → f.coeff 0 ≠ 0 →
      ∃ e : Polynomial F → ℕ, (∀ p, p ∉ P → e p = 0) ∧ (∀ p ∈ P, e p ≤ N) ∧
        f = ∏ p ∈ P, p ^ e p) ∧
    (∀ e₁ e₂ : Polynomial F → ℕ,
      ∏ p ∈ P, p ^ e₁ p = ∏ p ∈ P, p ^ e₂ p → ∀ p ∈ P, e₁ p = e₂ p) := by
  constructor
  · intro f hf hdeg hf0
    suffices hgen : ∀ d : ℕ, d ≤ N → ∀ g : Polynomial F, g.Monic → g.natDegree = d →
        g.coeff 0 ≠ 0 → ∃ e : Polynomial F → ℕ, (∀ p, p ∉ P → e p = 0) ∧
          (∑ p ∈ P, e p * p.natDegree = d) ∧ g = ∏ p ∈ P, p ^ e p by
      obtain ⟨e, he0, hsum, hprod⟩ := hgen f.natDegree hdeg f hf rfl hf0
      refine ⟨e, he0, fun p hp => ?_, hprod⟩
      have hp1 : 1 ≤ p.natDegree := ((hP p).mp hp).2.1.natDegree_pos
      have hle : e p * p.natDegree ≤ ∑ q ∈ P, e q * q.natDegree :=
        Finset.single_le_sum (f := fun q => e q * q.natDegree) (fun _ _ => Nat.zero_le _) hp
      have : e p * 1 ≤ e p * p.natDegree := Nat.mul_le_mul_left (e p) hp1
      omega
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hdN g hg hgd hg0
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨fun _ => 0, fun _ _ => rfl, by simp, ?_⟩
        simp [Polynomial.eq_one_of_monic_natDegree_zero hg hgd]
      · have hnu : ¬ IsUnit g := by
          rw [Polynomial.isUnit_iff_degree_eq_zero]
          intro h0
          exact hd0 (hgd ▸ Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
        obtain ⟨q₀, hq0_irr, q₁, hgfac⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg.ne_zero
        have hlc : q₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0_irr.ne_zero
        let q : Polynomial F := Polynomial.C q₀.leadingCoeff⁻¹ * q₀
        let r : Polynomial F := Polynomial.C q₀.leadingCoeff * q₁
        have hgr : g = q * r := by
          simp only [q, r]
          calc g = q₀ * q₁ := hgfac
            _ = Polynomial.C (q₀.leadingCoeff⁻¹ * q₀.leadingCoeff) * (q₀ * q₁) := by
              rw [inv_mul_cancel₀ hlc, map_one, one_mul]
            _ = (Polynomial.C q₀.leadingCoeff⁻¹ * q₀) *
                (Polynomial.C q₀.leadingCoeff * q₁) := by rw [map_mul]; ring
        have hq_mon : q.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ hlc]
        have hq_irr : Irreducible q := by
          have hu : IsUnit (Polynomial.C q₀.leadingCoeff⁻¹) :=
            IsUnit.map Polynomial.C (Ne.isUnit (inv_ne_zero hlc))
          exact (irreducible_isUnit_mul hu).mpr hq0_irr
        have hr_mon : r.Monic := by
          rw [Polynomial.Monic]
          have h1 : (q * r).leadingCoeff = 1 := hgr ▸ hg.leadingCoeff
          rw [Polynomial.leadingCoeff_mul, hq_mon.leadingCoeff, one_mul] at h1
          exact h1
        have hdeg_add : q.natDegree + r.natDegree = d := by
          rw [← hq_mon.natDegree_mul hr_mon, ← hgr, hgd]
        have hq_pos : 0 < q.natDegree := hq_irr.natDegree_pos
        have hqr0 : q.coeff 0 * r.coeff 0 ≠ 0 := by
          rw [← Polynomial.mul_coeff_zero, ← hgr]; exact hg0
        have hq_mem : q ∈ P :=
          (hP q).mpr ⟨hq_mon, hq_irr, by omega, left_ne_zero_of_mul hqr0⟩
        obtain ⟨e, he0, hsum, hrp⟩ :=
          ih r.natDegree (by omega) (by omega) r hr_mon rfl (right_ne_zero_of_mul hqr0)
        let _ : DecidableEq (Polynomial F) := Classical.typeDecidableEq _
        refine ⟨fun p => if p = q then e p + 1 else e p, ?_, ?_, ?_⟩
        · intro p hp
          dsimp only; rw [if_neg (fun h : p = q => hp (h.symm ▸ hq_mem))]
          exact he0 p hp
        · have : ∑ p ∈ P, (if p = q then e p + 1 else e p) * p.natDegree =
              (∑ p ∈ P, e p * p.natDegree) + q.natDegree := by
            rw [← Finset.add_sum_erase _ _ hq_mem, if_pos rfl, add_mul, one_mul]
            symm
            rw [← Finset.add_sum_erase _ _ hq_mem]
            have hsame : ∑ p ∈ P.erase q, e p * p.natDegree =
                ∑ p ∈ P.erase q, (if p = q then e p + 1 else e p) * p.natDegree :=
              Finset.sum_congr rfl (fun p hp => by rw [if_neg (Finset.mem_erase.mp hp).1])
            rw [hsame]
            ring
          rw [this, hsum]
          omega
        · rw [hgr, hrp, ← Finset.mul_prod_erase P
            (fun p => p ^ (if p = q then e p + 1 else e p)) hq_mem, if_pos rfl, pow_succ']
          rw [← Finset.mul_prod_erase _ (fun p => p ^ e p) hq_mem]
          have hsame : ∏ p ∈ P.erase q, p ^ e p =
              ∏ p ∈ P.erase q, p ^ (if p = q then e p + 1 else e p) :=
            Finset.prod_congr rfl (fun p hp => by rw [if_neg (Finset.mem_erase.mp hp).1])
          rw [hsame]
          ring
  · intro e₁ e₂
    suffices hind : ∀ K : ℕ, ∀ f₁ f₂ : Polynomial F → ℕ, ∑ p ∈ P, f₁ p = K →
        ∏ p ∈ P, p ^ f₁ p = ∏ p ∈ P, p ^ f₂ p → ∀ p ∈ P, f₁ p = f₂ p by
      exact hind (∑ p ∈ P, e₁ p) e₁ e₂ rfl
    intro K
    induction K with
    | zero =>
      intro f₁ f₂ hsum hprod p hp
      have hf1_0 : ∀ q ∈ P, f₁ q = 0 := Finset.sum_eq_zero_iff.mp hsum
      have h1 : (∏ q ∈ P, q ^ f₂ q) = 1 := by
        rw [← hprod]
        exact Finset.prod_eq_one (fun q hq => by rw [hf1_0 q hq, pow_zero])
      have hdeg0 : ∑ q ∈ P, f₂ q * q.natDegree = 0 := by
        have hmon : ∀ q ∈ P, (q ^ f₂ q).Monic := fun q hq => ((hP q).mp hq).1.pow (f₂ q)
        have hnd := Polynomial.natDegree_prod_of_monic (s := P) (f := fun q => q ^ f₂ q) hmon
        rw [h1, Polynomial.natDegree_one] at hnd
        simpa [Polynomial.natDegree_pow] using hnd.symm
      have hf2_0 := (Finset.sum_eq_zero_iff.mp hdeg0) p hp
      have hp_pos : 0 < p.natDegree := ((hP p).mp hp).2.1.natDegree_pos
      have : f₂ p = 0 := (mul_eq_zero.mp hf2_0).resolve_right hp_pos.ne'
      rw [hf1_0 p hp, this]
    | succ M ih =>
      intro f₁ f₂ hsum hprod
      have hex : ∃ q ∈ P, 0 < f₁ q := by
        by_contra hno
        have hall : ∀ q ∈ P, f₁ q = 0 := fun q hq =>
          Nat.eq_zero_of_not_pos (fun hp => hno ⟨q, hq, hp⟩)
        rw [Finset.sum_eq_zero hall] at hsum
        exact Nat.succ_ne_zero M hsum.symm
      obtain ⟨q, hqP, hqf1⟩ := hex
      have hq_mon := ((hP q).mp hqP).1
      have hq_irr := ((hP q).mp hqP).2.1
      have hqdvd : q ∣ ∏ p ∈ P, p ^ f₂ p := by
        let _ : DecidableEq (Polynomial F) := Classical.typeDecidableEq _
        rw [← hprod, ← Finset.mul_prod_erase P (fun p => p ^ f₁ p) hqP]
        exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
      obtain ⟨q', hq'P, hqdvd'⟩ := (Prime.dvd_finsetProd_iff hq_irr.prime _).mp hqdvd
      have hqf2 : 0 < f₂ q' := by
        rcases Nat.eq_zero_or_pos (f₂ q') with h0 | hpos
        · rw [h0, pow_zero] at hqdvd'
          exact absurd (isUnit_of_dvd_one hqdvd') hq_irr.not_isUnit
        · exact hpos
      have hq_dvd_q' : q ∣ q' := hq_irr.prime.dvd_of_dvd_pow hqdvd'
      have hqq' : q = q' := by
        have hq'_mon := ((hP q').mp hq'P).1
        have hq'_irr := ((hP q').mp hq'P).2.1
        obtain ⟨u, hu⟩ := (hq'_irr.dvd_iff.mp hq_dvd_q').resolve_left hq_irr.not_isUnit
        have hdeg_u : (u : Polynomial F).natDegree = 0 :=
          Polynomial.natDegree_eq_of_degree_eq_some
            (Polynomial.isUnit_iff_degree_eq_zero.mp u.isUnit)
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg_u
        rw [← hc] at hu
        have hlc : c = 1 := by
          have := congrArg Polynomial.leadingCoeff hu
          rw [hq_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hq'_mon.leadingCoeff,
            Polynomial.leadingCoeff_C, one_mul] at this
          exact this
        rw [hlc, map_one, mul_one] at hu
        exact hu.symm
      subst hqq'
      let _ : DecidableEq (Polynomial F) := Classical.typeDecidableEq _
      let g₁ : Polynomial F → ℕ := fun p => if p = q then f₁ p - 1 else f₁ p
      let g₂ : Polynomial F → ℕ := fun p => if p = q then f₂ p - 1 else f₂ p
      have hfactor : ∀ (f g : Polynomial F → ℕ), 0 < f q →
          (∀ p, g p = if p = q then f p - 1 else f p) →
          ∏ p ∈ P, p ^ f p = q * ∏ p ∈ P, p ^ g p := by
        intro f g hpos hdef
        rw [← Finset.mul_prod_erase P (fun p => p ^ f p) hqP,
          ← Finset.mul_prod_erase P (fun p => p ^ g p) hqP, hdef q, if_pos rfl]
        have hsame : ∏ p ∈ P.erase q, p ^ f p = ∏ p ∈ P.erase q, p ^ g p :=
          Finset.prod_congr rfl (fun p hp => by rw [hdef p, if_neg (Finset.mem_erase.mp hp).1])
        have hpow : q ^ f q = q * q ^ (f q - 1) := by
          cases hfq : f q with
          | zero => omega
          | succ t => simp [pow_succ']
        rw [hpow, hsame]
        ring
      have hgprod : ∏ p ∈ P, p ^ g₁ p = ∏ p ∈ P, p ^ g₂ p := by
        apply mul_left_cancel₀ hq_mon.ne_zero
        rw [← hfactor f₁ g₁ hqf1 (fun _ => rfl), ← hfactor f₂ g₂ hqf2 (fun _ => rfl), hprod]
      have hgsum : ∑ p ∈ P, g₁ p = M := by
        rw [← Finset.add_sum_erase _ _ hqP] at hsum ⊢
        simp only [g₁, ↓reduceIte]
        have hsame : ∑ p ∈ P.erase q, (if p = q then f₁ p - 1 else f₁ p) =
            ∑ p ∈ P.erase q, f₁ p :=
          Finset.sum_congr rfl (fun p hp => if_neg (Finset.mem_erase.mp hp).1)
        rw [hsame]
        omega
      have heq := ih g₁ g₂ hgsum hgprod
      intro p hp
      have hp_eq := heq p hp
      simp only [g₁, g₂] at hp_eq
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte] at hp_eq
        omega
      · simpa only [if_neg hpq] using hp_eq

private lemma truncated_euler_log_deriv {ι : Type*} (P : Finset ι)
    (deg : ι → ℕ) (w : ι → ℤ) (N : ℕ) (A : Polynomial ℤ)
    (hdeg_pos : ∀ p ∈ P, 1 ≤ deg p)
    (heuler : ∀ d ≤ N, A.coeff d =
      (∏ p ∈ P, ∑ e ∈ Finset.range (N + 1),
        Polynomial.C (w p ^ e) * Polynomial.X ^ (e * deg p)).coeff d) :
    ∀ r : ℕ, 1 ≤ r → r ≤ N →
      A.derivative.coeff (r - 1) =
        (A * ∑ k ∈ Finset.Icc 1 N,
          Polynomial.C (∑ p ∈ P.filter (fun p => deg p ∣ k),
            (deg p : ℤ) * w p ^ (k / deg p)) * Polynomial.X ^ (k - 1)).coeff (r - 1) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  let modEq : ℕ → Polynomial ℤ → Polynomial ℤ → Prop :=
    fun M U V => ∀ j < M, U.coeff j = V.coeff j
  have hmod_refl : ∀ M U, modEq M U U := fun _ _ _ _ => rfl
  have hmod_symm : ∀ M U V, modEq M U V → modEq M V U := fun _ _ _ h j hj => (h j hj).symm
  have hmod_trans : ∀ M U V W, modEq M U V → modEq M V W → modEq M U W :=
    fun _ _ _ _ h1 h2 j hj => (h1 j hj).trans (h2 j hj)
  have hmod_mono : ∀ {M₁ M₂} U V, M₁ ≤ M₂ → modEq M₂ U V → modEq M₁ U V :=
    fun _ _ hle h j hj => h j (lt_of_lt_of_le hj hle)
  have hmod_mul : ∀ M U₁ U₂ V₁ V₂, modEq M U₁ U₂ → modEq M V₁ V₂ →
      modEq M (U₁ * V₁) (U₂ * V₂) := by
    intro M U₁ U₂ V₁ V₂ hU hV j hj
    simp only [Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    have hab' : a + b = j := Finset.mem_antidiagonal.mp hab
    rw [hU a (by omega), hV b (by omega)]
  have hmod_sum : ∀ (M : ℕ) (S : Finset ι) (f g : ι → Polynomial ℤ),
      (∀ p ∈ S, modEq M (f p) (g p)) → modEq M (∑ p ∈ S, f p) (∑ p ∈ S, g p) := by
    intro M S f g h j hj
    simp only [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl (fun p hp => h p hp j hj)
  have hmod_prod : ∀ (M : ℕ) (S : Finset ι) (f g : ι → Polynomial ℤ),
      (∀ p ∈ S, modEq M (f p) (g p)) → modEq M (∏ p ∈ S, f p) (∏ p ∈ S, g p) := by
    intro M S f g
    induction S using Finset.induction_on with
    | empty => intro _; exact hmod_refl M 1
    | insert p S hp ih =>
      intro h
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      exact hmod_mul M _ _ _ _ (h p (Finset.mem_insert_self p S))
        (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))
  have hmod_deriv : ∀ U V, modEq (N + 1) U V → modEq N U.derivative V.derivative := by
    intro U V h j hj
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, h (j + 1) (by omega)]
  let B : ι → Polynomial ℤ := fun p => 1 - Polynomial.C (w p) * Polynomial.X ^ deg p
  let E : ι → Polynomial ℤ := fun p =>
    ∑ e ∈ Finset.range (N + 1), Polynomial.C (w p ^ e) * Polynomial.X ^ (e * deg p)
  have hBE : ∀ p ∈ P, modEq (N + 1) (B p * E p) 1 := by
    intro p hp
    have htel : B p * E p =
        1 - Polynomial.C (w p ^ (N + 1)) * Polynomial.X ^ ((N + 1) * deg p) := by
      simp only [B, E]
      clear heuler hmod_deriv
      induction N with
      | zero => simp [sub_eq_add_neg]
      | succ m ih =>
        rw [Finset.sum_range_succ (n := m + 1), mul_add, ih]
        have hmul_term : (1 - Polynomial.C (w p) * Polynomial.X ^ deg p) *
            (Polynomial.C (w p ^ (m + 1)) * Polynomial.X ^ ((m + 1) * deg p)) =
            Polynomial.C (w p ^ (m + 1)) * Polynomial.X ^ ((m + 1) * deg p) -
              Polynomial.C (w p ^ (m + 1 + 1)) * Polynomial.X ^ ((m + 1 + 1) * deg p) := by
          rw [sub_mul, one_mul, show w p ^ (m + 1 + 1) = w p * w p ^ (m + 1) from pow_succ' _ _,
            Polynomial.C_mul, show (m + 1 + 1) * deg p = deg p + (m + 1) * deg p by ring,
            pow_add Polynomial.X]
          ring
        rw [hmul_term]
        ring
    intro j hj
    rw [htel, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg (by have := hdeg_pos p hp; nlinarith), mul_zero, sub_zero]
  let Eprod := ∏ p ∈ P, E p
  let Bprod := ∏ p ∈ P, B p
  have hAE : modEq (N + 1) A Eprod := fun j hj => heuler j (by omega)
  have hBE_all : modEq (N + 1) (Bprod * Eprod) 1 := by
    rw [← Finset.prod_mul_distrib]
    have h1 := hmod_prod (N + 1) P (fun p => B p * E p) (fun _ => 1) hBE
    simpa using h1
  have hAB : modEq (N + 1) (A * Bprod) 1 :=
    hmod_trans (N + 1) _ (Eprod * Bprod) 1
      (hmod_mul (N + 1) A Eprod Bprod Bprod hAE (hmod_refl _ _))
      (by rw [mul_comm]; exact hBE_all)
  have hder : modEq N (A.derivative * Bprod + A * Bprod.derivative) 0 := by
    have h := hmod_deriv (A * Bprod) 1 hAB
    rwa [Polynomial.derivative_mul, Polynomial.derivative_one] at h
  have hBder : Bprod.derivative = ∑ p ∈ P,
      (-(Polynomial.C ((deg p : ℤ) * w p) * Polynomial.X ^ (deg p - 1))) *
        ∏ q ∈ P.erase p, B q := by
    rw [Polynomial.derivative_prod_finset]
    apply Finset.sum_congr rfl
    intro p hp
    have hdp := hdeg_pos p hp
    have hdB : (B p).derivative =
        -(Polynomial.C ((deg p : ℤ) * w p) * Polynomial.X ^ (deg p - 1)) := by
      simp only [B, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, zero_sub, Polynomial.C_mul,
        Polynomial.C_eq_natCast]
      ring
    rw [hdB, mul_comm]
  have hcancel : modEq N A.derivative
      (A * ∑ p ∈ P, Polynomial.C ((deg p : ℤ) * w p) * Polynomial.X ^ (deg p - 1) * E p) := by
    have hmulE := hmod_mul N _ _ Eprod Eprod hder (hmod_refl N Eprod)
    rw [zero_mul, add_mul, mul_assoc A.derivative,
      mul_assoc A Bprod.derivative Eprod] at hmulE
    have hterm1 : modEq N (A.derivative * (Bprod * Eprod)) A.derivative := by
      simpa using hmod_mul N A.derivative A.derivative (Bprod * Eprod) 1 (hmod_refl _ _)
        (hmod_mono _ _ (Nat.le_succ N) hBE_all)
    have hterm2 : modEq N (Bprod.derivative * Eprod)
        (-(∑ p ∈ P, Polynomial.C ((deg p : ℤ) * w p) * Polynomial.X ^ (deg p - 1) * E p)) := by
      rw [hBder, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply hmod_sum
      intro p hp
      have heq_E : Eprod = E p * ∏ q ∈ P.erase p, E q :=
        (Finset.mul_prod_erase P E hp).symm
      rw [heq_E]
      have hre : -(Polynomial.C ((deg p : ℤ) * w p) * Polynomial.X ^ (deg p - 1)) *
            (∏ q ∈ P.erase p, B q) * (E p * ∏ q ∈ P.erase p, E q) =
          (-(Polynomial.C ((deg p : ℤ) * w p) * Polynomial.X ^ (deg p - 1) * E p)) *
            ∏ q ∈ P.erase p, (B q * E q) := by
        rw [Finset.prod_mul_distrib]
        ring
      rw [hre]
      have hsub1 : modEq N (∏ q ∈ P.erase p, (B q * E q)) 1 := by
        have h1 := hmod_prod N (P.erase p) (fun q => B q * E q) (fun _ => 1)
          (fun q hq => hmod_mono _ _ (Nat.le_succ N) (hBE q (Finset.mem_erase.mp hq).2))
        simpa using h1
      have h2 := hmod_mul N _ _ _ 1
        (hmod_refl N (-(Polynomial.C ((deg p : ℤ) * w p) * Polynomial.X ^ (deg p - 1) * E p)))
        hsub1
      rw [mul_one] at h2
      exact h2
    intro j hj
    have h0 := hmulE j hj
    rw [Polynomial.coeff_add, hterm1 j hj,
      hmod_mul N A A _ _ (hmod_refl _ _) hterm2 j hj, mul_neg, Polynomial.coeff_neg,
      Polynomial.coeff_zero] at h0
    linarith
  have hS_eq : modEq N
      (∑ p ∈ P, Polynomial.C ((deg p : ℤ) * w p) * Polynomial.X ^ (deg p - 1) * E p)
      (∑ k ∈ Finset.Icc 1 N,
        Polynomial.C (∑ p ∈ P.filter (fun p => deg p ∣ k),
          (deg p : ℤ) * w p ^ (k / deg p)) * Polynomial.X ^ (k - 1)) := by
    intro j hj
    have hrhs : (∑ k ∈ Finset.Icc 1 N,
        Polynomial.C (∑ p ∈ P.filter (fun p => deg p ∣ k),
          (deg p : ℤ) * w p ^ (k / deg p)) * Polynomial.X ^ (k - 1)).coeff j =
        ∑ p ∈ P.filter (fun p => deg p ∣ j + 1), (deg p : ℤ) * w p ^ ((j + 1) / deg p) := by
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single (j + 1)]
      · simp
      · intro k hk hne
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [if_neg (by omega), mul_zero]
      · intro hni
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hni
    rw [hrhs, Polynomial.finsetSum_coeff, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hdp := hdeg_pos p hp
    simp only [E, Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ e : ℕ, (Polynomial.C ((deg p : ℤ) * w p) * Polynomial.X ^ (deg p - 1) *
        (Polynomial.C (w p ^ e) * Polynomial.X ^ (e * deg p))).coeff j =
        if (e + 1) * deg p - 1 = j then (deg p : ℤ) * w p ^ (e + 1) else 0 := by
      intro e
      have hre : Polynomial.C ((deg p : ℤ) * w p) * Polynomial.X ^ (deg p - 1) *
          (Polynomial.C (w p ^ e) * Polynomial.X ^ (e * deg p)) =
          Polynomial.C ((deg p : ℤ) * w p ^ (e + 1)) *
            Polynomial.X ^ ((e + 1) * deg p - 1) := by
        have hdp : 1 ≤ deg p := hdeg_pos p hp
        have hexp : deg p - 1 + e * deg p = (e + 1) * deg p - 1 := by
          rw [add_mul, one_mul]; omega
        have hw_e : (deg p : ℤ) * w p ^ (e + 1) = (deg p : ℤ) * w p * w p ^ e := by
          rw [pow_succ', ← mul_assoc]
        rw [← hexp, pow_add Polynomial.X, hw_e, Polynomial.C_mul (a := (deg p : ℤ) * w p)]
        ring
      rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      exact if_congr eq_comm rfl rfl
    simp_rw [hterm]
    by_cases hdvd : deg p ∣ j + 1
    · rw [if_pos hdvd]
      obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hq
        · exact hpos
      have hq_le : q - 1 < N + 1 := by
        have : 1 * q ≤ deg p * q := Nat.mul_le_mul_right q hdp
        omega
      rw [Finset.sum_eq_single (q - 1)]
      · have hq1 : q - 1 + 1 = q := by omega
        have hdiv : (j + 1) / deg p = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
        rw [hq1, hdiv, if_pos (by rw [mul_comm, ← hq]; omega)]
      · intro e _ hne
        have hne_mul : (e + 1) * deg p ≠ q * deg p :=
          fun heq => (by omega : e + 1 ≠ q) (Nat.eq_of_mul_eq_mul_right (by omega) heq)
        rw [if_neg]
        intro heq
        apply hne_mul
        have hpos1 : 1 ≤ (e + 1) * deg p := Nat.mul_pos (Nat.succ_pos e) hdp
        rw [mul_comm q, ← hq]
        omega
      · intro hni
        exact absurd (Finset.mem_range.mpr hq_le) hni
    · rw [if_neg hdvd]
      apply Finset.sum_eq_zero
      intro e _
      rw [if_neg]
      intro heq
      apply hdvd
      refine ⟨e + 1, ?_⟩
      have hpos1 : 1 ≤ (e + 1) * deg p := Nat.mul_pos (Nat.succ_pos e) hdp
      rw [mul_comm]
      omega
  intro r hr1 hrN
  exact (hmod_trans N _ _ _ hcancel (hmod_mul N A A _ _ (hmod_refl _ _) hS_eq)) (r - 1) (by omega)

private lemma prod_X_add_C_coeffs {L : Type*} [Field L] {ι : Type*}
    (s : Finset ι) (g : ι → L) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (g i))).coeff 0 = ∏ i ∈ s, g i ∧
      (s.Nonempty →
        (∏ i ∈ s, (Polynomial.X + Polynomial.C (g i))).coeff (s.card - 1) = ∑ i ∈ s, g i) ∧
      ((∀ i ∈ s, g i ≠ 0) →
        (∏ i ∈ s, (Polynomial.X + Polynomial.C (g i))).coeff 1 =
          (∏ i ∈ s, g i) * ∑ i ∈ s, (g i)⁻¹) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp, fun _ => ?_⟩
    rw [Finset.prod_empty, Finset.sum_empty, mul_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simp)]
  | insert a s ha ih =>
    rcases ih with ⟨ih0, ih_top, ih1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih0, Finset.prod_insert ha]
      simp
    · intro _
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel,
        Finset.sum_insert ha]
      by_cases hse : s.Nonempty
      · have hmon : (∏ i ∈ s, (Polynomial.X + Polynomial.C (g i))).Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (g i))
        have hnd : (∏ i ∈ s, (Polynomial.X + Polynomial.C (g i))).natDegree = s.card := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (g i))]
          simp
        have hpos : 1 ≤ s.card := Finset.Nonempty.card_pos hse
        have hsk : s.card = s.card - 1 + 1 := by omega
        conv_lhs => rw [hsk]
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
          ← hsk, ih_top hse, ← hnd, hmon.coeff_natDegree, mul_one, add_comm]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
        simp
    · intro hnz
      have ha_nz : g a ≠ 0 := hnz a (Finset.mem_insert_self a s)
      have hs_nz : ∀ i ∈ s, g i ≠ 0 := fun i hi => hnz i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, add_mul, Polynomial.coeff_add,
        show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        ih0, ih1 hs_nz, Finset.prod_insert ha, Finset.sum_insert ha, mul_add,
        mul_comm (g a) (∏ i ∈ s, g i), mul_assoc (∏ i ∈ s, g i) (g a) (g a)⁻¹,
        mul_inv_cancel₀ ha_nz, mul_one]
      ring

private lemma kloosterman_trace_formula {F : Type*} [Field F] [Finite F]
    [CharP F 2] (a : F) (P : Finset (Polynomial F)) (N r : ℕ) (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hP : ∀ p : Polynomial F, p ∈ P ↔
      p.Monic ∧ Irreducible p ∧ p.natDegree ≤ N ∧ p.coeff 0 ≠ 0)
    {L : Type*} [Field L] [Fintype L] [Algebra F L] (hfr : Module.finrank F L = r) :
    binaryKloosterman (algebraMap F L a) =
      ∑ p ∈ P.filter (fun p => p.natDegree ∣ r),
        (p.natDegree : ℤ) * kloostWt a p ^ (r / p.natDegree) := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.typeDecidableEq F
  let _ : DecidableEq L := Classical.typeDecidableEq L
  let _ : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap F L) 2 (by norm_num)
  obtain ⟨mF, hmF, hcardF⟩ := card_eq_two_pow_of_charP (K := F)
  let q : ℕ := Fintype.card F
  have hq_eq : q = 2 ^ mF := hcardF
  have hcardL : Fintype.card L = 2 ^ (mF * r) := by
    calc Fintype.card L = Nat.card L := Nat.card_eq_fintype_card.symm
      _ = Nat.card F ^ Module.finrank F L :=
        Module.natCard_eq_pow_finrank
      _ = (2 ^ mF) ^ r := by rw [Nat.card_eq_fintype_card, hcardF, hfr]
      _ = 2 ^ (mF * r) := (pow_mul 2 mF r).symm
  have htr_trans : ∀ (z : L) (y : F),
      (∑ j ∈ Finset.range r, z ^ (q ^ j)) = algebraMap F L y →
      traceSign z = traceSign y := by
    intro z y hrel
    have hbin : binTr (mF * r) z = algebraMap F L (binTr mF y) := by
      have hmap : algebraMap F L (binTr mF y) =
          ∑ i ∈ Finset.range mF, (∑ j ∈ Finset.range r, z ^ (q ^ j)) ^ (2 ^ i) := by
        unfold binTr
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_pow, hrel]
      rw [hmap]
      have hexp : ∑ i ∈ Finset.range mF, (∑ j ∈ Finset.range r, z ^ (q ^ j)) ^ (2 ^ i) =
          ∑ ij ∈ Finset.range mF ×ˢ Finset.range r, z ^ (2 ^ (mF * ij.2 + ij.1)) := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro i _
        rw [sum_pow_two_pow_char2 _]
        apply Finset.sum_congr rfl
        intro j _
        rw [hq_eq, ← pow_mul, ← pow_mul, ← pow_add]
      rw [hexp]
      unfold binTr
      symm
      apply Finset.sum_bij (fun ij _ => mF * ij.2 + ij.1)
      · intro ij hij
        rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
        rw [Finset.mem_range] at hi hj ⊢
        have : mF * ij.2 + mF ≤ mF * r := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left mF hj
        omega
      · intro ij₁ h₁ ij₂ h₂ h
        have hi₁ : ij₁.1 < mF := Finset.mem_range.mp (Finset.mem_product.mp h₁).1
        have hi₂ : ij₂.1 < mF := Finset.mem_range.mp (Finset.mem_product.mp h₂).1
        have hmod : ij₁.1 = ij₂.1 := by
          have := congrArg (· % mF) h
          simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] using this
        have hdiv : ij₁.2 = ij₂.2 := by
          rw [hmod] at h
          exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)
        exact Prod.ext hmod hdiv
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(t % mF, t / mF), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt t (by omega)),
           Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm]))⟩,
          Nat.div_add_mod t mF⟩
      · intro _ _; rfl
    have hiff : binTr (mF * r) z = 0 ↔ binTr mF y = 0 := by
      rw [hbin, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F L)]
    by_cases h : binTr mF y = 0
    · rw [traceSign_eq_of_binTr_zero hcardL (hiff.mpr h), traceSign_eq_of_binTr_zero hcardF h]
    · rw [traceSign_eq_of_binTr_ne_zero hcardL (mt hiff.mp h),
        traceSign_eq_of_binTr_ne_zero hcardF h]
  let Pd := P.filter (fun p => p.natDegree ∣ r)
  let U := Finset.univ.erase (0 : L)
  have hmaps : ∀ x ∈ U, minpoly F x ∈ Pd := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
    have hmon := minpoly.monic hint
    have hirr := minpoly.irreducible hint
    have hc0 := minpoly.coeff_zero_ne_zero hint hx0
    have hdvd : (minpoly F x).natDegree ∣ r := by
      have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F ({x} : Set L)) L
      rw [IntermediateField.adjoin.finrank hint, hfr] at hmul
      exact ⟨_, hmul.symm⟩
    have hle : (minpoly F x).natDegree ≤ N := le_trans (Nat.le_of_dvd hr1 hdvd) hrN
    exact Finset.mem_filter.mpr ⟨(hP _).mpr ⟨hmon, hirr, hle, hc0⟩, hdvd⟩
  have hbk : binaryKloosterman (algebraMap F L a) =
      ∑ x ∈ U, traceSign (x + algebraMap F L a * x⁻¹) := by
    unfold binaryKloosterman
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : L))]
    simp [traceSign_zero, U]
  rw [hbk, ← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp_mon, hp_irr, _, hp0⟩ := (hP p).mp hpP
  let d : ℕ := p.natDegree
  have hd_pos : 1 ≤ d := hp_irr.natDegree_pos
  have hex_root : ∃ x₀ : L, Polynomial.aeval x₀ p = 0 := by
    let _ : Fact (Irreducible p) := ⟨hp_irr⟩
    have hfrE : Module.finrank F (AdjoinRoot p) = d :=
      (AdjoinRoot.powerBasis hp_irr.ne_zero).finrank
    have hdvd' : Module.finrank F (AdjoinRoot p) ∣ Module.finrank F L := by
      rw [hfrE, hfr]; exact hdvd
    obtain ⟨phi⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd'
    refine ⟨phi (AdjoinRoot.root p), ?_⟩
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  obtain ⟨x₀, hx₀⟩ := hex_root
  have hmin_x0 : minpoly F x₀ = p := (minpoly.eq_of_irreducible_of_monic hp_irr hx₀ hp_mon).symm
  have hx0_qd : x₀ ^ (q ^ d) = x₀ := by
    have hint : IsIntegral F x₀ := Algebra.IsIntegral.isIntegral x₀
    let E := IntermediateField.adjoin F ({x₀} : Set L)
    let _ : Fintype E := Fintype.ofFinite E
    have hcardE : Fintype.card E = q ^ d := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E),
        Nat.card_eq_fintype_card, IntermediateField.adjoin.finrank hint, hmin_x0]
    let y₀ : E := ⟨x₀, IntermediateField.mem_adjoin_simple_self F x₀⟩
    have hy : y₀ ^ Fintype.card E = y₀ := FiniteField.pow_card y₀
    rw [hcardE] at hy
    exact congrArg Subtype.val hy
  have hq_inj : ∀ k : ℕ, Function.Injective (fun y : L => y ^ (q ^ k)) := by
    intro k
    have hqk : q ^ k = 2 ^ (mF * k) := by rw [hq_eq, pow_mul]
    rw [hqk]
    induction mF * k with
    | zero => intro u v h; simpa only [pow_zero, pow_one] using h
    | succ t ih =>
      have hfn : (fun y : L => y ^ 2 ^ (t + 1)) =
          (fun y : L => y ^ 2) ∘ (fun y : L => y ^ 2 ^ t) := by
        ext y; simp [pow_succ, pow_mul]
      rw [hfn]
      exact sq_injective_char2.comp ih
  have hconj_inj : Set.InjOn (fun i : ℕ => x₀ ^ (q ^ i)) (Finset.range d) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    have hfix : ∃ s : ℕ, 0 < s ∧ s < d ∧ x₀ ^ (q ^ s) = x₀ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨j - i, by omega, by omega, hq_inj i ?_⟩
        dsimp only
        rw [← pow_mul, ← pow_add, show j - i + i = j by omega]
        exact hij.symm
      · refine ⟨i - j, by omega, by omega, hq_inj j ?_⟩
        dsimp only
        rw [← pow_mul, ← pow_add, show i - j + j = i by omega]
        exact hij
    obtain ⟨s, _, hsd, hxs⟩ := hfix
    have hqs_pos : 1 ≤ q ^ s := Nat.one_le_pow s q (by rw [hq_eq]; exact Nat.one_le_two_pow)
    let fixF : IntermediateField F L :=
      { carrier := {y : L | y ^ (q ^ s) = y}
        add_mem' := fun {u v} hu hv => by
          change (u + v) ^ (q ^ s) = u + v
          rw [show q ^ s = 2 ^ (mF * s) by rw [hq_eq, ← pow_mul], add_pow_two_pow_char2,
            pow_mul, ← hq_eq, hu, hv]
        zero_mem' := zero_pow (by omega)
        mul_mem' := fun {u v} hu hv => by change (u * v) ^ _ = _; rw [mul_pow, hu, hv]
        one_mem' := one_pow _
        inv_mem' := fun {u} hu => by change u⁻¹ ^ _ = _; rw [inv_pow, hu]
        algebraMap_mem' := fun c => by
          change (algebraMap F L c) ^ (q ^ s) = algebraMap F L c
          rw [← map_pow]
          congr 1
          exact FiniteField.pow_card_pow s c }
    have hadj_le : IntermediateField.adjoin F ({x₀} : Set L) ≤ fixF :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxs)
    have hcard_adj : Nat.card (IntermediateField.adjoin F ({x₀} : Set L)) = q ^ d := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
        IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x₀), hmin_x0]
    have hcard_le : q ^ d ≤ Nat.card fixF := by
      rw [← hcard_adj]
      exact Nat.card_mono (Set.toFinite _) hadj_le
    let polyS : Polynomial L := Polynomial.X ^ (q ^ s) - Polynomial.X
    have hpolyS_nz : polyS ≠ 0 := by
      have hdeg : polyS.natDegree = q ^ s := by
        have hq2 : 2 ≤ q := by
          rw [hq_eq]
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ mF := Nat.pow_le_pow_right (by norm_num) hmF
        have hqs2 : 1 < q ^ s := Nat.one_lt_pow (by omega) hq2
        simp only [polyS]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by rwa [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]),
          Polynomial.natDegree_X_pow]
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hfix_le : Nat.card fixF ≤ q ^ s := by
      have hsub : (Finset.univ.filter (fun y : L => y ^ (q ^ s) = y)).val ⊆ polyS.roots := by
        rw [Multiset.subset_iff]
        intro y hy
        rw [Finset.mem_val, Finset.mem_filter] at hy
        rw [Polynomial.mem_roots hpolyS_nz, Polynomial.IsRoot]
        simp [polyS, hy.2]
      have h1 : Nat.card fixF = (Finset.univ.filter (fun y : L => y ^ (q ^ s) = y)).card := by
        change Nat.card {y : L | y ^ (q ^ s) = y} = _
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
        congr 1; ext y; simp
      have h2 : polyS.roots.card ≤ polyS.natDegree := Polynomial.card_roots' polyS
      have h3 : polyS.natDegree ≤ q ^ s := by
        simp only [polyS]
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        simp [Polynomial.natDegree_X, hqs_pos]
      have hcle : (Finset.univ.filter (fun y : L => y ^ (q ^ s) = y)).card ≤ polyS.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
      omega
    have hlt_pow : q ^ s < q ^ d :=
      Nat.pow_lt_pow_right (by rw [hq_eq]; exact Nat.one_lt_two_pow (by omega)) hsd
    omega
  have haeval_conj : ∀ i : ℕ, Polynomial.aeval (x₀ ^ (q ^ i)) p = 0 := by
    intro i
    induction i with
    | zero => simpa using hx₀
    | succ t ih =>
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at ih ⊢
      rw [pow_succ, pow_mul]
      have hfr_p : (∑ k ∈ Finset.range (p.natDegree + 1),
          algebraMap F L (p.coeff k) * (x₀ ^ q ^ t) ^ k) ^ q = 0 := by
        rw [ih, zero_pow (by rw [hq_eq]; exact (Nat.two_pow_pos mF).ne')]
      rw [hq_eq, sum_pow_two_pow_char2 _, ← hq_eq] at hfr_p
      rw [← hfr_p]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow, ← map_pow, FiniteField.pow_card]
      congr 1
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm q k]
  let rootsF := (Finset.range d).image (fun i => x₀ ^ (q ^ i))
  have hroots_card : rootsF.card = d := by
    rw [Finset.card_image_of_injOn hconj_inj, Finset.card_range]
  have hpmap : p.map (algebraMap F L) = ∏ z ∈ rootsF, (Polynomial.X + Polynomial.C z) := by
    let Q : Polynomial L := ∏ z ∈ rootsF, (Polynomial.X - Polynomial.C z)
    have hQeq : Q = ∏ z ∈ rootsF, (Polynomial.X + Polynomial.C z) :=
      Finset.prod_congr rfl (fun z _ => sub_eq_add_char2 _ _)
    have hdvdQ : Q ∣ p.map (algebraMap F L) := by
      apply Finset.prod_dvd_of_coprime
      · intro z₁ _ z₂ _ hne
        exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne
      · intro z hz
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact haeval_conj i
    have hpm_mon : (p.map (algebraMap F L)).Monic := hp_mon.map _
    have hQ_mon : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)
    have hpm_deg : (p.map (algebraMap F L)).natDegree = d := hp_mon.natDegree_map _
    have hQ_deg : Q.natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)]
      simp [hroots_card]
    obtain ⟨R, hR⟩ := hdvdQ
    have hR_nz : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hpm_mon.ne_zero)
    have hR_deg : R.natDegree = 0 := by
      have := Polynomial.natDegree_mul hQ_mon.ne_zero hR_nz
      rw [← hR, hpm_deg, hQ_deg] at this
      omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hR_deg
    rw [← hc] at hR
    have hc1 : c = 1 := by
      have := congrArg Polynomial.leadingCoeff hR
      rw [hpm_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_mon.leadingCoeff,
        Polynomial.leadingCoeff_C, one_mul] at this
      exact this.symm
    rw [hc1, map_one, mul_one, hQeq] at hR
    exact hR
  have hroots_nz : ∀ z ∈ rootsF, z ≠ 0 := by
    intro z hz h0
    have hae : Polynomial.aeval z p = 0 := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact haeval_conj i
    rw [h0, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F L)] at hae
    exact hp0 hae
  have hfib_eq : U.filter (fun x => minpoly F x = p) = rootsF := by
    ext x
    simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨_, hmp⟩
      have hev : (p.map (algebraMap F L)).eval x = 0 := by
        rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← hmp, minpoly.aeval]
      rw [hpmap, Polynomial.eval_prod] at hev
      obtain ⟨z, hz, hzx⟩ := Finset.prod_eq_zero_iff.mp hev
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hzx
      rwa [eq_of_add_eq_zero_char2 hzx]
    · intro hz
      refine ⟨hroots_nz x hz, ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact (minpoly.eq_of_irreducible_of_monic hp_irr (haeval_conj i) hp_mon).symm
  obtain ⟨hc0_eq, hctop_eq, hc1_eq⟩ := prod_X_add_C_coeffs (Finset.range d) (fun i => x₀ ^ (q ^ i))
  have hprod_rw : ∏ z ∈ rootsF, (Polynomial.X + Polynomial.C z) =
      ∏ i ∈ Finset.range d, (Polynomial.X + Polynomial.C (x₀ ^ (q ^ i))) :=
    Finset.prod_image hconj_inj
  rw [hprod_rw] at hpmap
  have hsum_d : (∑ i ∈ Finset.range d, x₀ ^ (q ^ i)) = algebraMap F L (leadNext p) := by
    unfold leadNext
    change _ = algebraMap F L (if d = 0 then 0 else p.coeff (d - 1))
    rw [if_neg (by omega), ← Polynomial.coeff_map, hpmap,
      ← hctop_eq (Finset.nonempty_range_iff.mpr (by omega)), Finset.card_range]
  have hinv_d : (∑ i ∈ Finset.range d, (x₀ ^ (q ^ i))⁻¹) = algebraMap F L (invNext p) := by
    have h0' : algebraMap F L (p.coeff 0) = ∏ i ∈ Finset.range d, x₀ ^ (q ^ i) := by
      rw [← Polynomial.coeff_map, hpmap, hc0_eq]
    have h1' : algebraMap F L (p.coeff 1) =
        (∏ i ∈ Finset.range d, x₀ ^ (q ^ i)) * ∑ i ∈ Finset.range d, (x₀ ^ (q ^ i))⁻¹ := by
      rw [← Polynomial.coeff_map, hpmap]
      exact hc1_eq (fun i hi => hroots_nz _ (Finset.mem_image_of_mem _ hi))
    have hp0L : algebraMap F L (p.coeff 0) ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F L)).mpr hp0
    rw [← h0'] at h1'
    unfold invNext
    rw [map_mul, map_inv₀]
    apply mul_left_cancel₀ hp0L
    rw [← h1']
    symm
    calc (algebraMap F L) (p.coeff 0) *
          ((algebraMap F L) (p.coeff 1) * ((algebraMap F L) (p.coeff 0))⁻¹)
        = ((algebraMap F L) (p.coeff 0) * ((algebraMap F L) (p.coeff 0))⁻¹) *
            (algebraMap F L) (p.coeff 1) := by ring
      _ = (algebraMap F L) (p.coeff 1) := by rw [mul_inv_cancel₀ hp0L, one_mul]
  have hperiod : ∀ i : ℕ, x₀ ^ (q ^ i) = x₀ ^ (q ^ (i % d)) := by
    intro i
    have hdiv : i = d * (i / d) + i % d := (Nat.div_add_mod i d).symm
    conv_lhs => rw [hdiv]
    have hstep : ∀ k : ℕ, x₀ ^ (q ^ (d * k)) = x₀ := by
      intro k
      induction k with
      | zero => simp
      | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx0_qd]
    rw [pow_add, pow_mul, hstep (i / d)]
  have hblock : ∀ (g : ℕ → L), (∀ j, g j = g (j % d)) →
      ∑ j ∈ Finset.range r, g j = (r / d) • ∑ i ∈ Finset.range d, g i := by
    intro g hper
    obtain ⟨k, hk⟩ := hdvd
    have hdiv : r / d = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
    rw [hdiv, hk]
    clear hk hdiv
    induction k with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [hper (d * t + i), Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  have heach_x : ∀ z ∈ rootsF,
      traceSign (z + algebraMap F L a * z⁻¹) = kloostWt a p ^ (r / d) := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    have hshift : ∀ (g : ℕ → L), (∀ j, g j = g (j % d)) →
        ∑ i ∈ Finset.range d, g (t + i) = ∑ i ∈ Finset.range d, g i := by
      intro g hper
      apply Finset.sum_bij (fun i _ => (t + i) % d)
      · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro i₁ hi₁ i₂ hi₂ h
        rw [Finset.mem_range] at hi₁ hi₂
        have hmod_z : ((t + i₁ : ℕ) : ℤ) % (d : ℤ) = ((t + i₂ : ℕ) : ℤ) % (d : ℤ) := by
          exact_mod_cast h
        have hdvd_diff : (d : ℤ) ∣ ((t + i₁ : ℕ) : ℤ) - ((t + i₂ : ℕ) : ℤ) :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_z, sub_self, Int.zero_emod])
        have hlt : |((t + i₁ : ℕ) : ℤ) - ((t + i₂ : ℕ) : ℤ)| < (d : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have h0 : ((t + i₁ : ℕ) : ℤ) - ((t + i₂ : ℕ) : ℤ) = 0 := by
          rcases hdvd_diff with ⟨m, hm⟩
          rw [hm, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ d)] at hlt
          have hm0 : m = 0 := by
            by_contra hmn
            have : (1 : ℤ) ≤ |m| := Int.one_le_abs hmn
            nlinarith
          rw [hm, hm0, mul_zero]
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        let i := (j + d - t % d) % d
        refine ⟨i, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        have htm : t % d < d := Nat.mod_lt t (by omega)
        have : (t + i) % d = (t % d + (j + d - t % d)) % d := by
          simp only [i, Nat.add_mod, Nat.mod_mod]
        rw [this, show t % d + (j + d - t % d) = j + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      · intro i _; exact hper (t + i)
    have hrel : (∑ j ∈ Finset.range r, (x₀ ^ q ^ t + algebraMap F L a * (x₀ ^ q ^ t)⁻¹) ^ q ^ j) =
        algebraMap F L ((r / d) • (leadNext p + a * invNext p)) := by
      have hterm : ∀ j ∈ Finset.range r,
          (x₀ ^ q ^ t + algebraMap F L a * (x₀ ^ q ^ t)⁻¹) ^ q ^ j =
          x₀ ^ q ^ (t + j) + algebraMap F L a * (x₀ ^ q ^ (t + j))⁻¹ := by
        intro j _
        have hqj : q ^ j = 2 ^ (mF * j) := by rw [hq_eq, ← pow_mul]
        rw [hqj, add_pow_two_pow_char2, ← hqj, mul_pow, ← map_pow,
          FiniteField.pow_card_pow, inv_pow, ← pow_mul, ← pow_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        hblock (fun j => x₀ ^ q ^ (t + j)) (fun j => by
          rw [hperiod (t + j), hperiod (t + j % d)]
          congr 2; simp [Nat.add_mod]),
        hblock (fun j => (x₀ ^ q ^ (t + j))⁻¹) (fun j => by
          rw [hperiod (t + j), hperiod (t + j % d)]
          congr 3; simp [Nat.add_mod]),
        hshift (fun i => x₀ ^ q ^ i) hperiod,
        hshift (fun i => (x₀ ^ q ^ i)⁻¹) (fun i => by rw [hperiod i]),
        hsum_d, hinv_d, map_nsmul, map_add, map_mul, smul_add, mul_smul_comm]
    rw [htr_trans _ _ hrel, traceSign_nsmul]
    rfl
  rw [hfib_eq, Finset.sum_congr rfl heach_x, Finset.sum_const, hroots_card, nsmul_eq_mul]

/-- Carlitz's second-order binary Kloosterman extension theorem: for every finite field `F` of
characteristic `2` and every nonzero `a ∈ F`, the binary Kloosterman sums `k_r(a)` over finite
extensions of `F` of degree `r` satisfy the initial quadratic law `k_2(a) = 2 |F| - k_1(a)^2` and
the homogeneous recurrence `k_{r + 2}(a) = -k_1(a) k_{r + 1}(a) - |F| k_r(a)` for all `r ≥ 1`. -/
theorem carlitz_kloosterman_recurrence {F : Type*} [Field F] [Fintype F] [CharP F 2] {a : F}
    (ha : a ≠ 0) :
    (∀ (L₂ : Type*) [Field L₂] [Fintype L₂] [Algebra F L₂], Module.finrank F L₂ = 2 →
      binaryKloosterman (algebraMap F L₂ a) =
        2 * (Fintype.card F : ℤ) - binaryKloosterman a ^ 2) ∧
    (∀ (r : ℕ), 1 ≤ r →
      ∀ (L₀ L₁ L₂ : Type*) [Field L₀] [Fintype L₀] [Algebra F L₀]
        [Field L₁] [Fintype L₁] [Algebra F L₁] [Field L₂] [Fintype L₂] [Algebra F L₂],
        Module.finrank F L₀ = r → Module.finrank F L₁ = r + 1 → Module.finrank F L₂ = r + 2 →
        binaryKloosterman (algebraMap F L₂ a) =
          -binaryKloosterman a * binaryKloosterman (algebraMap F L₁ a) -
            (Fintype.card F : ℤ) * binaryKloosterman (algebraMap F L₀ a)) := by
  let _ : DecidableEq F := Classical.typeDecidableEq F
  let q : ℤ := (Fintype.card F : ℤ)
  let k1 : ℤ := binaryKloosterman a
  let A : Polynomial ℤ := 1 + Polynomial.C k1 * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
  let Sfn : Finset (Polynomial F) → ℕ → ℤ := fun P k =>
    ∑ p ∈ P.filter (fun p => p.natDegree ∣ k),
      (p.natDegree : ℤ) * kloostWt a p ^ (k / p.natDegree)
  have hmain : ∀ N : ℕ, 2 ≤ N →
      ∃ P : Finset (Polynomial F),
        (∀ p : Polynomial F, p ∈ P ↔
          p.Monic ∧ Irreducible p ∧ p.natDegree ≤ N ∧ p.coeff 0 ≠ 0) ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ N →
          A.derivative.coeff (r - 1) =
            (A * ∑ k ∈ Finset.Icc 1 N, Polynomial.C (Sfn P k) * Polynomial.X ^ (k - 1)).coeff
              (r - 1)) := by
    intro N hN
    have hMd : ∀ d : ℕ, ∃ M : Finset (Polynomial F),
        ∀ p, p ∈ M ↔ p.Monic ∧ p.natDegree = d ∧ p.coeff 0 ≠ 0 := monic_nz_finset
    have hallM : ∃ Mall : Finset (Polynomial F),
        ∀ p, p ∈ Mall ↔ p.Monic ∧ p.natDegree ≤ N ∧ p.coeff 0 ≠ 0 := by
      induction N with
      | zero =>
        obtain ⟨M0, hM0⟩ := hMd 0
        exact ⟨M0, fun p => by rw [hM0]; simp⟩
      | succ m ih =>
        by_cases hm2 : 2 ≤ m
        · obtain ⟨Mm, hMm⟩ := ih hm2
          obtain ⟨Ms, hMs⟩ := hMd (m + 1)
          refine ⟨Mm ∪ Ms, fun p => ?_⟩
          rw [Finset.mem_union, hMm, hMs]
          constructor
          · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by omega, h3⟩
          · rintro ⟨h1, h2, h3⟩
            by_cases hlt : p.natDegree ≤ m
            · exact Or.inl ⟨h1, hlt, h3⟩
            · exact Or.inr ⟨h1, by omega, h3⟩
        · have hm1 : m = 1 := by omega
          subst hm1
          obtain ⟨M0, hM0⟩ := hMd 0
          obtain ⟨M1, hM1⟩ := hMd 1
          obtain ⟨M2, hM2⟩ := hMd 2
          refine ⟨M0 ∪ M1 ∪ M2, fun p => ?_⟩
          rw [Finset.mem_union, Finset.mem_union, hM0, hM1, hM2]
          constructor
          · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by omega, h3⟩
          · rintro ⟨h1, h2, h3⟩
            rcases (show p.natDegree = 0 ∨ p.natDegree = 1 ∨ p.natDegree = 2 by omega) with
              hd | hd | hd
            · exact Or.inl (Or.inl ⟨h1, hd, h3⟩)
            · exact Or.inl (Or.inr ⟨h1, hd, h3⟩)
            · exact Or.inr ⟨h1, hd, h3⟩
    obtain ⟨Mall, hMall⟩ := hallM
    let _ : DecidablePred (fun p : Polynomial F => Irreducible p) := Classical.decPred _
    let P : Finset (Polynomial F) := Mall.filter Irreducible
    have hP : ∀ p : Polynomial F, p ∈ P ↔
        p.Monic ∧ Irreducible p ∧ p.natDegree ≤ N ∧ p.coeff 0 ≠ 0 := by
      intro p
      simp only [P, Finset.mem_filter, hMall]
      exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h4, h2, h3⟩,
        fun ⟨h1, h4, h2, h3⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
    obtain ⟨huf_ex, huf_uniq⟩ := monic_unique_factorization P N hP
    have heuler : ∀ d ≤ N, A.coeff d =
        (∏ p ∈ P, ∑ e ∈ Finset.range (N + 1),
          Polynomial.C (kloostWt a p ^ e) * Polynomial.X ^ (e * p.natDegree)).coeff d := by
      intro d hdN
      have hA_d : A.coeff d = ∑ f ∈ Mall.filter (fun f => f.natDegree = d), kloostWt a f := by
        rw [sum_kloostWt_deg ha _ d (fun f => by
          simp only [Finset.mem_filter, hMall]
          exact ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ => ⟨h1, h4, h3⟩,
            fun ⟨h1, h4, h3⟩ => ⟨⟨h1, by omega, h3⟩, h4⟩⟩)]
        have hAc : ∀ m : ℕ, A.coeff m =
            (if m = 0 then 1 else 0) + k1 * (if 1 = m then 1 else 0) +
              q * (if m = 2 then 1 else 0) := fun m => by
          simp only [A, Polynomial.coeff_add, Polynomial.coeff_one,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        rcases d with _ | _ | _ | t
        · simp [hAc 0]
        · simp [hAc 1, k1]
        · simp [hAc 2, q]
        · rw [hAc (t + 3), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
      rw [hA_d, Finset.prod_sum]
      simp only [Polynomial.finsetSum_coeff]
      let Eset := (P.pi (fun _ => Finset.range (N + 1))).filter
        (fun e => (∑ p ∈ P.attach, e p.1 p.2 * p.1.natDegree) = d)
      have hprod_term : ∀ e ∈ P.pi (fun _ => Finset.range (N + 1)),
          (∏ p ∈ P.attach, Polynomial.C (kloostWt a p.1 ^ e p.1 p.2) *
            Polynomial.X ^ (e p.1 p.2 * p.1.natDegree)).coeff d =
          if (∑ p ∈ P.attach, e p.1 p.2 * p.1.natDegree) = d
          then ∏ p ∈ P.attach, kloostWt a p.1 ^ e p.1 p.2 else 0 := by
        intro e _
        have hcollapse : ∏ p ∈ P.attach, Polynomial.C (kloostWt a p.1 ^ e p.1 p.2) *
              Polynomial.X ^ (e p.1 p.2 * p.1.natDegree) =
            Polynomial.C (∏ p ∈ P.attach, kloostWt a p.1 ^ e p.1 p.2) *
              Polynomial.X ^ (∑ p ∈ P.attach, e p.1 p.2 * p.1.natDegree) := by
          rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
        rw [hcollapse, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases heq : ∑ p ∈ P.attach, e p.1 p.2 * p.1.natDegree = d
        · rw [if_pos heq.symm, if_pos heq]
        · rw [if_neg (Ne.symm heq), if_neg heq]
      rw [Finset.sum_congr rfl hprod_term, ← Finset.sum_filter]
      change _ = ∑ e ∈ Eset, ∏ p ∈ P.attach, kloostWt a p.1 ^ e p.1 p.2
      symm
      apply Finset.sum_bij (fun e _ => ∏ p ∈ P.attach, p.1 ^ e p.1 p.2)
      · intro e he
        obtain ⟨hepi, hsum⟩ := Finset.mem_filter.mp he
        have hmon : (∏ p ∈ P.attach, p.1 ^ e p.1 p.2).Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun p _ => ((hP p.1).mp p.2).1.pow _)
        have hnd : (∏ p ∈ P.attach, p.1 ^ e p.1 p.2).natDegree = d := by
          rw [Polynomial.natDegree_prod_of_monic P.attach _
            (fun p _ => ((hP p.1).mp p.2).1.pow _)]
          simpa [Polynomial.natDegree_pow] using hsum
        have hc0 : (∏ p ∈ P.attach, p.1 ^ e p.1 p.2).coeff 0 ≠ 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
          apply Finset.prod_ne_zero_iff.mpr
          intro p _
          rw [Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
          exact pow_ne_zero _ ((hP p.1).mp p.2).2.2.2
        exact Finset.mem_filter.mpr ⟨(hMall _).mpr ⟨hmon, hnd ▸ hdN, hc0⟩, hnd⟩
      · intro e₁ _ e₂ _ h
        let f₁ : Polynomial F → ℕ := fun p => if hp : p ∈ P then e₁ p hp else 0
        let f₂ : Polynomial F → ℕ := fun p => if hp : p ∈ P then e₂ p hp else 0
        have hrw : ∀ (e : (p : Polynomial F) → p ∈ P → ℕ) (f : Polynomial F → ℕ),
            (∀ p hp, f p = e p hp) →
            ∏ p ∈ P.attach, p.1 ^ e p.1 p.2 = ∏ p ∈ P, p ^ f p := by
          intro e f hf
          rw [← Finset.prod_attach P (fun p => p ^ f p)]
          exact Finset.prod_congr rfl (fun p _ => by rw [hf p.1 p.2])
        have h12 : ∏ p ∈ P, p ^ f₁ p = ∏ p ∈ P, p ^ f₂ p := by
          rw [← hrw e₁ f₁ (fun p hp => dif_pos hp), ← hrw e₂ f₂ (fun p hp => dif_pos hp), h]
        have hall := huf_uniq f₁ f₂ h12
        ext p hp
        have := hall p hp
        simpa only [f₁, f₂, dif_pos hp] using this
      · intro f hf
        obtain ⟨hfM, hfd⟩ := Finset.mem_filter.mp hf
        obtain ⟨hf_mon, hf_le, hf0⟩ := (hMall f).mp hfM
        obtain ⟨e, _, heN, hfp⟩ := huf_ex f hf_mon hf_le hf0
        let epi : (p : Polynomial F) → p ∈ P → ℕ := fun p _ => e p
        have hpr : ∏ p ∈ P.attach, p.1 ^ epi p.1 p.2 = f := by
          rw [hfp, ← Finset.prod_attach P (fun p => p ^ e p)]
        refine ⟨epi, Finset.mem_filter.mpr ⟨Finset.mem_pi.mpr (fun p hp =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (heN p hp))), ?_⟩, hpr⟩
        have hnd := Polynomial.natDegree_prod_of_monic (s := P.attach)
          (f := fun p => p.1 ^ epi p.1 p.2) (fun p _ => ((hP p.1).mp p.2).1.pow _)
        rw [hpr, hfd] at hnd
        simpa [Polynomial.natDegree_pow] using hnd.symm
      · intro e _
        have hwt : ∀ (S : Finset {x // x ∈ P}),
            kloostWt a (∏ p ∈ S, p.1 ^ e p.1 p.2) =
              ∏ p ∈ S, kloostWt a p.1 ^ e p.1 p.2 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp [kloostWt_one]
          | insert p S hpS ih =>
            have hp_m := ((hP p.1).mp p.2).1
            have hp_0 := ((hP p.1).mp p.2).2.2.2
            have hp_e0 : (p.1 ^ e p.1 p.2).coeff 0 ≠ 0 := by
              rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
                ← Polynomial.coeff_zero_eq_eval_zero]
              exact pow_ne_zero _ hp_0
            have hS_m : (∏ q ∈ S, q.1 ^ e q.1 q.2).Monic :=
              Polynomial.monic_prod_of_monic _ _ (fun q _ => ((hP q.1).mp q.2).1.pow _)
            have hS_0 : (∏ q ∈ S, q.1 ^ e q.1 q.2).coeff 0 ≠ 0 := by
              rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
              exact Finset.prod_ne_zero_iff.mpr (fun q _ => by
                rw [Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
                exact pow_ne_zero _ ((hP q.1).mp q.2).2.2.2)
            rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
              kloostWt_mul a (hp_m.pow _) hS_m hp_e0 hS_0, kloostWt_pow a hp_m hp_0, ih]
        exact (hwt P.attach).symm
    exact ⟨P, hP, truncated_euler_log_deriv P Polynomial.natDegree (kloostWt a) N A
      (fun p hp => ((hP p).mp hp).2.1.natDegree_pos) heuler⟩
  have hS_coeff : ∀ (N : ℕ) (S : ℕ → ℤ) (j : ℕ), j < N →
      (∑ k ∈ Finset.Icc 1 N, Polynomial.C (S k) * Polynomial.X ^ (k - 1)).coeff j = S (j + 1) := by
    intro N S j hj
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (j + 1)]
    · simp
    · intro k hk hne
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [if_neg (by omega), mul_zero]
    · intro hni; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hni
  have hAder : A.derivative = Polynomial.C k1 + Polynomial.C (2 * q) * Polynomial.X := by
    simp only [A, map_add, Polynomial.derivative_one, Polynomial.derivative_C_mul,
      Polynomial.derivative_X, Polynomial.derivative_X_pow, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, mul_one, zero_add, ← mul_assoc, ← Polynomial.C_mul]
    rw [mul_comm 2 q]
  constructor
  · intro L₂ _ _ _ hfr2
    obtain ⟨P, hP, hrel⟩ := hmain 2 le_rfl
    let S : ℕ → ℤ := Sfn P
    have hS1 : k1 = S 1 := by
      simpa only [k1, Algebra.algebraMap_self, RingHom.id_apply] using
        kloosterman_trace_formula (L := F) a P 2 1 le_rfl (by omega) hP (Module.finrank_self F)
    have hS2 : binaryKloosterman (algebraMap F L₂ a) = S 2 :=
      kloosterman_trace_formula (L := L₂) a P 2 2 (by omega) le_rfl hP hfr2
    have heq := hrel 2 (by omega) le_rfl
    simp only [Nat.add_one_sub_one] at heq
    have hlhs : A.derivative.coeff 1 = 2 * q := by
      rw [hAder, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero one_ne_zero,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, zero_add]
    let Sp := ∑ k ∈ Finset.Icc 1 2, Polynomial.C (S k) * Polynomial.X ^ (k - 1)
    have hrhs : (A * Sp).coeff 1 = S 2 + k1 * S 1 := by
      change ((1 + Polynomial.C k1 * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2) *
        Sp).coeff 1 = _
      rw [add_mul, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add,
        hS_coeff 2 S 1 (by omega)]
      have h1 : (Polynomial.C k1 * Polynomial.X * Sp).coeff 1 = k1 * S 1 := by
        rw [mul_assoc, Polynomial.coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl,
          Polynomial.coeff_X_mul, hS_coeff 2 S 0 (by omega)]
      have h2 : (Polynomial.C q * Polynomial.X ^ 2 * Sp).coeff 1 = 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ 2),
          Polynomial.coeff_mul_X_pow', if_neg (by omega), mul_zero]
      rw [h1, h2, add_zero]
    rw [hlhs, hrhs, ← hS1, ← hS2] at heq
    linarith
  · intro r hr L₀ L₁ L₂ _ _ _ _ _ _ _ _ _ hfr0 hfr1 hfr2
    obtain ⟨P, hP, hrel⟩ := hmain (r + 2) (by omega)
    let S : ℕ → ℤ := Sfn P
    have hS0 : binaryKloosterman (algebraMap F L₀ a) = S r :=
      kloosterman_trace_formula (L := L₀) a P (r + 2) r hr (by omega) hP hfr0
    have hS1 : binaryKloosterman (algebraMap F L₁ a) = S (r + 1) :=
      kloosterman_trace_formula (L := L₁) a P (r + 2) (r + 1) (by omega) (by omega) hP hfr1
    have hS2 : binaryKloosterman (algebraMap F L₂ a) = S (r + 2) :=
      kloosterman_trace_formula (L := L₂) a P (r + 2) (r + 2) (by omega) le_rfl hP hfr2
    have heq := hrel (r + 2) (by omega) le_rfl
    simp only [Nat.add_one_sub_one] at heq
    have hlhs : A.derivative.coeff (r + 1) = 0 := by
      rw [hAder, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega),
        Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero, add_zero]
    let Sp := ∑ k ∈ Finset.Icc 1 (r + 2), Polynomial.C (S k) * Polynomial.X ^ (k - 1)
    have hrhs : (A * Sp).coeff (r + 1) = S (r + 2) + k1 * S (r + 1) + q * S r := by
      change ((1 + Polynomial.C k1 * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2) *
        Sp).coeff (r + 1) = _
      rw [add_mul, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add,
        hS_coeff (r + 2) S (r + 1) (by omega)]
      have h1 : (Polynomial.C k1 * Polynomial.X * Sp).coeff (r + 1) = k1 * S (r + 1) := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
          hS_coeff (r + 2) S r (by omega)]
      have h2 : (Polynomial.C q * Polynomial.X ^ 2 * Sp).coeff (r + 1) = q * S r := by
        rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ 2),
          Polynomial.coeff_mul_X_pow', if_pos (by omega),
          show r + 1 - 2 = r - 1 by omega, hS_coeff (r + 2) S (r - 1) (by omega),
          show r - 1 + 1 = r by omega]
      rw [h1, h2]
    rw [hlhs, hrhs, ← hS0, ← hS1, ← hS2] at heq
    linarith

private lemma binaryKloosterman_ringEquiv {K K' : Type*} [Field K] [Fintype K] [CharP K 2]
    [Field K'] [Fintype K'] (e : K ≃+* K') (a : K) :
    binaryKloosterman (e a) = binaryKloosterman a := by
  have hcard : Fintype.card K' = Fintype.card K := Fintype.card_congr e.toEquiv.symm
  obtain ⟨m, _, hmK⟩ := card_eq_two_pow_of_charP (K := K)
  have hmK' : Fintype.card K' = 2 ^ m := hcard.trans hmK
  let _ : CharP K' 2 := charP_two_of_card hmK'
  have hts : ∀ x : K, traceSign (e x) = traceSign x := by
    intro x
    have hbin : binTr m (e x) = e (binTr m x) := by
      unfold binTr; rw [map_sum]; exact Finset.sum_congr rfl (fun i _ => (map_pow e x _).symm)
    have hiff : binTr m (e x) = 0 ↔ binTr m x = 0 := by
      rw [hbin, map_eq_zero_iff e e.injective]
    by_cases h : binTr m x = 0
    · rw [traceSign_eq_of_binTr_zero hmK' (hiff.mpr h), traceSign_eq_of_binTr_zero hmK h]
    · rw [traceSign_eq_of_binTr_ne_zero hmK' (mt hiff.mp h),
        traceSign_eq_of_binTr_ne_zero hmK h]
  unfold binaryKloosterman
  congr 1
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ (fun x => ?_)
  rw [← hts, map_add, map_mul, map_inv₀]
  rfl

private lemma exists_f4_prim {K : Type*} [Field K] [Fintype K] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card K = 4 ^ k) : ∃ w : K, w ^ 2 + w = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard2 : Fintype.card K = 2 ^ (2 * k) := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  let _ : CharP K 2 := charP_two_of_card hcard2
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcardF4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by norm_num)
  have hexF4 : ∃ w₀ : GaloisField 2 2, w₀ ^ 2 + w₀ = 1 := by
    let _ : DecidableEq (GaloisField 2 2) := Classical.typeDecidableEq _
    have hcardF4' : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by rw [hcardF4]; norm_num
    let _ : CharP (GaloisField 2 2) 2 := charP_two_of_card hcardF4'
    have htr1 : binTr 2 (1 : GaloisField 2 2) = 0 := binTr_one_even ⟨1, rfl⟩
    exact (artin_schreier_iff (by norm_num) hcardF4' 1).mpr htr1
  obtain ⟨w₀, hw₀⟩ := hexF4
  have hfrF4 : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by norm_num)
  have hfrK : Module.finrank (ZMod 2) (GaloisField 2 (2 * k)) = 2 * k :=
    GaloisField.finrank 2 (by omega)
  obtain ⟨phi⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod 2) (K := GaloisField 2 2) (L := GaloisField 2 (2 * k))
    (by rw [hfrF4, hfrK]; exact dvd_mul_right 2 k)
  let psi := (GaloisField.algEquivGaloisFieldOfFintype 2 (2 * k) hcard2).symm
  refine ⟨psi (phi w₀), ?_⟩
  calc (psi (phi w₀)) ^ 2 + psi (phi w₀) = psi (phi (w₀ ^ 2 + w₀)) := by
        rw [map_add, map_pow, map_add, map_pow]
    _ = 1 := by rw [hw₀, map_one, map_one]

private lemma f4_prim_eval : ∀ (F : Type*) [Field F] [Fintype F], Fintype.card F = 4 →
    ∀ w : F, w ^ 2 + w = 1 → binaryKloosterman w = -1 := by
  intro F _ _ hcardF w hw
  let _ : DecidableEq F := Classical.typeDecidableEq F
  let _ : CharP F 2 := charP_two_of_card (show Fintype.card F = 2 ^ 2 by rw [hcardF]; norm_num)
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hw1 : w ≠ 1 := by rintro rfl; rw [one_pow, add_self_eq_zero] at hw; exact zero_ne_one hw
  have hw1_nz : w + 1 ≠ 0 := fun h => hw1 (eq_of_add_eq_zero_char2 h)
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h0w1 : (0 : F) ≠ w + 1 := hw1_nz.symm
  have h1w1 : (1 : F) ≠ w + 1 := fun h =>
    hw0 (add_left_cancel (a := (1 : F)) (by rw [add_comm 1 w, ← h, add_zero]))
  have hww1 : w ≠ w + 1 := fun h =>
    one_ne_zero (add_left_cancel (a := w) (by rw [← h, add_zero]))
  let S : Finset F := {0, 1, w, w + 1}
  have hScard : S.card = 4 := by
    simp [S, h01, hw0.symm, h0w1, hw1.symm, h1w1, hww1]
  have huniv : (Finset.univ : Finset F) = S :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
      (by rw [Finset.card_univ, hcardF, hScard])).symm
  have hcardF2 : Fintype.card F = 2 ^ 2 := by rw [hcardF]; norm_num
  have htr_w : traceSign w = -1 := traceSign_eq_of_binTr_ne_zero hcardF2 (by
    unfold binTr
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one, add_comm, hw]
    exact one_ne_zero)
  have htr_1 : traceSign (1 : F) = 1 := traceSign_one_even ⟨1, rfl⟩ hcardF2
  have htr_w1 : traceSign (w + 1) = -1 := by rw [traceSign_add, htr_w, htr_1]; norm_num
  have hwinv : w⁻¹ = w + 1 := by
    apply mul_left_cancel₀ hw0
    rw [mul_inv_cancel₀ hw0, mul_add, ← sq, mul_one, hw]
  have hw1inv : (w + 1)⁻¹ = w := by
    apply mul_left_cancel₀ hw1_nz
    rw [mul_inv_cancel₀ hw1_nz, add_mul, ← sq, one_mul, hw]
  unfold binaryKloosterman
  rw [huniv]
  simp only [S, Finset.mem_insert, Finset.mem_singleton, h01, hw0.symm, h0w1, or_self,
    not_false_eq_true, Finset.sum_insert, hw1.symm, h1w1, hww1, Finset.sum_singleton]
  have hv0 : (0 : F) + w * 0⁻¹ = 0 := by simp
  have hv1 : (1 : F) + w * 1⁻¹ = w + 1 := by rw [inv_one, mul_one, add_comm]
  have hvw : w + w * w⁻¹ = w + 1 := by rw [mul_inv_cancel₀ hw0]
  have hvw1 : (w + 1) + w * (w + 1)⁻¹ = 0 := by
    rw [hw1inv, ← sq, add_comm (w + 1), ← add_assoc, hw, add_self_eq_zero]
  rw [hv0, hv1, hvw, hvw1, traceSign_zero, htr_w1]
  norm_num

/-- Exact closed-form evaluation `k(K; ω) = (-1)^{k + 1} U_k` of the binary Kloosterman sum over
every finite field `K` of cardinality `4^k` (`k ≥ 1`) at either root `ω ∈ K` of `ω^2 + ω = 1`. -/
theorem binaryKloosterman_f4_ext {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) {w : K} (hw : w ^ 2 + w = 1) :
    binaryKloosterman w = (-1 : ℤ) ^ (k + 1) * kloostermanLucas k := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by norm_num)
  let _ : CharP F 2 := charP_two_of_card (show Fintype.card F = 2 ^ 2 by rw [hcardF]; norm_num)
  obtain ⟨w₀, hw₀⟩ := exists_f4_prim (K := F) le_rfl (by rw [hcardF]; norm_num)
  have hw₀_nz : w₀ ≠ 0 := by rintro rfl; simp at hw₀
  have hk1 : binaryKloosterman w₀ = -1 := f4_prim_eval F hcardF w₀ hw₀
  obtain ⟨hinit, hrec⟩ := carlitz_kloosterman_recurrence hw₀_nz
  have hmk_alg : ∀ r : ℕ, 1 ≤ r →
      ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra F L),
        Module.finrank F L = r ∧ Fintype.card L = 4 ^ r ∧
          binaryKloosterman (algebraMap F L w₀) =
            (-1 : ℤ) ^ (r + 1) * kloostermanLucas r := by
    have hfield : ∀ r : ℕ, 1 ≤ r →
        ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra F L),
          Module.finrank F L = r ∧ Fintype.card L = 4 ^ r := by
      intro r hr
      let L := GaloisField 2 (2 * r)
      let _ : Fintype L := Fintype.ofFinite L
      have hcardL : Fintype.card L = 4 ^ r := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (2 * r) (by omega), pow_mul]; norm_num
      obtain ⟨phi⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
        (F := ZMod 2) (K := F) (L := L)
        (by
          rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by omega)]
          exact dvd_mul_right 2 r)
      let alg : Algebra F L := phi.toRingHom.toAlgebra
      have hfr : @Module.finrank F L _ _ alg.toModule = r := by
        have hpow : 4 ^ @Module.finrank F L _ _ alg.toModule = 4 ^ r := by
          calc 4 ^ @Module.finrank F L _ _ alg.toModule
              = Nat.card F ^ @Module.finrank F L _ _ alg.toModule := by
                rw [Nat.card_eq_fintype_card, hcardF]
            _ = Nat.card L := by
                let _ : Algebra F L := alg
                exact (Module.natCard_eq_pow_finrank (K := F) (V := L)).symm
            _ = 4 ^ r := by rw [Nat.card_eq_fintype_card, hcardL]
        exact Nat.pow_right_injective (by norm_num) hpow
      exact ⟨L, inferInstance, inferInstance, alg, hfr, hcardL⟩
    have hval : ∀ r : ℕ, 1 ≤ r →
        ∀ (L : Type) [Field L] [Fintype L] [Algebra F L], Module.finrank F L = r →
          binaryKloosterman (algebraMap F L w₀) =
            (-1 : ℤ) ^ (r + 1) * kloostermanLucas r := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro hr L _ _ _ hfr
        rcases r with _ | _ | _ | t
        · omega
        · have hcardL : Fintype.card L = 4 := by
            rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := L),
              hfr, pow_one, Nat.card_eq_fintype_card, hcardF]
          have hwL : (algebraMap F L w₀) ^ 2 + algebraMap F L w₀ = 1 := by
            rw [← map_pow, ← map_add, hw₀, map_one]
          rw [f4_prim_eval L hcardL _ hwL]
          norm_num [kloostermanLucas]
        · rw [hinit L hfr, hcardF, hk1]
          norm_num [kloostermanLucas]
        · obtain ⟨L₀, f0, ft0, a0, hfr0, _⟩ := hfield (t + 1) (by omega)
          obtain ⟨L₁, f1, ft1, a1, hfr1, _⟩ := hfield (t + 2) (by omega)
          have hr_step := @hrec (t + 1) (by omega) L₀ L₁ L f0 ft0 a0 f1 ft1 a1 _ _ _
            hfr0 hfr1 hfr
          have hv0 := @ih (t + 1) (by omega) (by omega) L₀ f0 ft0 a0 hfr0
          have hv1 := @ih (t + 2) (by omega) (by omega) L₁ f1 ft1 a1 hfr1
          rw [hr_step, hk1, hcardF, hv0, hv1]
          have hluc : kloostermanLucas (t + 3) =
              -kloostermanLucas (t + 2) - 4 * kloostermanLucas (t + 1) := rfl
          rw [hluc]
          have hp2 : (-1 : ℤ) ^ (t + 3) = -((-1 : ℤ) ^ (t + 2)) := by rw [pow_succ]; ring
          have hp3 : (-1 : ℤ) ^ (t + 4) = (-1 : ℤ) ^ (t + 2) := by
            rw [show t + 4 = (t + 2) + 2 by omega, pow_add]; norm_num
          rw [hp2, hp3]
          ring
    intro r hr
    obtain ⟨L, fL, ftL, aL, hfr, hcL⟩ := hfield r hr
    exact ⟨L, fL, ftL, aL, hfr, hcL, @hval r hr L fL ftL aL hfr⟩
  obtain ⟨L, fL, ftL, aL, _, hcL, hbkL⟩ := hmk_alg k hk
  let _ : Field L := fL
  let _ : Fintype L := ftL
  let _ : Algebra F L := aL
  have hcard2K : Fintype.card K = 2 ^ (2 * k) := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hcard2L : Fintype.card L = 2 ^ (2 * k) := by
    rw [hcL, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  let _ : CharP K 2 := charP_two_of_card hcard2K
  let _ : CharP L 2 := charP_two_of_card hcard2L
  let e : L ≃+* K := FiniteField.ringEquivOfCardEq (hcL.trans hcard.symm)
  let w₁ : K := e (algebraMap F L w₀)
  have hw₁ : w₁ ^ 2 + w₁ = 1 := by
    simp only [w₁, ← map_pow, ← map_add, hw₀, map_one]
  have hbk1 : binaryKloosterman w₁ = (-1 : ℤ) ^ (k + 1) * kloostermanLucas k := by
    rw [← hbkL]
    exact binaryKloosterman_ringEquiv e (algebraMap F L w₀)
  have hww1 : w = w₁ ∨ w = w₁ ^ 2 := by
    have hfac : (w + w₁) * (w + w₁ ^ 2) = 0 := by
      have hw1_add : w₁ ^ 2 = w₁ + 1 :=
        eq_of_add_eq_zero_char2 (by rw [← add_assoc, hw₁, add_self_eq_zero])
      rw [hw1_add]
      calc (w + w₁) * (w + (w₁ + 1))
          = (w ^ 2 + w) + (w₁ ^ 2 + w₁) + 2 * (w * w₁) := by ring
        _ = 0 := by
          rw [hw, hw₁, add_self_eq_zero, two_zero_char2, zero_mul, add_zero]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (eq_of_add_eq_zero_char2 h1)
    · exact Or.inr (eq_of_add_eq_zero_char2 h2)
  rcases hww1 with rfl | rfl
  · exact hbk1
  · rw [← hbk1]
    unfold binaryKloosterman
    congr 1
    let sqEquiv : K ≃ K := Equiv.ofBijective (fun x : K => x ^ 2)
      ⟨sq_injective_char2, sq_surjective_char2⟩
    symm
    refine Fintype.sum_equiv sqEquiv _ _ (fun x => ?_)
    have hsq : (x + w₁ * x⁻¹) ^ 2 = sqEquiv x + w₁ ^ 2 * (sqEquiv x)⁻¹ := by
      change (x + w₁ * x⁻¹) ^ 2 = x ^ 2 + w₁ ^ 2 * (x ^ 2)⁻¹
      rw [add_sq_char2, mul_pow, inv_pow]
    rw [← hsq, traceSign_frob]

private lemma traceSign_f4_prim {K : Type*} [Field K] [Fintype K] [CharP K 2] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card K = 4 ^ k) {w : K} (hw : w ^ 2 + w = 1) :
    traceSign w = (-1 : ℤ) ^ k := by
  have hcard2 : Fintype.card K = 2 ^ (2 * k) := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hw4 : w ^ 4 = w := by
    have h2 : w ^ 2 = w + 1 :=
      eq_of_add_eq_zero_char2 (by rw [← add_assoc, hw, add_self_eq_zero])
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = (w + 1) ^ 2 := by rw [h2]
      _ = w ^ 2 + 1 := by rw [add_sq_char2, one_pow]
      _ = w := by rw [h2, add_assoc, add_self_eq_zero, add_zero]
  have hbin : binTr (2 * k) w = (k : K) := by
    clear hk hcard hcard2
    induction k with
    | zero => simp [binTr]
    | succ n ih =>
      unfold binTr at ih ⊢
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hpow4 : ∀ t : ℕ, w ^ (2 ^ (2 * t)) = w := by
        intro t
        induction t with
        | zero => simp
        | succ s ihs =>
          rw [show 2 * (s + 1) = 2 * s + 2 by ring, pow_add, pow_mul, ihs,
            show (2 : ℕ) ^ 2 = 4 by norm_num, hw4]
      have ht1 : w ^ (2 ^ (2 * n)) = w := hpow4 n
      have ht2 : w ^ (2 ^ (2 * n + 1)) = w ^ 2 := by
        rw [pow_succ, pow_mul, hpow4 n]
      rw [ht1, ht2, add_assoc, add_comm w (w ^ 2), hw, Nat.cast_add, Nat.cast_one]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hk0 : binTr (2 * (t + t)) w = 0 := by
      rw [hbin]; push_cast; exact add_self_eq_zero _
    rw [traceSign_eq_of_binTr_zero hcard2 hk0, show t + t = 2 * t by ring, pow_mul]
    norm_num
  · have hk1 : binTr (2 * (2 * t + 1)) w ≠ 0 := by
      rw [hbin]; push_cast
      rw [two_zero_char2, zero_mul, zero_add]
      exact one_ne_zero
    rw [traceSign_eq_of_binTr_ne_zero hcard2 hk1, pow_add, pow_mul]
    norm_num

/-- Exact projective point count `|E(K)| = 4^k + 1 - U_k` of the ordinary elliptic curve
`E : y^2 + x y = x^3 + ω x^2 + ω^2` over every finite field `K` of cardinality `4^k` (`k ≥ 1`),
where `ω ∈ K` satisfies `ω^2 + ω = 1`. -/
theorem elliptic_f4_point_count {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) {w : K} (hw : w ^ 2 + w = 1) :
    ({p : K × K | p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 + w * p.1 ^ 2 + w ^ 2}.ncard : ℤ) + 1 =
      (4 : ℤ) ^ k + 1 - kloostermanLucas k := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  have hcard2 : Fintype.card K = 2 ^ (2 * k) := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  let _ : CharP K 2 := charP_two_of_card hcard2
  have hnc : {p : K × K | p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 + w * p.1 ^ 2 + w ^ 2}.ncard =
      ∑ x : K, (Finset.univ.filter
        (fun y : K => y ^ 2 + x * y = x ^ 3 + w * x ^ 2 + w ^ 2)).card := by
    rw [Set.ncard_eq_toFinset_card']
    have hprod : {p : K × K | p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 + w * p.1 ^ 2 + w ^ 2}.toFinset =
        Finset.univ.biUnion (fun x : K => (Finset.univ.filter
          (fun y : K => y ^ 2 + x * y = x ^ 3 + w * x ^ 2 + w ^ 2)).image (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp
    rw [hprod, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro x _
      exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    · intro x₁ _ x₂ _ hne
      apply Finset.disjoint_left.mpr
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
      exact hne (congrArg Prod.fst h2).symm
  rw [hnc, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), Nat.cast_add, Nat.cast_sum]
  have hx0 : (Finset.univ.filter
      (fun y : K => y ^ 2 + (0 : K) * y = 0 ^ 3 + w * 0 ^ 2 + w ^ 2)).card = 1 := by
    have hset : Finset.univ.filter
        (fun y : K => y ^ 2 + (0 : K) * y = 0 ^ 3 + w * 0 ^ 2 + w ^ 2) = {w} := by
      ext y
      simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_add, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => sq_injective_char2 h, fun h => h ▸ rfl⟩
    rw [hset, Finset.card_singleton]
  have hxnz : ∀ x ∈ Finset.univ.erase (0 : K),
      ((Finset.univ.filter
        (fun y : K => y ^ 2 + x * y = x ^ 3 + w * x ^ 2 + w ^ 2)).card : ℤ) =
      1 + traceSign w * traceSign (x + w * x⁻¹) := by
    intro x hx
    have hx_nz : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hbij : (Finset.univ.filter
        (fun y : K => y ^ 2 + x * y = x ^ 3 + w * x ^ 2 + w ^ 2)).card =
        (Finset.univ.filter (fun z : K => z ^ 2 + z = x + w + (w * x⁻¹) ^ 2)).card := by
      symm
      apply Finset.card_bij (fun z _ => x * z)
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        calc (x * z) ^ 2 + x * (x * z) = x ^ 2 * (z ^ 2 + z) := by ring
          _ = x ^ 2 * (x + w + (w * x⁻¹) ^ 2) := by rw [hz.2]
          _ = x ^ 3 + w * x ^ 2 + w ^ 2 * (x * x⁻¹) ^ 2 := by ring
          _ = x ^ 3 + w * x ^ 2 + w ^ 2 := by rw [mul_inv_cancel₀ hx_nz, one_pow, mul_one]
      · intro _ _ _ _ h; exact mul_left_cancel₀ hx_nz h
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨x⁻¹ * y, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hx_nz, one_mul]⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero 2 hx_nz)
        calc x ^ 2 * ((x⁻¹ * y) ^ 2 + x⁻¹ * y) = (x * x⁻¹) ^ 2 * y ^ 2 + x * (x * x⁻¹) * y := by
              ring
          _ = y ^ 2 + x * y := by rw [mul_inv_cancel₀ hx_nz, one_pow, one_mul, mul_one]
          _ = x ^ 3 + w * x ^ 2 + w ^ 2 := hy.2
          _ = x ^ 2 * (x + w + (w * x⁻¹) ^ 2) := by
            have : x ^ 2 * (w * x⁻¹) ^ 2 = w ^ 2 * (x * x⁻¹) ^ 2 := by ring
            rw [mul_add, mul_add, this, mul_inv_cancel₀ hx_nz, one_pow, mul_one]; ring
    rw [hbij, artin_schreier_card (by omega) hcard2]
    rw [Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero, ← indicator_trace_zero hcard2,
      traceSign_add, traceSign_add, traceSign_frob, traceSign_add]
    ring
  rw [hx0, Nat.cast_one, Finset.sum_congr rfl hxnz, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]
  have hbk_eq : (∑ x ∈ Finset.univ.erase (0 : K), traceSign (x + w * x⁻¹)) =
      binaryKloosterman w := by
    unfold binaryKloosterman
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    simp [traceSign_zero]
  rw [hbk_eq, traceSign_f4_prim hk hcard hw, binaryKloosterman_f4_ext hk hcard hw]
  have hsign : (-1 : ℤ) ^ k * ((-1 : ℤ) ^ (k + 1) * kloostermanLucas k) = -kloostermanLucas k := by
    rw [← mul_assoc, ← pow_add, show k + (k + 1) = 2 * k + 1 by ring, pow_succ, pow_mul]
    norm_num
  rw [hsign]
  have hpos4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  rw [Nat.cast_sub hpos4]
  push_cast
  ring

/-! ### Section 6: Cubic Character, Cubic Gauss and Jacobi Sums, and Hybrid Character Sum -/

private lemma three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    have : 4 ^ (n + 1) - 1 = 4 * (4 ^ n - 1) + 3 := by
      have hp : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
      rw [pow_succ]; omega
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)

private lemma neg_two_pow_emod_three (n : ℕ) : (-2 : ℤ) ^ n % 3 = 1 := by
  induction n with
  | zero => norm_num
  | succ m ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

private lemma exists_cubic_index {K : Type*} [Field K] [Fintype K] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card K = 4 ^ k) :
    ∃ idx : K → ZMod 3,
      (∀ x y : K, x ≠ 0 → y ≠ 0 → idx (x * y) = idx x + idx y) ∧
      (∀ x : K, x ≠ 0 → (idx x = 0 ↔ IsCubeElem x)) ∧
      (∀ r : ZMod 3, {x : K | x ≠ 0 ∧ idx x = r}.ncard = (4 ^ k - 1) / 3) := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let N : ℕ := 4 ^ k - 1
  have hcardU : Fintype.card Kˣ = N := by rw [Fintype.card_units, hcard]
  have h3N : 3 ∣ N := three_dvd_four_pow_sub_one k
  have hN_pos : 1 ≤ N := by
    have : 4 ≤ 4 ^ k := calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hord : orderOf g = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  have hsurj : ∀ u : Kˣ, ∃ e : ℕ, e < N ∧ g ^ e = u := by
    intro u
    obtain ⟨z, rfl⟩ := hg u
    let e : ℕ := (z % (N : ℤ)).toNat
    have hnn : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z (by omega)
    have hlt : z % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos z (by omega)
    have he_eq : (e : ℤ) = z % (N : ℤ) := Int.toNat_of_nonneg hnn
    refine ⟨e, by omega, ?_⟩
    rw [← zpow_natCast, he_eq]
    have hdiv : z = (N : ℤ) * (z / (N : ℤ)) + z % (N : ℤ) := (Int.mul_ediv_add_emod z N).symm
    calc g ^ (z % (N : ℤ)) = 1 * g ^ (z % (N : ℤ)) := (one_mul _).symm
      _ = (g ^ N) ^ (z / (N : ℤ)) * g ^ (z % (N : ℤ)) := by
          rw [← hord, pow_orderOf_eq_one, one_zpow]
      _ = g ^ ((N : ℤ) * (z / (N : ℤ)) + z % (N : ℤ)) := by
          rw [zpow_add, zpow_mul, zpow_natCast]
      _ = g ^ z := by rw [← hdiv]
  let eFn : Kˣ → Fin N := Function.surjInv (f := fun e : Fin N => g ^ (e : ℕ)) (fun u => by
    obtain ⟨e, he, hge⟩ := hsurj u
    exact ⟨⟨e, he⟩, hge⟩)
  have heFn : ∀ u : Kˣ, g ^ ((eFn u : Fin N) : ℕ) = u := fun u =>
    Function.surjInv_eq (f := fun e : Fin N => g ^ (e : ℕ)) _ u
  have heFn_mod : ∀ (u : Kˣ) (m : ℕ), g ^ m = u → ((eFn u : ℕ) : ZMod 3) = (m : ZMod 3) := by
    intro u m hm
    have heq : g ^ (eFn u : ℕ) = g ^ m := (heFn u).trans hm.symm
    have hmod : (eFn u : ℕ) ≡ m [MOD N] := by
      have hm0 : (eFn u : ℕ) ≡ m [MOD orderOf g] := pow_eq_pow_iff_modEq.mp heq
      rwa [hord] at hm0
    have hmod3 : (eFn u : ℕ) ≡ m [MOD 3] := Nat.ModEq.of_dvd h3N hmod
    exact (ZMod.natCast_eq_natCast_iff _ _ 3).mpr hmod3
  let idx : K → ZMod 3 := fun x =>
    if hx : x = 0 then 0 else ((eFn (Units.mk0 x hx) : ℕ) : ZMod 3)
  refine ⟨idx, ?_, ?_, ?_⟩
  · intro x y hx hy
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [idx, dif_neg hx, dif_neg hy, dif_neg hxy]
    have hpow : g ^ ((eFn (Units.mk0 x hx) : ℕ) + (eFn (Units.mk0 y hy) : ℕ)) =
        Units.mk0 (x * y) hxy := by
      rw [pow_add, heFn, heFn]
      ext; rfl
    rw [heFn_mod _ _ hpow, Nat.cast_add]
  · intro x hx
    simp only [idx, dif_neg hx]
    constructor
    · intro h0
      have h3e : 3 ∣ (eFn (Units.mk0 x hx) : ℕ) := (ZMod.natCast_eq_zero_iff _ 3).mp h0
      obtain ⟨t, ht⟩ := h3e
      refine ⟨((g ^ t : Kˣ) : K), ?_⟩
      have : (g ^ t) ^ 3 = Units.mk0 x hx := by rw [← pow_mul, mul_comm, ← ht, heFn]
      exact congrArg Units.val (by simpa using this)
    · rintro ⟨y, rfl⟩
      have hy : y ≠ 0 := fun h => hx (by rw [h]; norm_num)
      have hpow : g ^ (3 * (eFn (Units.mk0 y hy) : ℕ)) = Units.mk0 (y ^ 3) hx := by
        rw [pow_mul', heFn]; ext; simp
      rw [heFn_mod _ _ hpow, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul]
  · intro r
    rw [Set.ncard_eq_toFinset_card']
    obtain ⟨M, hM⟩ := h3N
    have hdiv : N / 3 = M := by rw [hM, Nat.mul_div_cancel_left M (by norm_num)]
    change {x : K | x ≠ 0 ∧ idx x = r}.toFinset.card = N / 3
    rw [hdiv]
    have hr_val : r.val < 3 := r.val_lt
    have hbij : (Finset.range M).card = {x : K | x ≠ 0 ∧ idx x = r}.toFinset.card := by
      apply Finset.card_bij (fun t _ => ((g ^ (3 * t + r.val) : Kˣ) : K))
      · intro t _
        simp only [Set.mem_toFinset]
        refine ⟨Units.ne_zero _, ?_⟩
        simp only [idx, dif_neg (Units.ne_zero _)]
        have hu : Units.mk0 ((g ^ (3 * t + r.val) : Kˣ) : K) (Units.ne_zero _) =
            g ^ (3 * t + r.val) := by ext; rfl
        rw [hu, heFn_mod _ (3 * t + r.val) rfl, Nat.cast_add, Nat.cast_mul,
          show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul, zero_add, ZMod.natCast_zmod_val]
      · intro t₁ ht₁ t₂ ht₂ h
        rw [Finset.mem_range] at ht₁ ht₂
        have hu : g ^ (3 * t₁ + r.val) = g ^ (3 * t₂ + r.val) := Units.ext h
        have hlt1 : 3 * t₁ + r.val < N := by omega
        have hlt2 : 3 * t₂ + r.val < N := by omega
        have hmeq : (3 * t₁ + r.val) % N = (3 * t₂ + r.val) % N := by
          have hm0 := pow_eq_pow_iff_modEq.mp hu
          rwa [hord] at hm0
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmeq
        omega
      · intro x hx
        simp only [Set.mem_toFinset] at hx
        rcases hx with ⟨hx0, hidx⟩
        let e : ℕ := (eFn (Units.mk0 x hx0) : ℕ)
        have he_lt : e < N := (eFn (Units.mk0 x hx0)).isLt
        have he_mod : e % 3 = r.val := by
          simp only [idx, dif_neg hx0] at hidx
          have := congrArg ZMod.val hidx
          rwa [ZMod.val_natCast] at this
        refine ⟨e / 3, Finset.mem_range.mpr (by omega), ?_⟩
        have hde : 3 * (e / 3) + r.val = e := by rw [← he_mod]; exact Nat.div_add_mod e 3
        rw [hde]
        exact congrArg Units.val (heFn (Units.mk0 x hx0))
    rw [← hbij, Finset.card_range]

private def r3Val (r : ZMod 3) : ℤ :=
  if r = 0 then 2 else -1

private lemma zmod3_ne_02 : (0 : ZMod 3) ≠ 2 := by
  intro h; have : (0 : ℕ) = 2 := congrArg ZMod.val h; omega

private lemma zmod3_ne_12 : (1 : ZMod 3) ≠ 2 := by
  intro h; have : (1 : ℕ) = 2 := congrArg ZMod.val h; omega

private lemma zmod3_mem_012 (z : ZMod 3) : z ∈ ({0, 1, 2} : Finset (ZMod 3)) := by
  fin_cases z
  · exact Finset.mem_insert_self 0 _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self 2))

private lemma zmod3_sum_012 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ j ∈ ({0, 1, 2} : Finset (ZMod 3)), f j = f 0 + (f 1 + f 2) := by
  have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨zero_ne_one, zmod3_ne_02⟩
  have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by
    rw [Finset.mem_singleton]; exact zmod3_ne_12
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]

private lemma card_cube_roots {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card K = 4 ^ k) (idx : K → ZMod 3)
    (hidx_cube : ∀ x, x ≠ 0 → (idx x = 0 ↔ IsCubeElem x))
    {v : K} (hv : v ≠ 0) :
    ((Finset.univ.filter (fun u : K => u ^ 3 = v)).card : ℤ) = 1 + r3Val (idx v) := by
  by_cases hc : idx v = 0
  · simp only [r3Val, if_pos hc]
    obtain ⟨u₀, rfl⟩ := (hidx_cube v hv).mp hc
    have hu0 : u₀ ≠ 0 := fun h => hv (by rw [h]; norm_num)
    obtain ⟨w, hw⟩ := exists_f4_prim (K := K) hk hcard
    have hcard2 : Fintype.card K = 2 ^ (2 * k) := by
      rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    let _ : CharP K 2 := charP_two_of_card hcard2
    have hw3 : w ^ 3 = 1 := by
      calc w ^ 3 = w * (w ^ 2 + w) + w ^ 2 := by
            have : w * w + w ^ 2 = 0 := by rw [← sq, add_self_eq_zero]
            calc w ^ 3 = w * w ^ 2 + (w * w + w ^ 2) := by rw [this, add_zero]; ring
              _ = w * (w ^ 2 + w) + w ^ 2 := by ring
        _ = w + w ^ 2 := by rw [hw, mul_one]
        _ = 1 := by rw [add_comm, hw]
    have hw1 : w ≠ 1 := by rintro rfl; rw [one_pow, add_self_eq_zero] at hw; exact zero_ne_one hw
    have hw21 : w ^ 2 ≠ 1 := by
      intro h; rw [h] at hw
      have hw0 : w ≠ 0 := by
        rintro rfl; rw [zero_pow (by norm_num)] at h; exact zero_ne_one h
      exact hw0 (add_left_cancel (a := (1 : K)) (by rw [hw, add_zero]))
    have hww2 : w ≠ w ^ 2 := by
      intro h; rw [← h, add_self_eq_zero] at hw; exact zero_ne_one hw
    have hset : Finset.univ.filter (fun u : K => u ^ 3 = u₀ ^ 3) =
        {u₀, u₀ * w, u₀ * w ^ 2} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hu
        let z := u * u₀⁻¹
        have hz3 : z ^ 3 = 1 := by
          simp only [z, mul_pow, inv_pow, hu, mul_inv_cancel₀ (pow_ne_zero 3 hu0)]
        have hfac : (z + 1) * (z + w) * (z + w ^ 2) = 0 := by
          have hw2 : w ^ 2 = w + 1 :=
            eq_of_add_eq_zero_char2 (by rw [← add_assoc, hw, add_self_eq_zero])
          have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
          rw [hw2]
          calc (z + 1) * (z + w) * (z + (w + 1))
              = (z ^ 3 + 1) + (w ^ 2 + w + 1) * (z + 1) +
                  2 * (z ^ 2 * w + z ^ 2 + z * w - 1) := by ring
            _ = 0 := by
              rw [hz3, hw, add_self_eq_zero, zero_mul, h2z, zero_mul, add_zero, add_zero]
        have hu_z : u = u₀ * z := by simp only [z]; rw [mul_comm u, ← mul_assoc,
          mul_inv_cancel₀ hu0, one_mul]
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl (by rw [hu_z, eq_of_add_eq_zero_char2 h1, mul_one])
          · exact Or.inr (Or.inl (by rw [hu_z, eq_of_add_eq_zero_char2 h2]))
        · exact Or.inr (Or.inr (by rw [hu_z, eq_of_add_eq_zero_char2 h3]))
      · rintro (rfl | rfl | rfl)
        · rfl
        · rw [mul_pow, hw3, mul_one]
        · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hw3, one_pow, mul_one]
    have hd1 : u₀ ≠ u₀ * w := fun h => hw1 (mul_left_cancel₀ hu0 (by simpa using h.symm))
    have hd2 : u₀ ≠ u₀ * w ^ 2 := fun h => hw21 (mul_left_cancel₀ hu0 (by simpa using h.symm))
    have hd3 : u₀ * w ≠ u₀ * w ^ 2 := fun h => hww2 (mul_left_cancel₀ hu0 h)
    rw [hset, Finset.card_insert_of_notMem (by simp [hd1, hd2]),
      Finset.card_pair hd3]
    norm_num
  · simp only [r3Val, if_neg hc]
    have hemp : Finset.univ.filter (fun u : K => u ^ 3 = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ hu
      exact hc ((hidx_cube v hv).mpr ⟨u, hu⟩)
    rw [hemp, Finset.card_empty]
    norm_num

/-- Exact evaluation of Carlitz's cubic trace sums over every finite field `K` of cardinality `4^k`
(`k ≥ 1`): `∑_{x ∈ K} (-1)^{Tr(x^3)} = -2 (-2)^k`, and for every nonzero non-cube `a ∈ K`,
`∑_{x ∈ K} (-1)^{Tr(a x^3)} = (-2)^k`. -/
theorem carlitz_cubic_trace_sum {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) :
    (∑ x : K, traceSign (x ^ 3)) = -2 * (-2 : ℤ) ^ k ∧
      ∀ a : K, a ≠ 0 → ¬ IsCubeElem a →
        (∑ x : K, traceSign (a * x ^ 3)) = (-2 : ℤ) ^ k := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  have hcard2 : Fintype.card K = 2 ^ (2 * k) := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  let _ : CharP K 2 := charP_two_of_card hcard2
  have htr1 : traceSign (1 : K) = 1 := traceSign_one_even ⟨k, by ring⟩ hcard2
  let S : ℤ := ∑ x : K, traceSign (x ^ 3)
  have hS_sq : S ^ 2 = (2 * (2 : ℤ) ^ k) ^ 2 := by
    have hexp : S ^ 2 =
        ∑ h : K, traceSign (h ^ 3) * ∑ x : K, traceSign (x ^ 2 * h + x * h ^ 2) := by
      calc S ^ 2
          = ∑ x : K, ∑ y : K, traceSign (x ^ 3) * traceSign (y ^ 3) := by
            simp only [S, sq, Finset.sum_mul]
            exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        _ = ∑ x : K, ∑ h : K, traceSign (h ^ 3) * traceSign (x ^ 2 * h + x * h ^ 2) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            symm
            refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h => ?_)
            rw [← traceSign_add, ← traceSign_add]
            congr 1
            have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
            calc h ^ 3 + (x ^ 2 * h + x * h ^ 2)
                = x ^ 3 + (x + h) ^ 3 - 2 * (x ^ 3 + x ^ 2 * h + x * h ^ 2) := by ring
              _ = x ^ 3 + (Equiv.addLeft x h) ^ 3 := by rw [h2z, zero_mul, sub_zero]; rfl
        _ = ∑ h : K, traceSign (h ^ 3) * ∑ x : K, traceSign (x ^ 2 * h + x * h ^ 2) := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    have hinner : ∀ h : K, (∑ x : K, traceSign (x ^ 2 * h + x * h ^ 2)) =
        if h ^ 4 + h = 0 then (4 : ℤ) ^ k else 0 := by
      intro h
      obtain ⟨r, hr⟩ : ∃ r : K, r ^ 2 = h := sq_surjective_char2 h
      have hterm : ∀ x : K, traceSign (x ^ 2 * h + x * h ^ 2) =
          traceSign ((r + h ^ 2) * x) := by
        intro x
        rw [traceSign_add, ← hr, ← mul_pow, traceSign_frob, hr, ← traceSign_add]
        congr 1
        ring
      simp_rw [hterm]
      rw [sum_traceSign_mul, hcard, Nat.cast_pow, Nat.cast_ofNat]
      have hiff : r + h ^ 2 = 0 ↔ h ^ 4 + h = 0 := by
        constructor
        · intro h0
          have hsq : (r + h ^ 2) ^ 2 = 0 := by rw [h0, zero_pow (by norm_num)]
          rw [add_sq_char2, hr, ← pow_mul, add_comm] at hsq
          exact hsq
        · intro h0
          apply sq_injective_char2
          change (r + h ^ 2) ^ 2 = 0 ^ 2
          rw [zero_pow (by norm_num), add_sq_char2, hr, ← pow_mul, add_comm]
          exact h0
      by_cases hc : h ^ 4 + h = 0
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · rw [if_neg (mt hiff.mp hc), if_neg hc]
    obtain ⟨w, hw⟩ := exists_f4_prim (K := K) hk hcard
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have hw1 : w ≠ 1 := by rintro rfl; rw [one_pow, add_self_eq_zero] at hw; exact zero_ne_one hw
    have hw3 : w ^ 3 = 1 := by
      have hw2 : w ^ 2 = w + 1 :=
        eq_of_add_eq_zero_char2 (by rw [← add_assoc, hw, add_self_eq_zero])
      calc w ^ 3 = w * w ^ 2 := by ring
        _ = w * (w + 1) := by rw [hw2]
        _ = w ^ 2 + w := by ring
        _ = 1 := hw
    have hroots : Finset.univ.filter (fun h : K => h ^ 4 + h = 0) = {0, 1, w, w + 1} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hfac : h ^ 4 + h = h * (h + 1) * (h + w) * (h + (w + 1)) := by
        have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc h ^ 4 + h = h * (h + 1) * (h + w) * (h + (w + 1)) -
              (w ^ 2 + w + 1) * (h ^ 2 + h) -
              2 * ((w + 1) * h ^ 3 + w * h ^ 2 - h) := by ring
          _ = h * (h + 1) * (h + w) * (h + (w + 1)) := by
            rw [hw, add_self_eq_zero, zero_mul, h2z, zero_mul, sub_zero, sub_zero]
      rw [hfac]
      simp only [mul_eq_zero, add_eq_zero_iff_eq_char2]
      constructor
      · rintro (((h | h) | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | h | h)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    have hcard4 : ({0, 1, w, w + 1} : Finset K).card = 4 := by
      have h0w1 : (0 : K) ≠ w + 1 := fun h => hw1 (eq_of_add_eq_zero_char2 h.symm)
      have h1w1 : (1 : K) ≠ w + 1 := fun h =>
        hw0 (add_left_cancel (a := (1 : K)) (by rw [add_comm 1 w, ← h, add_zero]))
      have hww1 : w ≠ w + 1 := fun h =>
        one_ne_zero (add_left_cancel (a := w) (by rw [← h, add_zero]))
      simp [zero_ne_one, hw0.symm, h0w1, hw1.symm, h1w1, hww1]
    have hval4 : ∀ h ∈ ({0, 1, w, w + 1} : Finset K), traceSign (h ^ 3) = 1 := by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · simp [traceSign_zero]
      · simpa using htr1
      · rw [hw3]; exact htr1
      · have hw1_3 : (w + 1) ^ 3 = 1 := by
          have : w + 1 = w ^ 2 :=
            (eq_of_add_eq_zero_char2 (by rw [← add_assoc, hw, add_self_eq_zero])).symm
          rw [this, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hw3, one_pow]
        rw [hw1_3]; exact htr1
    rw [hexp]
    simp_rw [hinner, mul_ite, mul_zero]
    rw [← Finset.sum_filter, hroots,
      Finset.sum_congr rfl (fun h hh => by rw [hval4 h hh, one_mul]),
      Finset.sum_const, hcard4, nsmul_eq_mul]
    have h4eq : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4eq]
    ring
  obtain ⟨idx, hidx_mul, hidx_cube, _⟩ := exists_cubic_index hk hcard
  have hS_mod3 : S % 3 = 1 := by
    have h0 : S = 1 + ∑ x ∈ Finset.univ.erase (0 : K), traceSign (x ^ 3) := by
      simp only [S]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
      simp [traceSign_zero]
    have hfib : (∑ x ∈ Finset.univ.erase (0 : K), traceSign (x ^ 3)) =
        3 * ∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 0), traceSign v := by
      let Cset := Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 0)
      have hmaps : ∀ x ∈ Finset.univ.erase (0 : K), x ^ 3 ∈ Cset := by
        intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 3 hx0,
          (hidx_cube _ (pow_ne_zero 3 hx0)).mpr ⟨x, rfl⟩⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨hv0, hvc⟩ := (Finset.mem_filter.mp hv).2
      have hsame : ∑ x ∈ (Finset.univ.erase (0 : K)).filter (fun x => x ^ 3 = v),
          traceSign (x ^ 3) =
          ((Finset.univ.filter (fun x : K => x ^ 3 = v)).card : ℤ) * traceSign v := by
        have hfeq : (Finset.univ.erase (0 : K)).filter (fun x => x ^ 3 = v) =
            Finset.univ.filter (fun x => x ^ 3 = v) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            true_and]
          exact ⟨fun h => h.2, fun h => ⟨by rintro rfl; simp at h; exact hv0 h.symm, h⟩⟩
        rw [hfeq, Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hsame, card_cube_roots hk hcard idx hidx_cube hv0, r3Val, if_pos hvc]
      ring
    rw [h0, hfib]
    omega
  have htarget_sq : (-2 * (-2 : ℤ) ^ k) ^ 2 = (2 * (2 : ℤ) ^ k) ^ 2 := by
    have : (-2 : ℤ) ^ k = (-1 : ℤ) ^ k * (2 : ℤ) ^ k := by rw [← mul_pow]; norm_num
    rw [this]
    have h1 : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination 4 * ((2 : ℤ) ^ k) ^ 2 * h1
  have htarget_mod3 : (-2 * (-2 : ℤ) ^ k) % 3 = 1 := by
    have hm2 : (-2 : ℤ) ^ k % 3 = 1 := by
      exact neg_two_pow_emod_three k
    rw [Int.mul_emod, hm2]
    norm_num
  have hS_val : S = -2 * (-2 : ℤ) ^ k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hS_sq.trans htarget_sq.symm) with h | h
    · exact h
    · exfalso
      have : S % 3 = 2 := by rw [h]; omega
      omega
  refine ⟨hS_val, fun a ha hnc => ?_⟩
  have ha_idx : idx a ≠ 0 := mt (hidx_cube a ha).mp hnc
  have hcoset : ∀ r : ZMod 3,
      3 * (∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = r), traceSign v) =
        if r = 0 then -2 * (-2 : ℤ) ^ k - 1 else (-2 : ℤ) ^ k - 1 := by
    intro r
    have hc0 : 3 * (∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 0), traceSign v) =
        -2 * (-2 : ℤ) ^ k - 1 := by
      have h0 : S = 1 + 3 * ∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 0),
          traceSign v := by
        simp only [S]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, traceSign_zero]
        congr 1
        let C0 := Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 0)
        have hm0 : ∀ x ∈ Finset.univ.erase (0 : K), x ^ 3 ∈ C0 := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 3 (Finset.mem_erase.mp hx).1,
            (hidx_cube _ (pow_ne_zero 3 (Finset.mem_erase.mp hx).1)).mpr ⟨x, rfl⟩⟩
        rw [← Finset.sum_fiberwise_of_maps_to hm0, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v hv => ?_)
        obtain ⟨hv0, hvc⟩ := (Finset.mem_filter.mp hv).2
        have hfeq : (Finset.univ.erase (0 : K)).filter (fun x => x ^ 3 = v) =
            Finset.univ.filter (fun x => x ^ 3 = v) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            true_and]
          exact ⟨fun h => h.2, fun h => ⟨by rintro rfl; simp at h; exact hv0 h.symm, h⟩⟩
        rw [hfeq, Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
          Finset.sum_const, nsmul_eq_mul, card_cube_roots hk hcard idx hidx_cube hv0,
          r3Val, if_pos hvc]
        ring
      linarith
    have hc12 : (∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 1), traceSign v) =
        ∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 2), traceSign v := by
      apply Finset.sum_bij (fun v _ => v ^ 2)
      · intro v hv
        obtain ⟨hv0, hv1⟩ := (Finset.mem_filter.mp hv).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 hv0, ?_⟩
        rw [sq, hidx_mul v v hv0 hv0, hv1]; rfl
      · intro _ _ _ _ h; exact sq_injective_char2 h
      · intro w hw
        obtain ⟨hw0, hw2⟩ := (Finset.mem_filter.mp hw).2
        obtain ⟨v, rfl⟩ : ∃ v : K, v ^ 2 = w := sq_surjective_char2 w
        have hv0 : v ≠ 0 := fun h => hw0 (by rw [h]; norm_num)
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, ?_⟩, rfl⟩
        rw [sq, hidx_mul v v hv0 hv0] at hw2
        have : ∀ z : ZMod 3, z + z = 2 → z = 1 := by
          intro z hz
          fin_cases z <;> trivial
        exact this (idx v) hw2
      · intro v _; exact (traceSign_frob v).symm
    have htot : (∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 0), traceSign v) +
        (∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 1), traceSign v) +
        (∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 2), traceSign v) = -1 := by
      have hall := sum_traceSign_eq_zero (K := K)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), traceSign_zero] at hall
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.erase (0 : K)) (t := ({0, 1, 2} : Finset (ZMod 3)))
        (g := idx) (fun x _ => zmod3_mem_012 (idx x)) traceSign
      rw [zmod3_sum_012] at hfib
      have hflt : ∀ j : ZMod 3, (Finset.univ.erase (0 : K)).filter (fun x => idx x = j) =
          Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = j) := fun j => by
        ext v; simp
      rw [hflt 0, hflt 1, hflt 2, ← add_assoc] at hfib
      linarith
    have hc1 : 3 * (∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 1), traceSign v) =
        (-2 : ℤ) ^ k - 1 := by linarith
    have hc2 : 3 * (∑ v ∈ Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = 2), traceSign v) =
        (-2 : ℤ) ^ k - 1 := by linarith
    fin_cases r
    · exact hc0
    · exact hc1
    · exact hc2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, traceSign_zero]
  let Ca := Finset.univ.filter (fun v : K => v ≠ 0 ∧ idx v = idx a)
  have hma : ∀ x ∈ Finset.univ.erase (0 : K), a * x ^ 3 ∈ Ca := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero ha (pow_ne_zero 3 hx0), ?_⟩
    rw [hidx_mul a (x ^ 3) ha (pow_ne_zero 3 hx0),
      (hidx_cube (x ^ 3) (pow_ne_zero 3 hx0)).mpr ⟨x, rfl⟩, add_zero]
  have hca_sum : (∑ x ∈ Finset.univ.erase (0 : K), traceSign (a * x ^ 3)) =
      3 * ∑ v ∈ Ca, traceSign v := by
    rw [← Finset.sum_fiberwise_of_maps_to hma, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    obtain ⟨hv0, hva⟩ := (Finset.mem_filter.mp hv).2
    have hcard_f : ((Finset.univ.erase (0 : K)).filter (fun x => a * x ^ 3 = v)).card =
        (Finset.univ.filter (fun x : K => x ^ 3 = a⁻¹ * v)).card := by
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨_, h⟩; rw [← h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · intro h
        refine ⟨by rintro rfl; simp [ha, hv0] at h, ?_⟩
        rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    have hav_idx : idx (a⁻¹ * v) = 0 := by
      have hai : idx a⁻¹ + idx a = 0 := by
        rw [← hidx_mul a⁻¹ a (inv_ne_zero ha) ha, inv_mul_cancel₀ ha]
        exact (hidx_cube 1 one_ne_zero).mpr ⟨1, one_pow 3⟩
      rw [hidx_mul a⁻¹ v (inv_ne_zero ha) hv0, hva, hai]
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
      Finset.sum_const, nsmul_eq_mul, hcard_f,
      card_cube_roots hk hcard idx hidx_cube (mul_ne_zero (inv_ne_zero ha) hv0),
      r3Val, if_pos hav_idx]
    ring
  rw [hca_sum, hcoset (idx a), if_neg ha_idx]
  ring

private lemma cubic_jacobi_and_hybrid {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card K = 4 ^ k) (idx : K → ZMod 3)
    (hidx_mul : ∀ x y, x ≠ 0 → y ≠ 0 → idx (x * y) = idx x + idx y)
    (hidx_cube : ∀ x, x ≠ 0 → (idx x = 0 ↔ IsCubeElem x))
    (hidx_card : ∀ r : ZMod 3, {x : K | x ≠ 0 ∧ idx x = r}.ncard = (4 ^ k - 1) / 3) :
    let U := Finset.univ.erase (0 : K)
    let U01 := (Finset.univ.erase (0 : K)).erase 1
    let gsum : ZMod 3 → ℤ := fun j =>
      ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = j), traceSign x
    (∑ x ∈ U, r3Val (idx x) = 0) ∧
      (∑ x ∈ U, traceSign x * r3Val (idx x) = -2 * (-2 : ℤ) ^ k) ∧
      (gsum 0 = (-2 * (-2 : ℤ) ^ k - 1) / 3 ∧ gsum 1 = ((-2 : ℤ) ^ k - 1) / 3 ∧
        gsum 2 = ((-2 : ℤ) ^ k - 1) / 3) ∧
      (∀ s₁ ∈ U01, ∑ s₂ ∈ U.erase (1 + s₁), r3Val (idx (s₁ * s₂ * (1 + s₁ + s₂))) =
        -(-2 : ℤ) ^ k * r3Val (idx (s₁ * (1 + s₁)⁻¹))) ∧
      (∑ v ∈ U01, traceSign (1 + v)⁻¹ * r3Val (idx v) = -2 * kloostermanLucas k) := by
  intro U U01 gsum
  obtain ⟨hcub, hncub⟩ := carlitz_cubic_trace_sum hk hcard
  have hcard2 : Fintype.card K = 2 ^ (2 * k) := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hidx1 : idx 1 = 0 := (hidx_cube 1 one_ne_zero).mpr ⟨1, one_pow 3⟩
  have hidx_inv : ∀ x : K, x ≠ 0 → idx x⁻¹ = -idx x := by
    intro x hx
    apply eq_neg_of_add_eq_zero_left
    rw [← hidx_mul x⁻¹ x (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hidx1]
  have hr3_neg : ∀ r : ZMod 3, r3Val (-r) = r3Val r := by
    intro r; fin_cases r <;> rfl
  have hcoset_card : ∀ r : ZMod 3,
      (Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = r)).card = (4 ^ k - 1) / 3 := by
    intro r
    rw [← hidx_card r, Set.ncard_eq_toFinset_card']
    congr 1; ext x; simp
  have hpart_U : ∀ (f : K → ℤ), ∑ x ∈ U, f x =
      (∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = 0), f x) +
      (∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = 1), f x) +
      (∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = 2), f x) := by
    intro f
    have hfib := Finset.sum_fiberwise_of_maps_to (s := U) (t := ({0, 1, 2} : Finset (ZMod 3)))
      (g := idx) (fun x _ => zmod3_mem_012 (idx x)) f
    rw [zmod3_sum_012] at hfib
    have hflt : ∀ j : ZMod 3, U.filter (fun x => idx x = j) =
        Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = j) := fun j => by ext x; simp [U]
    rw [hflt 0, hflt 1, hflt 2, ← add_assoc] at hfib
    exact hfib.symm
  have hsum_r3 : ∑ x ∈ U, r3Val (idx x) = 0 := by
    rw [hpart_U]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = 0), r3Val (idx x) =
        2 * (((4 ^ k - 1) / 3 : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl (fun x hx =>
          show r3Val (idx x) = 2 by rw [(Finset.mem_filter.mp hx).2.2]; rfl),
        Finset.sum_const, hcoset_card 0, nsmul_eq_mul, mul_comm]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = 1), r3Val (idx x) =
        -(((4 ^ k - 1) / 3 : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl (fun x hx =>
          show r3Val (idx x) = -1 by rw [(Finset.mem_filter.mp hx).2.2]; rfl),
        Finset.sum_const, hcoset_card 1, nsmul_eq_mul]; ring
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = 2), r3Val (idx x) =
        -(((4 ^ k - 1) / 3 : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl (fun x hx =>
          show r3Val (idx x) = -1 by rw [(Finset.mem_filter.mp hx).2.2]; rfl),
        Finset.sum_const, hcoset_card 2, nsmul_eq_mul]; ring
    rw [h0, h1, h2]; ring
  have hsum_tr_r3 : ∑ x ∈ U, traceSign x * r3Val (idx x) = -2 * (-2 : ℤ) ^ k := by
    have hrewrite : ∀ x ∈ U, traceSign x * (1 + r3Val (idx x)) =
        ∑ u ∈ Finset.univ.filter (fun u : K => u ^ 3 = x), traceSign (u ^ 3) := by
      intro x hx
      rw [← card_cube_roots hk hcard idx hidx_cube (Finset.mem_erase.mp hx).1,
        Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have htot : ∑ x ∈ U, traceSign x * (1 + r3Val (idx x)) = -2 * (-2 : ℤ) ^ k - 1 := by
      have hflt_u : ∀ x ∈ U, Finset.univ.filter (fun u : K => u ^ 3 = x) =
          U.filter (fun u : K => u ^ 3 = x) := fun x hx => by
        ext u; simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
          and_true]
        exact ⟨fun h => ⟨fun hu => (Finset.mem_erase.mp hx).1 (by rw [← h, hu]; norm_num), h⟩,
          fun h => h.2⟩
      rw [Finset.sum_congr rfl (fun x hx => (hrewrite x hx).trans (by rw [hflt_u x hx])),
        Finset.sum_fiberwise_of_maps_to (s := U) (g := fun u : K => u ^ 3)
          (fun u hu => Finset.mem_erase.mpr
            ⟨pow_ne_zero 3 (Finset.mem_erase.mp hu).1, Finset.mem_univ _⟩)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at hcub
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, traceSign_zero] at hcub
      linarith
    have hsum_U : ∑ x ∈ U, traceSign x = -1 := by
      have h := sum_traceSign_eq_zero (K := K)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), traceSign_zero] at h
      linarith
    have hexp : ∑ x ∈ U, traceSign x * (1 + r3Val (idx x)) =
        (∑ x ∈ U, traceSign x) + ∑ x ∈ U, traceSign x * r3Val (idx x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    linarith
  have hg_vals : gsum 0 = (-2 * (-2 : ℤ) ^ k - 1) / 3 ∧ gsum 1 = ((-2 : ℤ) ^ k - 1) / 3 ∧
      gsum 2 = ((-2 : ℤ) ^ k - 1) / 3 := by
    have htot : gsum 0 + gsum 1 + gsum 2 = -1 := by
      have h := sum_traceSign_eq_zero (K := K)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), traceSign_zero] at h
      have hp := hpart_U traceSign
      linarith
    have hr3g : 2 * gsum 0 - gsum 1 - gsum 2 = -2 * (-2 : ℤ) ^ k := by
      rw [← hsum_tr_r3, hpart_U]
      have h0 : ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = 0),
          traceSign x * r3Val (idx x) = 2 * gsum 0 := by
        simp only [gsum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x hx => by
          simp [r3Val, (Finset.mem_filter.mp hx).2.2, mul_comm])
      have h1 : ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = 1),
          traceSign x * r3Val (idx x) = -gsum 1 := by
        simp only [gsum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [(Finset.mem_filter.mp hx).2.2, show r3Val 1 = -1 from rfl]; ring
      have h2 : ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = 2),
          traceSign x * r3Val (idx x) = -gsum 2 := by
        simp only [gsum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [(Finset.mem_filter.mp hx).2.2, show r3Val 2 = -1 from rfl]; ring
      rw [h0, h1, h2]; ring
    have hg12 : gsum 1 = gsum 2 := by
      apply Finset.sum_bij (fun x _ => x ^ 2)
      · intro x hx
        obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 hx0, ?_⟩
        rw [sq, hidx_mul x x hx0 hx0, hx1]; rfl
      · intro _ _ _ _ h; exact sq_injective_char2 h
      · intro y hy
        obtain ⟨hy0, hy2⟩ := (Finset.mem_filter.mp hy).2
        obtain ⟨x, rfl⟩ : ∃ x : K, x ^ 2 = y := sq_surjective_char2 y
        have hx0 : x ≠ 0 := fun h => hy0 (by rw [h]; norm_num)
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, ?_⟩, rfl⟩
        rw [sq, hidx_mul x x hx0 hx0] at hy2
        have h21 : ∀ z : ZMod 3, z + z = 2 → z = 1 := by intro z hz; fin_cases z <;> trivial
        exact h21 (idx x) hy2
      · intro x _; exact (traceSign_frob x).symm
    exact ⟨by omega, by omega, by omega⟩
  have hjacobi : ∀ r : ZMod 3,
      ∑ t ∈ U01, r3Val (r + idx (t * (1 + t))) = -(-2 : ℤ) ^ k * r3Val r := by
    let jfn : ZMod 3 → ℤ := fun j =>
      ((U01.filter (fun t => idx (t * (1 + t)) = j)).card : ℤ)
    have hj12 : jfn 1 = jfn 2 := by
      simp only [jfn]; congr 1
      apply Finset.card_bij (fun t _ => t ^ 2)
      · intro t ht
        obtain ⟨htU, hti⟩ := Finset.mem_filter.mp ht
        have ht1 : t ≠ 1 := (Finset.mem_erase.mp htU).1
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp htU).2).1
        have ht1_nz : 1 + t ≠ 0 := fun h => ht1 (eq_of_add_eq_zero_char2 h).symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h => ht1 (sq_injective_char2 (by simpa using h)),
           Finset.mem_erase.mpr ⟨pow_ne_zero 2 ht0, Finset.mem_univ _⟩⟩, ?_⟩
        have hsq : t ^ 2 * (1 + t ^ 2) = (t * (1 + t)) ^ 2 := by
          rw [mul_pow, add_sq_char2, one_pow]
        rw [hsq, sq, hidx_mul _ _ (mul_ne_zero ht0 ht1_nz) (mul_ne_zero ht0 ht1_nz), hti]; rfl
      · intro _ _ _ _ h; exact sq_injective_char2 h
      · intro s hs
        obtain ⟨hsU, hsi⟩ := Finset.mem_filter.mp hs
        have hs1 : s ≠ 1 := (Finset.mem_erase.mp hsU).1
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hsU).2).1
        obtain ⟨t, rfl⟩ := sq_surjective_char2 s
        have ht0 : t ≠ 0 := fun h => hs0 (by rw [h]; norm_num)
        have ht1 : t ≠ 1 := fun h => hs1 (by rw [h]; norm_num)
        have ht1_nz : 1 + t ≠ 0 := fun h => ht1 (eq_of_add_eq_zero_char2 h).symm
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht1,
          Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ _⟩⟩, ?_⟩, rfl⟩
        have hsq : t ^ 2 * (1 + t ^ 2) = (t * (1 + t)) ^ 2 := by
          rw [mul_pow, add_sq_char2, one_pow]
        rw [hsq, sq, hidx_mul _ _ (mul_ne_zero ht0 ht1_nz) (mul_ne_zero ht0 ht1_nz)] at hsi
        have h21 : ∀ z : ZMod 3, z + z = 2 → z = 1 := by intro z hz; fin_cases z <;> trivial
        exact h21 _ hsi
    have hj_eval : 2 * jfn 0 - jfn 1 - jfn 2 = -2 * (-2 : ℤ) ^ k := by
      let g1 : ℤ := ∑ x ∈ U, traceSign x * (if idx x = 0 then 2 else -1)
      have hg1_val : g1 = -2 * (-2 : ℤ) ^ k := hsum_tr_r3
      let omega_sum : ℤ :=
        ∑ xy ∈ U ×ˢ U, traceSign (xy.1 + xy.2) * r3Val (idx (xy.1 * xy.2))
      have hom_direct : omega_sum = 2 * ((-2 : ℤ) ^ k) ^ 2 := by
        have hsp : ∀ j : ZMod 3,
            ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = j), traceSign x = gsum j :=
          fun _ => rfl
        have hprod_sum : omega_sum =
            2 * (gsum 0 ^ 2 + 2 * gsum 1 * gsum 2) -
              (gsum 2 ^ 2 + 2 * gsum 0 * gsum 1) -
              (gsum 1 ^ 2 + 2 * gsum 0 * gsum 2) := by
          simp only [omega_sum]
          rw [Finset.sum_product]
          have hrow : ∀ x ∈ U, ∑ y ∈ U, traceSign (x + y) * r3Val (idx (x * y)) =
              traceSign x * ∑ y ∈ U, traceSign y * r3Val (idx x + idx y) := by
            intro x hx
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y hy => ?_)
            rw [traceSign_add, hidx_mul x y (Finset.mem_erase.mp hx).1
              (Finset.mem_erase.mp hy).1, mul_assoc]
          rw [Finset.sum_congr rfl hrow, hpart_U]
          have hinner_j : ∀ i : ZMod 3,
              ∑ y ∈ U, traceSign y * r3Val (i + idx y) =
                r3Val i * gsum 0 + r3Val (i + 1) * gsum 1 + r3Val (i + 2) * gsum 2 := by
            intro i
            rw [hpart_U]
            congr 1
            · congr 1
              · simp only [gsum, Finset.mul_sum]
                exact Finset.sum_congr rfl (fun y hy => by
                  rw [(Finset.mem_filter.mp hy).2.2, add_zero, mul_comm])
              · simp only [gsum, Finset.mul_sum]
                exact Finset.sum_congr rfl (fun y hy => by
                  rw [(Finset.mem_filter.mp hy).2.2, mul_comm])
            · simp only [gsum, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun y hy => by
                rw [(Finset.mem_filter.mp hy).2.2, mul_comm])
          have hci : ∀ i : ZMod 3,
              ∑ x ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ idx x = i),
                traceSign x * ∑ y ∈ U, traceSign y * r3Val (idx x + idx y) =
              gsum i * (r3Val i * gsum 0 + r3Val (i + 1) * gsum 1 + r3Val (i + 2) * gsum 2) := by
            intro i
            rw [Finset.sum_congr rfl (fun x hx => by
              rw [(Finset.mem_filter.mp hx).2.2, hinner_j i]), ← Finset.sum_mul]
          have hr0 : r3Val 0 = 2 := rfl
          have hr1 : r3Val 1 = -1 := rfl
          have hr2 : r3Val 2 = -1 := rfl
          have ha11 : (1 + 1 : ZMod 3) = 2 := rfl
          have ha12 : (1 + 2 : ZMod 3) = 0 := rfl
          have ha21 : (2 + 1 : ZMod 3) = 0 := rfl
          have ha22 : (2 + 2 : ZMod 3) = 1 := rfl
          rw [hci 0, hci 1, hci 2, zero_add, zero_add, ha11, ha12, ha21, ha22, hr0, hr1, hr2]
          ring
        have h3g0 : 3 * gsum 0 = -2 * (-2 : ℤ) ^ k - 1 := by
          have h3 : (3 : ℤ) ∣ -2 * (-2 : ℤ) ^ k - 1 := by
            have hm : (-2 : ℤ) ^ k % 3 = 1 := by
              exact neg_two_pow_emod_three k
            omega
          rw [hg_vals.1]; exact Int.mul_ediv_cancel' h3
        have h3g1 : 3 * gsum 1 = (-2 : ℤ) ^ k - 1 := by
          have h3 : (3 : ℤ) ∣ (-2 : ℤ) ^ k - 1 := by
            have hm : (-2 : ℤ) ^ k % 3 = 1 := by
              exact neg_two_pow_emod_three k
            omega
          rw [hg_vals.2.1]; exact Int.mul_ediv_cancel' h3
        have h3g2 : 3 * gsum 2 = (-2 : ℤ) ^ k - 1 := by
          have hg12 : gsum 2 = gsum 1 := hg_vals.2.2.trans hg_vals.2.1.symm
          linarith
        have h9 : 9 * omega_sum = 18 * ((-2 : ℤ) ^ k) ^ 2 := by
          rw [hprod_sum]
          have : 9 * (2 * (gsum 0 ^ 2 + 2 * gsum 1 * gsum 2) -
              (gsum 2 ^ 2 + 2 * gsum 0 * gsum 1) - (gsum 1 ^ 2 + 2 * gsum 0 * gsum 2)) =
              2 * ((3 * gsum 0) ^ 2 + 2 * (3 * gsum 1) * (3 * gsum 2)) -
              ((3 * gsum 2) ^ 2 + 2 * (3 * gsum 0) * (3 * gsum 1)) -
              ((3 * gsum 1) ^ 2 + 2 * (3 * gsum 0) * (3 * gsum 2)) := by ring
          rw [this, h3g0, h3g1, h3g2]; ring
        linarith
      have hom_jac : omega_sum = -(-2 : ℤ) ^ k * (2 * jfn 0 - jfn 1 - jfn 2) := by
        let diag := (U ×ˢ U).filter (fun xy => xy.1 = xy.2)
        let off := (U ×ˢ U).filter (fun xy => ¬ xy.1 = xy.2)
        have hsplit : omega_sum =
            (∑ xy ∈ diag, traceSign (xy.1 + xy.2) * r3Val (idx (xy.1 * xy.2))) +
            (∑ xy ∈ off, traceSign (xy.1 + xy.2) * r3Val (idx (xy.1 * xy.2))) := by
          simp only [omega_sum, diag, off]
          exact (Finset.sum_filter_add_sum_filter_not (U ×ˢ U) (fun xy => xy.1 = xy.2) _).symm
        have hdiag0 : ∑ xy ∈ diag, traceSign (xy.1 + xy.2) * r3Val (idx (xy.1 * xy.2)) = 0 := by
          have hbij : ∑ xy ∈ diag, traceSign (xy.1 + xy.2) * r3Val (idx (xy.1 * xy.2)) =
              ∑ x ∈ U, r3Val (idx x) := by
            symm
            apply Finset.sum_bij (fun x _ => (x, x))
            · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩
            · intro _ _ _ _ h; exact congrArg Prod.fst h
            · rintro ⟨x, y⟩ hxy
              obtain ⟨hp, hxy_eq⟩ := Finset.mem_filter.mp hxy
              dsimp only at hxy_eq; subst hxy_eq
              exact ⟨x, (Finset.mem_product.mp hp).1, rfl⟩
            · intro x hx
              have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
              rw [add_self_eq_zero, traceSign_zero, one_mul, hidx_mul x x hx0 hx0]
              have : ∀ z : ZMod 3, r3Val (z + z) = r3Val z := by intro z; fin_cases z <;> rfl
              rw [this]
          rw [hbij, hsum_r3]
        have hoff : ∑ xy ∈ off, traceSign (xy.1 + xy.2) * r3Val (idx (xy.1 * xy.2)) =
            ∑ zt ∈ U ×ˢ U01, traceSign zt.1 * r3Val (idx (zt.1 ^ 2) + idx (zt.2 * (1 + zt.2))) := by
          symm
          apply Finset.sum_bij (fun zt _ => (zt.1 * zt.2, zt.1 * (1 + zt.2)))
          · rintro ⟨z, t⟩ hzt
            rcases Finset.mem_product.mp hzt with ⟨hzU, htU⟩
            have hz0 : z ≠ 0 := (Finset.mem_erase.mp hzU).1
            have ht1 : t ≠ 1 := (Finset.mem_erase.mp htU).1
            have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp htU).2).1
            have ht1_nz : 1 + t ≠ 0 := fun h => ht1 (eq_of_add_eq_zero_char2 h).symm
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_erase.mpr ⟨mul_ne_zero hz0 ht0, Finset.mem_univ _⟩,
               Finset.mem_erase.mpr ⟨mul_ne_zero hz0 ht1_nz, Finset.mem_univ _⟩⟩, ?_⟩
            intro heq
            have : t = 1 + t := mul_left_cancel₀ hz0 heq
            exact one_ne_zero (add_right_cancel (by rw [← this, zero_add] : 1 + t = 0 + t))
          · rintro ⟨z₁, t₁⟩ h₁ ⟨z₂, t₂⟩ h₂ h
            have hz1_0 : z₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp h₁).1).1
            have hfst : z₁ * t₁ = z₂ * t₂ := congrArg Prod.fst h
            have hsnd : z₁ * (1 + t₁) = z₂ * (1 + t₂) := congrArg Prod.snd h
            have hz : z₁ = z₂ := by
              have hsum := congrArg₂ (· + ·) hfst hsnd
              simp only [mul_add, mul_one] at hsum
              have hl : z₁ * t₁ + (z₁ + z₁ * t₁) = z₁ := by
                rw [add_comm z₁, ← add_assoc, add_self_eq_zero, zero_add]
              have hr : z₂ * t₂ + (z₂ + z₂ * t₂) = z₂ := by
                rw [add_comm z₂, ← add_assoc, add_self_eq_zero, zero_add]
              rwa [hl, hr] at hsum
            subst hz
            exact Prod.ext rfl (mul_left_cancel₀ hz1_0 hfst)
          · rintro ⟨x, y⟩ hxy
            obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hxy
            have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
            have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
            let z := x + y
            have hz0 : z ≠ 0 := fun h => hne (eq_of_add_eq_zero_char2 h)
            let t := z⁻¹ * x
            have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero hz0) hx0
            have ht1 : t ≠ 1 := by
              intro h1
              have : x = z := by
                have := congrArg (z * ·) h1
                simpa [t, ← mul_assoc, mul_inv_cancel₀ hz0] using this
              exact hy0 (add_left_cancel (a := x) (by
                calc x + y = z := rfl
                  _ = x + 0 := by rw [← this, add_zero]))
            refine ⟨(z, t), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ _⟩,
              Finset.mem_erase.mpr ⟨ht1, Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ _⟩⟩⟩, ?_⟩
            have hzt : z * t = x := by simp only [t, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
            ext
            · exact hzt
            · rw [mul_add, mul_one, hzt]
              simp only [z]
              rw [add_comm x y, add_assoc, add_self_eq_zero, add_zero]
          · rintro ⟨z, t⟩ hzt
            rcases Finset.mem_product.mp hzt with ⟨hzU, htU⟩
            have hz0 : z ≠ 0 := (Finset.mem_erase.mp hzU).1
            have ht1 : t ≠ 1 := (Finset.mem_erase.mp htU).1
            have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp htU).2).1
            have ht1_nz : 1 + t ≠ 0 := fun h => ht1 (eq_of_add_eq_zero_char2 h).symm
            have hadd : z * t + z * (1 + t) = z := by
              rw [mul_add, mul_one, add_comm z, ← add_assoc, add_self_eq_zero, zero_add]
            have hmul : z * t * (z * (1 + t)) = z ^ 2 * (t * (1 + t)) := by ring
            rw [hadd, hmul, hidx_mul (z ^ 2) (t * (1 + t)) (pow_ne_zero 2 hz0)
              (mul_ne_zero ht0 ht1_nz)]
        rw [hsplit, hdiag0, zero_add, hoff, Finset.sum_product, Finset.sum_comm]
        have hcol : ∀ t ∈ U01,
            ∑ z ∈ U, traceSign z * r3Val (idx (z ^ 2) + idx (t * (1 + t))) =
            -(-2 : ℤ) ^ k * r3Val (idx (t * (1 + t))) := by
          intro t _
          have hrw : ∀ z ∈ U, r3Val (idx (z ^ 2) + idx (t * (1 + t))) =
              r3Val (idx z - idx (t * (1 + t))) := by
            intro z hz
            have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
            rw [sq, hidx_mul z z hz0 hz0]
            have : ∀ a b : ZMod 3, r3Val (a + a + b) = r3Val (a - b) := by
              intro a b; fin_cases a <;> fin_cases b <;> rfl
            exact this (idx z) _
          rw [Finset.sum_congr rfl (fun z hz => by rw [hrw z hz]), hpart_U]
          have hcj : ∀ j : ZMod 3,
              ∑ z ∈ Finset.univ.filter (fun z : K => z ≠ 0 ∧ idx z = j),
                traceSign z * r3Val (idx z - idx (t * (1 + t))) =
              gsum j * r3Val (j - idx (t * (1 + t))) := fun j => by
            rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2.2]),
              ← Finset.sum_mul]
          rw [hcj 0, hcj 1, hcj 2]
          have h3g0 : 3 * gsum 0 = -2 * (-2 : ℤ) ^ k - 1 := by
            have hm : (-2 : ℤ) ^ k % 3 = 1 := by
              exact neg_two_pow_emod_three k
            rw [hg_vals.1]; exact Int.mul_ediv_cancel' (by omega)
          have h3g1 : 3 * gsum 1 = (-2 : ℤ) ^ k - 1 := by
            have hm : (-2 : ℤ) ^ k % 3 = 1 := by
              exact neg_two_pow_emod_three k
            rw [hg_vals.2.1]; exact Int.mul_ediv_cancel' (by omega)
          have h3g2 : gsum 2 = gsum 1 := hg_vals.2.2.trans hg_vals.2.1.symm
          rw [h3g2]
          have hcase : ∀ z : ZMod 3,
              gsum 0 * r3Val (0 - z) + gsum 1 * r3Val (1 - z) + gsum 1 * r3Val (2 - z) =
                -(-2 : ℤ) ^ k * r3Val z := by
            intro z; fin_cases z
            · change gsum 0 * 2 + gsum 1 * (-1) + gsum 1 * (-1) = -(-2 : ℤ) ^ k * 2; linarith
            · change gsum 0 * (-1) + gsum 1 * 2 + gsum 1 * (-1) = -(-2 : ℤ) ^ k * (-1); linarith
            · change gsum 0 * (-1) + gsum 1 * (-1) + gsum 1 * 2 = -(-2 : ℤ) ^ k * (-1); linarith
          exact hcase (idx (t * (1 + t)))
        rw [Finset.sum_congr rfl hcol, ← Finset.mul_sum]
        congr 1
        have hfib := Finset.sum_fiberwise_of_maps_to (s := U01)
          (t := ({0, 1, 2} : Finset (ZMod 3))) (g := fun t => idx (t * (1 + t)))
          (fun t _ => zmod3_mem_012 (idx (t * (1 + t))))
          (fun t => r3Val (idx (t * (1 + t))))
        rw [← hfib, zmod3_sum_012]
        have hfj : ∀ j : ZMod 3,
            ∑ t ∈ U01.filter (fun t => idx (t * (1 + t)) = j), r3Val (idx (t * (1 + t))) =
            r3Val j * jfn j := fun j => by
          rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hfj 0, hfj 1, hfj 2,
          show r3Val 0 = 2 from rfl, show r3Val 1 = -1 from rfl, show r3Val 2 = -1 from rfl]
        ring
      have hnz : (-2 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      apply mul_left_cancel₀ (neg_ne_zero.mpr hnz)
      rw [← hom_jac, hom_direct]; ring
    intro r
    have hfib := Finset.sum_fiberwise_of_maps_to (s := U01)
      (t := ({0, 1, 2} : Finset (ZMod 3))) (g := fun t => idx (t * (1 + t)))
      (fun t _ => zmod3_mem_012 (idx (t * (1 + t))))
      (fun t => r3Val (r + idx (t * (1 + t))))
    rw [← hfib, zmod3_sum_012]
    have hfj : ∀ j : ZMod 3,
        ∑ t ∈ U01.filter (fun t => idx (t * (1 + t)) = j), r3Val (r + idx (t * (1 + t))) =
        r3Val (r + j) * jfn j := fun j => by
      rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hfj 0, hfj 1, hfj 2]
    have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by
      fin_cases r
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hrv0 : r3Val 0 = 2 := rfl
    have hrv1 : r3Val 1 = -1 := rfl
    have hrv2 : r3Val 2 = -1 := rfl
    rcases hr012 with rfl | rfl | rfl
    · rw [zero_add, zero_add, zero_add, hrv0, hrv1, hrv2]; linarith
    · rw [add_zero, show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) + 2 = 0 from rfl,
        hrv0, hrv1, hrv2]
      linarith
    · rw [add_zero, show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) + 2 = 1 from rfl,
        hrv0, hrv1, hrv2]
      linarith
  refine ⟨hsum_r3, hsum_tr_r3, hg_vals, ?_, ?_⟩
  · intro s₁ hs₁
    have hs1_1 : s₁ ≠ 1 := (Finset.mem_erase.mp hs₁).1
    have hs1_0 : s₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs₁).2).1
    have h1s1 : 1 + s₁ ≠ 0 := fun h => hs1_1 (eq_of_add_eq_zero_char2 h).symm
    have hbij : ∑ s₂ ∈ U.erase (1 + s₁), r3Val (idx (s₁ * s₂ * (1 + s₁ + s₂))) =
        ∑ t ∈ U01, r3Val (idx (s₁ * (1 + s₁)⁻¹) + idx (t * (1 + t))) := by
      symm
      apply Finset.sum_bij (fun t _ => (1 + s₁) * t)
      · intro t ht
        have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        exact Finset.mem_erase.mpr
          ⟨fun h => ht1 (mul_left_cancel₀ h1s1 (by simpa using h)),
           Finset.mem_erase.mpr ⟨mul_ne_zero h1s1 ht0, Finset.mem_univ _⟩⟩
      · intro _ _ _ _ h; exact mul_left_cancel₀ h1s1 h
      · intro s₂ hs₂
        have hs2_ne : s₂ ≠ 1 + s₁ := (Finset.mem_erase.mp hs₂).1
        have hs2_0 : s₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs₂).2).1
        refine ⟨(1 + s₁)⁻¹ * s₂, Finset.mem_erase.mpr
          ⟨fun h => hs2_ne (by
            have := congrArg ((1 + s₁) * ·) h
            simpa [← mul_assoc, mul_inv_cancel₀ h1s1] using this),
           Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero h1s1) hs2_0, Finset.mem_univ _⟩⟩,
          by rw [← mul_assoc, mul_inv_cancel₀ h1s1, one_mul]⟩
      · intro t ht
        have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        have ht1_nz : 1 + t ≠ 0 := fun h => ht1 (eq_of_add_eq_zero_char2 h).symm
        have hfac : s₁ * ((1 + s₁) * t) * (1 + s₁ + (1 + s₁) * t) =
            s₁ * (1 + s₁) ^ 2 * (t * (1 + t)) := by ring
        rw [hfac, hidx_mul _ _ (mul_ne_zero hs1_0 (pow_ne_zero 2 h1s1)) (mul_ne_zero ht0 ht1_nz),
          hidx_mul s₁ ((1 + s₁) ^ 2) hs1_0 (pow_ne_zero 2 h1s1), sq, hidx_mul _ _ h1s1 h1s1,
          hidx_mul s₁ (1 + s₁)⁻¹ hs1_0 (inv_ne_zero h1s1), hidx_inv (1 + s₁) h1s1]
        have h2neg : ∀ z : ZMod 3, z + z = -z := by intro z; fin_cases z <;> rfl
        rw [h2neg]
    rw [hbij, hjacobi]
  · obtain ⟨w, hw⟩ := exists_f4_prim (K := K) hk hcard
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have hw1 : w ≠ 1 := by rintro rfl; rw [one_pow, add_self_eq_zero] at hw; exact zero_ne_one hw
    have hw2_eq : w ^ 2 = w + 1 :=
      eq_of_add_eq_zero_char2 (by rw [← add_assoc, hw, add_self_eq_zero])
    have hw3 : w ^ 3 = 1 := by calc w ^ 3 = w * w ^ 2 := by ring
      _ = w * (w + 1) := by rw [hw2_eq]
      _ = w ^ 2 + w := by ring
      _ = 1 := hw
    have hlift : ∑ v ∈ U01, traceSign (1 + v)⁻¹ * (1 + r3Val (idx v)) =
        ∑ u ∈ Finset.univ.filter (fun u : K => u ≠ 0 ∧ u ^ 3 ≠ 1),
          traceSign (1 + u ^ 3)⁻¹ := by
      have hterm : ∀ v ∈ U01, traceSign (1 + v)⁻¹ * (1 + r3Val (idx v)) =
          ∑ u ∈ (Finset.univ.filter (fun u : K => u ≠ 0 ∧ u ^ 3 ≠ 1)).filter
            (fun u => u ^ 3 = v), traceSign (1 + u ^ 3)⁻¹ := by
        intro v hv
        have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hfeq : (Finset.univ.filter (fun u : K => u ≠ 0 ∧ u ^ 3 ≠ 1)).filter
            (fun u => u ^ 3 = v) = Finset.univ.filter (fun u : K => u ^ 3 = v) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨⟨by rintro rfl; simp at h; exact hv0 h.symm,
            h.symm ▸ hv1⟩, h⟩⟩
        rw [hfeq, Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]),
          Finset.sum_const, nsmul_eq_mul,
          card_cube_roots hk hcard idx hidx_cube hv0, mul_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_fiberwise_of_maps_to
        (fun u hu => by
          obtain ⟨hu0, hu3⟩ := (Finset.mem_filter.mp hu).2
          exact Finset.mem_erase.mpr ⟨hu3, Finset.mem_erase.mpr ⟨pow_ne_zero 3 hu0,
            Finset.mem_univ _⟩⟩)]
    have hbase : ∑ v ∈ U01, traceSign (1 + v)⁻¹ = -2 := by
      have hbij : ∑ v ∈ U01, traceSign (1 + v)⁻¹ = ∑ z ∈ U01, traceSign z := by
        apply Finset.sum_bij (fun v _ => (1 + v)⁻¹)
        · intro v hv
          have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
          have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          have h1v : 1 + v ≠ 0 := fun h => hv1 (eq_of_add_eq_zero_char2 h).symm
          refine Finset.mem_erase.mpr ⟨fun h => hv0 ?_,
            Finset.mem_erase.mpr ⟨inv_ne_zero h1v, Finset.mem_univ _⟩⟩
          have : 1 + v = 1 := inv_injective (by simpa using h)
          exact add_left_cancel (by rw [this, add_zero])
        · intro v₁ _ v₂ _ h; exact add_left_cancel (inv_injective h)
        · intro z hz
          have hz1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
          have hz0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          refine ⟨1 + z⁻¹, Finset.mem_erase.mpr
            ⟨fun h => inv_ne_zero hz0 (add_left_cancel (by rw [h, add_zero])),
             Finset.mem_erase.mpr ⟨fun h => hz1 (inv_injective (by
               simpa using (eq_of_add_eq_zero_char2 h).symm)), Finset.mem_univ _⟩⟩, ?_⟩
          rw [← add_assoc, add_self_eq_zero, zero_add, inv_inv]
        · intro _ _; rfl
      rw [hbij]
      have h := sum_traceSign_eq_zero (K := K)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
        traceSign_zero, traceSign_one_even ⟨k, by ring⟩ hcard2] at h
      linarith
    let U3 := Finset.univ.filter (fun u : K => u ≠ 0 ∧ u ^ 3 ≠ 1)
    have hu_to_t : ∑ u ∈ U3, traceSign (1 + u ^ 3)⁻¹ =
        ∑ t ∈ U01, (1 + traceSign t⁻¹) * traceSign (w ^ 2 * t⁻¹ + (t + 1)⁻¹) := by
      have hmap : ∀ u ∈ U3, u + u⁻¹ ∈ U01 := by
        intro u hu
        obtain ⟨hu0, hu3⟩ := (Finset.mem_filter.mp hu).2
        have hne0 : u + u⁻¹ ≠ 0 := by
          intro h
          have hu1 : u = 1 := by
            have h2 : u ^ 2 = 1 := by
              have := congrArg (u * ·) (eq_of_add_eq_zero_char2 h)
              simpa [sq, mul_inv_cancel₀ hu0] using this
            exact sq_injective_char2 (by simpa using h2)
          exact hu3 (by rw [hu1, one_pow])
        have hne1 : u + u⁻¹ ≠ 1 := by
          intro h
          have hu2 : u ^ 2 + u + 1 = 0 := by
            have := congrArg (u * ·) h
            simp only [mul_add, ← sq, mul_inv_cancel₀ hu0, mul_one] at this
            rw [add_right_comm, this, add_self_eq_zero]
          have : u ^ 3 = 1 := eq_of_add_eq_zero_char2 (by
            have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
            calc u ^ 3 + 1 = (u + 1) * (u ^ 2 + u + 1) - 2 * (u ^ 2 + u) := by ring
              _ = 0 := by rw [hu2, h2z, mul_zero, zero_mul, sub_zero])
          exact hu3 this
        exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩⟩
      have htr_id : ∀ u ∈ U3,
          traceSign (1 + u ^ 3)⁻¹ =
            traceSign (w ^ 2 * (u + u⁻¹)⁻¹ + (u + u⁻¹ + 1)⁻¹) := by
        intro u hu
        obtain ⟨hu0, hu3⟩ := (Finset.mem_filter.mp hu).2
        let t := u + u⁻¹
        have htU := hmap u hu
        have ht1 : t ≠ 1 := (Finset.mem_erase.mp htU).1
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp htU).2).1
        have ht1_nz : t + 1 ≠ 0 := fun h => ht1 (eq_of_add_eq_zero_char2 h)
        have hu1_nz : u + 1 ≠ 0 := fun h => hu3 (by rw [eq_of_add_eq_zero_char2 h, one_pow])
        have hu3_nz : 1 + u ^ 3 ≠ 0 := fun h => hu3 (eq_of_add_eq_zero_char2 h).symm
        let xi := w * (u + 1)⁻¹
        have halg : (1 + u ^ 3)⁻¹ + (xi ^ 2 + xi) = w ^ 2 * t⁻¹ + (t + 1)⁻¹ := by
          have ht_eq : t = (u ^ 2 + 1) * u⁻¹ := by
            simp only [t]; field_simp
          have ht1_eq : t + 1 = (u ^ 2 + u + 1) * u⁻¹ := by
            simp only [t]; field_simp; ring
          have hu2_1 : u ^ 2 + 1 = (u + 1) ^ 2 := by rw [add_sq_char2, one_pow]
          have hu2u1_nz : u ^ 2 + u + 1 ≠ 0 := fun h => ht1_nz (by rw [ht1_eq, h, zero_mul])
          have hu3_fac : 1 + u ^ 3 = (u + 1) * (u ^ 2 + u + 1) := by
            have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
            calc 1 + u ^ 3 = (u + 1) * (u ^ 2 + u + 1) - 2 * (u ^ 2 + u) := by ring
              _ = (u + 1) * (u ^ 2 + u + 1) := by rw [h2z, zero_mul, sub_zero]
          have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
          have hd_nz : (u + 1) ^ 2 * (u ^ 2 + u + 1) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 hu1_nz) hu2u1_nz
          apply mul_right_cancel₀ hd_nz
          have hl1 : (1 + u ^ 3)⁻¹ * ((u + 1) ^ 2 * (u ^ 2 + u + 1)) = u + 1 := by
            rw [hu3_fac, mul_inv,
              show (u + 1)⁻¹ * (u ^ 2 + u + 1)⁻¹ * ((u + 1) ^ 2 * (u ^ 2 + u + 1)) =
                ((u + 1)⁻¹ * (u + 1)) * ((u ^ 2 + u + 1)⁻¹ * (u ^ 2 + u + 1)) * (u + 1) by ring,
              inv_mul_cancel₀ hu1_nz, inv_mul_cancel₀ hu2u1_nz, one_mul, one_mul]
          have hl2 : xi ^ 2 * ((u + 1) ^ 2 * (u ^ 2 + u + 1)) = w ^ 2 * (u ^ 2 + u + 1) := by
            simp only [xi, mul_pow, inv_pow]
            rw [show w ^ 2 * ((u + 1) ^ 2)⁻¹ * ((u + 1) ^ 2 * (u ^ 2 + u + 1)) =
              w ^ 2 * (((u + 1) ^ 2)⁻¹ * (u + 1) ^ 2) * (u ^ 2 + u + 1) by ring,
              inv_mul_cancel₀ (pow_ne_zero 2 hu1_nz), mul_one]
          have hl3 : xi * ((u + 1) ^ 2 * (u ^ 2 + u + 1)) = w * (u + 1) * (u ^ 2 + u + 1) := by
            simp only [xi]
            rw [show w * (u + 1)⁻¹ * ((u + 1) ^ 2 * (u ^ 2 + u + 1)) =
              w * ((u + 1)⁻¹ * (u + 1)) * (u + 1) * (u ^ 2 + u + 1) by ring,
              inv_mul_cancel₀ hu1_nz, mul_one]
          have hr1 : w ^ 2 * t⁻¹ * ((u + 1) ^ 2 * (u ^ 2 + u + 1)) =
              w ^ 2 * u * (u ^ 2 + u + 1) := by
            rw [ht_eq, hu2_1, mul_inv, inv_inv,
              show w ^ 2 * (((u + 1) ^ 2)⁻¹ * u) * ((u + 1) ^ 2 * (u ^ 2 + u + 1)) =
                w ^ 2 * (((u + 1) ^ 2)⁻¹ * (u + 1) ^ 2) * u * (u ^ 2 + u + 1) by ring,
              inv_mul_cancel₀ (pow_ne_zero 2 hu1_nz), mul_one]
          have hr2 : (t + 1)⁻¹ * ((u + 1) ^ 2 * (u ^ 2 + u + 1)) = u * (u + 1) ^ 2 := by
            rw [ht1_eq, mul_inv, inv_inv,
              show (u ^ 2 + u + 1)⁻¹ * u * ((u + 1) ^ 2 * (u ^ 2 + u + 1)) =
                ((u ^ 2 + u + 1)⁻¹ * (u ^ 2 + u + 1)) * u * (u + 1) ^ 2 by ring,
              inv_mul_cancel₀ hu2u1_nz, one_mul]
          rw [add_mul, add_mul, hl1, hl2, hl3, add_mul, hr1, hr2]
          calc (u + 1) + (w ^ 2 * (u ^ 2 + u + 1) + w * (u + 1) * (u ^ 2 + u + 1))
              = w ^ 2 * u * (u ^ 2 + u + 1) + u * (u + 1) ^ 2 +
                  (w ^ 2 + w + 1) * (1 - u ^ 3) +
                  2 * (w * u ^ 3 + (w - 1) * u ^ 2 + w * u) := by ring
            _ = w ^ 2 * u * (u ^ 2 + u + 1) + u * (u + 1) ^ 2 := by
              rw [hw, add_self_eq_zero, zero_mul, h2z, zero_mul, add_zero, add_zero]
        have htr_xi : traceSign (xi ^ 2 + xi) = 1 := by
          rw [traceSign_add, traceSign_frob, ← sq, traceSign_sq_val]
        rw [← halg, traceSign_add, htr_xi, mul_one]
      rw [Finset.sum_congr rfl htr_id, ← Finset.sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_congr rfl
      intro t ht
      have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]),
        Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_f : (U3.filter (fun u => u + u⁻¹ = t)).card =
          (Finset.univ.filter (fun z : K => z ^ 2 + z = (t⁻¹) ^ 2)).card := by
        apply Finset.card_bij (fun u _ => t⁻¹ * u)
        · intro u hu
          obtain ⟨huU, hut⟩ := Finset.mem_filter.mp hu
          have hu0 : u ≠ 0 := (Finset.mem_filter.mp huU).2.1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hu2 : u ^ 2 + t * u = 1 := by
            have := congrArg (u * ·) hut
            simp only [mul_add, ← sq, mul_inv_cancel₀ hu0] at this
            exact eq_of_add_eq_zero_char2 (by
              calc u ^ 2 + t * u + 1 = (u ^ 2 + 1) + t * u := by ring
                _ = 0 := by rw [this, mul_comm u t, add_self_eq_zero])
          calc (t⁻¹ * u) ^ 2 + t⁻¹ * u = (t⁻¹) ^ 2 * (u ^ 2 + t * u) := by
                rw [mul_add, mul_pow, ← mul_assoc, sq t⁻¹, mul_assoc t⁻¹ t⁻¹ t,
                  inv_mul_cancel₀ ht0, mul_one]
            _ = (t⁻¹) ^ 2 := by rw [hu2, mul_one]
        · intro _ _ _ _ h; exact mul_left_cancel₀ (inv_ne_zero ht0) h
        · intro z hz
          have hzt := (Finset.mem_filter.mp hz).2
          have hz0 : z ≠ 0 := by
            rintro rfl
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hzt
            exact pow_ne_zero 2 (inv_ne_zero ht0) hzt.symm
          let u := t * z
          have hu0 : u ≠ 0 := mul_ne_zero ht0 hz0
          have hut : u + u⁻¹ = t := by
            apply mul_left_cancel₀ hu0
            rw [mul_add, ← sq, mul_inv_cancel₀ hu0]
            have : u ^ 2 + u * t = 1 := by
              calc u ^ 2 + u * t = t ^ 2 * (z ^ 2 + z) := by simp only [u]; ring
                _ = t ^ 2 * (t⁻¹) ^ 2 := by rw [hzt]
                _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
            apply eq_of_add_eq_zero_char2
            calc u ^ 2 + 1 + u * t = (u ^ 2 + u * t) + 1 := by ring
              _ = 0 := by rw [this, add_self_eq_zero]
          have hu3 : u ^ 3 ≠ 1 := by
            intro h3
            have hfac : (u + 1) * (u ^ 2 + u + 1) = 0 := by
              have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
              calc (u + 1) * (u ^ 2 + u + 1) = (u ^ 3 + 1) + 2 * (u ^ 2 + u) := by ring
                _ = 0 := by rw [h3, add_self_eq_zero, h2z, zero_mul, add_zero]
            rcases mul_eq_zero.mp hfac with h1 | h2
            · have : u = 1 := eq_of_add_eq_zero_char2 h1
              rw [this, inv_one, add_self_eq_zero] at hut
              exact ht0 hut.symm
            · apply ht1
              rw [← hut]
              apply mul_left_cancel₀ hu0
              rw [mul_add, ← sq, mul_inv_cancel₀ hu0, mul_one]
              exact eq_of_add_eq_zero_char2 (by rwa [add_right_comm])
          refine ⟨u, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, hu3⟩, hut⟩,
            by simp only [u, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]⟩
      rw [hcard_f, artin_schreier_card (by omega) hcard2, indicator_trace_zero hcard2,
        binTr_sq hcard2]
      split_ifs <;> norm_num
    have hsplit_t : ∑ t ∈ U01, (1 + traceSign t⁻¹) * traceSign (w ^ 2 * t⁻¹ + (t + 1)⁻¹) =
        2 * ∑ t ∈ U01, traceSign (w * t⁻¹ + (t + 1)⁻¹) := by
      have hexp : ∀ t ∈ U01,
          (1 + traceSign t⁻¹) * traceSign (w ^ 2 * t⁻¹ + (t + 1)⁻¹) =
          traceSign (w ^ 2 * t⁻¹ + (t + 1)⁻¹) + traceSign (w * t⁻¹ + (t + 1)⁻¹) := by
        intro t _
        rw [add_mul, one_mul, ← traceSign_add]
        congr 2
        rw [hw2_eq]
        have : t⁻¹ + ((w + 1) * t⁻¹ + (t + 1)⁻¹) = w * t⁻¹ + (t + 1)⁻¹ + (t⁻¹ + t⁻¹) := by ring
        rw [this, add_self_eq_zero, add_zero]
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, two_mul]
      congr 1
      apply Finset.sum_bij (fun t _ => Function.surjInv sq_surjective_char2 t)
      · intro t ht
        have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        let r := Function.surjInv sq_surjective_char2 t
        have hr2 : r ^ 2 = t := Function.surjInv_eq sq_surjective_char2 t
        exact Finset.mem_erase.mpr ⟨fun h : r = 1 => ht1 (by rw [← hr2, h, one_pow]),
          Finset.mem_erase.mpr ⟨fun h : r = 0 => ht0 (by rw [← hr2, h, zero_pow (by norm_num)]),
            Finset.mem_univ _⟩⟩
      · intro t₁ _ t₂ _ h
        have := congrArg (· ^ 2) h
        simpa only [Function.surjInv_eq sq_surjective_char2] using this
      · intro s hs
        have hs1 : s ≠ 1 := (Finset.mem_erase.mp hs).1
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        refine ⟨s ^ 2, Finset.mem_erase.mpr
          ⟨fun h => hs1 (sq_injective_char2 (by simpa using h)),
           Finset.mem_erase.mpr ⟨pow_ne_zero 2 hs0, Finset.mem_univ _⟩⟩,
          sq_injective_char2 (Function.surjInv_eq sq_surjective_char2 (s ^ 2))⟩
      · intro t _
        let r := Function.surjInv sq_surjective_char2 t
        have hr2 : r ^ 2 = t := Function.surjInv_eq sq_surjective_char2 t
        have hsq : (w * r⁻¹ + (r + 1)⁻¹) ^ 2 = w ^ 2 * t⁻¹ + (t + 1)⁻¹ := by
          rw [add_sq_char2, mul_pow, inv_pow, inv_pow, add_sq_char2, one_pow, hr2]
        rw [← hsq, traceSign_frob]
    have hto_kloost : ∑ t ∈ U01, traceSign (w * t⁻¹ + (t + 1)⁻¹) = -kloostermanLucas k - 1 := by
      have hbij2 : ∑ t ∈ U01, traceSign (w * t⁻¹ + (t + 1)⁻¹) =
          traceSign w * ∑ y ∈ U01, traceSign (y + w * y⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_bij (fun t _ => 1 + (t + 1)⁻¹)
        · intro t ht
          have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
          have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have ht1_nz : t + 1 ≠ 0 := fun h => ht1 (eq_of_add_eq_zero_char2 h)
          refine Finset.mem_erase.mpr
            ⟨fun h => inv_ne_zero ht1_nz (add_left_cancel (by rw [h, add_zero])),
             Finset.mem_erase.mpr ⟨fun h => ht0 (add_right_cancel (by
               have : t + 1 = 1 := inv_injective (by simpa using (eq_of_add_eq_zero_char2 h).symm)
               rw [this, zero_add])), Finset.mem_univ _⟩⟩
        · intro _ _ _ _ h; exact add_right_cancel (inv_injective (add_left_cancel h))
        · intro y hy
          have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have h1y : 1 + y ≠ 0 := fun h => hy1 (eq_of_add_eq_zero_char2 h).symm
          refine ⟨(1 + y)⁻¹ + 1, Finset.mem_erase.mpr
            ⟨fun h => inv_ne_zero h1y (add_right_cancel (by rw [h, zero_add])),
             Finset.mem_erase.mpr ⟨fun h => hy0 (add_left_cancel (by
               have : 1 + y = 1 := inv_injective (by simpa using eq_of_add_eq_zero_char2 h)
               rw [this, add_zero])), Finset.mem_univ _⟩⟩,
            by rw [add_assoc, add_self_eq_zero, add_zero, inv_inv, ← add_assoc,
              add_self_eq_zero, zero_add]⟩
        · intro t ht
          have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
          have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have ht1_nz : t + 1 ≠ 0 := fun h => ht1 (eq_of_add_eq_zero_char2 h)
          let y := 1 + (t + 1)⁻¹
          have hy_eq : y = t * (t + 1)⁻¹ := by
            simp only [y]; field_simp; rw [add_assoc, add_self_eq_zero, add_zero]
          have hyinv : y⁻¹ = 1 + t⁻¹ := by
            rw [hy_eq, mul_inv, inv_inv, mul_add, inv_mul_cancel₀ ht0, mul_one, add_comm]
          have hid : w * t⁻¹ + (t + 1)⁻¹ = w + 1 + (y + w * y⁻¹) := by
            have h1t : (t + 1)⁻¹ = 1 + y := by
              simp only [y]; rw [← add_assoc, add_self_eq_zero, zero_add]
            rw [hyinv, h1t, mul_add, mul_one]
            have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
            calc w * t⁻¹ + (1 + y) = w + 1 + (y + (w + w * t⁻¹)) - 2 * w := by ring
              _ = w + 1 + (y + (w + w * t⁻¹)) := by rw [h2z, zero_mul, sub_zero]
          rw [hid, traceSign_add, traceSign_add,
            traceSign_one_even ⟨k, by ring⟩ hcard2, mul_one]
      have hbk_split : ∑ y ∈ U01, traceSign (y + w * y⁻¹) =
          binaryKloosterman w - traceSign (1 + w) := by
        unfold binaryKloosterman
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
        simp [traceSign_zero, U01]
      rw [hbij2, hbk_split, mul_sub, ← traceSign_add,
        show w + (1 + w) = 1 by rw [add_comm 1 w, ← add_assoc, add_self_eq_zero, zero_add],
        traceSign_one_even ⟨k, by ring⟩ hcard2,
        traceSign_f4_prim hk hcard hw, binaryKloosterman_f4_ext hk hcard hw]
      have : (-1 : ℤ) ^ k * ((-1 : ℤ) ^ (k + 1) * kloostermanLucas k) = -kloostermanLucas k := by
        rw [← mul_assoc, ← pow_add, show k + (k + 1) = 2 * k + 1 by ring, pow_succ, pow_mul]
        norm_num
      linarith
    have hexp_l : ∑ v ∈ U01, traceSign (1 + v)⁻¹ * (1 + r3Val (idx v)) =
        (∑ v ∈ U01, traceSign (1 + v)⁻¹) +
          ∑ v ∈ U01, traceSign (1 + v)⁻¹ * r3Val (idx v) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hexp_l, hbase, hu_to_t, hsplit_t, hto_kloost] at hlift
    linarith

/-! ### Section 7: Complete Closed-Form Even-Dimension Differential Spectra -/

private lemma even_tri_r3_sum {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] (hcard : Fintype.card K = 4 ^ k)
    (hcard2 : Fintype.card K = 2 ^ (2 * k)) (htr1 : binTr (2 * k) (1 : K) = 0)
    (idx : K → ZMod 3) (hidx_mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → idx (x * y) = idx x + idx y)
    (hidx1 : idx 1 = 0)
    (hsum_r3 : ∑ x ∈ Finset.univ.erase (0 : K), r3Val (idx x) = 0)
    (hsum_tr_r3 : ∑ x ∈ Finset.univ.erase (0 : K), traceSign x * r3Val (idx x) =
      -2 * (-2 : ℤ) ^ k)
    (hjac_slice : ∀ s₁ ∈ (Finset.univ.erase (0 : K)).erase 1,
      ∑ s₂ ∈ (Finset.univ.erase (0 : K)).erase (1 + s₁),
        r3Val (idx (s₁ * s₂ * (1 + s₁ + s₂))) =
      -(-2 : ℤ) ^ k * r3Val (idx (s₁ * (1 + s₁)⁻¹)))
    (hhybrid : ∑ v ∈ (Finset.univ.erase (0 : K)).erase 1,
      traceSign (1 + v)⁻¹ * r3Val (idx v) = -2 * kloostermanLucas k) :
    let H01 := Finset.univ.filter (fun s : K => s ≠ 0 ∧ s ≠ 1 ∧ binTr (2 * k) s = 0)
    let Tri := (H01 ×ˢ H01).filter (fun s : K × K => s.1 ≠ s.2 ∧ s.1 + s.2 ≠ 1)
    let t : ℤ := (-2 : ℤ) ^ k
    let u : ℤ := kloostermanLucas k
    2 * (∑ s ∈ Tri, r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2)))) =
      3 * t * u + 7 * t + 8 := by
  intro H01 Tri t u
  have _ := hk; have _ := hcard
  let U := Finset.univ.erase (0 : K)
  let U01 := U.erase 1
  let Dom := (U ×ˢ U).filter (fun s : K × K => 1 + s.1 + s.2 ≠ 0)
  have hS00 : ∑ s ∈ Dom, r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))) = 2 * t := by
    have hfb : Dom = U.biUnion
        (fun s₁ => (U.erase (1 + s₁)).image (fun s₂ => (s₁, s₂))) := by
      ext ⟨s₁, s₂⟩
      simp only [Dom, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨s₁, h1, s₂,
          ⟨fun hs => h3 (by rw [hs, add_self_eq_zero]), h2⟩, rfl, rfl⟩,
        fun ⟨_, h1, _, ⟨hne, h2⟩, rfl, rfl⟩ => ⟨⟨h1, h2⟩,
          fun h3 => hne (eq_of_add_eq_zero_char2 (by rwa [add_comm s₂]))⟩⟩
    rw [hfb, Finset.sum_biUnion (by
      intro x _ y _ hne; refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (congrArg Prod.fst h2').symm)]
    have himg : ∀ s₁ ∈ U,
        ∑ p ∈ (U.erase (1 + s₁)).image (fun s₂ => (s₁, s₂)),
          r3Val (idx (p.1 * p.2 * (1 + p.1 + p.2))) =
        ∑ s₂ ∈ U.erase (1 + s₁), r3Val (idx (s₁ * s₂ * (1 + s₁ + s₂))) := fun s₁ _ =>
      Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)
    rw [Finset.sum_congr rfl himg,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
    have hs1_eq1 : ∑ s₂ ∈ U.erase (1 + (1 : K)),
        r3Val (idx ((1 : K) * s₂ * (1 + 1 + s₂))) = 0 := by
      rw [add_self_eq_zero,
        Finset.erase_eq_of_notMem (Finset.notMem_erase 0 Finset.univ)]
      have : ∀ s₂ ∈ U, r3Val (idx ((1 : K) * s₂ * (0 + s₂))) = r3Val (idx s₂) := by
        intro s₂ hs₂
        have hs0 : s₂ ≠ 0 := (Finset.mem_erase.mp hs₂).1
        rw [one_mul, zero_add, hidx_mul s₂ s₂ hs0 hs0]
        exact (show ∀ z : ZMod 3, r3Val (z + z) = r3Val z by intro z; fin_cases z <;> rfl) _
      rw [Finset.sum_congr rfl this, hsum_r3]
    rw [hs1_eq1, zero_add, Finset.sum_congr rfl hjac_slice, ← Finset.mul_sum]
    have hsub_v : ∑ s₁ ∈ U01, r3Val (idx (s₁ * (1 + s₁)⁻¹)) = -2 := by
      have hbij : ∑ s₁ ∈ U01, r3Val (idx (s₁ * (1 + s₁)⁻¹)) =
          ∑ v ∈ U01, r3Val (idx v) := by
        apply Finset.sum_bij (fun s₁ _ => s₁ * (1 + s₁)⁻¹)
        · intro s₁ hs₁
          have h1 : s₁ ≠ 1 := (Finset.mem_erase.mp hs₁).1
          have h0 : s₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs₁).2).1
          have h1s : 1 + s₁ ≠ 0 := fun h => h1 (eq_of_add_eq_zero_char2 h).symm
          refine Finset.mem_erase.mpr ⟨fun h => (one_ne_zero : (1 : K) ≠ 0) ?_,
            Finset.mem_erase.mpr ⟨mul_ne_zero h0 (inv_ne_zero h1s), Finset.mem_univ _⟩⟩
          have := congrArg (· * (1 + s₁)) h
          simp only [mul_assoc, inv_mul_cancel₀ h1s, mul_one, one_mul] at this
          exact add_right_cancel (by rw [← this, zero_add])
        · intro s₁ h₁ s₂ h₂ h
          have ha1 : 1 + s₁ ≠ 0 := fun z =>
            (Finset.mem_erase.mp h₁).1 (eq_of_add_eq_zero_char2 z).symm
          have ha2 : 1 + s₂ ≠ 0 := fun z =>
            (Finset.mem_erase.mp h₂).1 (eq_of_add_eq_zero_char2 z).symm
          have hm : s₁ * (1 + s₂) = s₂ * (1 + s₁) := by
            have := congrArg (fun x => x * (1 + s₁) * (1 + s₂)) h
            simp only [mul_assoc, inv_mul_cancel₀ ha1, mul_one] at this
            rw [this]; field_simp
          exact add_right_cancel (a := s₁) (b := s₁ * s₂) (c := s₂) (by
            simpa [mul_add, mul_comm s₁ s₂] using hm)
        · intro v hv
          have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
          have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          have h1v : 1 + v ≠ 0 := fun h => hv1 (eq_of_add_eq_zero_char2 h).symm
          refine ⟨v * (1 + v)⁻¹, Finset.mem_erase.mpr
            ⟨fun h => one_ne_zero (by
              have := congrArg (· * (1 + v)) h
              simp only [mul_assoc, inv_mul_cancel₀ h1v, mul_one, one_mul] at this
              exact add_right_cancel (by rw [← this, zero_add])),
             Finset.mem_erase.mpr ⟨mul_ne_zero hv0 (inv_ne_zero h1v), Finset.mem_univ _⟩⟩, ?_⟩
          have hden : 1 + v * (1 + v)⁻¹ = (1 + v)⁻¹ := by
            field_simp; rw [add_assoc, add_self_eq_zero, add_zero]
          rw [hden, inv_inv, mul_assoc, inv_mul_cancel₀ h1v, mul_one]
        · intro _ _; rfl
      rw [hbij]
      have := hsum_r3
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
        hidx1] at this
      rw [show r3Val 0 = 2 from rfl] at this
      linarith
    rw [hsub_v]; simp only [t]; ring
  have hS10 : ∑ s ∈ Dom, traceSign s.1 * r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))) =
      2 * t * u := by
    have hfb : Dom = U.biUnion
        (fun s₁ => (U.erase (1 + s₁)).image (fun s₂ => (s₁, s₂))) := by
      ext ⟨s₁, s₂⟩
      simp only [Dom, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨s₁, h1, s₂,
          ⟨fun hs => h3 (by rw [hs, add_self_eq_zero]), h2⟩, rfl, rfl⟩,
        fun ⟨_, h1, _, ⟨hne, h2⟩, rfl, rfl⟩ => ⟨⟨h1, h2⟩,
          fun h3 => hne (eq_of_add_eq_zero_char2 (by rwa [add_comm s₂]))⟩⟩
    rw [hfb, Finset.sum_biUnion (by
      intro x _ y _ hne; refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (congrArg Prod.fst h2').symm)]
    have himg : ∀ s₁ ∈ U,
        ∑ p ∈ (U.erase (1 + s₁)).image (fun s₂ => (s₁, s₂)),
          traceSign p.1 * r3Val (idx (p.1 * p.2 * (1 + p.1 + p.2))) =
        traceSign s₁ * ∑ s₂ ∈ U.erase (1 + s₁), r3Val (idx (s₁ * s₂ * (1 + s₁ + s₂))) := by
      intro s₁ _; rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h), Finset.mul_sum]
    rw [Finset.sum_congr rfl himg,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
    have hs1_eq1 : ∑ s₂ ∈ U.erase (1 + (1 : K)),
        r3Val (idx ((1 : K) * s₂ * (1 + 1 + s₂))) = 0 := by
      rw [add_self_eq_zero,
        Finset.erase_eq_of_notMem (Finset.notMem_erase 0 Finset.univ)]
      have : ∀ s₂ ∈ U, r3Val (idx ((1 : K) * s₂ * (0 + s₂))) = r3Val (idx s₂) := by
        intro s₂ hs₂
        rw [one_mul, zero_add, hidx_mul s₂ s₂ (Finset.mem_erase.mp hs₂).1
          (Finset.mem_erase.mp hs₂).1]
        exact (show ∀ z : ZMod 3, r3Val (z + z) = r3Val z by intro z; fin_cases z <;> rfl) _
      rw [Finset.sum_congr rfl this, hsum_r3]
    rw [hs1_eq1, mul_zero, zero_add,
      Finset.sum_congr rfl (fun s₁ hs₁ => by rw [hjac_slice s₁ hs₁, mul_left_comm]),
      ← Finset.mul_sum]
    have hsub_h : ∑ s₁ ∈ U01, traceSign s₁ * r3Val (idx (s₁ * (1 + s₁)⁻¹)) = -2 * u := by
      rw [← hhybrid]
      apply Finset.sum_bij (fun s₁ _ => s₁ * (1 + s₁)⁻¹)
      · intro s₁ hs₁
        have h1 : s₁ ≠ 1 := (Finset.mem_erase.mp hs₁).1
        have h0 : s₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs₁).2).1
        have h1s : 1 + s₁ ≠ 0 := fun h => h1 (eq_of_add_eq_zero_char2 h).symm
        exact Finset.mem_erase.mpr ⟨fun h => one_ne_zero (by
          have := congrArg (· * (1 + s₁)) h
          simp only [mul_assoc, inv_mul_cancel₀ h1s, mul_one, one_mul] at this
          exact add_right_cancel (by rw [← this, zero_add])),
          Finset.mem_erase.mpr ⟨mul_ne_zero h0 (inv_ne_zero h1s), Finset.mem_univ _⟩⟩
      · intro s₁ h₁ s₂ h₂ h
        have ha1 : 1 + s₁ ≠ 0 := fun z =>
          (Finset.mem_erase.mp h₁).1 (eq_of_add_eq_zero_char2 z).symm
        have ha2 : 1 + s₂ ≠ 0 := fun z =>
          (Finset.mem_erase.mp h₂).1 (eq_of_add_eq_zero_char2 z).symm
        have hm : s₁ * (1 + s₂) = s₂ * (1 + s₁) := by
          have := congrArg (fun x => x * (1 + s₁) * (1 + s₂)) h
          simp only [mul_assoc, inv_mul_cancel₀ ha1, mul_one] at this
          rw [this]; field_simp
        exact add_right_cancel (a := s₁) (b := s₁ * s₂) (c := s₂) (by
          simpa [mul_add, mul_comm s₁ s₂] using hm)
      · intro v hv
        have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have h1v : 1 + v ≠ 0 := fun h => hv1 (eq_of_add_eq_zero_char2 h).symm
        refine ⟨v * (1 + v)⁻¹, Finset.mem_erase.mpr
          ⟨fun h => one_ne_zero (by
            have := congrArg (· * (1 + v)) h
            simp only [mul_assoc, inv_mul_cancel₀ h1v, mul_one, one_mul] at this
            exact add_right_cancel (by rw [← this, zero_add])),
           Finset.mem_erase.mpr ⟨mul_ne_zero hv0 (inv_ne_zero h1v), Finset.mem_univ _⟩⟩, ?_⟩
        have hden : 1 + v * (1 + v)⁻¹ = (1 + v)⁻¹ := by
          field_simp; rw [add_assoc, add_self_eq_zero, add_zero]
        rw [hden, inv_inv, mul_assoc, inv_mul_cancel₀ h1v, mul_one]
      · intro s₁ hs₁
        have h1 : s₁ ≠ 1 := (Finset.mem_erase.mp hs₁).1
        have h1s : 1 + s₁ ≠ 0 := fun h => h1 (eq_of_add_eq_zero_char2 h).symm
        have hden : (1 + s₁ * (1 + s₁)⁻¹)⁻¹ = 1 + s₁ := by
          have : 1 + s₁ * (1 + s₁)⁻¹ = (1 + s₁)⁻¹ := by
            field_simp; rw [add_assoc, add_self_eq_zero, add_zero]
          rw [this, inv_inv]
        rw [hden, traceSign_add, traceSign_one_even ⟨k, by ring⟩ hcard2, one_mul]
    rw [hsub_h]; simp only [t, u]; ring
  have hS01 : ∑ s ∈ Dom, traceSign s.2 * r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))) =
      2 * t * u := by
    rw [← hS10]
    apply Finset.sum_bij (fun s _ => (s.2, s.1))
    · rintro ⟨s₁, s₂⟩ hs
      simp only [Dom, Finset.mem_filter, Finset.mem_product] at hs ⊢
      refine ⟨⟨hs.1.2, hs.1.1⟩, ?_⟩
      rw [show 1 + s₂ + s₁ = 1 + s₁ + s₂ by ring]; exact hs.2
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · rintro ⟨s₁, s₂⟩ hs
      refine ⟨(s₂, s₁), ?_, rfl⟩
      simp only [Dom, Finset.mem_filter, Finset.mem_product] at hs ⊢
      refine ⟨⟨hs.1.2, hs.1.1⟩, ?_⟩
      rw [show 1 + s₂ + s₁ = 1 + s₁ + s₂ by ring]; exact hs.2
    · rintro ⟨s₁, s₂⟩ _
      congr 3; ring
  have hS11 : ∑ s ∈ Dom,
      traceSign s.1 * traceSign s.2 * r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))) =
      2 * t * u := by
    rw [← hS10]
    apply Finset.sum_bij (fun s _ => (1 + s.1 + s.2, s.2))
    · rintro ⟨s₁, s₂⟩ hs
      simp only [Dom, U, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, and_true] at hs ⊢
      have hrev : 1 + (1 + s₁ + s₂) + s₂ = s₁ := by
        have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc 1 + (1 + s₁ + s₂) + s₂ = s₁ + 2 * (1 + s₂) := by ring
          _ = s₁ := by rw [h2z, zero_mul, add_zero]
      exact ⟨⟨hs.2, hs.1.2⟩, by rw [hrev]; exact hs.1.1⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      have hb : b₁ = b₂ := congrArg Prod.snd h
      subst hb
      exact Prod.ext (add_left_cancel (add_right_cancel (congrArg Prod.fst h))) rfl
    · rintro ⟨s₁, s₂⟩ hs
      refine ⟨(1 + s₁ + s₂, s₂), ?_, ?_⟩
      · simp only [Dom, U, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true] at hs ⊢
        have hrev : 1 + (1 + s₁ + s₂) + s₂ = s₁ := by
          have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
          calc 1 + (1 + s₁ + s₂) + s₂ = s₁ + 2 * (1 + s₂) := by ring
            _ = s₁ := by rw [h2z, zero_mul, add_zero]
        exact ⟨⟨hs.2, hs.1.2⟩, by rw [hrev]; exact hs.1.1⟩
      · ext
        · dsimp
          have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
          calc 1 + (1 + s₁ + s₂) + s₂ = s₁ + 2 * (1 + s₂) := by ring
            _ = s₁ := by rw [h2z, zero_mul, add_zero]
        · rfl
    · rintro ⟨s₁, s₂⟩ _
      have hrev : 1 + (1 + s₁ + s₂) + s₂ = s₁ := by
        have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc 1 + (1 + s₁ + s₂) + s₂ = s₁ + 2 * (1 + s₂) := by ring
          _ = s₁ := by rw [h2z, zero_mul, add_zero]
      rw [hrev, ← traceSign_add]
      have hts : traceSign (1 + s₁ + s₂) = traceSign (s₁ + s₂) := by
        rw [add_assoc, traceSign_add, traceSign_one_even ⟨k, by ring⟩ hcard2, one_mul]
      rw [hts]; congr 3; ring
  let DomH := Dom.filter (fun s => binTr (2 * k) s.1 = 0 ∧ binTr (2 * k) s.2 = 0)
  have h4DomH : 4 * (∑ s ∈ DomH, r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2)))) =
      2 * t + 6 * t * u := by
    have hind : ∀ s ∈ Dom,
        (1 + traceSign s.1) * (1 + traceSign s.2) *
          r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))) =
        if binTr (2 * k) s.1 = 0 ∧ binTr (2 * k) s.2 = 0
        then 4 * r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))) else 0 := by
      intro s _
      rw [indicator_trace_zero hcard2 s.1, indicator_trace_zero hcard2 s.2]
      by_cases h1 : binTr (2 * k) s.1 = 0 <;> by_cases h2 : binTr (2 * k) s.2 = 0 <;>
        simp [h1, h2, mul_assoc]
    have hsum := Finset.sum_congr (rfl : Dom = Dom) hind
    rw [← Finset.sum_filter, ← Finset.mul_sum] at hsum
    have hexp : ∑ s ∈ Dom, (1 + traceSign s.1) * (1 + traceSign s.2) *
        r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))) =
        (∑ s ∈ Dom, r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2)))) +
        (∑ s ∈ Dom, traceSign s.1 * r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2)))) +
        (∑ s ∈ Dom, traceSign s.2 * r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2)))) +
        (∑ s ∈ Dom, traceSign s.1 * traceSign s.2 *
          r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2)))) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hexp, hS00, hS10, hS01, hS11] at hsum
    linarith
  have hH01_r3 : ∑ s ∈ H01, r3Val (idx (s ^ 2)) = -t - 2 := by
    have hsq_r3 : ∀ s ∈ H01, r3Val (idx (s ^ 2)) = r3Val (idx s) := by
      intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_filter.mp hs).2.1
      rw [sq, hidx_mul s s hs0 hs0]
      exact (show ∀ z : ZMod 3, r3Val (z + z) = r3Val z by intro z; fin_cases z <;> rfl) _
    rw [Finset.sum_congr rfl hsq_r3]
    have h2 : 2 * (∑ s ∈ U.filter (fun s => binTr (2 * k) s = 0), r3Val (idx s)) = -2 * t := by
      have hi : ∀ s ∈ U, (1 + traceSign s) * r3Val (idx s) =
          if binTr (2 * k) s = 0 then 2 * r3Val (idx s) else 0 := fun s _ => by
        rw [indicator_trace_zero hcard2 s]; split_ifs <;> ring
      have hs := Finset.sum_congr (rfl : U = U) hi
      rw [← Finset.sum_filter, ← Finset.mul_sum] at hs
      have he : ∑ s ∈ U, (1 + traceSign s) * r3Val (idx s) =
          (∑ s ∈ U, r3Val (idx s)) + ∑ s ∈ U, traceSign s * r3Val (idx s) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [he, hsum_r3, hsum_tr_r3] at hs
      linarith
    have h1m : (1 : K) ∈ U.filter (fun s => binTr (2 * k) s = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩, htr1⟩
    have her : (U.filter (fun s => binTr (2 * k) s = 0)).erase 1 = H01 := by
      ext s; simp only [U, H01, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        and_true, true_and]
      exact ⟨fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
    rw [← Finset.add_sum_erase _ _ h1m, her, hidx1] at h2
    rw [show r3Val 0 = 2 from rfl] at h2
    linarith
  have hDomH_split : ∑ s ∈ DomH, r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))) =
      (∑ s ∈ Tri, r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2)))) + (-3 * t - 4) := by
    let B0 : Finset (K × K) := {(1, 1)}
    let B1 : Finset (K × K) := H01.image (fun s => (1, s))
    let B2 : Finset (K × K) := H01.image (fun s => (s, 1))
    let B3 : Finset (K × K) := H01.image (fun s => (s, s))
    let Bnd := B0 ∪ B1 ∪ B2 ∪ B3
    have hpart : DomH = Tri ∪ Bnd := by
      ext ⟨s₁, s₂⟩
      simp only [DomH, Dom, U, Tri, H01, Bnd, B0, B1, B2, B3, Finset.mem_union,
        Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
        true_and, Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨h10, h20⟩, hsum⟩, h1t, h2t⟩
        by_cases h11 : s₁ = 1
        · subst h11
          by_cases h21 : s₂ = 1
          · subst h21; exact Or.inr (Or.inl (Or.inl (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨s₂, ⟨h20, h21, h2t⟩, rfl, rfl⟩)))
        · by_cases h21 : s₂ = 1
          · subst h21; exact Or.inr (Or.inl (Or.inr ⟨s₁, ⟨h10, h11, h1t⟩, rfl, rfl⟩))
          · by_cases h12 : s₁ = s₂
            · subst h12; exact Or.inr (Or.inr ⟨s₁, ⟨h10, h11, h1t⟩, rfl, rfl⟩)
            · refine Or.inl ⟨⟨⟨h10, h11, h1t⟩, ⟨h20, h21, h2t⟩⟩, h12, fun hs => hsum ?_⟩
              rw [add_assoc, hs, add_self_eq_zero]
      · rintro (⟨⟨⟨h10, _, h1t⟩, ⟨h20, _, h2t⟩⟩, _, hs⟩ |
            (((⟨rfl, rfl⟩ | ⟨s, ⟨hs0, _, hst⟩, rfl, rfl⟩) |
              ⟨s, ⟨hs0, _, hst⟩, rfl, rfl⟩) | ⟨s, ⟨hs0, _, hst⟩, rfl, rfl⟩))
        · refine ⟨⟨⟨h10, h20⟩, fun h0 => hs ?_⟩, h1t, h2t⟩
          exact eq_of_add_eq_zero_char2 (by rwa [add_comm (s₁ + s₂), ← add_assoc])
        · refine ⟨⟨⟨one_ne_zero, one_ne_zero⟩, ?_⟩, htr1, htr1⟩
          rw [add_self_eq_zero, zero_add]; exact one_ne_zero
        · exact ⟨⟨⟨one_ne_zero, hs0⟩, by rwa [add_self_eq_zero, zero_add]⟩, htr1, hst⟩
        · refine ⟨⟨⟨hs0, one_ne_zero⟩, ?_⟩, hst, htr1⟩
          rwa [add_comm 1 s, add_assoc, add_self_eq_zero, add_zero]
        · refine ⟨⟨⟨hs0, hs0⟩, ?_⟩, hst, hst⟩
          rw [add_assoc, add_self_eq_zero, add_zero]; exact one_ne_zero
    have hd_TB : Disjoint Tri Bnd := by
      rw [Finset.disjoint_left]
      rintro ⟨s₁, s₂⟩ hT hB
      simp only [Tri, H01, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hT
      simp only [Bnd, B0, B1, B2, B3, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Prod.mk.injEq] at hB
      rcases hB with (((⟨rfl, _⟩ | ⟨_, _, rfl, _⟩) | ⟨_, _, _, rfl⟩) | ⟨_, _, rfl, rfl⟩)
      · exact hT.1.1.2.1 rfl
      · exact hT.1.1.2.1 rfl
      · exact hT.1.2.2.1 rfl
      · exact hT.2.1 rfl
    have hd01 : Disjoint B0 B1 := by
      rw [Finset.disjoint_left]; rintro _ h0 h1
      rw [Finset.mem_singleton] at h0; subst h0
      obtain ⟨s, hs, hpr⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp hs).2.2.1 (congrArg Prod.snd hpr)
    have hd012 : Disjoint (B0 ∪ B1) B2 := by
      rw [Finset.disjoint_left]; rintro _ h01 h2
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
      simp only [B0, B1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Prod.mk.injEq] at h01
      rcases h01 with ⟨hs1, _⟩ | ⟨_, _, hs1, _⟩
      · exact (Finset.mem_filter.mp hs).2.2.1 hs1
      · exact (Finset.mem_filter.mp hs).2.2.1 hs1.symm
    have hd0123 : Disjoint (B0 ∪ B1 ∪ B2) B3 := by
      rw [Finset.disjoint_left]; rintro _ h012 h3
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h3
      simp only [B0, B1, B2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Prod.mk.injEq] at h012
      rcases h012 with ((⟨hs1, _⟩ | ⟨_, _, hs1, _⟩) | ⟨_, _, _, hs1⟩)
      · exact (Finset.mem_filter.mp hs).2.2.1 hs1
      · exact (Finset.mem_filter.mp hs).2.2.1 hs1.symm
      · exact (Finset.mem_filter.mp hs).2.2.1 hs1.symm
    rw [hpart, Finset.sum_union hd_TB]
    congr 1
    simp only [Bnd]
    rw [Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
    have hs0 : ∑ p ∈ B0, r3Val (idx (p.1 * p.2 * (1 + p.1 + p.2))) = 2 := by
      simp [B0, add_self_eq_zero, hidx1, r3Val]
    have hs1 : ∑ p ∈ B1, r3Val (idx (p.1 * p.2 * (1 + p.1 + p.2))) = -t - 2 := by
      simp only [B1]
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
      rw [← hH01_r3]
      exact Finset.sum_congr rfl (fun s _ => by
        rw [one_mul, add_self_eq_zero, zero_add, sq])
    have hs2 : ∑ p ∈ B2, r3Val (idx (p.1 * p.2 * (1 + p.1 + p.2))) = -t - 2 := by
      simp only [B2]
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h), ← hH01_r3]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [mul_one, add_comm 1 s, add_assoc, add_self_eq_zero, add_zero, sq]
    have hs3 : ∑ p ∈ B3, r3Val (idx (p.1 * p.2 * (1 + p.1 + p.2))) = -t - 2 := by
      simp only [B3]
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h), ← hH01_r3]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [add_assoc, add_self_eq_zero, add_zero, mul_one, sq]
    rw [hs0, hs1, hs2, hs3]; ring
  linarith

private lemma even_w6_nonspec {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] (hcard : Fintype.card K = 4 ^ k) {a : K} (ha : a ≠ 0)
    (htr1 : binTr (2 * k) (1 : K) = 0)
    (idx : K → ZMod 3) (hidx_mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → idx (x * y) = idx x + idx y)
    (hidx_cube : ∀ x : K, x ≠ 0 → (idx x = 0 ↔ IsCubeElem x))
    (hidx_inv : ∀ x : K, x ≠ 0 → idx x⁻¹ = -idx x) :
    let f := invQuinticParam (2 * k) a
    let H01 := Finset.univ.filter (fun s : K => s ≠ 0 ∧ s ≠ 1 ∧ binTr (2 * k) s = 0)
    let Tri := (H01 ×ˢ H01).filter (fun s : K × K => s.1 ≠ s.2 ∧ s.1 + s.2 ≠ 1)
    let TriJ : ZMod 3 → Finset (K × K) := fun j =>
      Tri.filter (fun s => idx (s.1 * s.2 * (1 + s.1 + s.2)) = j)
    2 * ((Finset.univ.filter (fun p : K × K => p.1 ≠ 0 ∧ p.2 ≠ (a * p.1 ^ 6)⁻¹ ∧
      diffMult f p.1 (a * p.1 ^ 5 * (p.2 + 1)) = 6)).card : ℤ) =
      ((TriJ (-(idx a))).card : ℤ) := by
  intro f H01 Tri TriJ
  have hcard2 : Fintype.card K = 2 ^ (2 * k) := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  let Rset (d v : K) : Finset K :=
    Finset.univ.filter
      (fun s : K => binTr (2 * k) s = 0 ∧ s ^ 3 + s ^ 2 + v * s + (a * d ^ 6)⁻¹ = 0)
  have hmult : ∀ d v : K, d ≠ 0 →
      diffMult f d (a * d ^ 5 * (v + 1)) =
        2 * (Rset d v).card + if v = (a * d ^ 6)⁻¹ then 2 else 0 :=
    fun d v hd => diffMult_cubic_reduction (by omega) hcard2 ha hd v
  let W6n := Finset.univ.filter (fun p : K × K => p.1 ≠ 0 ∧ p.2 ≠ (a * p.1 ^ 6)⁻¹ ∧
    diffMult f p.1 (a * p.1 ^ 5 * (p.2 + 1)) = 6)
  let Big := (Finset.univ.erase (0 : K) ×ˢ TriJ (-(idx a))).filter
    (fun ds => (a * ds.1 ^ 6)⁻¹ = ds.2.1 * ds.2.2 * (1 + ds.2.1 + ds.2.2))
  have hBig1 : (Big.card : ℤ) = 3 * ((TriJ (-(idx a))).card : ℤ) := by
    have hm : ∀ ds ∈ Big, ds.2 ∈ TriJ (-(idx a)) :=
      fun ds h => (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
    rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
    conv_rhs => arg 2; arg 1; rw [Finset.card_eq_sum_ones]
    rw [Nat.cast_sum, Finset.mul_sum]
    simp only [Nat.cast_one, mul_one]
    apply Finset.sum_congr rfl
    rintro ⟨s₁, s₂⟩ hs
    obtain ⟨hT, hj⟩ := Finset.mem_filter.mp hs
    simp only [Tri, H01, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hT
    have hs30 : 1 + s₁ + s₂ ≠ 0 := fun h => hT.2.2
      (eq_of_add_eq_zero_char2 (by rwa [add_comm (s₁ + s₂), ← add_assoc]))
    let c₀ := s₁ * s₂ * (1 + s₁ + s₂)
    have hc0 : c₀ ≠ 0 := mul_ne_zero (mul_ne_zero hT.1.1.1 hT.1.2.1) hs30
    obtain ⟨rc, hrc⟩ : ∃ rc : K, rc ^ 2 = (a * c₀)⁻¹ := sq_surjective_char2 (a * c₀)⁻¹
    have hrc_nz : rc ≠ 0 := fun h => inv_ne_zero (mul_ne_zero ha hc0)
      (by rw [← hrc, h, zero_pow (by norm_num)])
    have hfeq : (Big.filter (fun ds => ds.2 = (s₁, s₂))).card =
        (Finset.univ.filter (fun d : K => d ^ 3 = rc)).card := by
      apply Finset.card_bij (fun ds _ => ds.1)
      · rintro ⟨d, _, _⟩ hds
        obtain ⟨hB, heq⟩ := Finset.mem_filter.mp hds
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        dsimp at h1 h2; subst h1 h2
        have hcd : (a * d ^ 6)⁻¹ = c₀ := (Finset.mem_filter.mp hB).2
        have hd0 : d ≠ 0 :=
          (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp hB).1).1).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, sq_injective_char2 ?_⟩
        change (d ^ 3) ^ 2 = rc ^ 2
        rw [← pow_mul, show (3 : ℕ) * 2 = 6 by norm_num, hrc, ← hcd, mul_inv, inv_inv,
          ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · rintro ⟨d₁, q₁⟩ h₁ ⟨d₂, q₂⟩ h₂ h
        dsimp at h; subst h
        exact Prod.ext rfl ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      · intro d hd
        have hd3 : d ^ 3 = rc := (Finset.mem_filter.mp hd).2
        have hd0 : d ≠ 0 := fun h => hrc_nz (by rw [← hd3, h]; norm_num)
        have hcd : (a * d ^ 6)⁻¹ = c₀ := by
          have hd6 : d ^ 6 = (a * c₀)⁻¹ := by
            rw [show 6 = 3 * 2 by norm_num, pow_mul, hd3, hrc]
          rw [hd6, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        exact ⟨(d, (s₁, s₂)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hd0, Finset.mem_univ _⟩, hs⟩, hcd⟩,
          rfl⟩, rfl⟩
    have hrc_idx : idx rc = 0 := by
      have h2 : idx rc + idx rc = 0 := by
        rw [← hidx_mul rc rc hrc_nz hrc_nz, ← sq, hrc, hidx_inv _ (mul_ne_zero ha hc0),
          hidx_mul a c₀ ha hc0, hj, add_neg_cancel, neg_zero]
      exact (show ∀ z : ZMod 3, z + z = 0 → z = 0 by intro z h; fin_cases z <;> trivial) _ h2
    rw [hfeq, card_cube_roots hk hcard idx hidx_cube hrc_nz, r3Val, if_pos hrc_idx]
    norm_num
  have hBig2 : (Big.card : ℤ) = 6 * (W6n.card : ℤ) := by
    let proj : K × (K × K) → K × K := fun ds =>
      (ds.1, ds.2.1 * ds.2.2 + (ds.2.1 + ds.2.2) * (1 + ds.2.1 + ds.2.2))
    have hm : ∀ ds ∈ Big, proj ds ∈ W6n := by
      rintro ⟨d, s₁, s₂⟩ hds
      obtain ⟨hp, hcd⟩ := Finset.mem_filter.mp hds
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
      obtain ⟨hT, _⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
      simp only [Tri, H01, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hT
      rcases hT with ⟨⟨⟨h10, h11, h1t⟩, ⟨h20, h21, h2t⟩⟩, h12, hsum⟩
      let s₃ := 1 + s₁ + s₂
      let v₀ := s₁ * s₂ + (s₁ + s₂) * s₃
      have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
      have hfac : ∀ s : K, s ^ 3 + s ^ 2 + v₀ * s + (a * d ^ 6)⁻¹ =
          (s + s₁) * (s + s₂) * (s + s₃) := fun s => by
        rw [hcd]; simp only [v₀, s₃]
        calc s ^ 3 + s ^ 2 + (s₁ * s₂ + (s₁ + s₂) * (1 + s₁ + s₂)) * s +
              s₁ * s₂ * (1 + s₁ + s₂)
            = (s + s₁) * (s + s₂) * (s + (1 + s₁ + s₂)) -
                2 * ((s₁ + s₂) * s ^ 2) := by ring
          _ = (s + s₁) * (s + s₂) * (s + (1 + s₁ + s₂)) := by rw [h2z, zero_mul, sub_zero]
      have h1s3 : 1 + s₃ = s₁ + s₂ := by
        simp only [s₃]
        rw [add_assoc (1 : K) s₁ s₂, ← add_assoc 1 1, add_self_eq_zero, zero_add]
      have hvne : v₀ ≠ (a * d ^ 6)⁻¹ := by
        intro heq
        have h0 := hfac 1
        rw [one_pow, one_pow, add_self_eq_zero, zero_add, mul_one, heq, add_self_eq_zero,
          h1s3] at h0
        rcases mul_eq_zero.mp h0.symm with h12' | h3'
        · rcases mul_eq_zero.mp h12' with h1' | h2'
          · exact h11 (eq_of_add_eq_zero_char2 h1').symm
          · exact h21 (eq_of_add_eq_zero_char2 h2').symm
        · exact h12 (eq_of_add_eq_zero_char2 h3')
      have h13 : s₁ ≠ s₃ := fun h => h21 (eq_of_add_eq_zero_char2 (by
        calc s₂ + 1 = s₃ + s₁ := by
              have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
              simp only [s₃]
              calc s₂ + 1 = (1 + s₁ + s₂ + s₁) - 2 * s₁ := by ring
                _ = 1 + s₁ + s₂ + s₁ := by rw [h2z, zero_mul, sub_zero]
          _ = 0 := by rw [h, add_self_eq_zero]))
      have h23 : s₂ ≠ s₃ := fun h => h11 (eq_of_add_eq_zero_char2 (by
        calc s₁ + 1 = s₃ + s₂ := by
              simp only [s₃]; rw [add_assoc, add_assoc, add_self_eq_zero, add_zero, add_comm]
          _ = 0 := by rw [h, add_self_eq_zero]))
      have hfac_iff : ∀ s : K, (s ^ 3 + s ^ 2 + v₀ * s + (a * d ^ 6)⁻¹ = 0) ↔
          (s = s₁ ∨ s = s₂) ∨ s = s₃ := fun s => by
        rw [hfac s, mul_eq_zero, mul_eq_zero,
          add_eq_zero_iff_eq_char2, add_eq_zero_iff_eq_char2, add_eq_zero_iff_eq_char2]
      have hR : Rset d v₀ = {s₁, s₂, s₃} := by
        ext s
        simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, hfac_iff,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, hr⟩ => by rcases hr with (h | h) | h <;> simp [h],
          fun hr => by
            rcases hr with rfl | rfl | rfl
            · exact ⟨h1t, Or.inl (Or.inl rfl)⟩
            · exact ⟨h2t, Or.inl (Or.inr rfl)⟩
            · exact ⟨by simp only [s₃, binTr_add, htr1, h1t, h2t, add_zero], Or.inr rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0, hvne, ?_⟩
      rw [hmult d v₀ hd0, if_neg hvne, add_zero, hR,
        Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
    conv_rhs => arg 2; arg 1; rw [Finset.card_eq_sum_ones]
    rw [Nat.cast_sum, Finset.mul_sum]
    simp only [Nat.cast_one, mul_one]
    apply Finset.sum_congr rfl
    rintro ⟨d, v⟩ hp
    obtain ⟨hd0, hvne, hdm⟩ := (Finset.mem_filter.mp hp).2
    rw [hmult d v hd0, if_neg hvne, add_zero] at hdm
    have hrc : (Rset d v).card = 3 := by omega
    obtain ⟨s₁, s₂, s₃, h12, h13, h23, hR⟩ := Finset.card_eq_three.mp hrc
    have hm1 := (Finset.mem_filter.mp (by rw [hR]; simp : s₁ ∈ Rset d v)).2
    have hm2 := (Finset.mem_filter.mp (by rw [hR]; simp : s₂ ∈ Rset d v)).2
    have hm3 := (Finset.mem_filter.mp (by rw [hR]; simp : s₃ ∈ Rset d v)).2
    obtain ⟨hv_eq, hc_eq, hfac⟩ := cubic_factor_of_two_roots h12 hm1.2 hm2.2
    have hs3_eq : s₃ = 1 + s₁ + s₂ := by
      have h0 := (hfac s₃).symm.trans hm3.2
      rcases mul_eq_zero.mp h0 with h12' | h3'
      · rcases mul_eq_zero.mp h12' with h1' | h2'
        · exact absurd (eq_of_add_eq_zero_char2 h1').symm h13
        · exact absurd (eq_of_add_eq_zero_char2 h2').symm h23
      · exact eq_of_add_eq_zero_char2 h3'
    have hc_nz : (a * d ^ 6)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero ha (pow_ne_zero 6 hd0))
    have hroot_H01 : ∀ s ∈ Rset d v, s ∈ H01 := by
      intro s hs
      obtain ⟨hst, hsp⟩ := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rintro rfl; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
             add_zero, mul_zero, zero_add] at hsp; exact hc_nz hsp,
        by rintro rfl; rw [one_pow, one_pow, add_self_eq_zero, zero_add, mul_one] at hsp
           exact hvne (eq_of_add_eq_zero_char2 hsp),
        hst⟩
    have h1H := hroot_H01 s₁ (by rw [hR]; simp)
    have h2H := hroot_H01 s₂ (by rw [hR]; simp)
    have h3H := hroot_H01 s₃ (by rw [hR]; simp)
    have hidx_c : idx ((a * d ^ 6)⁻¹) = -(idx a) := by
      rw [hidx_inv _ (mul_ne_zero ha (pow_ne_zero 6 hd0)),
        hidx_mul a (d ^ 6) ha (pow_ne_zero 6 hd0),
        (hidx_cube (d ^ 6) (pow_ne_zero 6 hd0)).mpr ⟨d ^ 2, by ring⟩, add_zero]
    let S3 : Finset K := {s₁, s₂, s₃}
    let S6 := (S3 ×ˢ S3).filter (fun q => q.1 ≠ q.2)
    have hS6_card : S6.card = 6 := by
      have : S6 = {(s₁, s₂), (s₁, s₃), (s₂, s₁), (s₂, s₃), (s₃, s₁), (s₃, s₂)} := by
        ext ⟨x, y⟩
        simp only [S6, S3, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl | rfl | rfl, rfl | rfl | rfl⟩, hne⟩ <;> simp at hne ⊢
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨by simp, by simp⟩, h12⟩
          · exact ⟨⟨by simp, by simp⟩, h13⟩
          · exact ⟨⟨by simp, by simp⟩, h12.symm⟩
          · exact ⟨⟨by simp, by simp⟩, h23⟩
          · exact ⟨⟨by simp, by simp⟩, h13.symm⟩
          · exact ⟨⟨by simp, by simp⟩, h23.symm⟩
      rw [this]
      simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
    have hfib_eq : Big.filter (fun ds => proj ds = (d, v)) =
        S6.image (fun q => (d, q)) := by
      ext ⟨d', r₁, r₂⟩
      simp only [Big, proj, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, and_true, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, hrT⟩, hcr⟩, hd_eq, hvr⟩
        symm at hd_eq; subst hd_eq
        have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have hr1_in : r₁ ∈ Rset d v := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
           (Finset.mem_filter.mp (Finset.mem_product.mp
             (Finset.mem_filter.mp (Finset.mem_filter.mp hrT).1).1).1).2.2.2,
           by rw [← hvr, hcr]
              calc r₁ ^ 3 + r₁ ^ 2 + (r₁ * r₂ + (r₁ + r₂) * (1 + r₁ + r₂)) * r₁ +
                    r₁ * r₂ * (1 + r₁ + r₂)
                  = 2 * (r₁ ^ 3 + r₁ ^ 2 + 2 * r₁ ^ 2 * r₂ + r₁ * r₂ ^ 2 + r₁ * r₂) := by ring
                _ = 0 := by rw [h2z, zero_mul]⟩
        have hr2_in : r₂ ∈ Rset d v := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
           (Finset.mem_filter.mp (Finset.mem_product.mp
             (Finset.mem_filter.mp (Finset.mem_filter.mp hrT).1).1).2).2.2.2,
           by rw [← hvr, hcr]
              calc r₂ ^ 3 + r₂ ^ 2 + (r₁ * r₂ + (r₁ + r₂) * (1 + r₁ + r₂)) * r₂ +
                    r₁ * r₂ * (1 + r₁ + r₂)
                  = 2 * (r₂ ^ 3 + r₂ ^ 2 + 2 * r₁ * r₂ ^ 2 + r₁ ^ 2 * r₂ + r₁ * r₂) := by ring
                _ = 0 := by rw [h2z, zero_mul]⟩
        have hne12 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrT).1).2.1
        rw [hR] at hr1_in hr2_in
        exact ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr1_in, hr2_in⟩,
          hne12⟩, rfl, rfl⟩
      · rintro ⟨⟨x, y⟩, hxy, hdx, hpair⟩
        subst hdx
        rcases Prod.mk.inj hpair with ⟨hrx, hry⟩
        subst hrx; subst hry
        have hxy' := Finset.mem_filter.mp hxy
        have hxS := (Finset.mem_product.mp hxy'.1).1
        have hyS := (Finset.mem_product.mp hxy'.1).2
        have hxy_ne : x ≠ y := hxy'.2
        have hxR : x ∈ Rset d v := by rwa [hR]
        have hyR : y ∈ Rset d v := by rwa [hR]
        obtain ⟨hvx, hcx, _⟩ := cubic_factor_of_two_roots hxy_ne
          (Finset.mem_filter.mp hxR).2.2 (Finset.mem_filter.mp hyR).2.2
        have hsum_ne : x + y ≠ 1 := by
          intro h1
          have : 1 + x + y = 0 := by rw [add_assoc, h1, add_self_eq_zero]
          rw [this, mul_zero] at hcx
          exact hc_nz hcx
        exact ⟨⟨⟨hd0, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hroot_H01 x hxR, hroot_H01 y hyR⟩, hxy_ne, hsum_ne⟩,
           by rw [← hcx, hidx_c]⟩⟩, hcx⟩, rfl, hvx.symm⟩
    rw [hfib_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      hS6_card]
    norm_num
  linarith

private lemma even_spectrum_core {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) {a : K} (ha : a ≠ 0) :
    let f := invQuinticParam (2 * k) a
    let q : ℤ := (4 : ℤ) ^ k
    let t : ℤ := (-2 : ℤ) ^ k
    let u : ℤ := kloostermanLucas k
    (∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 6 → diffSpectrum f i = 0) ∧
      (IsCubeElem a →
        (diffSpectrum f 4 : ℤ) = (2 : ℤ) ^ (2 * k - 1) + t + 3 ∧
          24 * (diffSpectrum f 6 : ℤ) = q ^ 2 + 6 * t * u - 10 * t - 48 ∧
          8 * (diffSpectrum f 2 : ℤ) = 3 * q ^ 2 - 12 * q - 6 * t * u - 6 * t ∧
          12 * (diffSpectrum f 0 : ℤ) = 7 * q ^ 2 + 6 * t * u + 2 * t - 12) ∧
      (¬ IsCubeElem a →
        (diffSpectrum f 4 : ℤ) = (2 : ℤ) ^ (2 * k - 1) + (-2 : ℤ) ^ (k - 1) ∧
          24 * (diffSpectrum f 6 : ℤ) = q ^ 2 - 3 * t * u + 5 * t ∧
          8 * (diffSpectrum f 2 : ℤ) = 3 * q ^ 2 - 12 * q + 3 * t * u + 3 * t ∧
          12 * (diffSpectrum f 0 : ℤ) = 7 * q ^ 2 - 3 * t * u - t) := by
  intro f q t u
  let _ : DecidableEq K := Classical.typeDecidableEq K
  have hcard2 : Fintype.card K = 2 ^ (2 * k) := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  let _ : CharP K 2 := charP_two_of_card hcard2
  have htr1 : binTr (2 * k) (1 : K) = 0 := binTr_one_even ⟨k, by ring⟩
  obtain ⟨idx, hidx_mul, hidx_cube, hidx_card⟩ := exists_cubic_index hk hcard
  obtain ⟨hsum_r3, hsum_tr_r3, hg_vals, hjac_slice, hhybrid⟩ :=
    cubic_jacobi_and_hybrid hk hcard idx hidx_mul hidx_cube hidx_card
  have hidx1 : idx 1 = 0 := (hidx_cube 1 one_ne_zero).mpr ⟨1, one_pow 3⟩
  have hidx_inv : ∀ x : K, x ≠ 0 → idx x⁻¹ = -idx x := fun x hx =>
    eq_neg_of_add_eq_zero_left (by
      rw [← hidx_mul x⁻¹ x (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hidx1])
  let Rset (d v : K) : Finset K :=
    Finset.univ.filter
      (fun s : K => binTr (2 * k) s = 0 ∧ s ^ 3 + s ^ 2 + v * s + (a * d ^ 6)⁻¹ = 0)
  have hmult : ∀ d v : K, d ≠ 0 →
      diffMult f d (a * d ^ 5 * (v + 1)) =
        2 * (Rset d v).card + if v = (a * d ^ 6)⁻¹ then 2 else 0 :=
    fun d v hd => diffMult_cubic_reduction (by omega) hcard2 ha hd v
  obtain ⟨r_a, hra⟩ : ∃ r_a : K, r_a ^ 2 = a⁻¹ := sq_surjective_char2 a⁻¹
  have hra_nz : r_a ≠ 0 := fun h => inv_ne_zero ha (by rw [← hra, h, zero_pow (by norm_num)])
  have hspec_roots : ∀ d : K, d ≠ 0 →
      (Rset d (a * d ^ 6)⁻¹).card =
        if r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0 then 2 else 1 := by
    intro d hd
    let e := r_a * (d ^ 3)⁻¹
    have he2 : e ^ 2 = (a * d ^ 6)⁻¹ := by
      simp only [e, mul_pow, hra, inv_pow, ← pow_mul, mul_inv]
    have hfac : ∀ s : K, (s ^ 3 + s ^ 2 + (a * d ^ 6)⁻¹ * s + (a * d ^ 6)⁻¹ = 0) ↔
        s = 1 ∨ s = e := fun s => by
      rw [show s ^ 3 + s ^ 2 + (a * d ^ 6)⁻¹ * s + (a * d ^ 6)⁻¹ = (s + 1) * (s + e) ^ 2 by
          rw [add_sq_char2, he2]; ring,
        mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
        add_eq_zero_iff_eq_char2, add_eq_zero_iff_eq_char2]
    by_cases hcond : e ≠ 1 ∧ binTr (2 * k) e = 0
    · rw [if_pos hcond]
      have hset : Rset d (a * d ^ 6)⁻¹ = {1, e} := by
        ext s
        simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, hfac, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => by
          rcases h with rfl | rfl
          · exact ⟨htr1, Or.inl rfl⟩
          · exact ⟨hcond.2, Or.inr rfl⟩⟩
      rw [hset, Finset.card_pair hcond.1.symm]
    · rw [if_neg hcond]
      have hset : Rset d (a * d ^ 6)⁻¹ = {1} := by
        ext s
        simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, hfac, Finset.mem_singleton]
        constructor
        · rintro ⟨hts, rfl | rfl⟩
          · rfl
          · by_cases he1 : e = 1
            · exact he1
            · exact absurd ⟨he1, hts⟩ hcond
        · rintro rfl; exact ⟨htr1, Or.inl rfl⟩
      rw [hset, Finset.card_singleton]
  have hnonspec_card : ∀ d v : K, d ≠ 0 → v ≠ (a * d ^ 6)⁻¹ →
      (Rset d v).card = 0 ∨ (Rset d v).card = 1 ∨ (Rset d v).card = 3 := by
    intro d v hd hne
    have hle3 : (Rset d v).card ≤ 3 := by
      let P : Polynomial K := Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.C v * Polynomial.X + Polynomial.C (a * d ^ 6)⁻¹
      have hP_deg : P.natDegree = 3 := by
        have hlt : (Polynomial.X ^ 2 + (Polynomial.C v * Polynomial.X +
            Polynomial.C (a * d ^ 6)⁻¹)).natDegree < 3 := by
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt (by simp) ?_)
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
            (max_lt ?_ (by rw [Polynomial.natDegree_C]; omega))
          have h1 := Polynomial.natDegree_C_mul_X_pow_le v 1
          rw [pow_one] at h1
          omega
        simp only [P, add_assoc]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rwa [Polynomial.natDegree_X_pow]), Polynomial.natDegree_X_pow]
      have hP_nz : P ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hP_deg; omega
      have hsub : (Rset d v).val ≤ P.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _), Multiset.subset_iff]
        intro s hs
        rw [Finset.mem_val] at hs
        rw [Polynomial.mem_roots hP_nz, Polynomial.IsRoot]
        simpa [P] using (Finset.mem_filter.mp hs).2.2
      exact le_trans (Multiset.card_le_card hsub)
        (le_trans (Polynomial.card_roots' P) (le_of_eq hP_deg))
    have hnot2 : (Rset d v).card ≠ 2 := by
      intro h2
      obtain ⟨s₁, s₂, h12, hR⟩ := Finset.card_eq_two.mp h2
      have hm1 := (Finset.mem_filter.mp (by rw [hR]; simp : s₁ ∈ Rset d v)).2
      have hm2 := (Finset.mem_filter.mp (by rw [hR]; simp : s₂ ∈ Rset d v)).2
      obtain ⟨hv_eq, hc_eq, hfac⟩ := cubic_factor_of_two_roots h12 hm1.2 hm2.2
      let s₃ := 1 + s₁ + s₂
      have hp1 : (1 + s₁) * (1 + s₂) * (1 + s₃) ≠ 0 := by
        intro h0
        have := (hfac 1).trans h0
        rw [one_pow, one_pow, add_self_eq_zero, zero_add, mul_one] at this
        exact hne (eq_of_add_eq_zero_char2 this)
      have hs1_1 : s₁ ≠ 1 := fun h => hp1 (by rw [h, add_self_eq_zero, zero_mul, zero_mul])
      have hs2_1 : s₂ ≠ 1 := fun h => hp1 (by rw [h, add_self_eq_zero, mul_zero, zero_mul])
      have hs3_tr : binTr (2 * k) s₃ = 0 := by
        simp only [s₃, binTr_add, htr1, hm1.1, hm2.1, add_zero]
      have hs3_in : s₃ ∈ Rset d v := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hs3_tr, by rw [hfac s₃, add_self_eq_zero, mul_zero]⟩
      rw [hR] at hs3_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs3_in
      rcases hs3_in with h31 | h32
      · apply hs2_1
        apply eq_of_add_eq_zero_char2
        have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc s₂ + 1 = ((1 + s₁ + s₂) + s₁) - 2 * s₁ := by ring
          _ = 0 := by
            rw [show 1 + s₁ + s₂ = s₁ from h31, add_self_eq_zero, h2z, zero_mul, sub_zero]
      · apply hs1_1
        apply eq_of_add_eq_zero_char2
        have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc s₁ + 1 = ((1 + s₁ + s₂) + s₂) - 2 * s₂ := by ring
          _ = 0 := by
            rw [show 1 + s₁ + s₂ = s₂ from h32, add_self_eq_zero, h2z, zero_mul, sub_zero]
    omega
  have hsupp : ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 6 → diffSpectrum f i = 0 := by
    intro i h0 h2 h4 h6
    rw [diffSpectrum_eq_card_reparam ha i, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨d, v⟩ _ ⟨hd, hdm⟩
    rw [hmult d v hd] at hdm
    by_cases hvc : v = (a * d ^ 6)⁻¹
    · rw [hvc, if_pos rfl, hspec_roots d hd] at hdm
      split_ifs at hdm <;> omega
    · rw [if_neg hvc, add_zero] at hdm
      rcases hnonspec_card d v hd hvc with hr | hr | hr <;> omega
  let H01 := Finset.univ.filter (fun s : K => s ≠ 0 ∧ s ≠ 1 ∧ binTr (2 * k) s = 0)
  have hH01_card : H01.card = 2 ^ (2 * k - 1) - 2 := by
    have heq : H01 = (Finset.univ.filter (fun s : K => s ≠ 0 ∧ binTr (2 * k) s = 0)).erase 1 := by
      ext s; simp only [H01, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
    have h1m : (1 : K) ∈ Finset.univ.filter (fun s : K => s ≠ 0 ∧ binTr (2 * k) s = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero, htr1⟩
    rw [heq, Finset.card_erase_of_mem h1m, card_trace_zero_nz (by omega) hcard2]; omega
  let _ : Decidable (IsCubeElem a) := Classical.propDecidable _
  have hspec6 : ((Finset.univ.filter (fun d : K => d ≠ 0 ∧
      r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0)).card : ℤ) =
      if IsCubeElem a then (2 : ℤ) ^ (2 * k - 1) - 4 - t
      else (2 : ℤ) ^ (2 * k - 1) - 1 - (-2 : ℤ) ^ (k - 1) := by
    let target := Finset.univ.filter (fun e : K => e ≠ 0 ∧ e ≠ 1 ∧
      binTr (2 * k) e = 0 ∧ idx e = idx r_a)
    have hfib3 : ((Finset.univ.filter (fun d : K => d ≠ 0 ∧
        r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0)).card : ℤ) =
        3 * (target.card : ℤ) := by
      have hm : ∀ d ∈ Finset.univ.filter (fun d : K => d ≠ 0 ∧
          r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0),
          r_a * (d ^ 3)⁻¹ ∈ target := by
        intro d hd
        obtain ⟨hd0, hne1, htr⟩ := (Finset.mem_filter.mp hd).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mul_ne_zero hra_nz (inv_ne_zero (pow_ne_zero 3 hd0)), hne1, htr, ?_⟩
        rw [hidx_mul _ _ hra_nz (inv_ne_zero (pow_ne_zero 3 hd0)),
          (hidx_cube _ (inv_ne_zero (pow_ne_zero 3 hd0))).mpr ⟨d⁻¹, inv_pow d 3⟩, add_zero]
      rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
      conv_rhs => arg 2; arg 1; rw [Finset.card_eq_sum_ones]
      rw [Nat.cast_sum, Finset.mul_sum]
      simp only [Nat.cast_one, mul_one]
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨he0, he1, htr, heidx⟩ := (Finset.mem_filter.mp he).2
      have hfeq : ((Finset.univ.filter (fun d : K => d ≠ 0 ∧
          r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0)).filter
          (fun d => r_a * (d ^ 3)⁻¹ = e)).card =
          (Finset.univ.filter (fun u : K => u ^ 3 = e⁻¹ * r_a)).card := by
        apply Finset.card_bij (fun d _ => d)
        · intro d hd
          obtain ⟨hdF, hde⟩ := Finset.mem_filter.mp hd
          have hd0 : d ≠ 0 := (Finset.mem_filter.mp hdF).2.1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          apply mul_left_cancel₀ he0
          rw [← mul_assoc, mul_inv_cancel₀ he0, one_mul, ← hde, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 3 hd0), mul_one]
        · intro _ _ _ _ h; exact h
        · intro d hd
          have hd3 := (Finset.mem_filter.mp hd).2
          have hd0 : d ≠ 0 := by rintro rfl; simp [he0, hra_nz] at hd3
          have hde : r_a * (d ^ 3)⁻¹ = e := by
            rw [hd3, mul_inv, inv_inv, mul_comm e, ← mul_assoc, mul_inv_cancel₀ hra_nz, one_mul]
          exact ⟨d, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0, hde ▸ he1, hde ▸ htr⟩, hde⟩, rfl⟩
      have hidx0 : idx (e⁻¹ * r_a) = 0 := by
        rw [hidx_mul _ _ (inv_ne_zero he0) hra_nz, hidx_inv e he0, heidx, neg_add_cancel]
      rw [hfeq, card_cube_roots hk hcard idx hidx_cube
        (mul_ne_zero (inv_ne_zero he0) hra_nz), r3Val, if_pos hidx0]
      norm_num
    have hra_eq_idx : idx r_a = idx a := by
      have h1 : idx r_a + idx r_a = -idx a := by
        rw [← hidx_mul r_a r_a hra_nz hra_nz, ← sq, hra, hidx_inv a ha]
      have hzz : ∀ x y : ZMod 3, x + x = -y → x = y := by
        intro x y h; fin_cases x <;> fin_cases y <;> trivial
      exact hzz (idx r_a) (idx a) h1
    let Cj := Finset.univ.filter (fun e : K => e ≠ 0 ∧ idx e = idx r_a)
    have h2card : 2 * ((Cj.filter (fun e => binTr (2 * k) e = 0)).card : ℤ) =
        (Cj.card : ℤ) + ∑ e ∈ Cj, traceSign e := by
      have hind : ∀ e ∈ Cj, 1 + traceSign e = if binTr (2 * k) e = 0 then 2 else 0 :=
        fun e _ => indicator_trace_zero hcard2 e
      have := Finset.sum_congr (rfl : Cj = Cj) hind
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm] at this
      exact this.symm
    have hCj_card : 3 * (Cj.card : ℤ) = (4 : ℤ) ^ k - 1 := by
      have hcc : Cj.card = (4 ^ k - 1) / 3 := by
        rw [← hidx_card (idx r_a), Set.ncard_eq_toFinset_card']; congr 1; ext e; simp [Cj]
      have h3 : 3 ∣ 4 ^ k - 1 := three_dvd_four_pow_sub_one k
      have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
      have hnat : 3 * Cj.card = 4 ^ k - 1 := by rw [hcc]; exact Nat.mul_div_cancel' h3
      zify [hpos] at hnat
      exact_mod_cast hnat
    have hpow42 : (4 : ℤ) ^ k = 2 * (2 : ℤ) ^ (2 * k - 1) := by
      calc (4 : ℤ) ^ k = (2 : ℤ) ^ ((2 * k - 1) + 1) := by
            rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
        _ = 2 * (2 : ℤ) ^ (2 * k - 1) := by rw [pow_succ, mul_comm]
    have htm : t = -2 * (-2 : ℤ) ^ (k - 1) := by
      simp only [t]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hfib3]
    by_cases hca : IsCubeElem a
    · rw [if_pos hca]
      have hr0 : idx r_a = 0 := by rw [hra_eq_idx]; exact (hidx_cube a ha).mpr hca
      have h1in : (1 : K) ∈ Cj.filter (fun e => binTr (2 * k) e = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero,
          hidx1.trans hr0.symm⟩, htr1⟩
      have hteq : target = (Cj.filter (fun e => binTr (2 * k) e = 0)).erase 1 := by
        ext e; simp only [target, Cj, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          true_and]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, ⟨h1, h4⟩, h3⟩,
          fun ⟨h2, ⟨h1, h4⟩, h3⟩ => ⟨h1, h2, h3, h4⟩⟩
      have htcard : (target.card : ℤ) =
          ((Cj.filter (fun e => binTr (2 * k) e = 0)).card : ℤ) - 1 := by
        rw [hteq, Finset.card_erase_of_mem h1in]
        have hpos := Finset.card_pos.mpr ⟨1, h1in⟩
        omega
      have h3g : 3 * ∑ e ∈ Cj, traceSign e = -2 * t - 1 := by
        simp only [Cj, hr0]
        have hm : t % 3 = 1 := by
          simp only [t]
          exact neg_two_pow_emod_three k
        have hg0 : ∑ e with e ≠ 0 ∧ idx e = 0, traceSign e = (-2 * t - 1) / 3 := hg_vals.1
        rw [hg0]; exact Int.mul_ediv_cancel' (by omega)
      linarith
    · rw [if_neg hca]
      have hrnz : idx r_a ≠ 0 := by rw [hra_eq_idx]; exact mt (hidx_cube a ha).mp hca
      have hteq : target = Cj.filter (fun e => binTr (2 * k) e = 0) := by
        ext e; simp only [target, Cj, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, _, h3, h4⟩ => ⟨⟨h1, h4⟩, h3⟩,
          fun ⟨⟨h1, h4⟩, h3⟩ => ⟨h1, fun he1 => hrnz (by rw [← h4, he1, hidx1]), h3, h4⟩⟩
      have h3g : 3 * ∑ e ∈ Cj, traceSign e = t - 1 := by
        have hm : t % 3 = 1 := by
          simp only [t]
          exact neg_two_pow_emod_three k
        have hr12 : idx r_a = 1 ∨ idx r_a = 2 := by
          generalize hzr : idx r_a = zr at *; fin_cases zr
          · exact absurd rfl hrnz
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hr12 with hr1 | hr2
        · have hg1 : ∑ e with e ≠ 0 ∧ idx e = 1, traceSign e = (t - 1) / 3 := hg_vals.2.1
          simp only [Cj, hr1]; rw [hg1]; exact Int.mul_ediv_cancel' (by omega)
        · have hg2 : ∑ e with e ≠ 0 ∧ idx e = 2, traceSign e = (t - 1) / 3 := hg_vals.2.2
          simp only [Cj, hr2]; rw [hg2]; exact Int.mul_ediv_cancel' (by omega)
      rw [hteq]
      linarith
  have hw4 : (diffSpectrum f 4 : ℤ) =
      if IsCubeElem a then (2 : ℤ) ^ (2 * k - 1) + t + 3
      else (2 : ℤ) ^ (2 * k - 1) + (-2 : ℤ) ^ (k - 1) := by
    rw [diffSpectrum_eq_card_reparam ha 4]
    have hbij : (Finset.univ.filter (fun p : K × K =>
        p.1 ≠ 0 ∧ diffMult f p.1 (a * p.1 ^ 5 * (p.2 + 1)) = 4)).card =
        (Finset.univ.filter (fun d : K => d ≠ 0 ∧
          ¬ (r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0))).card := by
      apply Finset.card_bij (fun p _ => p.1)
      · rintro ⟨d, v⟩ hp
        obtain ⟨hd, hdm⟩ := (Finset.mem_filter.mp hp).2
        rw [hmult d v hd] at hdm
        have hvc : v = (a * d ^ 6)⁻¹ := by
          by_contra hne
          rw [if_neg hne, add_zero] at hdm
          rcases hnonspec_card d v hd hne with hr | hr | hr <;> omega
        rw [hvc, if_pos rfl, hspec_roots d hd] at hdm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, fun hc => ?_⟩
        rw [if_pos hc] at hdm; omega
      · rintro ⟨d₁, v₁⟩ hp₁ ⟨d₂, v₂⟩ hp₂ h
        simp only at h; subst h
        have hv1 : v₁ = (a * d₁ ^ 6)⁻¹ := by
          obtain ⟨hd, hdm⟩ := (Finset.mem_filter.mp hp₁).2
          rw [hmult d₁ v₁ hd] at hdm
          by_contra hne; rw [if_neg hne, add_zero] at hdm
          rcases hnonspec_card d₁ v₁ hd hne with hr | hr | hr <;> omega
        have hv2 : v₂ = (a * d₁ ^ 6)⁻¹ := by
          obtain ⟨hd, hdm⟩ := (Finset.mem_filter.mp hp₂).2
          rw [hmult d₁ v₂ hd] at hdm
          by_contra hne; rw [if_neg hne, add_zero] at hdm
          rcases hnonspec_card d₁ v₂ hd hne with hr | hr | hr <;> omega
        exact Prod.ext rfl (hv1.trans hv2.symm)
      · intro d hd
        obtain ⟨hd0, hnc⟩ := (Finset.mem_filter.mp hd).2
        refine ⟨(d, (a * d ^ 6)⁻¹), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0, ?_⟩, rfl⟩
        rw [hmult d _ hd0, if_pos rfl, hspec_roots d hd0, if_neg hnc]
    rw [hbij]
    have hcomp : ((Finset.univ.filter (fun d : K => d ≠ 0 ∧
        r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0)).card : ℤ) +
        ((Finset.univ.filter (fun d : K => d ≠ 0 ∧
          ¬ (r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0))).card : ℤ) =
        q - 1 := by
      have hf1 : Finset.univ.filter (fun d : K => d ≠ 0 ∧
          r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0) =
          (Finset.univ.erase 0).filter
            (fun d : K => r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0) := by
        ext d; simp
      have hf2 : Finset.univ.filter (fun d : K => d ≠ 0 ∧
          ¬ (r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0)) =
          (Finset.univ.erase 0).filter
            (fun d : K => ¬ (r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0)) := by
        ext d; simp
      rw [hf1, hf2, ← Nat.cast_add, Finset.card_filter_add_card_filter_not,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
      have hp : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
      rw [Nat.cast_sub hp]; simp [q]
    have hq2 : q = 2 * (2 : ℤ) ^ (2 * k - 1) := by
      simp only [q]
      calc (4 : ℤ) ^ k = (2 : ℤ) ^ ((2 * k - 1) + 1) := by
            rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
        _ = 2 * (2 : ℤ) ^ (2 * k - 1) := by rw [pow_succ, mul_comm]
    rw [hspec6] at hcomp
    split_ifs at hcomp ⊢ <;> linarith
  let Tri := (H01 ×ˢ H01).filter (fun s : K × K => s.1 ≠ s.2 ∧ s.1 + s.2 ≠ 1)
  have hTri_card : 4 * (Tri.card : ℤ) = q ^ 2 - 12 * q + 32 := by
    have hfib : Tri.card = ∑ s₁ ∈ H01, ((H01.erase s₁).erase (1 + s₁)).card := by
      have heq : Tri = H01.biUnion
          (fun s₁ => ((H01.erase s₁).erase (1 + s₁)).image (fun s₂ => (s₁, s₂))) := by
        ext ⟨s₁, s₂⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h1, h2⟩, hne, hsum⟩
          refine ⟨s₁, h1, s₂, ⟨fun h => hsum ?_, hne.symm, h2⟩, rfl, rfl⟩
          rw [h, add_comm 1 s₁, ← add_assoc, add_self_eq_zero, zero_add]
        · rintro ⟨x₁, h1, x₂, ⟨hs21, hne, h2⟩, rfl, rfl⟩
          refine ⟨⟨h1, h2⟩, hne.symm, fun hsum => hs21 ?_⟩
          apply eq_of_add_eq_zero_char2
          rw [add_comm 1 x₁, ← add_assoc, add_comm x₂ x₁, hsum, add_self_eq_zero]
      rw [heq, Finset.card_biUnion]
      · exact Finset.sum_congr rfl (fun _ _ =>
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))
      · intro x _ y _ hne; refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst h2').symm
    have heach : ∀ s₁ ∈ H01, ((H01.erase s₁).erase (1 + s₁)).card = 2 ^ (2 * k - 1) - 4 := by
      intro s₁ hs₁
      obtain ⟨hs1_0, hs1_1, hs1_tr⟩ := (Finset.mem_filter.mp hs₁).2
      have hmem : 1 + s₁ ∈ H01.erase s₁ := Finset.mem_erase.mpr
        ⟨fun h => one_ne_zero (add_right_cancel (by rw [h, zero_add])),
         Finset.mem_filter.mpr ⟨Finset.mem_univ _,
           fun h => hs1_1 (eq_of_add_eq_zero_char2 h).symm,
           fun h => hs1_0 (add_left_cancel (by rw [h, add_zero])),
           by rw [binTr_add, htr1, hs1_tr, add_zero]⟩⟩
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem hs₁, hH01_card]; omega
    rw [hfib, Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hH01_card]
    have hq2 : q = 2 * (2 : ℤ) ^ (2 * k - 1) := by
      simp only [q]
      calc (4 : ℤ) ^ k = (2 : ℤ) ^ ((2 * k - 1) + 1) := by
            rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
        _ = 2 * (2 : ℤ) ^ (2 * k - 1) := by rw [pow_succ, mul_comm]
    rcases k with _ | _ | k'
    · omega
    · norm_num [q]
    · have hge4 : 4 ≤ 2 ^ (2 * (k' + 2) - 1) :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * (k' + 2) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hge2 : 2 ≤ 2 ^ (2 * (k' + 2) - 1) := by omega
      rw [Nat.cast_mul, Nat.cast_sub hge2, Nat.cast_sub hge4, Nat.cast_pow,
        Nat.cast_ofNat, hq2]
      ring
  have hTri_r3 : 2 * (∑ s ∈ Tri, r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2)))) =
      3 * t * u + 7 * t + 8 :=
    even_tri_r3_sum hk hcard hcard2 htr1 idx hidx_mul hidx1 hsum_r3 hsum_tr_r3 hjac_slice hhybrid
  let TriJ : ZMod 3 → Finset (K × K) := fun j =>
    Tri.filter (fun s => idx (s.1 * s.2 * (1 + s.1 + s.2)) = j)
  have hTri12 : (TriJ 1).card = (TriJ 2).card := by
    apply Finset.card_bij (fun s _ => (s.1 ^ 2, s.2 ^ 2))
    · rintro ⟨s₁, s₂⟩ hs
      obtain ⟨hT, hj⟩ := Finset.mem_filter.mp hs
      simp only [Tri, H01, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hT
      rcases hT with ⟨⟨⟨h10, h11, h1t⟩, ⟨h20, h21, h2t⟩⟩, h12, hsum⟩
      have hs3_0 : 1 + s₁ + s₂ ≠ 0 := fun h => hsum
        (eq_of_add_eq_zero_char2 (by rwa [add_comm (s₁ + s₂), ← add_assoc]))
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 h10,
          fun h => h11 (sq_injective_char2 (by simpa using h)), by rw [binTr_sq hcard2, h1t]⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 h20,
          fun h => h21 (sq_injective_char2 (by simpa using h)), by rw [binTr_sq hcard2, h2t]⟩⟩,
        fun h => h12 (sq_injective_char2 h),
        fun h => hsum (sq_injective_char2 (by
          change (s₁ + s₂) ^ 2 = 1 ^ 2; rw [add_sq_char2, one_pow]; exact h))⟩, ?_⟩
      have hsq : s₁ ^ 2 * s₂ ^ 2 * (1 + s₁ ^ 2 + s₂ ^ 2) = (s₁ * s₂ * (1 + s₁ + s₂)) ^ 2 := by
        rw [mul_pow, mul_pow, add_sq_char2, add_sq_char2, one_pow]
      have hp_nz := mul_ne_zero (mul_ne_zero h10 h20) hs3_0
      rw [hsq, sq, hidx_mul _ _ hp_nz hp_nz, hj]; rfl
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      exact Prod.ext (sq_injective_char2 (congrArg Prod.fst h))
        (sq_injective_char2 (congrArg Prod.snd h))
    · rintro ⟨w₁, w₂⟩ hw
      obtain ⟨hT, hj⟩ := Finset.mem_filter.mp hw
      obtain ⟨s₁, rfl⟩ : ∃ s₁ : K, s₁ ^ 2 = w₁ := sq_surjective_char2 w₁
      obtain ⟨s₂, rfl⟩ : ∃ s₂ : K, s₂ ^ 2 = w₂ := sq_surjective_char2 w₂
      simp only [Tri, H01, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hT
      rcases hT with ⟨⟨⟨h10, h11, h1t⟩, ⟨h20, h21, h2t⟩⟩, h12, hsum⟩
      have hs10 : s₁ ≠ 0 := fun h => h10 (by rw [h]; norm_num)
      have hs20 : s₂ ≠ 0 := fun h => h20 (by rw [h]; norm_num)
      have hs30 : 1 + s₁ + s₂ ≠ 0 := fun h => hsum (by
        have := congrArg (· ^ 2) h
        rw [add_sq_char2, add_sq_char2, one_pow, zero_pow (by norm_num)] at this
        exact eq_of_add_eq_zero_char2 (by rwa [add_comm (s₁ ^ 2 + s₂ ^ 2), ← add_assoc]))
      refine ⟨(s₁, s₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs10,
          fun h : s₁ = 1 => h11 (by rw [h]; norm_num), by rwa [binTr_sq hcard2] at h1t⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs20,
          fun h : s₂ = 1 => h21 (by rw [h]; norm_num), by rwa [binTr_sq hcard2] at h2t⟩⟩,
        fun h : s₁ = s₂ => h12 (by rw [h]),
        fun h : s₁ + s₂ = 1 => hsum (by rw [← add_sq_char2, h, one_pow])⟩, ?_⟩, rfl⟩
      have hsq : s₁ ^ 2 * s₂ ^ 2 * (1 + s₁ ^ 2 + s₂ ^ 2) = (s₁ * s₂ * (1 + s₁ + s₂)) ^ 2 := by
        rw [mul_pow, mul_pow, add_sq_char2, add_sq_char2, one_pow]
      have hp_nz := mul_ne_zero (mul_ne_zero hs10 hs20) hs30
      rw [hsq, sq, hidx_mul _ _ hp_nz hp_nz] at hj
      have h21 : ∀ z : ZMod 3, z + z = 2 → z = 1 := by intro z hz; fin_cases z <;> trivial
      exact h21 _ hj
  have hTri_sum : (TriJ 0).card + (TriJ 1).card + (TriJ 2).card = Tri.card := by
    have hfb := Finset.card_eq_sum_card_fiberwise (s := Tri) (t := ({0, 1, 2} : Finset (ZMod 3)))
      (f := fun s => idx (s.1 * s.2 * (1 + s.1 + s.2)))
      (fun s _ => zmod3_mem_012 _)
    rw [zmod3_sum_012] at hfb
    change Tri.card = (TriJ 0).card + ((TriJ 1).card + (TriJ 2).card) at hfb
    omega
  have hTri_diff : 2 * ((TriJ 0).card : ℤ) - ((TriJ 1).card : ℤ) - ((TriJ 2).card : ℤ) =
      ∑ s ∈ Tri, r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))) := by
    have hfb := Finset.sum_fiberwise_of_maps_to (s := Tri) (t := ({0, 1, 2} : Finset (ZMod 3)))
      (g := fun s => idx (s.1 * s.2 * (1 + s.1 + s.2)))
      (fun s _ => zmod3_mem_012 _)
      (fun s => r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))))
    rw [← hfb, zmod3_sum_012]
    have hfj : ∀ j : ZMod 3,
        ∑ s ∈ TriJ j, r3Val (idx (s.1 * s.2 * (1 + s.1 + s.2))) = r3Val j * ((TriJ j).card : ℤ) :=
      fun j => by
        rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
          Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hfj 0, hfj 1, hfj 2,
      show r3Val 0 = 2 from rfl, show r3Val 1 = -1 from rfl, show r3Val 2 = -1 from rfl]
    ring
  have hw6_non : 2 * ((Finset.univ.filter (fun p : K × K => p.1 ≠ 0 ∧ p.2 ≠ (a * p.1 ^ 6)⁻¹ ∧
      diffMult f p.1 (a * p.1 ^ 5 * (p.2 + 1)) = 6)).card : ℤ) =
      ((TriJ (-(idx a))).card : ℤ) :=
    even_w6_nonspec hk hcard ha htr1 idx hidx_mul hidx_cube hidx_inv
  have hw6_split : (diffSpectrum f 6 : ℤ) =
      ((Finset.univ.filter (fun d : K => d ≠ 0 ∧
        r_a * (d ^ 3)⁻¹ ≠ 1 ∧ binTr (2 * k) (r_a * (d ^ 3)⁻¹) = 0)).card : ℤ) +
      ((Finset.univ.filter (fun p : K × K => p.1 ≠ 0 ∧ p.2 ≠ (a * p.1 ^ 6)⁻¹ ∧
        diffMult f p.1 (a * p.1 ^ 5 * (p.2 + 1)) = 6)).card : ℤ) := by
    rw [diffSpectrum_eq_card_reparam ha 6]
    let W6 := Finset.univ.filter
      (fun p : K × K => p.1 ≠ 0 ∧ diffMult f p.1 (a * p.1 ^ 5 * (p.2 + 1)) = 6)
    rw [← Finset.card_filter_add_card_filter_not (s := W6)
      (fun p => p.2 = (a * p.1 ^ 6)⁻¹), Nat.cast_add]
    congr 2
    · apply Finset.card_bij (fun p _ => p.1)
      · rintro ⟨d, v⟩ hp
        obtain ⟨hW, hvc⟩ := Finset.mem_filter.mp hp
        obtain ⟨hd0, hdm⟩ := (Finset.mem_filter.mp hW).2
        dsimp at hvc
        rw [hmult d v hd0, hvc, if_pos rfl, hspec_roots d hd0] at hdm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0, ?_⟩
        by_contra hnc; rw [if_neg hnc] at hdm; omega
      · rintro ⟨d₁, v₁⟩ h₁ ⟨d₂, v₂⟩ h₂ h
        dsimp at h; subst h
        exact Prod.ext rfl
          ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      · intro d hd
        obtain ⟨hd0, hc⟩ := (Finset.mem_filter.mp hd).2
        refine ⟨(d, (a * d ^ 6)⁻¹), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0, ?_⟩, rfl⟩, rfl⟩
        rw [hmult d _ hd0, if_pos rfl, hspec_roots d hd0, if_pos hc]
    · congr 1; ext ⟨p₁, p₂⟩
      simp only [W6, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
  obtain ⟨hsum0, hsum1⟩ := sum_diffSpectrum_all f {0, 2, 4, 6} (fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact hsupp i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr (Or.inl h)))
      (fun h => hi (Or.inr (Or.inr (Or.inl h))))
      (fun h => hi (Or.inr (Or.inr (Or.inr h)))))
  simp only [Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    zero_mul, zero_add, hcard] at hsum0 hsum1
  have hp4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  have hsum0z : (diffSpectrum f 0 : ℤ) + (diffSpectrum f 2 : ℤ) + (diffSpectrum f 4 : ℤ) +
      (diffSpectrum f 6 : ℤ) = q * (q - 1) := by
    have : ((diffSpectrum f 0 + (diffSpectrum f 2 + (diffSpectrum f 4 + diffSpectrum f 6)) :
        ℕ) : ℤ) = (((4 ^ k - 1) * 4 ^ k : ℕ) : ℤ) := congrArg Nat.cast hsum0
    push_cast [Nat.cast_sub hp4] at this
    simp only [q]; linarith
  have hsum1z : 2 * (diffSpectrum f 2 : ℤ) + 4 * (diffSpectrum f 4 : ℤ) +
      6 * (diffSpectrum f 6 : ℤ) = q * (q - 1) := by
    have : ((2 * diffSpectrum f 2 + (4 * diffSpectrum f 4 + 6 * diffSpectrum f 6) : ℕ) : ℤ) =
        (((4 ^ k - 1) * 4 ^ k : ℕ) : ℤ) := congrArg Nat.cast hsum1
    push_cast [Nat.cast_sub hp4] at this
    simp only [q]; linarith
  have hq2 : q = 2 * (2 : ℤ) ^ (2 * k - 1) := by
    simp only [q]
    calc (4 : ℤ) ^ k = (2 : ℤ) ^ ((2 * k - 1) + 1) := by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
      _ = 2 * (2 : ℤ) ^ (2 * k - 1) := by rw [pow_succ, mul_comm]
  have htm : t = -2 * (-2 : ℤ) ^ (k - 1) := by
    simp only [t]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hTri_sumz : ((TriJ 0).card : ℤ) + ((TriJ 1).card : ℤ) + ((TriJ 2).card : ℤ) =
      (Tri.card : ℤ) := by exact_mod_cast hTri_sum
  have hTri12z : ((TriJ 1).card : ℤ) = ((TriJ 2).card : ℤ) := by exact_mod_cast hTri12
  refine ⟨hsupp, ?_, ?_⟩
  · intro hca
    have hw4c : (diffSpectrum f 4 : ℤ) = (2 : ℤ) ^ (2 * k - 1) + t + 3 := by
      rw [hw4, if_pos hca]
    have hna0 : -(idx a) = 0 := by rw [(hidx_cube a ha).mpr hca, neg_zero]
    have hw6n := hw6_non
    rw [hna0] at hw6n
    have hsp6 := hspec6
    rw [if_pos hca] at hsp6
    have hw6c : 24 * (diffSpectrum f 6 : ℤ) = q ^ 2 + 6 * t * u - 10 * t - 48 := by
      linarith only [hw6_split, hw6n, hsp6, hTri_sumz, hTri_diff, hTri12z, hTri_card, hTri_r3, hq2]
    have hw2c : 8 * (diffSpectrum f 2 : ℤ) = 3 * q ^ 2 - 12 * q - 6 * t * u - 6 * t := by
      linarith only [hsum1z, hw4c, hw6c, hq2]
    have hw0c : 12 * (diffSpectrum f 0 : ℤ) = 7 * q ^ 2 + 6 * t * u + 2 * t - 12 := by
      linarith only [hsum0z, hw2c, hw4c, hw6c, hq2]
    exact ⟨hw4c, hw6c, hw2c, hw0c⟩
  · intro hnca
    have hw4n : (diffSpectrum f 4 : ℤ) = (2 : ℤ) ^ (2 * k - 1) + (-2 : ℤ) ^ (k - 1) := by
      rw [hw4, if_neg hnca]
    have hna12 : ((TriJ (-(idx a))).card : ℤ) = ((TriJ 1).card : ℤ) := by
      have hanz : idx a ≠ 0 := mt (hidx_cube a ha).mp hnca
      have hcs : ∀ z : ZMod 3, z ≠ 0 → ((TriJ (-z)).card : ℤ) = ((TriJ 1).card : ℤ) := by
        intro z hz; fin_cases z
        · exact absurd rfl hz
        · exact hTri12z.symm
        · rfl
      exact hcs (idx a) hanz
    have hw6n := hw6_non
    rw [hna12] at hw6n
    have hsp6 := hspec6
    rw [if_neg hnca] at hsp6
    have hw6nc : 24 * (diffSpectrum f 6 : ℤ) = q ^ 2 - 3 * t * u + 5 * t := by
      linarith only [hw6_split, hw6n, hsp6, hTri_sumz, hTri_diff, hTri12z, hTri_card, hTri_r3,
        hq2, htm]
    have hw2nc : 8 * (diffSpectrum f 2 : ℤ) = 3 * q ^ 2 - 12 * q + 3 * t * u + 3 * t := by
      linarith only [hsum1z, hw4n, hw6nc, hq2, htm]
    have hw0nc : 12 * (diffSpectrum f 0 : ℤ) = 7 * q ^ 2 - 3 * t * u - t := by
      linarith only [hsum0z, hw2nc, hw4n, hw6nc, hq2, htm]
    exact ⟨hw4n, hw6nc, hw2nc, hw0nc⟩

/-- Complete closed-form differential spectrum of `f_a(x) = x^{4^k - 2} + a x^5` over every finite
field `K` of cardinality `4^k` (`k ≥ 1`, even degree `m = 2k`) when `a ∈ (K^*)^3` is a nonzero cube
(in particular `a = 1`, i.e., `f_1(x) = x^{4^k - 2} + x^5`), expressed via the Kloosterman-Lucas
sequence `U_k = kloostermanLucas k`. -/
theorem diffSpectrum_even_cube {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) {a : K} (ha : a ≠ 0) (hcube : IsCubeElem a) :
    12 * (diffSpectrum (invQuinticParam (2 * k) a) 0 : ℤ) =
        7 * (16 : ℤ) ^ k + 6 * (-2 : ℤ) ^ k * kloostermanLucas k + 2 * (-2 : ℤ) ^ k - 12 ∧
      8 * (diffSpectrum (invQuinticParam (2 * k) a) 2 : ℤ) =
        3 * (16 : ℤ) ^ k - 12 * (4 : ℤ) ^ k - 6 * (-2 : ℤ) ^ k * kloostermanLucas k -
          6 * (-2 : ℤ) ^ k ∧
      (diffSpectrum (invQuinticParam (2 * k) a) 4 : ℤ) =
        (2 : ℤ) ^ (2 * k - 1) + (-2 : ℤ) ^ k + 3 ∧
      24 * (diffSpectrum (invQuinticParam (2 * k) a) 6 : ℤ) =
        (16 : ℤ) ^ k + 6 * (-2 : ℤ) ^ k * kloostermanLucas k - 10 * (-2 : ℤ) ^ k - 48 ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 6 →
        diffSpectrum (invQuinticParam (2 * k) a) i = 0 := by
  obtain ⟨hs, hc, _⟩ := even_spectrum_core hk hcard ha
  obtain ⟨h4, h6, h2, h0⟩ := hc hcube
  have h16 : ((4 : ℤ) ^ k) ^ 2 = (16 : ℤ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h16] at h0 h2 h6
  exact ⟨h0, h2, h4, h6, hs⟩

/-- Complete closed-form differential spectrum of `f_a(x) = x^{4^k - 2} + a x^5` over every finite
field `K` of cardinality `4^k` (`k ≥ 1`, even degree `m = 2k`) when `a ∈ K^* \ (K^*)^3` is a
non-cube, expressed via the Kloosterman-Lucas sequence `U_k = kloostermanLucas k`. -/
theorem diffSpectrum_even_noncube {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) {a : K} (ha : a ≠ 0) (hncube : ¬ IsCubeElem a) :
    12 * (diffSpectrum (invQuinticParam (2 * k) a) 0 : ℤ) =
        7 * (16 : ℤ) ^ k - 3 * (-2 : ℤ) ^ k * kloostermanLucas k - (-2 : ℤ) ^ k ∧
      8 * (diffSpectrum (invQuinticParam (2 * k) a) 2 : ℤ) =
        3 * (16 : ℤ) ^ k - 12 * (4 : ℤ) ^ k + 3 * (-2 : ℤ) ^ k * kloostermanLucas k +
          3 * (-2 : ℤ) ^ k ∧
      (diffSpectrum (invQuinticParam (2 * k) a) 4 : ℤ) =
        (2 : ℤ) ^ (2 * k - 1) + (-2 : ℤ) ^ (k - 1) ∧
      24 * (diffSpectrum (invQuinticParam (2 * k) a) 6 : ℤ) =
        (16 : ℤ) ^ k - 3 * (-2 : ℤ) ^ k * kloostermanLucas k + 5 * (-2 : ℤ) ^ k ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 6 →
        diffSpectrum (invQuinticParam (2 * k) a) i = 0 := by
  obtain ⟨hs, _, hn⟩ := even_spectrum_core hk hcard ha
  obtain ⟨h4, h6, h2, h0⟩ := hn hncube
  have h16 : ((4 : ℤ) ^ k) ^ 2 = (16 : ℤ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h16] at h0 h2 h6
  exact ⟨h0, h2, h4, h6, hs⟩

private lemma diffUniformity_eq_of_spectrum {K : Type*} [Field K] [Finite K] (f : K → K)
    {M : ℕ} (hpos : 0 < diffSpectrum f M) (hub : ∀ i : ℕ, M < i → diffSpectrum f i = 0) :
    diffUniformity f = M := by
  unfold diffUniformity
  have hmem : ∀ i : ℕ, (∃ a b : K, a ≠ 0 ∧ diffMult f a b = i) ↔ 0 < diffSpectrum f i := by
    intro i
    unfold diffSpectrum
    rw [Set.ncard_pos (Set.toFinite _)]
    constructor
    · rintro ⟨a, b, ha, h⟩; exact ⟨(a, b), ha, h⟩
    · rintro ⟨⟨a, b⟩, ha, h⟩; exact ⟨a, b, ha, h⟩
  apply le_antisymm
  · apply csSup_le ⟨M, (hmem M).mpr hpos⟩
    intro i hi
    by_contra hgt
    have h0 := hub i (by omega)
    have hp := (hmem i).mp hi
    omega
  · apply le_csSup ⟨M, fun i hi => by
      by_contra hgt
      have h0 := hub i (by omega)
      have hp := (hmem i).mp hi
      omega⟩
    exact (hmem M).mpr hpos

/-- Complete differential uniformity classification of `f_a(x) = x^{2^m - 2} + a x^5` for every
integer `m ≥ 2`, every finite field `K` of cardinality `2^m`, and every nonzero `a ∈ K`: `δ(f_a)`
equals `4` if `m` is odd, `m = 2`, or (`m = 4` and `a` is a cube), and equals `6` if (`m = 4` and
`a` is a non-cube) or `m ≥ 6` is even. -/
theorem diffUniformity_complete {m : ℕ} (hm : 2 ≤ m) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    (diffUniformity (invQuinticParam m a) = 4 ↔ Odd m ∨ m = 2 ∨ (m = 4 ∧ IsCubeElem a)) ∧
      (diffUniformity (invQuinticParam m a) = 6 ↔
        ¬ (Odd m ∨ m = 2 ∨ (m = 4 ∧ IsCubeElem a))) := by
  let _ : Decidable (Odd m ∨ m = 2 ∨ (m = 4 ∧ IsCubeElem a)) := Classical.propDecidable _
  suffices hmain : diffUniformity (invQuinticParam m a) =
      if Odd m ∨ m = 2 ∨ (m = 4 ∧ IsCubeElem a) then 4 else 6 by
    rw [hmain]; by_cases h : Odd m ∨ m = 2 ∨ (m = 4 ∧ IsCubeElem a) <;> simp [h]
  rcases Nat.even_or_odd m with ⟨k, hk_eq⟩ | hodd
  · have hmk : m = 2 * k := by omega
    subst hmk
    have hk1 : 1 ≤ k := by omega
    have hcard4 : Fintype.card K = 4 ^ k := by
      rw [hcard, pow_mul]; norm_num
    have hnot_odd : ¬ Odd (2 * k) := by rintro ⟨t, ht⟩; omega
    have ht_abs : |(-2 : ℤ) ^ k| = (2 : ℤ) ^ k := by rw [abs_pow]; norm_num
    have htu_abs : |(-2 : ℤ) ^ k * kloostermanLucas k| < 2 * (4 : ℤ) ^ k := by
      have hu_lt := kloostermanLucas_abs_lt hk1
      have hp2 : (0 : ℤ) < (2 : ℤ) ^ k := pow_pos (by norm_num) k
      have h42 : (2 : ℤ) ^ k * (2 * (2 : ℤ) ^ k) = 2 * (4 : ℤ) ^ k := by
        have : (2 : ℤ) ^ k * (2 : ℤ) ^ k = (4 : ℤ) ^ k := by rw [← mul_pow]; norm_num
        linarith
      rw [abs_mul, ht_abs, ← h42]
      exact mul_lt_mul_of_pos_left hu_lt hp2
    by_cases hca : IsCubeElem a
    · obtain ⟨_, _, h4, h6, hs⟩ := diffSpectrum_even_cube hk1 hcard4 ha hca
      rcases k with _ | _ | _ | k'
      · omega
      · rw [if_pos (Or.inr (Or.inl rfl))]
        have h4p : (0 : ℤ) < (diffSpectrum (invQuinticParam (2 * 1) a) 4 : ℤ) := by
          norm_num at h4; linarith only [h4]
        have h6z : (diffSpectrum (invQuinticParam (2 * 1) a) 6 : ℤ) = 0 := by
          simp only [kloostermanLucas] at h6; norm_num at h6; linarith only [h6]
        apply diffUniformity_eq_of_spectrum _ (by exact_mod_cast h4p)
        intro i hi
        by_cases hi6 : i = 6
        · subst hi6; exact_mod_cast h6z
        · exact hs i (by omega) (by omega) (by omega) hi6
      · rw [if_pos (Or.inr (Or.inr ⟨rfl, hca⟩))]
        have h4p : (0 : ℤ) < (diffSpectrum (invQuinticParam (2 * 2) a) 4 : ℤ) := by
          norm_num at h4; linarith only [h4]
        have h6z : (diffSpectrum (invQuinticParam (2 * 2) a) 6 : ℤ) = 0 := by
          simp only [kloostermanLucas] at h6; norm_num at h6; linarith only [h6]
        apply diffUniformity_eq_of_spectrum _ (by exact_mod_cast h4p)
        intro i hi
        by_cases hi6 : i = 6
        · subst hi6; exact_mod_cast h6z
        · exact hs i (by omega) (by omega) (by omega) hi6
      · rw [if_neg (by
          rintro (ho | h2 | ⟨h4', _⟩)
          · exact hnot_odd ho
          · omega
          · omega)]
        have hk3 : 3 ≤ k' + 3 := by omega
        have h16_ge : 64 * (4 : ℤ) ^ (k' + 3) ≤ (16 : ℤ) ^ (k' + 3) := by
          have h16_eq : (16 : ℤ) ^ (k' + 3) = (4 : ℤ) ^ (k' + 3) * (4 : ℤ) ^ (k' + 3) := by
            rw [← mul_pow]; norm_num
          have h4_ge : (64 : ℤ) ≤ (4 : ℤ) ^ (k' + 3) :=
            calc (64 : ℤ) = (4 : ℤ) ^ 3 := by norm_num
              _ ≤ (4 : ℤ) ^ (k' + 3) := pow_le_pow_right₀ (by norm_num) hk3
          have h4_pos : (0 : ℤ) < (4 : ℤ) ^ (k' + 3) := pow_pos (by norm_num) _
          rw [h16_eq]; nlinarith
        have h2_le : (2 : ℤ) ^ (k' + 3) ≤ (4 : ℤ) ^ (k' + 3) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have htu_lb : -2 * (4 : ℤ) ^ (k' + 3) <
            (-2 : ℤ) ^ (k' + 3) * kloostermanLucas (k' + 3) := by
          linarith [(abs_lt.mp htu_abs).1]
        have ht_ub : (-2 : ℤ) ^ (k' + 3) ≤ (2 : ℤ) ^ (k' + 3) := by
          rw [← ht_abs]; exact le_abs_self _
        have h4_64 : (64 : ℤ) ≤ (4 : ℤ) ^ (k' + 3) :=
          calc (64 : ℤ) = (4 : ℤ) ^ 3 := by norm_num
            _ ≤ (4 : ℤ) ^ (k' + 3) := pow_le_pow_right₀ (by norm_num) hk3
        have hw6_z : (0 : ℤ) < 24 * (diffSpectrum (invQuinticParam (2 * (k' + 3)) a) 6 : ℤ) := by
          linarith only [h6, h16_ge, h2_le, htu_lb, ht_ub, h4_64]
        have hw6_pos : 0 < diffSpectrum (invQuinticParam (2 * (k' + 3)) a) 6 := by omega
        exact diffUniformity_eq_of_spectrum _ hw6_pos
          (fun i hi => hs i (by omega) (by omega) (by omega) (by omega))
    · obtain ⟨_, _, h4, h6, hs⟩ := diffSpectrum_even_noncube hk1 hcard4 ha hca
      rcases k with _ | _ | k'
      · omega
      · rw [if_pos (Or.inr (Or.inl rfl))]
        have h4p : (0 : ℤ) < (diffSpectrum (invQuinticParam (2 * 1) a) 4 : ℤ) := by
          norm_num at h4; linarith only [h4]
        have h6z : (diffSpectrum (invQuinticParam (2 * 1) a) 6 : ℤ) = 0 := by
          simp only [kloostermanLucas] at h6; norm_num at h6; linarith only [h6]
        apply diffUniformity_eq_of_spectrum _ (by exact_mod_cast h4p)
        intro i hi
        by_cases hi6 : i = 6
        · subst hi6; exact_mod_cast h6z
        · exact hs i (by omega) (by omega) (by omega) hi6
      · rw [if_neg (by
          rintro (ho | h2 | ⟨_, hc⟩)
          · exact hnot_odd ho
          · omega
          · exact hca hc)]
        have hk2 : 2 ≤ k' + 2 := by omega
        have h16_ge : 16 * (4 : ℤ) ^ (k' + 2) ≤ (16 : ℤ) ^ (k' + 2) := by
          have h16_eq : (16 : ℤ) ^ (k' + 2) = (4 : ℤ) ^ (k' + 2) * (4 : ℤ) ^ (k' + 2) := by
            rw [← mul_pow]; norm_num
          have h4_ge : (16 : ℤ) ≤ (4 : ℤ) ^ (k' + 2) :=
            calc (16 : ℤ) = (4 : ℤ) ^ 2 := by norm_num
              _ ≤ (4 : ℤ) ^ (k' + 2) := pow_le_pow_right₀ (by norm_num) hk2
          rw [h16_eq]; nlinarith
        have h2_le : (2 : ℤ) ^ (k' + 2) ≤ (4 : ℤ) ^ (k' + 2) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have htu_ub : (-2 : ℤ) ^ (k' + 2) * kloostermanLucas (k' + 2) <
            2 * (4 : ℤ) ^ (k' + 2) := (abs_lt.mp htu_abs).2
        have ht_lb : -(2 : ℤ) ^ (k' + 2) ≤ (-2 : ℤ) ^ (k' + 2) := by
          rw [← ht_abs]; exact neg_abs_le _
        have h4_pos : (0 : ℤ) < (4 : ℤ) ^ (k' + 2) := pow_pos (by norm_num) _
        have hw6_z : (0 : ℤ) < 24 * (diffSpectrum (invQuinticParam (2 * (k' + 2)) a) 6 : ℤ) := by
          linarith only [h6, h16_ge, h2_le, htu_ub, ht_lb, h4_pos]
        have hw6_pos : 0 < diffSpectrum (invQuinticParam (2 * (k' + 2)) a) 6 := by omega
        exact diffUniformity_eq_of_spectrum _ hw6_pos
          (fun i hi => hs i (by omega) (by omega) (by omega) (by omega))
  · rw [if_pos (Or.inl hodd)]
    have hm3 : 3 ≤ m := by rcases hodd with ⟨t, rfl⟩; omega
    obtain ⟨_, h4, _, hs⟩ := diffSpectrum_odd_param hm3 hodd hcard ha
    have hw4_pos : 0 < diffSpectrum (invQuinticParam m a) 4 := by
      rw [h4]
      have h1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
      have h2 : 4 ≤ 2 ^ (m - 1) :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.mul_pos (by omega) (by omega)
    exact diffUniformity_eq_of_spectrum _ hw4_pos
      (fun i hi => hs i (by omega) (by omega) (by omega))

/-! ### Section 8: Dickson `D_5` Permutation, Strict Two-to-One Law, and Hermite Non-Permutation -/

/-- The fifth Dickson polynomial `D_5(w) = w^5 + w^3 + w` is a permutation of every finite field
`K` of cardinality `2^m` with `m ≥ 1` odd, since `gcd(5, 2^{2m} - 1) = 1`. -/
theorem dicksonFive_bijective_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) {K : Type*} [Field K]
    [Fintype K] (hcard : Fintype.card K = 2 ^ m) :
    Function.Bijective (dicksonFive (K := K)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CharP K 2 := charP_two_of_card hcard
  have hcop5 : Nat.Coprime 5 (2 ^ (2 * m) - 1) := by
    have hmod : 2 ^ (2 * m) % 5 = 4 := by
      rcases hodd with ⟨t, rfl⟩
      have : 2 ^ (2 * (2 * t + 1)) = 4 * 16 ^ t := by
        rw [show 2 * (2 * t + 1) = 2 + 4 * t by ring, pow_add, pow_mul]; norm_num
      rw [this]
      rw [Nat.mul_mod, Nat.pow_mod]; norm_num
    have hp5 : Nat.Prime 5 := Nat.prime_def.mpr ⟨by norm_num, fun d hd => by
      have hle : d ≤ 5 := Nat.le_of_dvd (by norm_num) hd
      rcases d with _ | _ | _ | _ | _ | _ | d <;> omega⟩
    rw [Nat.Prime.coprime_iff_not_dvd hp5, Nat.dvd_iff_mod_eq_zero]
    have hp : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    omega
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let L := GaloisField 2 (2 * m)
  let _ : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = 2 ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (2 * m) (by omega)
  let _ : CharP L 2 := charP_two_of_card hcardL
  have hbij5L := pow_coprime_bijective (K := L) (by norm_num : 5 ≠ 0) (by rwa [hcardL])
  let eK := GaloisField.algEquivGaloisFieldOfFintype 2 m hcard
  obtain ⟨phi⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod 2) (K := GaloisField 2 m) (L := L)
    (by
      rw [GaloisField.finrank 2 (by omega), GaloisField.finrank 2 (by omega)]
      exact dvd_mul_left m 2)
  let emb : K →+* L := phi.toRingHom.comp eK.toRingHom
  have hquad : ∀ v : K, v ≠ 0 → ∃ z : L, z ≠ 0 ∧ z + z⁻¹ = emb v := by
    intro v hv
    have hvL : emb v ≠ 0 := (map_ne_zero_iff emb emb.injective).mpr hv
    have htr0 : binTr (2 * m) ((emb v)⁻¹ ^ 2) = 0 := by
      have h1 : binTr (2 * m) (emb ((v⁻¹) ^ 2)) = 0 := by
        unfold binTr
        have h2m : ∑ i ∈ Finset.range (2 * m), emb (v⁻¹ ^ 2) ^ 2 ^ i =
            ∑ i ∈ Finset.range (m + m), emb (v⁻¹ ^ 2) ^ 2 ^ i :=
          congrArg (fun n => ∑ i ∈ Finset.range n, emb (v⁻¹ ^ 2) ^ 2 ^ i) (two_mul m)
        rw [h2m, Finset.sum_range_add]
        have hshift : ∑ x ∈ Finset.range m, emb (v⁻¹ ^ 2) ^ 2 ^ (m + x) =
            ∑ x ∈ Finset.range m, emb (v⁻¹ ^ 2) ^ 2 ^ x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [pow_add, pow_mul, ← map_pow, ← hcard, FiniteField.pow_card, map_pow]
        rw [hshift, add_self_eq_zero]
      rwa [map_pow, map_inv₀] at h1
    obtain ⟨t, ht⟩ := (artin_schreier_iff (by omega) hcardL _).mpr htr0
    have ht0 : t ≠ 0 := by
      rintro rfl; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] at ht
      exact pow_ne_zero 2 (inv_ne_zero hvL) ht.symm
    let z := emb v * t
    have hz0 : z ≠ 0 := mul_ne_zero hvL ht0
    refine ⟨z, hz0, ?_⟩
    apply mul_left_cancel₀ hz0
    rw [mul_add, ← sq, mul_inv_cancel₀ hz0]
    have hz2 : z ^ 2 + z * emb v = 1 := by
      calc z ^ 2 + z * emb v = (emb v) ^ 2 * (t ^ 2 + t) := by simp only [z]; ring
        _ = (emb v) ^ 2 * ((emb v)⁻¹) ^ 2 := by rw [ht]
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hvL, one_pow]
    apply eq_of_add_eq_zero_char2
    calc z ^ 2 + 1 + z * emb v = (z ^ 2 + z * emb v) + 1 := by ring
      _ = 0 := by rw [hz2, add_self_eq_zero]
  have hd5_id : ∀ z : L, z ≠ 0 → dicksonFive (z + z⁻¹) = z ^ 5 + (z⁻¹) ^ 5 := by
    intro z hz
    unfold dicksonFive
    have h2z : (2 : L) = 0 := CharP.cast_eq_zero L 2
    apply mul_right_cancel₀ (pow_ne_zero 5 hz)
    have hlhs : ((z + z⁻¹) ^ 5 + (z + z⁻¹) ^ 3 + (z + z⁻¹)) * z ^ 5 =
        (z ^ 2 + 1) ^ 5 + (z ^ 2 + 1) ^ 3 * z ^ 2 + (z ^ 2 + 1) * z ^ 4 := by
      have h1 : (z + z⁻¹) * z = z ^ 2 + 1 := by rw [add_mul, sq, inv_mul_cancel₀ hz]
      calc ((z + z⁻¹) ^ 5 + (z + z⁻¹) ^ 3 + (z + z⁻¹)) * z ^ 5
          = ((z + z⁻¹) * z) ^ 5 + ((z + z⁻¹) * z) ^ 3 * z ^ 2 +
              ((z + z⁻¹) * z) * z ^ 4 := by ring
        _ = (z ^ 2 + 1) ^ 5 + (z ^ 2 + 1) ^ 3 * z ^ 2 + (z ^ 2 + 1) * z ^ 4 := by rw [h1]
    have hrhs : (z ^ 5 + (z⁻¹) ^ 5) * z ^ 5 = z ^ 10 + 1 := by
      rw [add_mul, ← pow_add, ← mul_pow, inv_mul_cancel₀ hz, one_pow]
    rw [hlhs, hrhs]
    calc (z ^ 2 + 1) ^ 5 + (z ^ 2 + 1) ^ 3 * z ^ 2 + (z ^ 2 + 1) * z ^ 4
        = z ^ 10 + 1 + 2 * (3 * z ^ 8 + 7 * z ^ 6 + 7 * z ^ 4 + 3 * z ^ 2) := by ring
      _ = z ^ 10 + 1 := by rw [h2z, zero_mul, add_zero]
  refine Finite.injective_iff_bijective.mp ?_
  intro v₁ v₂ h12
  have hL : dicksonFive (emb v₁) = dicksonFive (emb v₂) := by
    unfold dicksonFive at h12 ⊢
    simpa only [map_add, map_pow] using congrArg emb h12
  by_cases hv1 : v₁ = 0
  · subst hv1
    symm; by_contra hv2
    obtain ⟨z, hz0, hzv⟩ := hquad v₂ hv2
    rw [map_zero, show dicksonFive (0 : L) = 0 by simp [dicksonFive], ← hzv, hd5_id z hz0] at hL
    have hz5 : z ^ 5 = (z⁻¹) ^ 5 := eq_of_add_eq_zero_char2 hL.symm
    have hzz : z = z⁻¹ := hbij5L.1 hz5
    rw [← hzz, add_self_eq_zero] at hzv
    exact (map_ne_zero_iff emb emb.injective).mpr hv2 hzv.symm
  · have hv2 : v₂ ≠ 0 := by
      rintro rfl
      obtain ⟨z, hz0, hzv⟩ := hquad v₁ hv1
      rw [map_zero, show dicksonFive (0 : L) = 0 by simp [dicksonFive], ← hzv, hd5_id z hz0] at hL
      have hzz : z = z⁻¹ := hbij5L.1 (eq_of_add_eq_zero_char2 hL)
      rw [← hzz, add_self_eq_zero] at hzv
      exact (map_ne_zero_iff emb emb.injective).mpr hv1 hzv.symm
    obtain ⟨z₁, hz1, hzv1⟩ := hquad v₁ hv1
    obtain ⟨z₂, hz2, hzv2⟩ := hquad v₂ hv2
    rw [← hzv1, ← hzv2, hd5_id z₁ hz1, hd5_id z₂ hz2] at hL
    have hfac : (z₁ ^ 5 + z₂ ^ 5) * ((z₁ * z₂) ^ 5 + 1) = 0 := by
      have hsum : z₁ ^ 5 + z₁⁻¹ ^ 5 + (z₂ ^ 5 + z₂⁻¹ ^ 5) = 0 := by
        rw [hL, add_self_eq_zero]
      have hmul := congrArg (fun t => z₁ ^ 5 * z₂ ^ 5 * t) hsum
      simp only [mul_zero] at hmul
      have h1i : z₁ ^ 5 * z₁⁻¹ ^ 5 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz1, one_pow]
      have h2i : z₂ ^ 5 * z₂⁻¹ ^ 5 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz2, one_pow]
      calc (z₁ ^ 5 + z₂ ^ 5) * ((z₁ * z₂) ^ 5 + 1)
          = z₁ ^ 5 * z₂ ^ 5 * (z₁ ^ 5 + z₂ ^ 5) + z₁ ^ 5 * (z₂ ^ 5 * z₂⁻¹ ^ 5) +
              z₂ ^ 5 * (z₁ ^ 5 * z₁⁻¹ ^ 5) := by rw [h1i, h2i]; ring
        _ = z₁ ^ 5 * z₂ ^ 5 * (z₁ ^ 5 + z₁⁻¹ ^ 5 + (z₂ ^ 5 + z₂⁻¹ ^ 5)) := by ring
        _ = 0 := hmul
    apply emb.injective
    rw [← hzv1, ← hzv2]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [hbij5L.1 (eq_of_add_eq_zero_char2 h1)]
    · have hprod1 : z₁ * z₂ = 1 := hbij5L.1 (by simpa using eq_of_add_eq_zero_char2 h2)
      have hz12 : z₁ = z₂⁻¹ := mul_right_cancel₀ hz2 (by rw [hprod1, inv_mul_cancel₀ hz2])
      rw [hz12, inv_inv, add_comm]

/-- For every odd integer `m ≥ 3`, every finite field `K` of cardinality `2^m`, and every nonzero
`a ∈ K`, the function `f_a(x) = x^{2^m - 2} + a x^5` is strictly two-to-one: every preimage fiber
has cardinality `0` or `2`, the value set `f_a(K)` has cardinality `2^{m - 1}`, and `f_a` admits a
fixed-point-free fiber-preserving involution `g : K → K` constructed via `D_5^{-1}`. -/
theorem invQuinticParam_strictly_two_to_one_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    {K : Type*} [Field K] [Fintype K] (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    (∀ y : K, {x : K | invQuinticParam m a x = y}.ncard = 0 ∨
        {x : K | invQuinticParam m a x = y}.ncard = 2) ∧
      (Set.range (invQuinticParam m a)).ncard = 2 ^ (m - 1) ∧
      ∃ g : K → K, ∀ x : K,
        g (g x) = x ∧ g x ≠ x ∧ invQuinticParam m a (g x) = invQuinticParam m a x := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  let _ : CharP K 2 := charP_two_of_card hcard
  have hbijD := dicksonFive_bijective_odd (by omega) hodd hcard
  have hbij6 := pow_coprime_bijective (K := K) (by norm_num : 6 ≠ 0)
    (by rw [hcard]; exact coprime_six_two_pow_sub_one hodd)
  obtain ⟨c, hc6⟩ : ∃ c : K, c ^ 6 = a⁻¹ := hbij6.2 a⁻¹
  have hc_nz : c ≠ 0 := fun h => inv_ne_zero ha (by rw [← hc6, h]; norm_num)
  have hac : a * c ^ 6 = 1 := by rw [hc6, mul_inv_cancel₀ ha]
  let f : K → K := invQuinticParam m a
  have hf_eq : ∀ x : K, f x = x⁻¹ + a * x ^ 5 := fun x => by
    unfold f invQuinticParam; rw [inv_eq_pow_card_sub_two (by omega) hcard]
  have hpoly_id : ∀ w : K, (w + 1) ^ 5 + (w + 1) ^ 4 + (w + 1) ^ 3 + (w + 1) ^ 2 + (w + 1) =
      dicksonFive w + 1 := by
    intro w
    unfold dicksonFive
    have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
    calc (w + 1) ^ 5 + (w + 1) ^ 4 + (w + 1) ^ 3 + (w + 1) ^ 2 + (w + 1)
        = w ^ 5 + w ^ 3 + w + 1 + 2 * (3 * w ^ 4 + 7 * w ^ 3 + 10 * w ^ 2 + 7 * w + 2) := by ring
      _ = w ^ 5 + w ^ 3 + w + 1 := by rw [h2z, zero_mul, add_zero]
  have hpair_eq : ∀ x z : K, x ≠ 0 → x ≠ c →
      (z ≠ x ∧ f z = f x ↔ ∃ w : K, dicksonFive w = (a * x ^ 6)⁻¹ + 1 ∧ z = x * (w + 1)) := by
    intro x z hx0 hxc
    have hax6 : a * x ^ 6 ≠ 1 := by
      intro h1
      have : x ^ 6 = c ^ 6 := mul_left_cancel₀ ha (h1.trans hac.symm)
      exact hxc (hbij6.1 this)
    have hfx_nz : f x ≠ 0 := by
      rw [hf_eq]
      intro h0
      have := congrArg (x * ·) h0
      simp only [mul_add, mul_inv_cancel₀ hx0, mul_zero] at this
      exact hax6 (eq_of_add_eq_zero_char2 (by
        calc a * x ^ 6 + 1 = 1 + x * (a * x ^ 5) := by ring
          _ = 0 := this))
    constructor
    · rintro ⟨hzx, hfz⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [hf_eq, inv_zero, zero_pow (by norm_num), mul_zero, add_zero] at hfz
        exact hfx_nz hfz.symm
      let v := x⁻¹ * z
      have hv0 : v ≠ 0 := mul_ne_zero (inv_ne_zero hx0) hz0
      have hv1 : v ≠ 1 := fun h => hzx (by
        have := congrArg (x * ·) h
        simpa [v, ← mul_assoc, mul_inv_cancel₀ hx0] using this)
      let w := v + 1
      have hzv : z = x * (w + 1) := by
        simp only [w, v, add_assoc, add_self_eq_zero, add_zero, ← mul_assoc,
          mul_inv_cancel₀ hx0, one_mul]
      refine ⟨w, ?_, hzv⟩
      have hv_eq : w + 1 = v := by simp only [w, add_assoc, add_self_eq_zero, add_zero]
      have hdiff : f (x * v) + f x = 0 := by rw [← hv_eq, ← hzv, hfz, add_self_eq_zero]
      rw [hf_eq, hf_eq] at hdiff
      have hmul := congrArg (fun t => x * v * t) hdiff
      simp only [mul_zero] at hmul
      have hfac : (v + 1) * (1 + a * x ^ 6 * (v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v)) = 0 := by
        have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have hxv_i : x * v * (x * v)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hx0 hv0)
        have hx_i : x * v * x⁻¹ = v := by rw [mul_comm x v, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
        calc (v + 1) * (1 + a * x ^ 6 * (v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v))
            = 1 + v + a * x ^ 6 * v * (v ^ 5 + 1) +
                2 * (a * x ^ 6 * (v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2)) := by ring
          _ = x * v * ((x * v)⁻¹ + a * (x * v) ^ 5 + (x⁻¹ + a * x ^ 5)) := by
            rw [h2z, zero_mul, add_zero,
              show x * v * ((x * v)⁻¹ + a * (x * v) ^ 5 + (x⁻¹ + a * x ^ 5)) =
                x * v * (x * v)⁻¹ + x * v * x⁻¹ + a * x ^ 6 * v * (v ^ 5 + 1) by ring,
              hxv_i, hx_i]
          _ = 0 := hmul
      have hv1_nz : v + 1 ≠ 0 := fun h => hv1 (eq_of_add_eq_zero_char2 h)
      have hpoly := (mul_eq_zero.mp hfac).resolve_left hv1_nz
      rw [← hv_eq, hpoly_id] at hpoly
      have hax_nz : a * x ^ 6 ≠ 0 := mul_ne_zero ha (pow_ne_zero 6 hx0)
      have h1 : dicksonFive w + 1 = (a * x ^ 6)⁻¹ := by
        apply mul_left_cancel₀ hax_nz
        rw [mul_inv_cancel₀ hax_nz]
        exact eq_of_add_eq_zero_char2 (by rwa [add_comm])
      rw [← h1, add_assoc, add_self_eq_zero, add_zero]
    · rintro ⟨w, hdw, rfl⟩
      have hw0 : w ≠ 0 := by
        rintro rfl
        simp only [dicksonFive, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero] at hdw
        have : (a * x ^ 6)⁻¹ = 1 := eq_of_add_eq_zero_char2 hdw.symm
        exact hax6 (inv_eq_one.mp this)
      have hw1 : w ≠ 1 := by
        rintro rfl
        have hd1 : dicksonFive (1 : K) = 1 := by
          simp [dicksonFive, add_self_eq_zero]
        rw [hd1] at hdw
        exact inv_ne_zero (mul_ne_zero ha (pow_ne_zero 6 hx0))
          (add_right_cancel (by rw [← hdw, zero_add]))
      have hv0 : w + 1 ≠ 0 := fun h => hw1 (eq_of_add_eq_zero_char2 h)
      refine ⟨fun h => hw0 (add_right_cancel (a := w) (b := 1) (c := 0)
        (mul_left_cancel₀ hx0 (by rw [h, zero_add, mul_one]))), ?_⟩
      apply eq_of_add_eq_zero_char2
      rw [hf_eq, hf_eq]
      apply mul_left_cancel₀ (mul_ne_zero hx0 hv0)
      rw [mul_zero]
      have hax_nz : a * x ^ 6 ≠ 0 := mul_ne_zero ha (pow_ne_zero 6 hx0)
      have hax_dw : a * x ^ 6 * (dicksonFive w + 1) = 1 := by
        rw [hdw, add_assoc, add_self_eq_zero, add_zero, mul_inv_cancel₀ hax_nz]
      have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
      have h1i : x * (w + 1) * (x * (w + 1))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hx0 hv0)
      have h2i : x * (w + 1) * x⁻¹ = w + 1 := by
        rw [mul_comm x, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
      let v := w + 1
      change x * v * ((x * v)⁻¹ + a * (x * v) ^ 5 + (x⁻¹ + a * x ^ 5)) = 0
      calc x * v * ((x * v)⁻¹ + a * (x * v) ^ 5 + (x⁻¹ + a * x ^ 5))
          = 1 + v + a * x ^ 6 * v * (v ^ 5 + 1) := by
            rw [show x * v * ((x * v)⁻¹ + a * (x * v) ^ 5 + (x⁻¹ + a * x ^ 5)) =
              x * v * (x * v)⁻¹ + x * v * x⁻¹ + a * x ^ 6 * v * (v ^ 5 + 1) by ring,
              h1i, h2i]
        _ = (v + 1) * (1 + a * x ^ 6 * (v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2 + v)) -
              2 * (a * x ^ 6 * (v ^ 5 + v ^ 4 + v ^ 3 + v ^ 2)) := by ring
        _ = (v + 1) * (1 + a * x ^ 6 * (dicksonFive w + 1)) := by
          rw [h2z, zero_mul, sub_zero, hpoly_id]
        _ = 0 := by rw [hax_dw, add_self_eq_zero, mul_zero]
  have hfib0 : Finset.univ.filter (fun x : K => f x = 0) = {0, c} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hfx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        rw [hf_eq] at hfx
        have := congrArg (x * ·) hfx
        simp only [mul_add, mul_inv_cancel₀ hx0, mul_zero] at this
        have hax : a * x ^ 6 = 1 := eq_of_add_eq_zero_char2 (by
          calc a * x ^ 6 + 1 = 1 + x * (a * x ^ 5) := by ring
            _ = 0 := this)
        exact hbij6.1 (mul_left_cancel₀ ha (hax.trans hac.symm))
    · rintro (hx | hx)
      · rw [hx, hf_eq, inv_zero, zero_pow (by norm_num), mul_zero, add_zero]
      · rw [hx, hf_eq]
        apply mul_left_cancel₀ hc_nz
        rw [mul_add, mul_inv_cancel₀ hc_nz, mul_zero, show c * (a * c ^ 5) = a * c ^ 6 by ring,
          hac, add_self_eq_zero]
  have hf0_val : f 0 = 0 := by rw [hf_eq, inv_zero, zero_pow (by norm_num), mul_zero, add_zero]
  have hfc_val : f c = 0 := by
    have hcm : c ∈ Finset.univ.filter (fun x : K => f x = 0) := by rw [hfib0]; simp
    exact (Finset.mem_filter.mp hcm).2
  let g : K → K := fun x =>
    if x = 0 then c
    else if x = c then 0
    else x * (Function.surjInv hbijD.2 ((a * x ^ 6)⁻¹ + 1) + 1)
  have hg_spec : ∀ x : K, g x ≠ x ∧ f (g x) = f x := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      simp only [g, ↓reduceIte]
      refine ⟨hc_nz, ?_⟩
      have h0 : f 0 = 0 := hf0_val
      have hc : f c = 0 := hfc_val
      rw [h0, hc]
    · by_cases hxc : x = c
      · rw [hxc]
        simp only [g, if_neg hc_nz, ↓reduceIte]
        have h0 : f 0 = 0 := hf0_val
        have hc : f c = 0 := hfc_val
        exact ⟨hc_nz.symm, h0.trans hc.symm⟩
      · simp only [g, if_neg hx0, if_neg hxc]
        exact (hpair_eq x _ hx0 hxc).mpr
          ⟨_, Function.surjInv_eq hbijD.2 ((a * x ^ 6)⁻¹ + 1), rfl⟩
  have hfib_x : ∀ x : K, Finset.univ.filter (fun z : K => f z = f x) = {x, g x} := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : f 0 = 0 := hf0_val
      rw [h0, hfib0]; simp [g]
    · by_cases hxc : x = c
      · rw [hxc, hfc_val, hfib0]; simp [g, if_neg hc_nz, Finset.pair_comm]
      · ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hfz
          by_cases hzx : z = x
          · exact Or.inl hzx
          · right
            obtain ⟨w, hdw, rfl⟩ := (hpair_eq x z hx0 hxc).mp ⟨hzx, hfz⟩
            simp only [g, if_neg hx0, if_neg hxc]
            have hw_eq : w = Function.surjInv hbijD.2 ((a * x ^ 6)⁻¹ + 1) :=
              hbijD.1 (hdw.trans (Function.surjInv_eq hbijD.2 _).symm)
            rw [hw_eq]
        · rintro (rfl | rfl)
          · rfl
          · exact (hg_spec x).2
  have hfib2 : ∀ y : K, {x : K | f x = y}.ncard = 0 ∨ {x : K | f x = y}.ncard = 2 := by
    intro y
    by_cases hex : ∃ x : K, f x = y
    · obtain ⟨x, rfl⟩ := hex
      right
      rw [Set.ncard_eq_toFinset_card']
      have : {z : K | f z = f x}.toFinset = Finset.univ.filter (fun z : K => f z = f x) := by
        ext z; simp
      rw [this, hfib_x x, Finset.card_pair (hg_spec x).1.symm]
    · left
      rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      exact fun x hx => hex ⟨x, hx⟩
  have hrange : (Set.range f).ncard = 2 ^ (m - 1) := by
    rw [Set.ncard_eq_toFinset_card']
    let Im := (Set.range f).toFinset
    have hsum : 2 * Im.card = 2 ^ m := by
      have htot : (Finset.univ : Finset K).card =
          ∑ y ∈ Im, (Finset.univ.filter (fun x : K => f x = y)).card :=
        Finset.card_eq_sum_card_fiberwise (fun x _ => by simp [Im])
      have heach : ∀ y ∈ Im, (Finset.univ.filter (fun x : K => f x = y)).card = 2 := by
        intro y hy
        obtain ⟨x, rfl⟩ := Set.mem_toFinset.mp hy
        rw [hfib_x x, Finset.card_pair (hg_spec x).1.symm]
      rw [Finset.card_univ, hcard, Finset.sum_congr rfl heach, Finset.sum_const,
        smul_eq_mul, mul_comm] at htot
      exact htot.symm
    have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    linarith
  refine ⟨hfib2, hrange, g, fun x => ⟨?_, (hg_spec x).1, (hg_spec x).2⟩⟩
  have hmem : g (g x) ∈ Finset.univ.filter (fun z : K => f z = f x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hg_spec (g x)).2.trans (hg_spec x).2⟩
  rw [hfib_x x] at hmem
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exact h1
  · exact absurd (Finset.mem_singleton.mp h2) (hg_spec (g x)).1

/-- Exact monomial Hermite power-sum evaluation `∑_{x ∈ K} f_a(x)^{4^k - 7} = a^{2(4^k - 1)/3 - 1}`
for every even dimension `m = 2k ≥ 4` (`k ≥ 2`), every finite field `K` of cardinality `4^k`, and
every `a ∈ K`. Whenever `a ≠ 0` the right-hand side is nonzero and `1 ≤ 4^k - 7 ≤ 4^k - 2`, which
immediately rules out permutation behavior for both cubes and non-cubes in all even dimensions
`m ≥ 4`, settling the computational observation in Section 9 of Calderini (arXiv:2612.04615). -/
theorem hermite_power_sum_even {k : ℕ} (hk : 2 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) (a : K) :
    (∑ x : K, invQuinticParam (2 * k) a x ^ (4 ^ k - 7)) = a ^ (2 * ((4 ^ k - 1) / 3) - 1) := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  have hcard2 : Fintype.card K = 2 ^ (2 * k) := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  let _ : CharP K 2 := charP_two_of_card hcard2
  have hq16 : 16 ≤ 4 ^ k :=
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hpoly : ∀ n : ℕ, 3 ≤ n → ∀ u < 2 ^ n,
      (((2 ^ n - 7).choose u : ℕ) : K) = if u % 8 = 0 ∨ u % 8 = 1 then 1 else 0 := by
    intro n hn
    have hbase : ((1 + Polynomial.X : Polynomial K) ^ (2 ^ n - 7)) =
        (1 + Polynomial.X) * ∏ j ∈ Finset.Ico 3 n, (1 + Polynomial.X ^ (2 ^ j)) := by
      have hexp : 1 + (∑ j ∈ Finset.Ico 3 n, 2 ^ j) = 2 ^ n - 7 := by
        have hsum : ∀ t : ℕ, 3 ≤ t → ∑ j ∈ Finset.Ico 3 t, 2 ^ j = 2 ^ t - 8 := by
          intro t ht
          induction t with
          | zero => omega
          | succ s ih =>
            by_cases hs3 : 3 ≤ s
            · rw [Finset.sum_Ico_succ_top hs3, ih hs3, pow_succ]
              have : 8 ≤ 2 ^ s := calc 8 = 2 ^ 3 := by norm_num
                _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs3
              omega
            · have hs2 : s = 2 := by omega
              subst hs2; simp
        rw [hsum n hn]
        have : 8 ≤ 2 ^ n := calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
      rw [← hexp, pow_add, pow_one, ← Finset.prod_pow_eq_pow_sum]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [add_pow_two_pow_char2 _, one_pow]
    have hprod_c : ∀ t : ℕ, 3 ≤ t →
        ((1 + Polynomial.X : Polynomial K) *
          ∏ j ∈ Finset.Ico 3 t, (1 + Polynomial.X ^ (2 ^ j))) =
        ∑ u ∈ (Finset.range (2 ^ t)).filter (fun u => u % 8 = 0 ∨ u % 8 = 1),
          Polynomial.X ^ u := by
      intro t ht
      induction t with
      | zero => omega
      | succ s ih =>
        by_cases hs3 : 3 ≤ s
        · rw [Finset.prod_Ico_succ_top hs3, ← mul_assoc, ih hs3, mul_add, mul_one,
            Finset.sum_mul]
          have h8s : 8 ∣ 2 ^ s := by
            rw [show s = 3 + (s - 3) by omega, pow_add]; exact dvd_mul_right 8 _
          have hdisj : Disjoint
              ((Finset.range (2 ^ s)).filter (fun u => u % 8 = 0 ∨ u % 8 = 1))
              (((Finset.range (2 ^ s)).filter (fun u => u % 8 = 0 ∨ u % 8 = 1)).image
                (· + 2 ^ s)) := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            have hlt : u < 2 ^ s := Finset.mem_range.mp (Finset.mem_filter.mp hu1).1
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu2
            omega
          have hunion : ((Finset.range (2 ^ s)).filter (fun u => u % 8 = 0 ∨ u % 8 = 1)) ∪
              (((Finset.range (2 ^ s)).filter (fun u => u % 8 = 0 ∨ u % 8 = 1)).image
                (· + 2 ^ s)) =
              (Finset.range (2 ^ (s + 1))).filter (fun u => u % 8 = 0 ∨ u % 8 = 1) := by
            ext u
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨v, ⟨h1, h2⟩, rfl⟩)
              · exact ⟨by rw [pow_succ]; omega, h2⟩
              · refine ⟨by rw [pow_succ]; omega, ?_⟩
                obtain ⟨q, hq⟩ := h8s
                rw [hq, show v + 8 * q = v + q * 8 by ring, Nat.add_mul_mod_self_right]
                exact h2
            · rintro ⟨h1, h2⟩
              by_cases hlt : u < 2 ^ s
              · exact Or.inl ⟨hlt, h2⟩
              · right
                refine ⟨u - 2 ^ s, ⟨by rw [pow_succ] at h1; omega, ?_⟩, by omega⟩
                obtain ⟨q, hq⟩ := h8s
                have : u = (u - 2 ^ s) + q * 8 := by rw [mul_comm, ← hq]; omega
                rw [this, Nat.add_mul_mod_self_right] at h2
                exact h2
          rw [← hunion, Finset.sum_union hdisj,
            Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
          congr 1
          exact Finset.sum_congr rfl (fun u _ => (pow_add Polynomial.X u (2 ^ s)).symm)
        · have hs2 : s = 2 := by omega
          subst hs2
          simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
          have hset : (Finset.range (2 ^ 3)).filter (fun u => u % 8 = 0 ∨ u % 8 = 1) = {0, 1} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
              Finset.mem_singleton]
            omega
          rw [hset, Finset.sum_pair zero_ne_one, pow_zero, pow_one]
    intro u hu
    have hc1 : ((1 + Polynomial.X : Polynomial K) ^ (2 ^ n - 7)).coeff u =
        (((2 ^ n - 7).choose u : ℕ) : K) := by
      rw [add_comm, Polynomial.coeff_X_add_one_pow]
    rw [← hc1, hbase, hprod_c n hn, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    have hite : (∑ x ∈ (Finset.range (2 ^ n)).filter (fun j => j % 8 = 0 ∨ j % 8 = 1),
        if u = x then (1 : K) else 0) =
        if u ∈ (Finset.range (2 ^ n)).filter (fun j => j % 8 = 0 ∨ j % 8 = 1) then 1 else 0 :=
      Finset.sum_ite_eq _ u (fun _ => (1 : K))
    rw [hite]
    have hmem : u ∈ (Finset.range (2 ^ n)).filter (fun j => j % 8 = 0 ∨ j % 8 = 1) ↔
        (u % 8 = 0 ∨ u % 8 = 1) := by
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right hu]
    by_cases hm8 : u % 8 = 0 ∨ u % 8 = 1
    · rw [if_pos (hmem.mpr hm8), if_pos hm8]
    · rw [if_neg (mt hmem.mp hm8), if_neg hm8]
  have hsum_pow : ∀ e : ℕ, (∑ x ∈ Finset.univ.erase (0 : K), x ^ e) =
      if (4 ^ k - 1) ∣ e then 1 else 0 := by
    intro e
    by_cases hdvd : (4 ^ k - 1) ∣ e
    · rw [if_pos hdvd]
      obtain ⟨t, rfl⟩ := hdvd
      have hone : ∀ x ∈ Finset.univ.erase (0 : K), x ^ ((4 ^ k - 1) * t) = 1 := fun x hx => by
        rw [pow_mul, ← hcard, FiniteField.pow_card_sub_one_eq_one x (Finset.mem_erase.mp hx).1,
          one_pow]
      rw [Finset.sum_congr rfl hone, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard, nsmul_eq_mul,
        mul_one]
      have hodd : Odd (4 ^ k - 1) := by
        refine ⟨2 * 4 ^ (k - 1) - 1, ?_⟩
        have : 4 ^ k = 4 * 4 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        have hp : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow _ 4 (by norm_num)
        omega
      rcases hodd with ⟨s, hs⟩
      rw [hs]; push_cast; rw [two_zero_char2, zero_mul, zero_add]
    · rw [if_neg hdvd]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have hord : orderOf g = 4 ^ k - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units, hcard]
      have hge_ne : (g : K) ^ e ≠ 1 := by
        intro h1
        have hu : g ^ e = 1 := Units.ext (by simpa using h1)
        exact hdvd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hu)
      have hmul : (g : K) ^ e * (∑ x ∈ Finset.univ.erase (0 : K), x ^ e) =
          ∑ x ∈ Finset.univ.erase (0 : K), x ^ e := by
        rw [Finset.mul_sum]
        apply Finset.sum_bij (fun x _ => (g : K) * x)
        · intro x hx
          exact Finset.mem_erase.mpr
            ⟨mul_ne_zero (Units.ne_zero g) (Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
        · intro _ _ _ _ h; exact mul_left_cancel₀ (Units.ne_zero g) h
        · intro y hy
          exact ⟨((g⁻¹ : Kˣ) : K) * y, Finset.mem_erase.mpr
            ⟨mul_ne_zero (Units.ne_zero g⁻¹) (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩,
            by simp⟩
        · intro x _; rw [mul_pow]
      have hzero : ((g : K) ^ e + 1) * (∑ x ∈ Finset.univ.erase (0 : K), x ^ e) = 0 := by
        rw [add_mul, one_mul, hmul, add_self_eq_zero]
      exact (mul_eq_zero.mp hzero).resolve_left (fun h => hge_ne (eq_of_add_eq_zero_char2 h))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  have hf0 : invQuinticParam (2 * k) a (0 : K) ^ (4 ^ k - 7) = 0 := by
    unfold invQuinticParam
    rw [inv_eq_pow_card_sub_two (by omega) hcard2, inv_zero, zero_pow (by norm_num), mul_zero,
      add_zero, zero_pow (by omega)]
  rw [hf0, zero_add]
  have hexp_x : ∀ x ∈ Finset.univ.erase (0 : K),
      invQuinticParam (2 * k) a x ^ (4 ^ k - 7) =
        ∑ u ∈ Finset.range (4 ^ k - 6),
          (((4 ^ k - 7).choose u : ℕ) : K) * a ^ u * x ^ (6 * (u + 1)) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hx1 : x ^ (4 ^ k - 1) = 1 := by
      rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one x hx0
    unfold invQuinticParam
    rw [inv_eq_pow_card_sub_two (by omega) hcard2, add_comm, add_pow,
      show 4 ^ k - 7 + 1 = 4 ^ k - 6 by omega]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hle : u ≤ 4 ^ k - 7 := by have := Finset.mem_range.mp hu; omega
    rw [mul_pow, inv_pow, ← pow_mul]
    have hpow : x ^ (5 * u) * (x ^ (4 ^ k - 7 - u))⁻¹ = x ^ (6 * (u + 1)) := by
      apply mul_right_cancel₀ (pow_ne_zero (4 ^ k - 7 - u) hx0)
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx0), mul_one, ← pow_add,
        show 6 * (u + 1) + (4 ^ k - 7 - u) = 5 * u + (4 ^ k - 1) by omega,
        pow_add, hx1, mul_one]
    calc a ^ u * x ^ (5 * u) * (x ^ (4 ^ k - 7 - u))⁻¹ *
          (((4 ^ k - 7).choose u : ℕ) : K)
        = (((4 ^ k - 7).choose u : ℕ) : K) * a ^ u *
            (x ^ (5 * u) * (x ^ (4 ^ k - 7 - u))⁻¹) := by ring
      _ = (((4 ^ k - 7).choose u : ℕ) : K) * a ^ u * x ^ (6 * (u + 1)) := by rw [hpow]
  rw [Finset.sum_congr rfl hexp_x, Finset.sum_comm]
  have hterm : ∀ u ∈ Finset.range (4 ^ k - 6),
      (∑ x ∈ Finset.univ.erase (0 : K),
        (((4 ^ k - 7).choose u : ℕ) : K) * a ^ u * x ^ (6 * (u + 1))) =
      (((4 ^ k - 7).choose u : ℕ) : K) * a ^ u *
        if (4 ^ k - 1) ∣ 6 * (u + 1) then 1 else 0 := by
    intro u _; rw [← Finset.mul_sum, hsum_pow]
  rw [Finset.sum_congr rfl hterm]
  let M : ℕ := (4 ^ k - 1) / 3
  have h3M : 3 * M = 4 ^ k - 1 := Nat.mul_div_cancel' (three_dvd_four_pow_sub_one k)
  have hM_pos : 5 ≤ M := by omega
  let u₂ : ℕ := 2 * M - 1
  have hu2_mem : u₂ ∈ Finset.range (4 ^ k - 6) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single u₂]
  · have hdvd2 : (4 ^ k - 1) ∣ 6 * (u₂ + 1) := ⟨4, by dsimp only [u₂]; omega⟩
    have h4eq : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h16d : 16 ∣ 4 ^ k := ⟨4 ^ (k - 2), by
      conv_lhs => rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num⟩
    have hu2_mod : u₂ % 8 = 1 := by
      obtain ⟨r, hr⟩ := h16d; dsimp only [u₂]; omega
    have hch : (((4 ^ k - 7).choose u₂ : ℕ) : K) = 1 := by
      rw [h4eq, hpoly (2 * k) (by omega) u₂ (by rw [← h4eq]; omega), if_pos (Or.inr hu2_mod)]
    rw [if_pos hdvd2, mul_one, hch, one_mul]
  · intro u hu hne
    have hlt : u < 4 ^ k - 6 := Finset.mem_range.mp hu
    by_cases hdvd : (4 ^ k - 1) ∣ 6 * (u + 1)
    · have h2cop : Nat.Coprime (4 ^ k - 1) 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        have h4d : 4 ∣ 4 ^ k := dvd_pow_self 4 (by omega)
        omega
      have h3d : (4 ^ k - 1) ∣ 3 * (u + 1) :=
        h2cop.dvd_of_dvd_mul_left (by rwa [show 2 * (3 * (u + 1)) = 6 * (u + 1) by ring])
      rw [← h3M] at h3d
      have hMd : M ∣ u + 1 := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp h3d
      obtain ⟨c, hc⟩ := hMd
      have hc_lt3 : c < 3 := by
        by_contra hge3; have : 3 * M ≤ M * c := by nlinarith
        omega
      have hc_pos : 1 ≤ c := by
        rcases c with _ | c'
        · simp at hc
        · omega
      have hc1 : c = 1 := by
        by_cases h2 : c = 2
        · exfalso; apply hne; dsimp only [u₂]; subst h2; omega
        · omega
      have hu1 : u = M - 1 := by subst hc1; omega
      have hu1_mod : u % 8 = 4 := by
        have h16d : 16 ∣ 4 ^ k := ⟨4 ^ (k - 2), by
          conv_lhs => rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num⟩
        obtain ⟨r, hr⟩ := h16d
        omega
      have h4eq : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4eq, hpoly (2 * k) (by omega) u (by rw [← h4eq]; omega),
        if_neg (by omega), zero_mul, zero_mul]
    · rw [if_neg hdvd, mul_zero]
  · intro hni; exact absurd hu2_mem hni

/-- Complete permutation characterization of `f_a(x) = x^{2^m - 2} + a x^5` across all dimensions
`m ≥ 2`, all finite fields `K` of cardinality `2^m`, and all nonzero `a ∈ K`: `f_a` is a bijection
if and only if `m = 2` and `a` is not a cube in `K` (equivalently `a ∈ F_4 \ F_2`). -/
theorem invQuinticParam_bijective_iff {m : ℕ} (hm : 2 ≤ m) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    Function.Bijective (invQuinticParam m a) ↔ m = 2 ∧ ¬ IsCubeElem a := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  let _ : CharP K 2 := charP_two_of_card hcard
  constructor
  · intro hbij
    rcases Nat.even_or_odd m with ⟨k, hk_eq⟩ | hodd
    · have hmk : m = 2 * k := by omega
      subst hmk
      have hcard4 : Fintype.card K = 4 ^ k := by rw [hcard, pow_mul]; norm_num
      rcases k with _ | _ | k'
      · omega
      · refine ⟨rfl, ?_⟩
        rintro ⟨y, rfl⟩
        have hy0 : y ≠ 0 := fun h => ha (by rw [h]; norm_num)
        have hy3 : y ^ 3 = 1 := by
          rw [show 3 = Fintype.card K - 1 by rw [hcard4]; norm_num]
          exact FiniteField.pow_card_sub_one_eq_one y hy0
        have hf0 : invQuinticParam 2 (y ^ 3) 0 = 0 := by simp [invQuinticParam]
        have hf1 : invQuinticParam 2 (y ^ 3) 1 = 0 := by
          simp [invQuinticParam, hy3, add_self_eq_zero]
        exact zero_ne_one (hbij.1 (hf0.trans hf1.symm))
      · exfalso
        have hk2 : 2 ≤ k' + 2 := by omega
        have hq16 : 16 ≤ 4 ^ (k' + 2) :=
          calc 16 = 4 ^ 2 := by norm_num
            _ ≤ 4 ^ (k' + 2) := Nat.pow_le_pow_right (by norm_num) hk2
        have hpow_sum := hermite_power_sum_even hk2 hcard4 a
        have hperm_sum : (∑ x : K, invQuinticParam (2 * (k' + 2)) a x ^ (4 ^ (k' + 2) - 7)) =
            ∑ y : K, y ^ (4 ^ (k' + 2) - 7) :=
          Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ (fun _ => rfl)
        have hzero : (∑ y : K, y ^ (4 ^ (k' + 2) - 7)) = 0 := by
          obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
          have hord : orderOf g = 4 ^ (k' + 2) - 1 := by
            rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
              Fintype.card_units, hcard4]
          have hne1 : (g : K) ^ (4 ^ (k' + 2) - 7) ≠ 1 := by
            intro h1
            have hd := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using h1))
            have hle := Nat.le_of_dvd (by omega) hd
            omega
          have hmul : (g : K) ^ (4 ^ (k' + 2) - 7) * (∑ y : K, y ^ (4 ^ (k' + 2) - 7)) =
              ∑ y : K, y ^ (4 ^ (k' + 2) - 7) := by
            rw [Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : K) (Units.ne_zero g)) _ _ (fun y => ?_)
            simp [mul_pow]
          have h0 : ((g : K) ^ (4 ^ (k' + 2) - 7) + 1) * (∑ y : K, y ^ (4 ^ (k' + 2) - 7)) = 0 := by
            rw [add_mul, one_mul, hmul, add_self_eq_zero]
          exact (mul_eq_zero.mp h0).resolve_left (fun h => hne1 (eq_of_add_eq_zero_char2 h))
        rw [hperm_sum, hzero] at hpow_sum
        exact pow_ne_zero _ ha hpow_sum.symm
    · exfalso
      have hm3 : 3 ≤ m := by rcases hodd with ⟨t, rfl⟩; omega
      obtain ⟨_, _, g, hg⟩ := invQuinticParam_strictly_two_to_one_odd hm3 hodd hcard ha
      exact (hg 0).2.1 (hbij.1 (hg 0).2.2)
  · rintro ⟨rfl, hnc⟩
    have ha1 : a ≠ 1 := fun h => hnc ⟨1, by rw [h, one_pow]⟩
    have h1a : 1 + a ≠ 0 := fun h => ha1 (eq_of_add_eq_zero_char2 h).symm
    have hform : ∀ x : K, invQuinticParam 2 a x = (1 + a) * x ^ 2 := by
      intro x
      unfold invQuinticParam
      have hx4 : x ^ 4 = x := by
        rw [show 4 = Fintype.card K by rw [hcard]; norm_num]; exact FiniteField.pow_card x
      have hx5 : x ^ 5 = x ^ 2 := by calc x ^ 5 = x ^ 4 * x := by ring
        _ = x ^ 2 := by rw [hx4, sq]
      rw [show 2 ^ 2 - 2 = 2 by norm_num, hx5]; ring
    have hfn : invQuinticParam 2 a = (fun y : K => (1 + a) * y) ∘ (fun x : K => x ^ 2) :=
      funext hform
    rw [hfn]
    exact (Equiv.mulLeft₀ (1 + a) h1a).bijective.comp ⟨sq_injective_char2, sq_surjective_char2⟩

/-! ### Section 9: Exact Fourth Walsh-Hadamard Moments and Second-Order Derivatives -/

private lemma walsh_fourth_moment_general {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (f : K → K) (S : Finset ℕ) (hsupp : ∀ i : ℕ, i ∉ S → diffSpectrum f i = 0) :
    (∑ p : K × K, walshCoeff f p.1 p.2 ^ 4) - (Fintype.card K : ℤ) ^ 4 =
      (Fintype.card K : ℤ) ^ 2 * ∑ i ∈ S, (i : ℤ) ^ 2 * (diffSpectrum f i : ℤ) := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  let q : ℤ := (Fintype.card K : ℤ)
  have hv0 : (∑ u : K, walshCoeff f u 0 ^ 4) = q ^ 4 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have h00 : walshCoeff f 0 0 = q := by simp [walshCoeff, traceSign_zero, q]
    have hunz : ∀ u ∈ Finset.univ.erase (0 : K), walshCoeff f u 0 ^ 4 = 0 := by
      intro u hu
      have hw : walshCoeff f u 0 = 0 := by
        simp only [walshCoeff, zero_mul, add_zero]
        rw [sum_traceSign_mul, if_neg (Finset.mem_erase.mp hu).1]
      rw [hw]; norm_num
    rw [h00, Finset.sum_congr rfl hunz, Finset.sum_const_zero, add_zero]
  have hsplit : (∑ p : K × K, walshCoeff f p.1 p.2 ^ 4) - q ^ 4 =
      ∑ u : K, ∑ v ∈ Finset.univ.erase (0 : K), walshCoeff f u v ^ 4 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), hv0, add_sub_cancel_left,
      Finset.sum_comm]
  have htot4 : (∑ p : K × K, walshCoeff f p.1 p.2 ^ 4) =
      q ^ 2 * ((Finset.univ.filter (fun t : (K × K) × (K × K) =>
        t.1.1 + t.1.2 + t.2.1 + t.2.2 = 0 ∧
          f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2 = 0)).card : ℤ) := by
    rw [Fintype.sum_prod_type]
    have hexp : ∀ u v : K, walshCoeff f u v ^ 4 =
        ∑ t : (K × K) × (K × K),
          traceSign (u * (t.1.1 + t.1.2 + t.2.1 + t.2.2)) *
            traceSign (v * (f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2)) := by
      intro u v
      have h4 : walshCoeff f u v ^ 4 = (walshCoeff f u v * walshCoeff f u v) *
          (walshCoeff f u v * walshCoeff f u v) := by ring
      rw [h4]
      simp only [walshCoeff, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ =>
        Finset.sum_congr rfl (fun x₃ _ => Finset.sum_congr rfl (fun x₄ _ => ?_))))
      simp only [← traceSign_add]
      congr 1; ring
    have hswap : (∑ u : K, ∑ v : K, walshCoeff f u v ^ 4) =
        ∑ t : (K × K) × (K × K), ∑ u : K, ∑ v : K,
          traceSign (u * (t.1.1 + t.1.2 + t.2.1 + t.2.2)) *
            traceSign (v * (f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2)) := by
      simp_rw [hexp]
      calc (∑ u : K, ∑ v : K, ∑ t : (K × K) × (K × K),
              traceSign (u * (t.1.1 + t.1.2 + t.2.1 + t.2.2)) *
                traceSign (v * (f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2)))
          = ∑ u : K, ∑ t : (K × K) × (K × K), ∑ v : K,
              traceSign (u * (t.1.1 + t.1.2 + t.2.1 + t.2.2)) *
                traceSign (v * (f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2)) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ t : (K × K) × (K × K), ∑ u : K, ∑ v : K,
              traceSign (u * (t.1.1 + t.1.2 + t.2.1 + t.2.2)) *
                traceSign (v * (f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2)) := Finset.sum_comm
    rw [hswap]
    have hinner : ∀ t : (K × K) × (K × K),
        (∑ u : K, ∑ v : K,
          traceSign (u * (t.1.1 + t.1.2 + t.2.1 + t.2.2)) *
            traceSign (v * (f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2))) =
        if t.1.1 + t.1.2 + t.2.1 + t.2.2 = 0 ∧ f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2 = 0
        then q ^ 2 else 0 := by
      intro t
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hsu : (∑ u : K, traceSign (u * (t.1.1 + t.1.2 + t.2.1 + t.2.2))) =
          if t.1.1 + t.1.2 + t.2.1 + t.2.2 = 0 then q else 0 := by
        simp_rw [mul_comm _ (t.1.1 + t.1.2 + t.2.1 + t.2.2)]
        exact sum_traceSign_mul _
      have hsv : (∑ v : K, traceSign (v * (f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2))) =
          if f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2 = 0 then q else 0 := by
        simp_rw [mul_comm _ (f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2)]
        exact sum_traceSign_mul _
      rw [hsu, hsv]
      by_cases h1 : t.1.1 + t.1.2 + t.2.1 + t.2.2 = 0 <;>
        by_cases h2 : f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2 = 0 <;> simp [h1, h2, sq]
    rw [Finset.sum_congr rfl (fun t _ => hinner t), ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hcount : ((Finset.univ.filter (fun t : (K × K) × (K × K) =>
      t.1.1 + t.1.2 + t.2.1 + t.2.2 = 0 ∧
        f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2 = 0)).card : ℤ) =
      q ^ 2 + ∑ a ∈ Finset.univ.erase (0 : K), ∑ b : K, (diffMult f a b : ℤ) ^ 2 := by
    let Q := Finset.univ.filter (fun t : (K × K) × (K × K) =>
      t.1.1 + t.1.2 + t.2.1 + t.2.2 = 0 ∧ f t.1.1 + f t.1.2 + f t.2.1 + f t.2.2 = 0)
    have hfb : Q.card = ∑ a : K, (Q.filter (fun t => t.1.1 + t.1.2 = a)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hslice : ∀ a : K, (Q.filter (fun t => t.1.1 + t.1.2 = a)).card =
        ∑ b : K, diffMult f a b ^ 2 := by
      intro a
      have hdm : ∀ b : K, diffMult f a b =
          (Finset.univ.filter (fun x : K => f (x + a) + f x = b)).card := fun b => by
        unfold diffMult; rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
      have hfb2 : (Q.filter (fun t => t.1.1 + t.1.2 = a)).card =
          ∑ b : K, ((Q.filter (fun t => t.1.1 + t.1.2 = a)).filter
            (fun t => f t.1.2 + f t.1.1 = b)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      rw [hfb2]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hdm b, sq, ← Finset.card_product]
      let Fb := Finset.univ.filter (fun x : K => f (x + a) + f x = b)
      apply Finset.card_bij (fun t _ => (t.1.1, t.2.1))
      · rintro ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩ ht
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases ht with ⟨⟨⟨hsum, hfsum⟩, ha_eq⟩, hb_eq⟩
        have hx2 : x₂ = x₁ + a := eq_of_add_eq_zero_char2 (by
          have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
          rw [← ha_eq]
          calc x₂ + (x₁ + (x₁ + x₂)) = 2 * (x₁ + x₂) := by ring
            _ = 0 := by rw [h2z, zero_mul])
        have hx4 : x₄ = x₃ + a := eq_of_add_eq_zero_char2 (by
          have : a + x₃ + x₄ = 0 := by rwa [ha_eq] at hsum
          rw [show x₄ + (x₃ + a) = a + x₃ + x₄ by ring, this])
        have hfb2' : f (x₃ + a) + f x₃ = b := eq_of_add_eq_zero_char2 (by
          rw [← hx4, ← hb_eq]
          calc f x₄ + f x₃ + (f x₂ + f x₁) = f x₁ + f x₂ + f x₃ + f x₄ := by ring
            _ = 0 := hfsum)
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2 ▸ hb_eq⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb2'⟩⟩
      · rintro ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩ h₁ ⟨⟨y₁, y₂⟩, ⟨y₃, y₄⟩⟩ h₂ h
        have hx := congrArg Prod.fst h; have hz := congrArg Prod.snd h
        dsimp at hx hz; subst hx hz
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hy2 : x₂ = y₂ := add_left_cancel (h₁.1.2.trans h₂.1.2.symm)
        subst hy2
        have hy4 : x₄ = y₄ := add_left_cancel (h₁.1.1.1.trans h₂.1.1.1.symm)
        subst hy4; rfl
      · rintro ⟨x₁, x₃⟩ hx
        rcases Finset.mem_product.mp hx with ⟨h1, h3⟩
        have hf1 := (Finset.mem_filter.mp h1).2
        have hf3 := (Finset.mem_filter.mp h3).2
        refine ⟨((x₁, x₁ + a), (x₃, x₃ + a)), ?_, rfl⟩
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨⟨?_, ?_⟩, by rw [← add_assoc, add_self_eq_zero, zero_add]⟩, hf1⟩
        · calc x₁ + (x₁ + a) + x₃ + (x₃ + a) = (x₁ + x₁) + (x₃ + x₃) + (a + a) := by ring
            _ = 0 := by simp [add_self_eq_zero]
        · calc f x₁ + f (x₁ + a) + f x₃ + f (x₃ + a)
              = (f (x₁ + a) + f x₁) + (f (x₃ + a) + f x₃) := by ring
            _ = 0 := by rw [hf1, hf3, add_self_eq_zero]
    have ha0 : (∑ b : K, diffMult f 0 b ^ 2) = Fintype.card K ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
      have h00 : diffMult f 0 0 = Fintype.card K := by
        unfold diffMult; simp [add_self_eq_zero, Set.ncard_univ, Nat.card_eq_fintype_card]
      have hbnz : ∀ b ∈ Finset.univ.erase (0 : K), diffMult f 0 b ^ 2 = 0 := by
        intro b hb
        have : diffMult f 0 b = 0 := by
          unfold diffMult
          simp [add_self_eq_zero, (Finset.mem_erase.mp hb).1.symm]
        rw [this]; norm_num
      rw [h00, Finset.sum_congr rfl hbnz, Finset.sum_const_zero, add_zero]
    rw [hfb, Finset.sum_congr rfl (fun a _ => hslice a),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), ha0]
    push_cast; rfl
  have hmom2 : (∑ a ∈ Finset.univ.erase (0 : K), ∑ b : K, (diffMult f a b : ℤ) ^ 2) =
      ∑ i ∈ S, (i : ℤ) ^ 2 * (diffSpectrum f i : ℤ) := by
    let P := (Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset K)
    rw [← Finset.sum_product']
    change (∑ p ∈ P, (diffMult f p.1 p.2 : ℤ) ^ 2) = _
    have hsp : ∀ i : ℕ, diffSpectrum f i = (P.filter (fun p => diffMult f p.1 p.2 = i)).card := by
      intro i; unfold diffSpectrum; rw [Set.ncard_eq_toFinset_card']; congr 1; ext p; simp [P]
    have hm : ∀ p ∈ P, diffMult f p.1 p.2 ∈ S := by
      intro p hp; by_contra hni
      have h0 := hsupp _ hni; rw [hsp] at h0
      have hpos : 0 < (P.filter (fun r => diffMult f r.1 r.2 = diffMult f p.1 p.2)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      exact (ne_of_gt hpos) h0
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hsp i, Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [htot4, hcount, hmom2]; ring

/-- Exact fourth Walsh-Hadamard moment `∑_{u ∈ K, v ∈ K^*} W_{f_a}(u, v)^4 = 2^{3m} (3 * 2^m - 4)`
and universal squared-Walsh peak bound `max_{u ∈ K, v ∈ K^*} W_{f_a}(u, v)^2 ≥ 3 * 2^m` (ruling out
almost-bent nonlinearity `2^{m - 1} - 2^{(m - 1)/2}`) for `f_a(x) = x^{2^m - 2} + a x^5` over every
finite field `K` of cardinality `2^m` with `m ≥ 3` odd and every nonzero `a ∈ K`. -/
theorem walsh_fourth_moment_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {K : Type*} [Field K]
    [Fintype K] (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    (∑ p : K × K, walshCoeff (invQuinticParam m a) p.1 p.2 ^ 4) - (2 : ℤ) ^ (4 * m) =
        (2 : ℤ) ^ (3 * m) * (3 * (2 : ℤ) ^ m - 4) ∧
      ∃ u v : K, v ≠ 0 ∧ 3 * (2 : ℤ) ^ m ≤ walshCoeff (invQuinticParam m a) u v ^ 2 := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  let _ : CharP K 2 := charP_two_of_card hcard
  let f := invQuinticParam m a
  obtain ⟨h2, h4, _, hs⟩ := diffSpectrum_odd_param hm hodd hcard ha
  have hgen := walsh_fourth_moment_general f {0, 2, 4} (fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact hs i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr (Or.inl h)))
      (fun h => hi (Or.inr (Or.inr h))))
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, CharP.cast_eq_zero,
    hcard, Nat.cast_pow, Nat.cast_ofNat] at hgen
  norm_num at hgen
  have h4m : ((2 : ℤ) ^ m) ^ 4 = (2 : ℤ) ^ (4 * m) := by rw [← pow_mul, mul_comm]
  have hm4 : (∑ p : K × K, walshCoeff f p.1 p.2 ^ 4) - (2 : ℤ) ^ (4 * m) =
      (2 : ℤ) ^ (3 * m) * (3 * (2 : ℤ) ^ m - 4) := by
    rw [← h4m, hgen, h2, h4]
    have hp1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    push_cast [Nat.cast_sub hp1]
    have he1 : (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) := by
      calc (2 : ℤ) ^ m = (2 : ℤ) ^ ((m - 2) + 2) := by congr 1; omega
        _ = 4 * (2 : ℤ) ^ (m - 2) := by rw [pow_add]; ring
    have he2 : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
      calc (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ ((m - 2) + 1) := by congr 1; omega
        _ = 2 * (2 : ℤ) ^ (m - 2) := by rw [pow_succ]; ring
    have he3 : (2 : ℤ) ^ (2 * m - 2) = 4 * ((2 : ℤ) ^ (m - 2)) ^ 2 := by
      calc (2 : ℤ) ^ (2 * m - 2) = (2 : ℤ) ^ ((m - 2) * 2 + 2) := by congr 1; omega
        _ = 4 * ((2 : ℤ) ^ (m - 2)) ^ 2 := by rw [pow_add, pow_mul]; ring
    have he4 : (2 : ℤ) ^ (3 * m) = ((2 : ℤ) ^ m) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [he4, he3, he2, he1]; ring
  refine ⟨hm4, ?_⟩
  by_contra hno
  have hub : ∀ u v : K, v ≠ 0 → walshCoeff f u v ^ 2 ≤ 3 * (2 : ℤ) ^ m - 4 := by
    intro u v hv
    have hlt : walshCoeff f u v ^ 2 < 3 * (2 : ℤ) ^ m := by
      by_contra hge; exact hno ⟨u, v, hv, not_lt.mp hge⟩
    have heven : (2 : ℤ) ∣ walshCoeff f u v := by
      have hmod : ∀ x : K, (traceSign (u * x + v * f x) - 1) % 2 = 0 := by
        intro x
        rcases sq_eq_one_iff.mp (traceSign_sq_val (u * x + v * f x)) with h | h <;>
          rw [h] <;> norm_num
      have hdiff : walshCoeff f u v - (2 : ℤ) ^ m =
          ∑ x : K, (traceSign (u * x + v * f x) - 1) := by
        simp [walshCoeff, Finset.sum_sub_distrib, hcard]
      have hd1 : (2 : ℤ) ∣ ∑ x : K, (traceSign (u * x + v * f x) - 1) :=
        Finset.dvd_sum (fun x _ => Int.dvd_of_emod_eq_zero (hmod x))
      have hd2 : (2 : ℤ) ∣ (2 : ℤ) ^ m := dvd_pow_self 2 (by omega)
      obtain ⟨r1, hr1⟩ := hd1; obtain ⟨r2, hr2⟩ := hd2
      exact ⟨r1 + r2, by linarith⟩
    have h4w : (4 : ℤ) ∣ walshCoeff f u v ^ 2 := by
      obtain ⟨r, hr⟩ := heven; exact ⟨r ^ 2, by rw [hr]; ring⟩
    have h4q : (4 : ℤ) ∣ (2 : ℤ) ^ m := by
      rw [show m = 2 + (m - 2) by omega, pow_add]; exact ⟨(2 : ℤ) ^ (m - 2), by ring⟩
    obtain ⟨a1, ha1⟩ := h4w; obtain ⟨a2, ha2⟩ := h4q
    omega
  let Pnz := (Finset.univ : Finset K) ×ˢ (Finset.univ.erase (0 : K))
  have hpars : (∑ p ∈ Pnz, walshCoeff f p.1 p.2 ^ 2) =
      ((2 : ℤ) ^ m) ^ 2 * ((2 : ℤ) ^ m - 1) := by
    rw [Finset.sum_product, Finset.sum_comm]
    have hcol : ∀ v ∈ Finset.univ.erase (0 : K),
        (∑ u : K, walshCoeff f u v ^ 2) = ((2 : ℤ) ^ m) ^ 2 := by
      intro v _
      have hexp : ∀ u : K, walshCoeff f u v ^ 2 =
          ∑ xy : K × K, traceSign ((xy.1 + xy.2) * u) *
            traceSign (v * (f xy.1 + f xy.2)) := by
        intro u
        simp only [walshCoeff, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        simp only [← traceSign_add]; congr 1; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hin : ∀ xy : K × K,
          (∑ u : K, traceSign ((xy.1 + xy.2) * u) * traceSign (v * (f xy.1 + f xy.2))) =
          if xy.1 = xy.2 then (2 : ℤ) ^ m else 0 := by
        intro xy
        rw [← Finset.sum_mul, sum_traceSign_mul, hcard, Nat.cast_pow, Nat.cast_ofNat]
        by_cases h : xy.1 = xy.2
        · rw [if_pos (by rw [h, add_self_eq_zero]), if_pos h, h, add_self_eq_zero, mul_zero,
            traceSign_zero, mul_one]
        · rw [if_neg (fun h0 => h (eq_of_add_eq_zero_char2 h0)), if_neg h, zero_mul]
      rw [Finset.sum_congr rfl (fun xy _ => hin xy), ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      have hdiag : (Finset.univ.filter (fun xy : K × K => xy.1 = xy.2)).card = 2 ^ m := by
        rw [← hcard, ← Finset.card_univ]
        symm
        apply Finset.card_bij (fun x _ => (x, x))
        · intro x _; simp
        · intro _ _ _ _ h; exact congrArg Prod.fst h
        · rintro ⟨x, y⟩ h
          obtain ⟨_, hxy⟩ := Finset.mem_filter.mp h
          dsimp only at hxy; subst hxy
          exact ⟨x, Finset.mem_univ _, rfl⟩
      rw [hdiag, Nat.cast_pow, Nat.cast_ofNat, sq]
    rw [Finset.sum_congr rfl hcol, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard, nsmul_eq_mul,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_comm]
  have hsum4_nz : (∑ p ∈ Pnz, walshCoeff f p.1 p.2 ^ 4) =
      (2 : ℤ) ^ (3 * m) * (3 * (2 : ℤ) ^ m - 4) := by
    rw [← hm4, Fintype.sum_prod_type, Finset.sum_product, Finset.sum_comm]
    conv_rhs => arg 1; rw [Finset.sum_comm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have hv0 : (∑ u : K, walshCoeff f u 0 ^ 4) = (2 : ℤ) ^ (4 * m) := by
      rw [← h4m, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
      have h00 : walshCoeff f 0 0 = (2 : ℤ) ^ m := by
        simp [walshCoeff, traceSign_zero, hcard]
      have hunz : ∀ u ∈ Finset.univ.erase (0 : K), walshCoeff f u 0 ^ 4 = 0 := by
        intro u hu
        have hw : walshCoeff f u 0 = 0 := by
          simp only [walshCoeff, zero_mul, add_zero]
          rw [sum_traceSign_mul, if_neg (Finset.mem_erase.mp hu).1]
        rw [hw]; norm_num
      rw [h00, Finset.sum_congr rfl hunz, Finset.sum_const_zero, add_zero]
    rw [hv0, add_sub_cancel_left]
  have hle_sum : (∑ p ∈ Pnz, walshCoeff f p.1 p.2 ^ 4) ≤
      (3 * (2 : ℤ) ^ m - 4) * ∑ p ∈ Pnz, walshCoeff f p.1 p.2 ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hv : p.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
    have h42 : walshCoeff f p.1 p.2 ^ 4 = walshCoeff f p.1 p.2 ^ 2 * walshCoeff f p.1 p.2 ^ 2 := by
      ring
    rw [h42]
    exact mul_le_mul_of_nonneg_right (hub p.1 p.2 hv) (sq_nonneg _)
  rw [hsum4_nz, hpars, show (2 : ℤ) ^ (3 * m) = ((2 : ℤ) ^ m) ^ 2 * (2 : ℤ) ^ m by
    rw [← pow_mul, ← pow_add]; congr 1; ring] at hle_sum
  have hq8 : (8 : ℤ) ≤ (2 : ℤ) ^ m :=
    calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
      _ ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hq2_pos : (0 : ℤ) < ((2 : ℤ) ^ m) ^ 2 := by nlinarith
  have hcancel : (2 : ℤ) ^ m * (3 * (2 : ℤ) ^ m - 4) ≤
      (3 * (2 : ℤ) ^ m - 4) * ((2 : ℤ) ^ m - 1) := by nlinarith
  nlinarith

/-- Exact closed-form fourth Walsh-Hadamard moment `∑_{u ∈ K, v ∈ K^*} W_{f_a}(u, v)^4` of
`f_a(x) = x^{4^k - 2} + a x^5` in every even dimension `m = 2k ≥ 2` (`k ≥ 1`) over every finite
field `K` of cardinality `4^k` and every nonzero `a ∈ K`, covering both cubes and non-cubes. -/
theorem walsh_fourth_moment_even {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) {a : K} (ha : a ≠ 0) :
    (IsCubeElem a →
      (∑ p : K × K, walshCoeff (invQuinticParam (2 * k) a) p.1 p.2 ^ 4) - (4 : ℤ) ^ (4 * k) =
        (16 : ℤ) ^ k * (3 * (16 : ℤ) ^ k + 2 * (4 : ℤ) ^ k +
          6 * (-2 : ℤ) ^ k * kloostermanLucas k - 2 * (-2 : ℤ) ^ k - 24)) ∧
    (¬ IsCubeElem a →
      (∑ p : K × K, walshCoeff (invQuinticParam (2 * k) a) p.1 p.2 ^ 4) - (4 : ℤ) ^ (4 * k) =
        (16 : ℤ) ^ k * (3 * (16 : ℤ) ^ k + 2 * (4 : ℤ) ^ k -
          3 * (-2 : ℤ) ^ k * kloostermanLucas k + (-2 : ℤ) ^ k)) := by
  have hcard2 : Fintype.card K = 2 ^ (2 * k) := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  let _ : CharP K 2 := charP_two_of_card hcard2
  let f := invQuinticParam (2 * k) a
  obtain ⟨hs, hc, hn⟩ := even_spectrum_core hk hcard ha
  have hgen := walsh_fourth_moment_general f {0, 2, 4, 6} (fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact hs i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr (Or.inl h)))
      (fun h => hi (Or.inr (Or.inr (Or.inl h))))
      (fun h => hi (Or.inr (Or.inr (Or.inr h)))))
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, CharP.cast_eq_zero,
    hcard, Nat.cast_pow, Nat.cast_ofNat] at hgen
  norm_num at hgen
  have h4k : ((4 : ℤ) ^ k) ^ 4 = (4 : ℤ) ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have h16 : ((4 : ℤ) ^ k) ^ 2 = (16 : ℤ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hq2 : (4 : ℤ) ^ k = 2 * (2 : ℤ) ^ (2 * k - 1) := by
    calc (4 : ℤ) ^ k = (2 : ℤ) ^ ((2 * k - 1) + 1) := by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
      _ = 2 * (2 : ℤ) ^ (2 * k - 1) := by rw [pow_succ, mul_comm]
  have htm : (-2 : ℤ) ^ k = -2 * (-2 : ℤ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  constructor
  · intro hca
    rw [← h4k, hgen, h16]; congr 1
    obtain ⟨h4, h6, h2, _⟩ := hc hca
    rw [h16] at h2 h6; linarith
  · intro hca
    rw [← h4k, hgen, h16]; congr 1
    obtain ⟨h4, h6, h2, _⟩ := hn hca
    rw [h16] at h2 h6; linarith

/-- Exact count `2^m (2^m - 2)` of vanishing second-order derivative triples `(α, β, x)` with
`α, β ∈ K^*` and `α ≠ β` satisfying `f_a(x) + f_a(x + α) + f_a(x + β) + f_a(x + α + β) = 0` for
`f_a(x) = x^{2^m - 2} + a x^5` over every finite field `K` of cardinality `2^m` with `m ≥ 3` odd
and every nonzero `a ∈ K` (contrasting with `0` for APN functions such as `x^{2^m - 2}`). -/
theorem second_deriv_zero_count_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {K : Type*} [Field K]
    [Fintype K] (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    {t : K × K × K | t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 ≠ t.2.1 ∧
      invQuinticParam m a t.2.2 + invQuinticParam m a (t.2.2 + t.1) +
        invQuinticParam m a (t.2.2 + t.2.1) +
        invQuinticParam m a (t.2.2 + t.1 + t.2.1) = 0}.ncard =
      2 ^ m * (2 ^ m - 2) := by
  let _ : DecidableEq K := Classical.typeDecidableEq K
  let _ : CharP K 2 := charP_two_of_card hcard
  let f := invQuinticParam m a
  obtain ⟨h2, h4, _, hs⟩ := diffSpectrum_odd_param hm hodd hcard ha
  rw [Set.ncard_eq_toFinset_card']
  let Z := {t : K × K × K | t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 ≠ t.2.1 ∧
    f t.2.2 + f (t.2.2 + t.1) + f (t.2.2 + t.2.1) + f (t.2.2 + t.1 + t.2.1) = 0}.toFinset
  let Q := Finset.univ.filter (fun p : K × (K × K) =>
    p.1 ≠ 0 ∧ p.2.2 ≠ p.2.1 ∧ p.2.2 ≠ p.2.1 + p.1 ∧
      f (p.2.1 + p.1) + f p.2.1 = f (p.2.2 + p.1) + f p.2.2)
  have hZQ : Z.card = Q.card := by
    apply Finset.card_bij (fun t _ => (t.1, (t.2.2, t.2.2 + t.2.1)))
    · rintro ⟨d, e, x⟩ ht
      simp only [Z, Set.mem_toFinset] at ht
      rcases ht with ⟨hd, he, hde, hf0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd,
        fun h : x + e = x => he (add_left_cancel (a := x) (by rw [h, add_zero])),
        fun h => hde (add_left_cancel h).symm, ?_⟩
      apply eq_of_add_eq_zero_char2
      calc f (x + d) + f x + (f (x + e + d) + f (x + e))
          = f x + f (x + d) + f (x + e) + f (x + d + e) := by
            rw [show x + e + d = x + d + e by ring]; ring
        _ = 0 := hf0
    · rintro ⟨d₁, e₁, x₁⟩ _ ⟨d₂, e₂, x₂⟩ _ h
      have hd : d₁ = d₂ := congrArg Prod.fst h
      have hx : x₁ = x₂ := congrArg (fun p => p.2.1) h
      subst hd hx
      have he : e₁ = e₂ := add_left_cancel (congrArg (fun p => p.2.2) h)
      subst he; rfl
    · rintro ⟨d, x, y⟩ hp
      obtain ⟨hd, hyx, hyxd, hfeq⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨(d, x + y, x), ?_, ?_⟩
      · simp only [Z, Set.mem_toFinset]
        have hxy : x + (x + y) = y := by rw [← add_assoc, add_self_eq_zero, zero_add]
        have hxdy : x + d + (x + y) = y + d := by
          calc x + d + (x + y) = (x + x) + y + d := by ring
            _ = y + d := by rw [add_self_eq_zero, zero_add]
        refine ⟨hd, fun h => hyx (eq_of_add_eq_zero_char2 h).symm,
          fun h : d = x + y => hyxd (by rw [h, hxy]), ?_⟩
        rw [hxy, hxdy]
        calc f x + f (x + d) + f y + f (y + d)
            = (f (x + d) + f x) + (f (y + d) + f y) := by ring
          _ = 0 := by rw [hfeq, add_self_eq_zero]
      · simp [← add_assoc, add_self_eq_zero]
  change Z.card = _
  rw [hZQ]
  let P := (Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset K)
  have hfib : Q.card = ∑ db ∈ P, diffMult f db.1 db.2 * (diffMult f db.1 db.2 - 2) := by
    have hm : ∀ p ∈ Q, (p.1, f (p.2.1 + p.1) + f p.2.1) ∈ P := fun p hp =>
      Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1, Finset.mem_univ _⟩,
         Finset.mem_univ _⟩
    rw [Finset.card_eq_sum_card_fiberwise hm]
    refine Finset.sum_congr rfl (fun ⟨d, b⟩ hdb => ?_)
    have hd : d ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hdb).1).1
    let Fb := Finset.univ.filter (fun x : K => f (x + d) + f x = b)
    have hdm : diffMult f d b = Fb.card := by
      unfold diffMult; rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [Fb]
    rw [hdm]
    have heq_f : (Q.filter (fun p => (p.1, f (p.2.1 + p.1) + f p.2.1) = (d, b))).card =
        ∑ x ∈ Fb, ((Fb.erase x).erase (x + d)).card := by
      have hset : Q.filter (fun p => (p.1, f (p.2.1 + p.1) + f p.2.1) = (d, b)) =
          Fb.biUnion (fun x => ((Fb.erase x).erase (x + d)).image (fun y => (d, (x, y)))) := by
        ext ⟨d', x, y⟩
        simp only [Q, Fb, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hyx, hyxd, hfeq⟩, rfl, hfb⟩
          exact ⟨x, hfb, y, ⟨hyxd, hyx, hfeq.symm.trans hfb⟩, rfl, rfl, rfl⟩
        · rintro ⟨_, hfx, _, ⟨hyxd, hyx, hfy⟩, rfl, rfl, rfl⟩
          exact ⟨⟨hd, hyx, hyxd, hfx.trans hfy.symm⟩, rfl, hfx⟩
      rw [hset, Finset.card_biUnion]
      · exact Finset.sum_congr rfl (fun _ _ =>
          Finset.card_image_of_injective _ (fun _ _ h => congrArg (fun p => p.2.2) h))
      · intro x₁ _ x₂ _ hne; refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne (congrArg (fun q => q.2.1) h2').symm
    have heach : ∀ x ∈ Fb, ((Fb.erase x).erase (x + d)).card = Fb.card - 2 := by
      intro x hx
      have hxd : x + d ∈ Fb.erase x := Finset.mem_erase.mpr
        ⟨fun h => hd (add_left_cancel (a := x) (by rw [h, add_zero])),
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
           rw [add_assoc, add_self_eq_zero, add_zero, add_comm]
           exact (Finset.mem_filter.mp hx).2⟩⟩
      rw [Finset.card_erase_of_mem hxd, Finset.card_erase_of_mem hx]; omega
    rw [heq_f, Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hsp : ∀ i : ℕ, diffSpectrum f i = (P.filter (fun db => diffMult f db.1 db.2 = i)).card := by
    intro i; unfold diffSpectrum; rw [Set.ncard_eq_toFinset_card']; congr 1; ext db; simp [P]
  have hmemS : ∀ db ∈ P, diffMult f db.1 db.2 ∈ ({0, 2, 4} : Finset ℕ) := by
    intro db hdb; by_contra hni
    simp only [Finset.mem_insert, Finset.mem_singleton] at hni
    have h0 := hs _ (fun h => hni (Or.inl h)) (fun h => hni (Or.inr (Or.inl h)))
      (fun h => hni (Or.inr (Or.inr h)))
    rw [hsp] at h0
    have hpos : 0 < (P.filter (fun q => diffMult f q.1 q.2 = diffMult f db.1 db.2)).card :=
      Finset.card_pos.mpr ⟨db, Finset.mem_filter.mpr ⟨hdb, rfl⟩⟩
    exact (ne_of_gt hpos) h0
  rw [hfib, ← Finset.sum_fiberwise_of_maps_to hmemS]
  have hsi : ∀ i : ℕ, ∑ db ∈ P.filter (fun db => diffMult f db.1 db.2 = i),
      diffMult f db.1 db.2 * (diffMult f db.1 db.2 - 2) = i * (i - 2) * diffSpectrum f i := by
    intro i
    rw [hsp i, Finset.sum_congr rfl (fun db h => by rw [(Finset.mem_filter.mp h).2]),
      Finset.sum_const, smul_eq_mul, mul_comm]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hsi]
  rw [h4]
  have h8 : 2 ^ m = 8 * 2 ^ (m - 3) := by
    calc 2 ^ m = 2 ^ ((m - 3) + 3) := by congr 1; omega
      _ = 8 * 2 ^ (m - 3) := by rw [pow_add]; ring
  have h4p : 2 ^ (m - 1) = 4 * 2 ^ (m - 3) := by
    calc 2 ^ (m - 1) = 2 ^ ((m - 3) + 2) := by congr 1; omega
      _ = 4 * 2 ^ (m - 3) := by rw [pow_add]; ring
  have h2p : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
    calc 2 ^ (m - 2) = 2 ^ ((m - 3) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (m - 3) := by rw [pow_succ]; ring
  have hk : 1 ≤ 2 ^ (m - 3) := Nat.one_le_two_pow
  simp only [zero_mul, Nat.sub_self, mul_zero, zero_add, show 4 * (4 - 2) = 8 by norm_num]
  rw [h8, h4p, h2p]
  zify [(by omega : 1 ≤ 4 * 2 ^ (m - 3)), (by omega : 2 ≤ 8 * 2 ^ (m - 3))]
  ring

end Arxiv261204615

end
