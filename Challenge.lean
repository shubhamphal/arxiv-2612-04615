module

public import Mathlib.FieldTheory.Finite.Trace

@[expose] public section

namespace Arxiv261204615

def invQuintic {K : Type*} [Field K] (m : ℕ) (x : K) : K :=
  x ^ (2 ^ m - 2) + x ^ 5

def invQuinticParam {K : Type*} [Field K] (m : ℕ) (a x : K) : K :=
  x ^ (2 ^ m - 2) + a * x ^ 5

noncomputable def diffMult {K : Type*} [Add K] (f : K → K) (a b : K) : ℕ :=
  {x : K | f (x + a) + f x = b}.ncard

noncomputable def diffSpectrum {K : Type*} [Field K] (f : K → K) (i : ℕ) : ℕ :=
  {p : K × K | p.1 ≠ 0 ∧ diffMult f p.1 p.2 = i}.ncard

noncomputable def diffUniformity {K : Type*} [Field K] (f : K → K) : ℕ :=
  sSup {i : ℕ | ∃ a b : K, a ≠ 0 ∧ diffMult f a b = i}

def IsCubeElem {K : Type*} [Monoid K] (a : K) : Prop :=
  ∃ y : K, y ^ 3 = a

def dicksonFive {K : Type*} [Semiring K] (w : K) : K :=
  w ^ 5 + w ^ 3 + w

def kloostermanLucas : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | k + 2 => -kloostermanLucas (k + 1) - 4 * kloostermanLucas k

noncomputable def traceSign {K : Type*} [Field K] (x : K) : ℤ :=
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  if Algebra.trace (ZMod (ringChar K)) K x = 0 then 1 else -1

noncomputable def binaryKloosterman {K : Type*} [Field K] [Fintype K] (a : K) : ℤ :=
  (∑ x : K, traceSign (x + a * x⁻¹)) - 1

noncomputable def walshCoeff {K : Type*} [Field K] [Fintype K] (f : K → K) (u v : K) : ℤ :=
  ∑ x : K, traceSign (u * x + v * f x)

theorem kloostermanLucas_norm_identity (k : ℕ) :
    (2 * kloostermanLucas (k + 1) + kloostermanLucas k) ^ 2 + 15 * kloostermanLucas k ^ 2 =
      60 * (4 : ℤ) ^ k := by
  sorry

theorem kloostermanLucas_abs_lt {k : ℕ} (hk : 1 ≤ k) :
    |kloostermanLucas k| < 2 * (2 : ℤ) ^ k := by
  sorry

theorem diffSpectrum_odd_param {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {K : Type*} [Field K]
    [Fintype K] (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    diffSpectrum (invQuinticParam m a) 2 = 2 ^ (2 * m - 2) ∧
      diffSpectrum (invQuinticParam m a) 4 = 2 ^ (m - 2) * (2 ^ (m - 1) - 1) ∧
      diffSpectrum (invQuinticParam m a) 0 = 2 ^ (m - 2) * (5 * 2 ^ (m - 1) - 3) ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → diffSpectrum (invQuinticParam m a) i = 0 := by
  sorry

theorem diffSpectrum_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 2 ^ m) :
    diffSpectrum (invQuintic (K := K) m) 2 = 2 ^ (2 * m - 2) ∧
      diffSpectrum (invQuintic (K := K) m) 4 = 2 ^ (m - 2) * (2 ^ (m - 1) - 1) ∧
      diffSpectrum (invQuintic (K := K) m) 0 =
        (2 ^ m - 1) * 2 ^ m - 2 ^ (2 * m - 2) - 2 ^ (m - 2) * (2 ^ (m - 1) - 1) ∧
      diffSpectrum (invQuintic (K := K) m) 0 = 2 ^ (m - 2) * (5 * 2 ^ (m - 1) - 3) ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → diffSpectrum (invQuintic (K := K) m) i = 0 := by
  sorry

theorem diffSpectrum_odd_galoisField {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    diffSpectrum (invQuintic (K := GaloisField 2 m) m) 2 = 2 ^ (2 * m - 2) ∧
      diffSpectrum (invQuintic (K := GaloisField 2 m) m) 4 = 2 ^ (m - 2) * (2 ^ (m - 1) - 1) ∧
      diffSpectrum (invQuintic (K := GaloisField 2 m) m) 0 = 2 ^ (m - 2) * (5 * 2 ^ (m - 1) - 3) ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 →
        diffSpectrum (invQuintic (K := GaloisField 2 m) m) i = 0 := by
  sorry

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
  sorry

theorem binaryKloosterman_f4_ext {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) {w : K} (hw : w ^ 2 + w = 1) :
    binaryKloosterman w = (-1 : ℤ) ^ (k + 1) * kloostermanLucas k := by
  sorry

theorem elliptic_f4_point_count {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) {w : K} (hw : w ^ 2 + w = 1) :
    ({p : K × K | p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 + w * p.1 ^ 2 + w ^ 2}.ncard : ℤ) + 1 =
      (4 : ℤ) ^ k + 1 - kloostermanLucas k := by
  sorry

theorem carlitz_cubic_trace_sum {k : ℕ} (hk : 1 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) :
    (∑ x : K, traceSign (x ^ 3)) = -2 * (-2 : ℤ) ^ k ∧
      ∀ a : K, a ≠ 0 → ¬ IsCubeElem a →
        (∑ x : K, traceSign (a * x ^ 3)) = (-2 : ℤ) ^ k := by
  sorry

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
  sorry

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
  sorry

theorem diffUniformity_complete {m : ℕ} (hm : 2 ≤ m) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    (diffUniformity (invQuinticParam m a) = 4 ↔ Odd m ∨ m = 2 ∨ (m = 4 ∧ IsCubeElem a)) ∧
      (diffUniformity (invQuinticParam m a) = 6 ↔
        ¬ (Odd m ∨ m = 2 ∨ (m = 4 ∧ IsCubeElem a))) := by
  sorry

theorem dicksonFive_bijective_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) {K : Type*} [Field K]
    [Fintype K] (hcard : Fintype.card K = 2 ^ m) :
    Function.Bijective (dicksonFive (K := K)) := by
  sorry

theorem invQuinticParam_strictly_two_to_one_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    {K : Type*} [Field K] [Fintype K] (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    (∀ y : K, {x : K | invQuinticParam m a x = y}.ncard = 0 ∨
        {x : K | invQuinticParam m a x = y}.ncard = 2) ∧
      (Set.range (invQuinticParam m a)).ncard = 2 ^ (m - 1) ∧
      ∃ g : K → K, ∀ x : K,
        g (g x) = x ∧ g x ≠ x ∧ invQuinticParam m a (g x) = invQuinticParam m a x := by
  sorry

theorem hermite_power_sum_even {k : ℕ} (hk : 2 ≤ k) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4 ^ k) (a : K) :
    (∑ x : K, invQuinticParam (2 * k) a x ^ (4 ^ k - 7)) = a ^ (2 * ((4 ^ k - 1) / 3) - 1) := by
  sorry

theorem invQuinticParam_bijective_iff {m : ℕ} (hm : 2 ≤ m) {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    Function.Bijective (invQuinticParam m a) ↔ m = 2 ∧ ¬ IsCubeElem a := by
  sorry

theorem walsh_fourth_moment_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {K : Type*} [Field K]
    [Fintype K] (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    (∑ p : K × K, walshCoeff (invQuinticParam m a) p.1 p.2 ^ 4) - (2 : ℤ) ^ (4 * m) =
        (2 : ℤ) ^ (3 * m) * (3 * (2 : ℤ) ^ m - 4) ∧
      ∃ u v : K, v ≠ 0 ∧ 3 * (2 : ℤ) ^ m ≤ walshCoeff (invQuinticParam m a) u v ^ 2 := by
  sorry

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
  sorry

theorem second_deriv_zero_count_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {K : Type*} [Field K]
    [Fintype K] (hcard : Fintype.card K = 2 ^ m) {a : K} (ha : a ≠ 0) :
    {t : K × K × K | t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 ≠ t.2.1 ∧
      invQuinticParam m a t.2.2 + invQuinticParam m a (t.2.2 + t.1) +
        invQuinticParam m a (t.2.2 + t.2.1) +
        invQuinticParam m a (t.2.2 + t.1 + t.2.1) = 0}.ncard =
      2 ^ m * (2 ^ m - 2) := by
  sorry

end Arxiv261204615

end
