import LonelyRunner.Model

namespace LonelyRunner

/-- A speed covers its assigned subinterval when its phase is in the closed band
at both ends. This is the soundness step for the interval certificates. -/
theorem band_between {n v k : ℤ} {a b t : ℝ} (hn : 0 ≤ n) (hv : 0 ≤ v)
    (left : Band n v a k) (right : Band n v b k) (ha : a ≤ t) (hb : t ≤ b) :
    Band n v t k := by
  have nr : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have vr : (0 : ℝ) ≤ v := by exact_mod_cast hv
  apply abs_le.mpr
  constructor
  · exact (abs_le.mp left).1.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left ha vr) _) nr)
  · exact le_trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left hb vr) _) nr)
      (abs_le.mp right).2

theorem covered_of_half_lap {n : ℤ} {S : ℤ → Prop}
    (half : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → ∃ v, S v ∧ ∃ k, Band n v t k) :
    Covered n S := by
  apply (covered_iff_one_lap n S).2
  intro t ht ht1
  by_cases ht2 : t ≤ 1/2
  · exact half t ht ht2
  obtain ⟨v,hv,k,hk⟩ := half (1-t) (by linarith) (by linarith)
  refine ⟨v,hv,v-k,?_⟩
  unfold Band at *
  have e : (n : ℝ) * (v*t-((v-k : ℤ) : ℝ)) = -(n*(v*(1-t)-k)) := by push_cast; ring
  rwa [e,abs_neg]

/-- Endpoints are supplied as rationals, so the certificate can be checked by norm_num. -/
structure Segment where
  stop : ℚ
  speed : ℤ
  centre : ℤ

def ValidChain (n : ℤ) (S : ℤ → Prop) (start : ℚ) : List Segment → Prop
  | [] => 1/2 ≤ start
  | row :: rest => S row.speed ∧ 0 ≤ row.speed ∧
      |(n : ℚ)*(row.speed*start-row.centre)| ≤ 1 ∧
      |(n : ℚ)*(row.speed*row.stop-row.centre)| ≤ 1 ∧
      ValidChain n S row.stop rest

theorem chain_sound {n : ℤ} {S : ℤ → Prop} (hn : 0 ≤ n) {start : ℚ}
    {rows : List Segment} (check : ValidChain n S start rows)
    {t : ℝ} (lo : (start : ℝ) ≤ t) (hi : t < 1/2) :
    ∃ v, S v ∧ ∃ k, Band n v t k := by
  induction rows generalizing start with
  | nil =>
    have h : (1/2 : ℚ) ≤ start := check
    have h' : (1/2 : ℝ) ≤ start := by
      have hc := (Rat.cast_le (K:=ℝ)).2 h
      norm_num at hc ⊢
      exact hc
    linarith
  | cons row rest ih =>
    obtain ⟨mem,hv,atLeft,atRight,tail⟩ := check
    by_cases stop : t ≤ (row.stop : ℝ)
    · refine ⟨row.speed,mem,row.centre,band_between hn hv ?_ ?_ lo stop⟩
      · unfold Band; exact_mod_cast atLeft
      · unfold Band; exact_mod_cast atRight
    · exact ih tail (by linarith)

/-- A concrete chain includes its right endpoint by an explicit last band. -/
theorem covered_of_chain {n : ℤ} {S : ℤ → Prop} (hn : 0 ≤ n)
    (rows : List Segment) (check : ValidChain n S 0 rows)
    (endpoint : ∃ v, S v ∧ ∃ k, Band n v (1/2) k) : Covered n S := by
  apply covered_of_half_lap
  intro t ht h
  rcases lt_or_eq_of_le h with h' | rfl
  · exact chain_sound hn check (by simpa using ht) h'
  · exact endpoint

end LonelyRunner
