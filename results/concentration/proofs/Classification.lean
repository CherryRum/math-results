import Location

/-! Small-window comparison for two peaks, and an abstract bound for
coincident values after splitting off the first Bernoulli coordinate. -/
namespace Peak

/-- The endpoint case, where the two supports touch. The edge inequality
compares the mass gained near a with the mass lost near h. -/
theorem touching {F : ℝ → ℝ} {a δ h : ℝ} (b : Bounds F a δ)
    (hh : 0 < h) (hs : h ≤ δ)
    (translate : ∀ t, 0 < t → t ≤ δ → window F a t = window F 0 t)
    (edge : ∀ s, 0 < s → s < h → F a - F (a-s) < F h - F (h-s))
    (x : ℝ) :
    window F x h ≤ window F 0 h ∧ (window F x h = window F 0 h ↔ x = 0 ∨ x = a) := by
  have eq := translate h hh hs
  have z : window F 0 h ≤ window F x h → x = 0 ∨ x = a := by
    intro ge
    rcases alternatives b hh hs (eq.le.trans ge) with e|⟨lo,hi⟩
    · exact Or.inl e
    right
    by_contra hne
    have lt := lt_of_le_of_ne hi hne
    have u := edge (a-x) (by linarith) (by linarith)
    have v := translate (h-(a-x)) (by linarith) (by linarith)
    unfold window at ge v
    rw [show a+(h-(a-x))=x+h by linarith,zero_add] at v
    rw [show a-(a-x)=x by linarith] at u
    rw [zero_add] at ge
    linarith
  have e : x = 0 ∨ x = a → window F x h = window F 0 h := by
    rintro (rfl|rfl)
    · exact rfl
    exact eq
  exact ⟨le_of_not_gt (fun v => v.ne (e (z v.le)).symm),fun g => z g.ge,e⟩

/-- A sufficient separation of the two exceptional levels. Here w(t)
is the weight from subsets of the odd primes. -/
theorem fibre_bound {a c t : ℝ} {w : ℝ → ℝ}
    (hc : 0 < c) (ha : c < a)
    (neg : ∀ z, z < 0 → w z = 0)
    (single : w c ≤ 3/4)
    (rest : ∀ z, 0 < z → z ≠ c → w z ≤ 19/40)
    (three : w (a+c) ≤ 19/80)
    (nt : t ≠ 0) (na : t ≠ a) :
    w t + w (t-a) ≤ 79/80 := by
  by_cases ht : t < 0
  · rw [neg t ht,neg (t-a) (by linarith)]
    norm_num
  have pos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht) nt.symm
  rcases lt_or_gt_of_ne na with l|r
  · rw [neg (t-a) (by linarith)]
    by_cases he : t=c
    · rw [he]; linarith
    linarith [rest t pos he]
  by_cases he : t-a=c
  · rw [he, show t=a+c by linarith]; linarith
  linarith [rest (t-a) (by linarith) he, rest t pos (by linarith)]

/-- A finite collision at the second peak raises its coefficient. -/
theorem collision_gain {w : ℝ → ℝ} {a : ℝ} (unit : w 0 = 1)
    (collision : 1/8 ≤ w a) : 9/8 ≤ w a + w (a-a) := by
  rw [sub_self,unit]
  linarith

#print axioms touching
#print axioms fibre_bound
end Peak
