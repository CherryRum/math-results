import RationalCap
open Real
open scoped FourierTransform
open ConjectureLab.Brocard.Spill

example {f : ℝ → ℂ} (F : UnitBand f)
    (cap : outerMass (1 / 4) f ≤ (500001 / 1000000)) :
    ∀ x, ‖f x - window (1 / 4) x / ↑(sin (2*π*(1 / 4)))‖ ≤ 2*(6158839079 / 1000000000000) := by
  apply (rationalCertificate F (by norm_num : (0:ℝ) < (1 / 4))
    (by norm_num) (by norm_num : (0:ℝ) < (6158839079 / 1000000000000)) (cap.trans (by
      norm_num [safeBudget,safeSine,min_def,max_def]))).2
