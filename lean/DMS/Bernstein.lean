import DMS.BernCompute

namespace DMS.Bern

theorem GF_homog : homogDeg GF 3 = true := by native_decide
theorem Gb_homog : homogDeg Gb 4 = true := by native_decide

theorem KF_deg4 : (kBound GF 3 4).1 = 4 := by native_decide
theorem KF_deg8 : (kBound GF 3 8).1 = 27/7 := by native_decide
theorem KF_deg12 : kBound GF 3 12 = (42/11, (0, 1)) := by native_decide

theorem Kb_deg4 : (kBound Gb 4 4).1 = 4 := by native_decide
theorem Kb_deg8 : (kBound Gb 4 8).1 = 27/7 := by native_decide
theorem Kb_deg12 : kBound Gb 4 12 = (42/11, (0, 1)) := by native_decide

end DMS.Bern
