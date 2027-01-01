import Collatz.Community.Ledger.SevenHeightLinks

/-!
# Seven whole heights from low Bottom helpers (n-89a5c4d46a), part 2: row 314 heights 19, 18, 17

Part lean-aaa82716f08e. Same format as `SevenHeightLinks` (which has rows 224 h18 and 303 h18–20),
reusing its `arm` lemma.
-/

namespace CollatzConjecture.SevenHeightLinks

open ThreeGradeLadder TriplingNineStackedThree

/-- Row 314, height 19: the whole family `B = 122100850+150994944*k` from 6 helpers. -/
theorem link314_h19 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (q1 : P (39560679604+48922361856*k) ↔ P (9*(39560679604+48922361856*k)-1))
    (q2 : P (4945084948+6115295232*k) ↔ P (9*(4945084948+6115295232*k)-1))
    (q3 : P (26373784978+32614907904*k) ↔ P (9*(26373784978+32614907904*k)-1))
    (q4 : P (824180779+1019215872*k) ↔ P (9*(824180779+1019215872*k)-1))
    (q5 : P (8791261300+10871635968*k) ↔ P (9*(8791261300+10871635968*k)-1))
    (q6 : P (3296722987+4076863488*k) ↔ P (9*(3296722987+4076863488*k)-1)) :
    P (122100850+150994944*k) ↔ P (9*(122100850+150994944*k)-1) := by
  have eB : 9*(122100850+150994944*k)-1 = 1098907649+1358954496*k := by omega
  rw [eB]
  have e1 : 9*(39560679604+48922361856*k)-1 = 356046116435+440301256704*k := by omega
  rw [e1] at q1
  have e2 : 9*(4945084948+6115295232*k)-1 = 44505764531+55037657088*k := by omega
  rw [e2] at q2
  have e3 : 9*(26373784978+32614907904*k)-1 = 237364064801+293534171136*k := by omega
  rw [e3] at q3
  have e4 : 9*(824180779+1019215872*k)-1 = 7417627010+9172942848*k := by omega
  rw [e4] at q4
  have e5 : 9*(8791261300+10871635968*k)-1 = 79121351699+97844723712*k := by omega
  rw [e5] at q5
  have e6 : 9*(3296722987+4076863488*k)-1 = 29670506882+36691771392*k := by omega
  rw [e6] at q6
  have bl := (arm hp (a:=122100850) (b:=150994944) (a':=11603132) (b':=14348907) (K:=24) (m:=9) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have bu := (arm hp (a:=1098907649) (b:=1358954496) (a':=104428160) (b':=129140163) (K:=24) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have l1 := (arm hp (a:=39560679604) (b:=48922361856) (a':=11603132) (b':=14348907) (K:=26) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q1.trans (arm hp (a:=356046116435) (b:=440301256704) (a':=2819560531) (b':=3486784401) (K:=26) (m:=6561) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l2 := (arm hp (a:=4945084948) (b:=6115295232) (a':=3867710) (b':=4782969) (K:=23) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q2.trans (arm hp (a:=44505764531) (b:=55037657088) (a':=2819560531) (b':=3486784401) (K:=23) (m:=6561) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l3 := (arm hp (a:=26373784978) (b:=32614907904) (a':=3867710) (b':=4782969) (K:=27) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q3.trans (arm hp (a:=237364064801) (b:=293534171136) (a':=939853460) (b':=1162261467) (K:=27) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l4 := (arm hp (a:=824180779) (b:=1019215872) (a':=34809389) (b':=43046721) (K:=22) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q4.trans (arm hp (a:=7417627010) (b:=9172942848) (a':=939853460) (b':=1162261467) (K:=22) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l5 := (arm hp (a:=8791261300) (b:=10871635968) (a':=34809389) (b':=43046721) (K:=27) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q5.trans (arm hp (a:=79121351699) (b:=97844723712) (a':=8458680793) (b':=10460353203) (K:=27) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l6 := (arm hp (a:=3296722987) (b:=4076863488) (a':=104428160) (b':=129140163) (K:=24) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q6.trans (arm hp (a:=29670506882) (b:=36691771392) (a':=8458680793) (b':=10460353203) (K:=24) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  exact bl.trans (l1.trans (l2.symm.trans (l3.trans (l4.symm.trans (l5.trans (l6.symm.trans bu.symm))))))

/-- The family is exactly row 314 at height 19. -/
theorem caller314_h19 (H : ℕ) (h1 : 2^19 ∣ 46+162*H) (h2 : ¬ 2^20 ∣ 46+162*H) :
    ∃ k, 82+288*H = 122100850+150994944*k := by
  rw [show (2:ℕ)^19 = 524288 by norm_num] at h1
  rw [show (2:ℕ)^20 = 1048576 by norm_num] at h2
  exact ⟨H / 524288, by omega⟩

theorem helper314_h19_1 (k : ℕ) :
    0 < (39560679604+48922361856*k) ∧ (39560679604+48922361856*k) % 9 = 1 ∧ Bottom (39560679604+48922361856*k) ∧
      (∃ K, (39560679604+48922361856*k) = 244+288*K ∧ 2^3 ∣ 56+72*K ∧ ¬ 2^4 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨137363470+169869312*k, by omega, by rw [show (2:ℕ)^3 = 8 by norm_num]; omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega⟩⟩

theorem helper314_h19_2 (k : ℕ) :
    0 < (4945084948+6115295232*k) ∧ (4945084948+6115295232*k) % 9 = 1 ∧ Bottom (4945084948+6115295232*k) ∧
      (∃ K, (4945084948+6115295232*k) = 244+288*K ∧ 2^7 ∣ 56+72*K ∧ ¬ 2^8 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨17170433+21233664*k, by omega, by rw [show (2:ℕ)^7 = 128 by norm_num]; omega, by rw [show (2:ℕ)^8 = 256 by norm_num]; omega⟩⟩

theorem helper314_h19_3 (k : ℕ) :
    0 < (26373784978+32614907904*k) ∧ (26373784978+32614907904*k) % 9 = 1 ∧ Bottom (26373784978+32614907904*k) ∧
      (∃ H, (26373784978+32614907904*k) = 82+288*H ∧ 2^1 ∣ 46+162*H ∧ ¬ 2^2 ∣ 46+162*H) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨91575642+113246208*k, by omega, by rw [show (2:ℕ)^1 = 2 by norm_num]; omega, by rw [show (2:ℕ)^2 = 4 by norm_num]; omega⟩⟩

theorem helper314_h19_4 (k : ℕ) :
    0 < (824180779+1019215872*k) ∧ (824180779+1019215872*k) % 9 = 1 ∧ Bottom (824180779+1019215872*k) ∧
      ((824180779+1019215872*k) % 144 = 91 ∧ 2^7 ∣ 3*(824180779+1019215872*k)-1 ∧ ¬ 2^8 ∣ 3*(824180779+1019215872*k)-1) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨by omega, by rw [show (2:ℕ)^7 = 128 by norm_num]; omega, by rw [show (2:ℕ)^8 = 256 by norm_num]; omega⟩⟩

theorem helper314_h19_5 (k : ℕ) :
    0 < (8791261300+10871635968*k) ∧ (8791261300+10871635968*k) % 9 = 1 ∧ Bottom (8791261300+10871635968*k) ∧
      (∃ K, (8791261300+10871635968*k) = 244+288*K ∧ 2^3 ∣ 56+72*K ∧ ¬ 2^4 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨30525212+37748736*k, by omega, by rw [show (2:ℕ)^3 = 8 by norm_num]; omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega⟩⟩

theorem helper314_h19_6 (k : ℕ) :
    0 < (3296722987+4076863488*k) ∧ (3296722987+4076863488*k) % 9 = 1 ∧ Bottom (3296722987+4076863488*k) ∧
      ((3296722987+4076863488*k) % 144 = 91 ∧ 2^7 ∣ 3*(3296722987+4076863488*k)-1 ∧ ¬ 2^8 ∣ 3*(3296722987+4076863488*k)-1) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨by omega, by rw [show (2:ℕ)^7 = 128 by norm_num]; omega, by rw [show (2:ℕ)^8 = 256 by norm_num]; omega⟩⟩

/-- Row 314, height 18: the whole family `B = 8854642+75497472*k` from 4 helpers. -/
theorem link314_h18 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (q1 : P (7650416404+65229815808*k) ↔ P (9*(7650416404+65229815808*k)-1))
    (q2 : P (15300832843+130459631616*k) ↔ P (9*(15300832843+130459631616*k)-1))
    (q3 : P (637534324+5435817984*k) ↔ P (9*(637534324+5435817984*k)-1))
    (q4 : P (239075371+2038431744*k) ↔ P (9*(239075371+2038431744*k)-1)) :
    P (8854642+75497472*k) ↔ P (9*(8854642+75497472*k)-1) := by
  have eB : 9*(8854642+75497472*k)-1 = 79691777+679477248*k := by omega
  rw [eB]
  have e1 : 9*(7650416404+65229815808*k)-1 = 68853747635+587068342272*k := by omega
  rw [e1] at q1
  have e2 : 9*(15300832843+130459631616*k)-1 = 137707495586+1174136684544*k := by omega
  rw [e2] at q2
  have e3 : 9*(637534324+5435817984*k)-1 = 5737808915+48922361856*k := by omega
  rw [e3] at q3
  have e4 : 9*(239075371+2038431744*k)-1 = 2151678338+18345885696*k := by omega
  rw [e4] at q4
  have bl := (arm hp (a:=8854642) (b:=75497472) (a':=186989) (b':=1594323) (K:=23) (m:=9) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have bu := (arm hp (a:=79691777) (b:=679477248) (a':=1682897) (b':=14348907) (K:=23) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have l1 := (arm hp (a:=7650416404) (b:=65229815808) (a':=186989) (b':=1594323) (K:=28) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q1.trans (arm hp (a:=68853747635) (b:=587068342272) (a':=1226832506) (b':=10460353203) (K:=28) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l2 := (arm hp (a:=15300832843) (b:=130459631616) (a':=560966) (b':=4782969) (K:=29) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q2.trans (arm hp (a:=137707495586) (b:=1174136684544) (a':=1226832506) (b':=10460353203) (K:=29) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l3 := (arm hp (a:=637534324) (b:=5435817984) (a':=560966) (b':=4782969) (K:=26) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q3.trans (arm hp (a:=5737808915) (b:=48922361856) (a':=408943927) (b':=3486784401) (K:=26) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l4 := (arm hp (a:=239075371) (b:=2038431744) (a':=1682897) (b':=14348907) (K:=23) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q4.trans (arm hp (a:=2151678338) (b:=18345885696) (a':=408943927) (b':=3486784401) (K:=23) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  exact bl.trans (l1.trans (l2.symm.trans (l3.trans (l4.symm.trans bu.symm))))

set_option maxHeartbeats 4000000 in
/-- The family is exactly row 314 at height 18. -/
theorem caller314_h18 (H : ℕ) (h1 : 2^18 ∣ 46+162*H) (h2 : ¬ 2^19 ∣ 46+162*H) :
    ∃ k, 82+288*H = 8854642+75497472*k := by
  rw [show (2:ℕ)^18 = 262144 by norm_num] at h1
  rw [show (2:ℕ)^19 = 524288 by norm_num] at h2
  exact ⟨H / 262144, by omega⟩

theorem helper314_h18_1 (k : ℕ) :
    0 < (7650416404+65229815808*k) ∧ (7650416404+65229815808*k) % 9 = 1 ∧ Bottom (7650416404+65229815808*k) ∧
      (∃ K, (7650416404+65229815808*k) = 244+288*K ∧ 2^6 ∣ 56+72*K ∧ ¬ 2^7 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨26563945+226492416*k, by omega, by rw [show (2:ℕ)^6 = 64 by norm_num]; omega, by rw [show (2:ℕ)^7 = 128 by norm_num]; omega⟩⟩

theorem helper314_h18_2 (k : ℕ) :
    0 < (15300832843+130459631616*k) ∧ (15300832843+130459631616*k) % 9 = 1 ∧ Bottom (15300832843+130459631616*k) ∧
      ((15300832843+130459631616*k) % 144 = 91 ∧ 2^5 ∣ 3*(15300832843+130459631616*k)-1 ∧ ¬ 2^6 ∣ 3*(15300832843+130459631616*k)-1) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨by omega, by rw [show (2:ℕ)^5 = 32 by norm_num]; omega, by rw [show (2:ℕ)^6 = 64 by norm_num]; omega⟩⟩

theorem helper314_h18_3 (k : ℕ) :
    0 < (637534324+5435817984*k) ∧ (637534324+5435817984*k) % 9 = 1 ∧ Bottom (637534324+5435817984*k) ∧
      (∃ K, (637534324+5435817984*k) = 244+288*K ∧ 2^3 ∣ 56+72*K ∧ ¬ 2^4 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨2213660+18874368*k, by omega, by rw [show (2:ℕ)^3 = 8 by norm_num]; omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega⟩⟩

theorem helper314_h18_4 (k : ℕ) :
    0 < (239075371+2038431744*k) ∧ (239075371+2038431744*k) % 9 = 1 ∧ Bottom (239075371+2038431744*k) ∧
      ((239075371+2038431744*k) % 144 = 91 ∧ 2^7 ∣ 3*(239075371+2038431744*k)-1 ∧ ¬ 2^8 ∣ 3*(239075371+2038431744*k)-1) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨by omega, by rw [show (2:ℕ)^7 = 128 by norm_num]; omega, by rw [show (2:ℕ)^8 = 256 by norm_num]; omega⟩⟩

/-- Row 314, height 17: the whole family `B = 27729010+37748736*k` from 5 helpers. -/
theorem link314_h17 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (q1 : P (95831472340+130459631616*k) ↔ P (9*(95831472340+130459631616*k)-1))
    (q2 : P (15971912020+21743271936*k) ↔ P (9*(15971912020+21743271936*k)-1))
    (q3 : P (124780555+169869312*k) ↔ P (9*(124780555+169869312*k)-1))
    (q4 : P (23957865874+32614907904*k) ↔ P (9*(23957865874+32614907904*k)-1))
    (q5 : P (748683307+1019215872*k) ↔ P (9*(748683307+1019215872*k)-1)) :
    P (27729010+37748736*k) ↔ P (9*(27729010+37748736*k)-1) := by
  have eB : 9*(27729010+37748736*k)-1 = 249561089+339738624*k := by omega
  rw [eB]
  have e1 : 9*(95831472340+130459631616*k)-1 = 862483251059+1174136684544*k := by omega
  rw [e1] at q1
  have e2 : 9*(15971912020+21743271936*k)-1 = 143747208179+195689447424*k := by omega
  rw [e2] at q2
  have e3 : 9*(124780555+169869312*k)-1 = 1123024994+1528823808*k := by omega
  rw [e3] at q3
  have e4 : 9*(23957865874+32614907904*k)-1 = 215620792865+293534171136*k := by omega
  rw [e4] at q4
  have e5 : 9*(748683307+1019215872*k)-1 = 6738149762+9172942848*k := by omega
  rw [e5] at q5
  have bl := (arm hp (a:=27729010) (b:=37748736) (a':=3513419) (b':=4782969) (K:=22) (m:=9) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have bu := (arm hp (a:=249561089) (b:=339738624) (a':=31620743) (b':=43046721) (K:=22) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have l1 := (arm hp (a:=95831472340) (b:=130459631616) (a':=3513419) (b':=4782969) (K:=29) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q1.trans (arm hp (a:=862483251059) (b:=1174136684544) (a':=94862233) (b':=129140163) (K:=29) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l2 := (arm hp (a:=15971912020) (b:=21743271936) (a':=1171139) (b':=1594323) (K:=28) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q2.trans (arm hp (a:=143747208179) (b:=195689447424) (a':=94862233) (b':=129140163) (K:=28) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l3 := (arm hp (a:=124780555) (b:=169869312) (a':=1171139) (b':=1594323) (K:=21) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q3.trans (arm hp (a:=1123024994) (b:=1528823808) (a':=3513416) (b':=4782969) (K:=21) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l4 := (arm hp (a:=23957865874) (b:=32614907904) (a':=3513416) (b':=4782969) (K:=27) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q4.trans (arm hp (a:=215620792865) (b:=293534171136) (a':=853760018) (b':=1162261467) (K:=27) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l5 := (arm hp (a:=748683307) (b:=1019215872) (a':=31620743) (b':=43046721) (K:=22) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q5.trans (arm hp (a:=6738149762) (b:=9172942848) (a':=853760018) (b':=1162261467) (K:=22) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  exact bl.trans (l1.trans (l2.symm.trans (l3.trans (l4.trans (l5.symm.trans bu.symm)))))

set_option maxHeartbeats 4000000 in
/-- The family is exactly row 314 at height 17. -/
theorem caller314_h17 (H : ℕ) (h1 : 2^17 ∣ 46+162*H) (h2 : ¬ 2^18 ∣ 46+162*H) :
    ∃ k, 82+288*H = 27729010+37748736*k := by
  rw [show (2:ℕ)^17 = 131072 by norm_num] at h1
  rw [show (2:ℕ)^18 = 262144 by norm_num] at h2
  exact ⟨H / 131072, by omega⟩

theorem helper314_h17_1 (k : ℕ) :
    0 < (95831472340+130459631616*k) ∧ (95831472340+130459631616*k) % 9 = 1 ∧ Bottom (95831472340+130459631616*k) ∧
      (∃ K, (95831472340+130459631616*k) = 244+288*K ∧ 2^4 ∣ 56+72*K ∧ ¬ 2^5 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨332748167+452984832*k, by omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega, by rw [show (2:ℕ)^5 = 32 by norm_num]; omega⟩⟩

theorem helper314_h17_2 (k : ℕ) :
    0 < (15971912020+21743271936*k) ∧ (15971912020+21743271936*k) % 9 = 1 ∧ Bottom (15971912020+21743271936*k) ∧
      (∃ K, (15971912020+21743271936*k) = 244+288*K ∧ 2^4 ∣ 56+72*K ∧ ¬ 2^5 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨55458027+75497472*k, by omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega, by rw [show (2:ℕ)^5 = 32 by norm_num]; omega⟩⟩

theorem helper314_h17_3 (k : ℕ) :
    0 < (124780555+169869312*k) ∧ (124780555+169869312*k) % 9 = 1 ∧ Bottom (124780555+169869312*k) ∧
      ((124780555+169869312*k) % 144 = 91 ∧ 2^5 ∣ 3*(124780555+169869312*k)-1 ∧ ¬ 2^6 ∣ 3*(124780555+169869312*k)-1) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨by omega, by rw [show (2:ℕ)^5 = 32 by norm_num]; omega, by rw [show (2:ℕ)^6 = 64 by norm_num]; omega⟩⟩

theorem helper314_h17_4 (k : ℕ) :
    0 < (23957865874+32614907904*k) ∧ (23957865874+32614907904*k) % 9 = 1 ∧ Bottom (23957865874+32614907904*k) ∧
      (∃ H, (23957865874+32614907904*k) = 82+288*H ∧ 2^1 ∣ 46+162*H ∧ ¬ 2^2 ∣ 46+162*H) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨83187034+113246208*k, by omega, by rw [show (2:ℕ)^1 = 2 by norm_num]; omega, by rw [show (2:ℕ)^2 = 4 by norm_num]; omega⟩⟩

theorem helper314_h17_5 (k : ℕ) :
    0 < (748683307+1019215872*k) ∧ (748683307+1019215872*k) % 9 = 1 ∧ Bottom (748683307+1019215872*k) ∧
      ((748683307+1019215872*k) % 144 = 91 ∧ 2^7 ∣ 3*(748683307+1019215872*k)-1 ∧ ¬ 2^8 ∣ 3*(748683307+1019215872*k)-1) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨by omega, by rw [show (2:ℕ)^7 = 128 by norm_num]; omega, by rw [show (2:ℕ)^8 = 256 by norm_num]; omega⟩⟩

end CollatzConjecture.SevenHeightLinks
