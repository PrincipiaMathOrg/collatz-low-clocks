import Collatz.Community.Ledger.ThreeGradeLadder

/-!
# Seven whole heights from low Bottom helpers (n-89a5c4d46a), part 1: rows 224 and 303

Part lean-aaa82716f08e (asked for by @mali). `Q P c := (P c ↔ P (9*c-1))`, `P` shortcut-invariant.
For each whole family (every cofactor, parametrised by `k`), `Q` at the caller follows from `Q` at
explicit helpers (`link…`); `caller…` shows the family is the whole height; `helper…` shows each
helper is positive, `≡ 1 mod 9`, `Bottom`, and in the stated low row and height. This file: row 224
height 18 and row 303 heights 20, 19, 18. Row 314 heights 19, 18, 17: `SevenHeightLinks314`.

Every arm is one `ThreeGradeLadder.affine_run` over `v₂` of its slope (`arm`), with the run and
odd count of the constant term decided by the kernel. No price is proved here (sibling part
lean-52e2d2c1bc9e).
-/

namespace CollatzConjecture.SevenHeightLinks

open ThreeGradeLadder TriplingNineStackedThree

/-- One affine arm: `P (a + b k) ↔ P (a' + b' k)` when `b = 2^K m`, `T^[K] a = a'` and
`3^(oddc K a) m = b'`. -/
theorem arm {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {a b a' b' K m : ℕ}
    (hb : b = 2^K * m) (hrun : shortcutStep^[K] a = a') (hodd : 3^(oddc K a) * m = b')
    (k : ℕ) : P (a + b*k) ↔ P (a' + b'*k) := by
  rw [hb, mul_assoc, affine_run hp K a (m*k), hrun, ← mul_assoc, hodd]

/-- Row 224, height 18: the whole family `B = 11534356+18874368*k` from 3 helpers. -/
theorem link224_h18 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (q1 : P (92275156+150994944*k) ↔ P (9*(92275156+150994944*k)-1))
    (q2 : P (53150495284+86973087744*k) ↔ P (9*(53150495284+86973087744*k)-1))
    (q3 : P (5905592884+9663676416*k) ↔ P (9*(5905592884+9663676416*k)-1)) :
    P (11534356+18874368*k) ↔ P (9*(11534356+18874368*k)-1) := by
  have eB : 9*(11534356+18874368*k)-1 = 103809203+169869312*k := by omega
  rw [eB]
  have e1 : 9*(92275156+150994944*k)-1 = 830476403+1358954496*k := by omega
  rw [e1] at q1
  have e2 : 9*(53150495284+86973087744*k)-1 = 478354457555+782757789696*k := by omega
  rw [e2] at q2
  have e3 : 9*(5905592884+9663676416*k)-1 = 53150335955+86973087744*k := by omega
  rw [e3] at q3
  have bl := (arm hp (a:=11534356) (b:=18874368) (a':=36086) (b':=59049) (K:=21) (m:=9) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have bu := (arm hp (a:=103809203) (b:=169869312) (a':=2922932) (b':=4782969) (K:=21) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have l1 := (arm hp (a:=92275156) (b:=150994944) (a':=36086) (b':=59049) (K:=24) (m:=9) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q1.trans (arm hp (a:=830476403) (b:=1358954496) (a':=8768822) (b':=14348907) (K:=24) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l2 := (arm hp (a:=53150495284) (b:=86973087744) (a':=324773) (b':=531441) (K:=30) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q2.trans (arm hp (a:=478354457555) (b:=782757789696) (a':=8768822) (b':=14348907) (K:=30) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l3 := (arm hp (a:=5905592884) (b:=9663676416) (a':=324773) (b':=531441) (K:=30) (m:=9) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q3.trans (arm hp (a:=53150335955) (b:=86973087744) (a':=2922932) (b':=4782969) (K:=30) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  exact bl.trans (l1.trans (l2.symm.trans (l3.trans bu.symm)))

/-- The family is exactly row 224 at height 18. -/
theorem caller224_h18 (K : ℕ) (h1 : 2^18 ∣ 56+72*K) (h2 : ¬ 2^19 ∣ 56+72*K) :
    ∃ k, 244+288*K = 11534356+18874368*k := by
  rw [show (2:ℕ)^18 = 262144 by norm_num] at h1
  rw [show (2:ℕ)^19 = 524288 by norm_num] at h2
  exact ⟨K / 65536, by omega⟩

theorem helper224_h18_1 (k : ℕ) :
    0 < (92275156+150994944*k) ∧ (92275156+150994944*k) % 9 = 1 ∧ Bottom (92275156+150994944*k) ∧
      (∃ K, (92275156+150994944*k) = 244+288*K ∧ 2^4 ∣ 56+72*K ∧ ¬ 2^5 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨320399+524288*k, by omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega, by rw [show (2:ℕ)^5 = 32 by norm_num]; omega⟩⟩

theorem helper224_h18_2 (k : ℕ) :
    0 < (53150495284+86973087744*k) ∧ (53150495284+86973087744*k) % 9 = 1 ∧ Bottom (53150495284+86973087744*k) ∧
      (∃ K, (53150495284+86973087744*k) = 244+288*K ∧ 2^3 ∣ 56+72*K ∧ ¬ 2^4 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨184550330+301989888*k, by omega, by rw [show (2:ℕ)^3 = 8 by norm_num]; omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega⟩⟩

theorem helper224_h18_3 (k : ℕ) :
    0 < (5905592884+9663676416*k) ∧ (5905592884+9663676416*k) % 9 = 1 ∧ Bottom (5905592884+9663676416*k) ∧
      (∃ K, (5905592884+9663676416*k) = 244+288*K ∧ 2^3 ∣ 56+72*K ∧ ¬ 2^4 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨20505530+33554432*k, by omega, by rw [show (2:ℕ)^3 = 8 by norm_num]; omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega⟩⟩

/-- Row 303, height 20: the whole family `B = 14330539+18874368*k` from 4 helpers. -/
theorem link303_h20 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (q1 : P (12381589684+16307453952*k) ↔ P (9*(12381589684+16307453952*k)-1))
    (q2 : P (1547698708+2038431744*k) ↔ P (9*(1547698708+2038431744*k)-1))
    (q3 : P (8254391698+10871635968*k) ↔ P (9*(8254391698+10871635968*k)-1))
    (q4 : P (257949739+339738624*k) ↔ P (9*(257949739+339738624*k)-1)) :
    P (14330539+18874368*k) ↔ P (9*(14330539+18874368*k)-1) := by
  have eB : 9*(14330539+18874368*k)-1 = 128974850+169869312*k := by omega
  rw [eB]
  have e1 : 9*(12381589684+16307453952*k)-1 = 111434307155+146767085568*k := by omega
  rw [e1] at q1
  have e2 : 9*(1547698708+2038431744*k)-1 = 13929288371+18345885696*k := by omega
  rw [e2] at q2
  have e3 : 9*(8254391698+10871635968*k)-1 = 74289525281+97844723712*k := by omega
  rw [e3] at q3
  have e4 : 9*(257949739+339738624*k)-1 = 2321547650+3057647616*k := by omega
  rw [e4] at q4
  have bl := (arm hp (a:=14330539) (b:=18874368) (a':=3631517) (b':=4782969) (K:=21) (m:=9) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have bu := (arm hp (a:=128974850) (b:=169869312) (a':=10894544) (b':=14348907) (K:=21) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have l1 := (arm hp (a:=12381589684) (b:=16307453952) (a':=3631517) (b':=4782969) (K:=26) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q1.trans (arm hp (a:=111434307155) (b:=146767085568) (a':=882458086) (b':=1162261467) (K:=26) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l2 := (arm hp (a:=1547698708) (b:=2038431744) (a':=1210505) (b':=1594323) (K:=23) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q2.trans (arm hp (a:=13929288371) (b:=18345885696) (a':=882458086) (b':=1162261467) (K:=23) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l3 := (arm hp (a:=8254391698) (b:=10871635968) (a':=1210505) (b':=1594323) (K:=27) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q3.trans (arm hp (a:=74289525281) (b:=97844723712) (a':=294152645) (b':=387420489) (K:=27) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l4 := (arm hp (a:=257949739) (b:=339738624) (a':=10894544) (b':=14348907) (K:=22) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q4.trans (arm hp (a:=2321547650) (b:=3057647616) (a':=294152645) (b':=387420489) (K:=22) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  exact bl.trans (l1.trans (l2.symm.trans (l3.trans (l4.symm.trans bu.symm))))

/-- The family is exactly row 303 at height 20. -/
theorem caller303_h20 (i : ℕ) (h1 : 2^20 ∣ 272+432*i) (h2 : ¬ 2^21 ∣ 272+432*i) :
    ∃ k, 91+144*i = 14330539+18874368*k := by
  rw [show (2:ℕ)^20 = 1048576 by norm_num] at h1
  rw [show (2:ℕ)^21 = 2097152 by norm_num] at h2
  exact ⟨i / 131072, by omega⟩

theorem helper303_h20_1 (k : ℕ) :
    0 < (12381589684+16307453952*k) ∧ (12381589684+16307453952*k) % 9 = 1 ∧ Bottom (12381589684+16307453952*k) ∧
      (∃ K, (12381589684+16307453952*k) = 244+288*K ∧ 2^3 ∣ 56+72*K ∧ ¬ 2^4 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨42991630+56623104*k, by omega, by rw [show (2:ℕ)^3 = 8 by norm_num]; omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega⟩⟩

theorem helper303_h20_2 (k : ℕ) :
    0 < (1547698708+2038431744*k) ∧ (1547698708+2038431744*k) % 9 = 1 ∧ Bottom (1547698708+2038431744*k) ∧
      (∃ K, (1547698708+2038431744*k) = 244+288*K ∧ 2^7 ∣ 56+72*K ∧ ¬ 2^8 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨5373953+7077888*k, by omega, by rw [show (2:ℕ)^7 = 128 by norm_num]; omega, by rw [show (2:ℕ)^8 = 256 by norm_num]; omega⟩⟩

theorem helper303_h20_3 (k : ℕ) :
    0 < (8254391698+10871635968*k) ∧ (8254391698+10871635968*k) % 9 = 1 ∧ Bottom (8254391698+10871635968*k) ∧
      (∃ H, (8254391698+10871635968*k) = 82+288*H ∧ 2^1 ∣ 46+162*H ∧ ¬ 2^2 ∣ 46+162*H) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨28661082+37748736*k, by omega, by rw [show (2:ℕ)^1 = 2 by norm_num]; omega, by rw [show (2:ℕ)^2 = 4 by norm_num]; omega⟩⟩

theorem helper303_h20_4 (k : ℕ) :
    0 < (257949739+339738624*k) ∧ (257949739+339738624*k) % 9 = 1 ∧ Bottom (257949739+339738624*k) ∧
      ((257949739+339738624*k) % 144 = 91 ∧ 2^7 ∣ 3*(257949739+339738624*k)-1 ∧ ¬ 2^8 ∣ 3*(257949739+339738624*k)-1) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨by omega, by rw [show (2:ℕ)^7 = 128 by norm_num]; omega, by rw [show (2:ℕ)^8 = 256 by norm_num]; omega⟩⟩

/-- Row 303, height 19: the whole family `B = 174763+9437184*k` from 2 helpers. -/
theorem link303_h19 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (q1 : P (402659092+21743271936*k) ↔ P (9*(402659092+21743271936*k)-1))
    (q2 : P (805318219+43486543872*k) ↔ P (9*(805318219+43486543872*k)-1)) :
    P (174763+9437184*k) ↔ P (9*(174763+9437184*k)-1) := by
  have eB : 9*(174763+9437184*k)-1 = 1572866+84934656*k := by omega
  rw [eB]
  have e1 : 9*(402659092+21743271936*k)-1 = 3623931827+195689447424*k := by omega
  rw [e1] at q1
  have e2 : 9*(805318219+43486543872*k)-1 = 7247863970+391378894848*k := by omega
  rw [e2] at q2
  have bl := (arm hp (a:=174763) (b:=9437184) (a':=9842) (b':=531441) (K:=20) (m:=9) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have bu := (arm hp (a:=1572866) (b:=84934656) (a':=29525) (b':=1594323) (K:=20) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have l1 := (arm hp (a:=402659092) (b:=21743271936) (a':=9842) (b':=531441) (K:=28) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q1.trans (arm hp (a:=3623931827) (b:=195689447424) (a':=64571039) (b':=3486784401) (K:=28) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l2 := (arm hp (a:=805318219) (b:=43486543872) (a':=29525) (b':=1594323) (K:=29) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q2.trans (arm hp (a:=7247863970) (b:=391378894848) (a':=64571039) (b':=3486784401) (K:=29) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  exact bl.trans (l1.trans (l2.symm.trans bu.symm))

/-- The family is exactly row 303 at height 19. -/
theorem caller303_h19 (i : ℕ) (h1 : 2^19 ∣ 272+432*i) (h2 : ¬ 2^20 ∣ 272+432*i) :
    ∃ k, 91+144*i = 174763+9437184*k := by
  rw [show (2:ℕ)^19 = 524288 by norm_num] at h1
  rw [show (2:ℕ)^20 = 1048576 by norm_num] at h2
  exact ⟨i / 65536, by omega⟩

theorem helper303_h19_1 (k : ℕ) :
    0 < (402659092+21743271936*k) ∧ (402659092+21743271936*k) % 9 = 1 ∧ Bottom (402659092+21743271936*k) ∧
      (∃ K, (402659092+21743271936*k) = 244+288*K ∧ 2^6 ∣ 56+72*K ∧ ¬ 2^7 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨1398121+75497472*k, by omega, by rw [show (2:ℕ)^6 = 64 by norm_num]; omega, by rw [show (2:ℕ)^7 = 128 by norm_num]; omega⟩⟩

theorem helper303_h19_2 (k : ℕ) :
    0 < (805318219+43486543872*k) ∧ (805318219+43486543872*k) % 9 = 1 ∧ Bottom (805318219+43486543872*k) ∧
      ((805318219+43486543872*k) % 144 = 91 ∧ 2^5 ∣ 3*(805318219+43486543872*k)-1 ∧ ¬ 2^6 ∣ 3*(805318219+43486543872*k)-1) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨by omega, by rw [show (2:ℕ)^5 = 32 by norm_num]; omega, by rw [show (2:ℕ)^6 = 64 by norm_num]; omega⟩⟩

/-- Row 303, height 18: the whole family `B = 2534059+4718592*k` from 5 helpers. -/
theorem link303_h18 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (q1 : P (23353899220+43486543872*k) ↔ P (9*(23353899220+43486543872*k)-1))
    (q2 : P (3892316500+7247757312*k) ↔ P (9*(3892316500+7247757312*k)-1))
    (q3 : P (30408715+56623104*k) ↔ P (9*(30408715+56623104*k)-1))
    (q4 : P (1094713876+2038431744*k) ↔ P (9*(1094713876+2038431744*k)-1))
    (q5 : P (8757711028+16307453952*k) ↔ P (9*(8757711028+16307453952*k)-1)) :
    P (2534059+4718592*k) ↔ P (9*(2534059+4718592*k)-1) := by
  have eB : 9*(2534059+4718592*k)-1 = 22806530+42467328*k := by omega
  rw [eB]
  have e1 : 9*(23353899220+43486543872*k)-1 = 210185092979+391378894848*k := by omega
  rw [e1] at q1
  have e2 : 9*(3892316500+7247757312*k)-1 = 35030848499+65229815808*k := by omega
  rw [e2] at q2
  have e3 : 9*(30408715+56623104*k)-1 = 273678434+509607936*k := by omega
  rw [e3] at q3
  have e4 : 9*(1094713876+2038431744*k)-1 = 9852424883+18345885696*k := by omega
  rw [e4] at q4
  have e5 : 9*(8757711028+16307453952*k)-1 = 78819399251+146767085568*k := by omega
  rw [e5] at q5
  have bl := (arm hp (a:=2534059) (b:=4718592) (a':=856214) (b':=1594323) (K:=19) (m:=9) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have bu := (arm hp (a:=22806530) (b:=42467328) (a':=2568635) (b':=4782969) (K:=19) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k)
  have l1 := (arm hp (a:=23353899220) (b:=43486543872) (a':=856214) (b':=1594323) (K:=29) (m:=81) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q1.trans (arm hp (a:=210185092979) (b:=391378894848) (a':=23117698) (b':=43046721) (K:=29) (m:=729) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l2 := (arm hp (a:=3892316500) (b:=7247757312) (a':=285404) (b':=531441) (K:=28) (m:=27) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q2.trans (arm hp (a:=35030848499) (b:=65229815808) (a':=23117698) (b':=43046721) (K:=28) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l3 := (arm hp (a:=30408715) (b:=56623104) (a':=285404) (b':=531441) (K:=21) (m:=27) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q3.trans (arm hp (a:=273678434) (b:=509607936) (a':=856211) (b':=1594323) (K:=21) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l4 := (arm hp (a:=1094713876) (b:=2038431744) (a':=856211) (b':=1594323) (K:=23) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q4.trans (arm hp (a:=9852424883) (b:=18345885696) (a':=624177760) (b':=1162261467) (K:=23) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  have l5 := (arm hp (a:=8757711028) (b:=16307453952) (a':=2568635) (b':=4782969) (K:=26) (m:=243) (by norm_num) (by decide +kernel) (by decide +kernel) k).symm.trans (q5.trans (arm hp (a:=78819399251) (b:=146767085568) (a':=624177760) (b':=1162261467) (K:=26) (m:=2187) (by norm_num) (by decide +kernel) (by decide +kernel) k))
  exact bl.trans (l1.trans (l2.symm.trans (l3.trans (l4.trans (l5.symm.trans bu.symm)))))

/-- The family is exactly row 303 at height 18. -/
theorem caller303_h18 (i : ℕ) (h1 : 2^18 ∣ 272+432*i) (h2 : ¬ 2^19 ∣ 272+432*i) :
    ∃ k, 91+144*i = 2534059+4718592*k := by
  rw [show (2:ℕ)^18 = 262144 by norm_num] at h1
  rw [show (2:ℕ)^19 = 524288 by norm_num] at h2
  exact ⟨i / 32768, by omega⟩

theorem helper303_h18_1 (k : ℕ) :
    0 < (23353899220+43486543872*k) ∧ (23353899220+43486543872*k) % 9 = 1 ∧ Bottom (23353899220+43486543872*k) ∧
      (∃ K, (23353899220+43486543872*k) = 244+288*K ∧ 2^4 ∣ 56+72*K ∧ ¬ 2^5 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨81089927+150994944*k, by omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega, by rw [show (2:ℕ)^5 = 32 by norm_num]; omega⟩⟩

theorem helper303_h18_2 (k : ℕ) :
    0 < (3892316500+7247757312*k) ∧ (3892316500+7247757312*k) % 9 = 1 ∧ Bottom (3892316500+7247757312*k) ∧
      (∃ K, (3892316500+7247757312*k) = 244+288*K ∧ 2^4 ∣ 56+72*K ∧ ¬ 2^5 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨13514987+25165824*k, by omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega, by rw [show (2:ℕ)^5 = 32 by norm_num]; omega⟩⟩

theorem helper303_h18_3 (k : ℕ) :
    0 < (30408715+56623104*k) ∧ (30408715+56623104*k) % 9 = 1 ∧ Bottom (30408715+56623104*k) ∧
      ((30408715+56623104*k) % 144 = 91 ∧ 2^5 ∣ 3*(30408715+56623104*k)-1 ∧ ¬ 2^6 ∣ 3*(30408715+56623104*k)-1) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨by omega, by rw [show (2:ℕ)^5 = 32 by norm_num]; omega, by rw [show (2:ℕ)^6 = 64 by norm_num]; omega⟩⟩

theorem helper303_h18_4 (k : ℕ) :
    0 < (1094713876+2038431744*k) ∧ (1094713876+2038431744*k) % 9 = 1 ∧ Bottom (1094713876+2038431744*k) ∧
      (∃ K, (1094713876+2038431744*k) = 244+288*K ∧ 2^7 ∣ 56+72*K ∧ ¬ 2^8 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨3801089+7077888*k, by omega, by rw [show (2:ℕ)^7 = 128 by norm_num]; omega, by rw [show (2:ℕ)^8 = 256 by norm_num]; omega⟩⟩

theorem helper303_h18_5 (k : ℕ) :
    0 < (8757711028+16307453952*k) ∧ (8757711028+16307453952*k) % 9 = 1 ∧ Bottom (8757711028+16307453952*k) ∧
      (∃ K, (8757711028+16307453952*k) = 244+288*K ∧ 2^3 ∣ 56+72*K ∧ ¬ 2^4 ∣ 56+72*K) :=
  ⟨by omega, by omega, by unfold Bottom; omega,
    ⟨30408718+56623104*k, by omega, by rw [show (2:ℕ)^3 = 8 by norm_num]; omega, by rw [show (2:ℕ)^4 = 16 by norm_num]; omega⟩⟩

end CollatzConjecture.SevenHeightLinks
