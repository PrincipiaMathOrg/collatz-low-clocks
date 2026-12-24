import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314B02SixteenHeights
open ThreeLowPairRank (Q)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev B (k : ℕ) := 658+2304*k
abbrev Need (P : ℕ → Prop) (k : ℕ) := Below old P (B k) → Q P (B k)
def State (P : ℕ → Prop) (h : ℕ) := ∀ k n : ℕ, 0<n → n%2=1 →
  210+729*k=2^h*n → Need P k
abbrev Ray (P : ℕ → Prop) (a d : ℕ) := ∀ t, Need P (a+d*t)
abbrev Banks (P : ℕ → Prop) := Ray P 57310 65536 ∧ Ray P 24542 131072 ∧ Ray P 221150 262144

private theorem split {P : ℕ → Prop} {a d : ℕ} (l : Ray P a (2*d))
    (r : Ray P (a+d) (2*d)) : Ray P a d := by
  intro t
  have base := Nat.mod_add_div t 2
  by_cases e : t%2=0
  · have eqn : t=2*(t/2) := by omega
    rw [show a+d*t=a+(2*d)*(t/2) by
      calc a+d*t = a+d*(2*(t/2)) := congrArg (fun z => a+d*z) eqn
           _ = _ := by ring]
    exact l _
  · have eqn : t=1+2*(t/2) := by omega
    rw [show a+d*t=(a+d)+(2*d)*(t/2) by
      calc a+d*t = a+d*(1+2*(t/2)) := congrArg (fun z => a+d*z) eqn
           _ = _ := by ring]
    exact r _

def Menu (P : ℕ → Prop) := ∀ h, h≤14 ∨ h=17 → State P h

private theorem tail {P : ℕ → Prop} (b : Banks P) : Ray P 221150 262144 := b.2.2

private theorem h17 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 90078 131072 := by

  have leaf : Ray P 90078 262144 := by
    intro t
    apply pay 17 (by decide) (90078+262144*t) (501+1458*t)
    · omega
    · omega
    · change 210+729*(90078+262144*t)=131072*(501+1458*t)
      omega

  exact split (a:=90078) (d:=131072) leaf (tail b)

private theorem h16 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 24542 65536 := by

  have leaf : Ray P 24542 131072 := b.2.1

  exact split (a:=24542) (d:=65536) leaf (h17 pay b)

private theorem h15 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 24542 32768 := by

  have leaf : Ray P 57310 65536 := b.1

  exact split (a:=24542) (d:=32768) (h16 pay b) leaf

private theorem h14 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 8158 16384 := by

  have leaf : Ray P 8158 32768 := by
    intro t
    apply pay 14 (by decide) (8158+32768*t) (363+1458*t)
    · omega
    · omega
    · change 210+729*(8158+32768*t)=16384*(363+1458*t)
      omega

  exact split (a:=8158) (d:=16384) leaf (h15 pay b)

private theorem h13 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 8158 8192 := by

  have leaf : Ray P 16350 16384 := by
    intro t
    apply pay 13 (by decide) (16350+16384*t) (1455+1458*t)
    · omega
    · omega
    · change 210+729*(16350+16384*t)=8192*(1455+1458*t)
      omega

  exact split (a:=8158) (d:=8192) (h14 pay b) leaf

private theorem h12 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 4062 4096 := by

  have leaf : Ray P 4062 8192 := by
    intro t
    apply pay 12 (by decide) (4062+8192*t) (723+1458*t)
    · omega
    · omega
    · change 210+729*(4062+8192*t)=4096*(723+1458*t)
      omega

  exact split (a:=4062) (d:=4096) leaf (h13 pay b)

private theorem h11 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 2014 2048 := by

  have leaf : Ray P 2014 4096 := by
    intro t
    apply pay 11 (by decide) (2014+4096*t) (717+1458*t)
    · omega
    · omega
    · change 210+729*(2014+4096*t)=2048*(717+1458*t)
      omega

  exact split (a:=2014) (d:=2048) leaf (h12 pay b)

private theorem h10 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 990 1024 := by

  have leaf : Ray P 990 2048 := by
    intro t
    apply pay 10 (by decide) (990+2048*t) (705+1458*t)
    · omega
    · omega
    · change 210+729*(990+2048*t)=1024*(705+1458*t)
      omega

  exact split (a:=990) (d:=1024) leaf (h11 pay b)

private theorem h9 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 478 512 := by

  have leaf : Ray P 478 1024 := by
    intro t
    apply pay 9 (by decide) (478+1024*t) (681+1458*t)
    · omega
    · omega
    · change 210+729*(478+1024*t)=512*(681+1458*t)
      omega

  exact split (a:=478) (d:=512) leaf (h10 pay b)

private theorem h8 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 222 256 := by

  have leaf : Ray P 222 512 := by
    intro t
    apply pay 8 (by decide) (222+512*t) (633+1458*t)
    · omega
    · omega
    · change 210+729*(222+512*t)=256*(633+1458*t)
      omega

  exact split (a:=222) (d:=256) leaf (h9 pay b)

private theorem h7 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 94 128 := by

  have leaf : Ray P 94 256 := by
    intro t
    apply pay 7 (by decide) (94+256*t) (537+1458*t)
    · omega
    · omega
    · change 210+729*(94+256*t)=128*(537+1458*t)
      omega

  exact split (a:=94) (d:=128) leaf (h8 pay b)

private theorem h6 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 30 64 := by

  have leaf : Ray P 30 128 := by
    intro t
    apply pay 6 (by decide) (30+128*t) (345+1458*t)
    · omega
    · omega
    · change 210+729*(30+128*t)=64*(345+1458*t)
      omega

  exact split (a:=30) (d:=64) leaf (h7 pay b)

private theorem h5 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 30 32 := by

  have leaf : Ray P 62 64 := by
    intro t
    apply pay 5 (by decide) (62+64*t) (1419+1458*t)
    · omega
    · omega
    · change 210+729*(62+64*t)=32*(1419+1458*t)
      omega

  exact split (a:=30) (d:=32) (h6 pay b) leaf

private theorem h4 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 14 16 := by

  have leaf : Ray P 14 32 := by
    intro t
    apply pay 4 (by decide) (14+32*t) (651+1458*t)
    · omega
    · omega
    · change 210+729*(14+32*t)=16*(651+1458*t)
      omega

  exact split (a:=14) (d:=16) leaf (h5 pay b)

private theorem h3 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 6 8 := by

  have leaf : Ray P 6 16 := by
    intro t
    apply pay 3 (by decide) (6+16*t) (573+1458*t)
    · omega
    · omega
    · change 210+729*(6+16*t)=8*(573+1458*t)
      omega

  exact split (a:=6) (d:=8) leaf (h4 pay b)

private theorem h2 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 2 4 := by

  have leaf : Ray P 2 8 := by
    intro t
    apply pay 2 (by decide) (2+8*t) (417+1458*t)
    · omega
    · omega
    · change 210+729*(2+8*t)=4*(417+1458*t)
      omega

  exact split (a:=2) (d:=4) leaf (h3 pay b)

private theorem h1 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 0 2 := by

  have leaf : Ray P 0 4 := by
    intro t
    apply pay 1 (by decide) (0+4*t) (105+1458*t)
    · omega
    · omega
    · change 210+729*(0+4*t)=2*(105+1458*t)
      omega

  exact split (a:=0) (d:=2) leaf (h2 pay b)

private theorem h0 {P : ℕ → Prop} (pay : Menu P) (b : Banks P) : Ray P 0 1 := by

  have leaf : Ray P 1 2 := by
    intro t
    apply pay 0 (by decide) (1+2*t) (939+1458*t)
    · omega
    · omega
    · change 210+729*(1+2*t)=1*(939+1458*t)
      omega

  exact split (a:=0) (d:=1) (h1 pay b) leaf

theorem coverage {P : ℕ → Prop} (pay : Menu P) (banks : Banks P) (k : ℕ) : Need P k := by
  simpa only [Nat.one_mul,Nat.zero_add] using h0 pay banks k

#print axioms coverage
end CollatzConjecture.Row314B02SixteenHeights
