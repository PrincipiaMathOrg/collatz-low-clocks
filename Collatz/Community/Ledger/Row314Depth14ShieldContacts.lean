import Collatz.Community.Ledger.Row314GuardedMergerExcursions

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

namespace CollatzConjecture.Row314Depth14ShieldContacts

open Function Relation
open Row314GuardedMergerExcursions (State Step ScaledOrder scaled_order_path)

private theorem lift_merge {j a b d e : ℕ}
    (join : shortcutStep^[j] a=shortcutStep^[j] b)
    (slope : shortcutSlope j a*d=shortcutSlope j b*e) (v : ℕ) :
    shortcutStep^[j] (a+2^j*(d*v))=shortcutStep^[j] (b+2^j*(e*v)) := by
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,←Nat.mul_assoc,←Nat.mul_assoc,join,slope]

abbrev parent1 (v : ℕ) := 2294728273428562+2437438960041984*v

theorem contacts1 (v : ℕ) :
    shortcutStep^[21] (parent1 v) = 1744526894129492+1853020188851841*v ∧
    shortcutStep^[21] (9*parent1 v-1) = 15700742047165400+16677181699666569*v := by
  constructor
  · rw [show parent1 v = 2294728273428562+2^21*(1162261467*v) by unfold parent1; ring,
      shortcutIterate_add_pow,
      show shortcutStep^[21] 2294728273428562=1744526894129492 by decide +kernel,
      show shortcutSlope 21 2294728273428562=1594323 by decide +kernel]
    ring
  · rw [show 9*parent1 v-1 = 20652554460857057+2^21*(10460353203*v) by unfold parent1; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[21] 20652554460857057=15700742047165400 by decide +kernel,
      show shortcutSlope 21 20652554460857057=1594323 by decide +kernel]
    ring

theorem strict_at_balance1 (v b c : ℕ)
    (path : ReflTransGen Step ⟨2,15700742047165400+16677181699666569*v,1744526894129492+1853020188851841*v⟩ ⟨0,b,c⟩) : b<c := by
  have starts : ScaledOrder ⟨2,15700742047165400+16677181699666569*v,1744526894129492+1853020188851841*v⟩ := by
    change 15700742047165400+16677181699666569*v<3^2*(1744526894129492+1853020188851841*v)
    omega
  simpa only [ScaledOrder,pow_zero,one_mul] using scaled_order_path path starts

theorem merge1 (v : ℕ) :
    shortcutStep^[31] (parent1 (136+1024*v)) =
      shortcutStep^[31] (9*parent1 (136+1024*v)-1) := by
  rw [show parent1 (136+1024*v)=333786426839138386+2^31*(1162261467*v) by unfold parent1; ring,
      show 9*(333786426839138386+2^31*(1162261467*v))-1=3004077841552245473+2^31*(10460353203*v) by omega]
  exact lift_merge (by decide +kernel) (by decide +kernel) v

abbrev parent2 (v : ℕ) := 126768278387294290+184884258895036416*v

theorem contacts2 (v : ℕ) :
    shortcutStep^[32] (parent2 v) = 102914323942373318+150094635296999121*v ∧
    shortcutStep^[32] (9*parent2 v-1) = 11434924882485926+16677181699666569*v := by
  constructor
  · rw [show parent2 v = 126768278387294290+2^32*(43046721*v) by unfold parent2; ring,
      shortcutIterate_add_pow,
      show shortcutStep^[32] 126768278387294290=102914323942373318 by decide +kernel,
      show shortcutSlope 32 126768278387294290=3486784401 by decide +kernel]
    ring
  · rw [show 9*parent2 v-1 = 1140914505485648609+2^32*(387420489*v) by unfold parent2; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[32] 1140914505485648609=11434924882485926 by decide +kernel,
      show shortcutSlope 32 1140914505485648609=43046721 by decide +kernel]
    ring

theorem strict_at_balance2 (v b c : ℕ)
    (path : ReflTransGen Step ⟨2,102914323942373318+150094635296999121*v,11434924882485926+16677181699666569*v⟩ ⟨0,b,c⟩) : b<c := by
  have starts : ScaledOrder ⟨2,102914323942373318+150094635296999121*v,11434924882485926+16677181699666569*v⟩ := by
    change 102914323942373318+150094635296999121*v<3^2*(11434924882485926+16677181699666569*v)
    omega
  simpa only [ScaledOrder,pow_zero,one_mul] using scaled_order_path path starts

theorem merge2 (v : ℕ) :
    shortcutStep^[42] (parent2 (282+1024*v)) =
      shortcutStep^[42] (9*parent2 (282+1024*v)-1) := by
  rw [show parent2 (282+1024*v)=52264129286787563602+2^42*(43046721*v) by unfold parent2; ring,
      show 9*(52264129286787563602+2^42*(43046721*v))-1=470377163581088072417+2^42*(387420489*v) by omega]
  exact lift_merge (by decide +kernel) (by decide +kernel) v

abbrev parent3 (v : ℕ) := 415018688095715410+554652776685109248*v

theorem contacts3 (v : ℕ) :
    shortcutStep^[32] (parent3 v) = 37436080883764790+50031545098999707*v ∧
    shortcutStep^[32] (9*parent3 v-1) = 1010774183861649286+1350851717672992089*v := by
  constructor
  · rw [show parent3 v = 415018688095715410+2^32*(129140163*v) by unfold parent3; ring,
      shortcutIterate_add_pow,
      show shortcutStep^[32] 415018688095715410=37436080883764790 by decide +kernel,
      show shortcutSlope 32 415018688095715410=387420489 by decide +kernel]
    ring
  · rw [show 9*parent3 v-1 = 3735168192861438689+2^32*(1162261467*v) by unfold parent3; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[32] 3735168192861438689=1010774183861649286 by decide +kernel,
      show shortcutSlope 32 3735168192861438689=1162261467 by decide +kernel]
    ring

theorem strict_at_balance3 (v b c : ℕ)
    (path : ReflTransGen Step ⟨3,1010774183861649286+1350851717672992089*v,37436080883764790+50031545098999707*v⟩ ⟨0,b,c⟩) : b<c := by
  have starts : ScaledOrder ⟨3,1010774183861649286+1350851717672992089*v,37436080883764790+50031545098999707*v⟩ := by
    change 1010774183861649286+1350851717672992089*v<3^3*(37436080883764790+50031545098999707*v)
    omega
  simpa only [ScaledOrder,pow_zero,one_mul] using scaled_order_path path starts

theorem merge3 (v : ℕ) :
    shortcutStep^[43] (parent3 (1802+2048*v)) =
      shortcutStep^[43] (9*parent3 (1802+2048*v)-1) := by
  rw [show parent3 (1802+2048*v)=999899322274662580306+2^43*(129140163*v) by unfold parent3; ring,
      show 9*(999899322274662580306+2^43*(129140163*v))-1=8999093900471963222753+2^43*(1162261467*v) by omega]
  exact lift_merge (by decide +kernel) (by decide +kernel) v

abbrev parent4 (v : ℕ) := 45250170305642578+554652776685109248*v

theorem contacts4 (v : ℕ) :
    shortcutStep^[32] (parent4 v) = 4081717484431652+50031545098999707*v ∧
    shortcutStep^[32] (9*parent4 v-1) = 110206372079654560+1350851717672992089*v := by
  constructor
  · rw [show parent4 v = 45250170305642578+2^32*(129140163*v) by unfold parent4; ring,
      shortcutIterate_add_pow,
      show shortcutStep^[32] 45250170305642578=4081717484431652 by decide +kernel,
      show shortcutSlope 32 45250170305642578=387420489 by decide +kernel]
    ring
  · rw [show 9*parent4 v-1 = 407251532750783201+2^32*(1162261467*v) by unfold parent4; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[32] 407251532750783201=110206372079654560 by decide +kernel,
      show shortcutSlope 32 407251532750783201=1162261467 by decide +kernel]
    ring

theorem strict_at_balance4 (v b c : ℕ)
    (path : ReflTransGen Step ⟨3,110206372079654560+1350851717672992089*v,4081717484431652+50031545098999707*v⟩ ⟨0,b,c⟩) : b<c := by
  have starts : ScaledOrder ⟨3,110206372079654560+1350851717672992089*v,4081717484431652+50031545098999707*v⟩ := by
    change 110206372079654560+1350851717672992089*v<3^3*(4081717484431652+50031545098999707*v)
    omega
  simpa only [ScaledOrder,pow_zero,one_mul] using scaled_order_path path starts

theorem merge4 (v : ℕ) :
    shortcutStep^[43] (parent4 (1120+2048*v)) =
      shortcutStep^[43] (9*parent4 (1120+2048*v)-1) := by
  rw [show parent4 (1120+2048*v)=621256360057628000338+2^43*(129140163*v) by unfold parent4; ring,
      show 9*(621256360057628000338+2^43*(129140163*v))-1=5591307240518652003041+2^43*(1162261467*v) by omega]
  exact lift_merge (by decide +kernel) (by decide +kernel) v

abbrev parent5 (v : ℕ) := 3291221746778194+184884258895036416*v

theorem contacts5 (v : ℕ) :
    shortcutStep^[32] (parent5 v) = 296879266049771+16677181699666569*v ∧
    shortcutStep^[32] (9*parent5 v-1) = 8015740183343773+450283905890997363*v := by
  constructor
  · rw [show parent5 v = 3291221746778194+2^32*(43046721*v) by unfold parent5; ring,
      shortcutIterate_add_pow,
      show shortcutStep^[32] 3291221746778194=296879266049771 by decide +kernel,
      show shortcutSlope 32 3291221746778194=387420489 by decide +kernel]
    ring
  · rw [show 9*parent5 v-1 = 29620995721003745+2^32*(387420489*v) by unfold parent5; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[32] 29620995721003745=8015740183343773 by decide +kernel,
      show shortcutSlope 32 29620995721003745=1162261467 by decide +kernel]
    ring

theorem strict_at_balance5 (v b c : ℕ)
    (path : ReflTransGen Step ⟨3,8015740183343773+450283905890997363*v,296879266049771+16677181699666569*v⟩ ⟨0,b,c⟩) : b<c := by
  have starts : ScaledOrder ⟨3,8015740183343773+450283905890997363*v,296879266049771+16677181699666569*v⟩ := by
    change 8015740183343773+450283905890997363*v<3^3*(296879266049771+16677181699666569*v)
    omega
  simpa only [ScaledOrder,pow_zero,one_mul] using scaled_order_path path starts

theorem merge5 (v : ℕ) :
    shortcutStep^[43] (parent5 (849+2048*v)) =
      shortcutStep^[43] (9*parent5 (849+2048*v)-1) := by
  rw [show parent5 (849+2048*v)=156970027023632695378+2^43*(43046721*v) by unfold parent5; ring,
      show 9*(156970027023632695378+2^43*(43046721*v))-1=1412730243212694258401+2^43*(387420489*v) by omega]
  exact lift_merge (by decide +kernel) (by decide +kernel) v

abbrev parent6 (v : ℕ) := 456104078961279058+554652776685109248*v

theorem contacts6 (v : ℕ) :
    shortcutStep^[32] (parent6 v) = 41142121261468472+50031545098999707*v ∧
    shortcutStep^[32] (9*parent6 v-1) = 1110837274059648700+1350851717672992089*v := by
  constructor
  · rw [show parent6 v = 456104078961279058+2^32*(129140163*v) by unfold parent6; ring,
      shortcutIterate_add_pow,
      show shortcutStep^[32] 456104078961279058=41142121261468472 by decide +kernel,
      show shortcutSlope 32 456104078961279058=387420489 by decide +kernel]
    ring
  · rw [show 9*parent6 v-1 = 4104936710651511521+2^32*(1162261467*v) by unfold parent6; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[32] 4104936710651511521=1110837274059648700 by decide +kernel,
      show shortcutSlope 32 4104936710651511521=1162261467 by decide +kernel]
    ring

theorem strict_at_balance6 (v b c : ℕ)
    (path : ReflTransGen Step ⟨3,1110837274059648700+1350851717672992089*v,41142121261468472+50031545098999707*v⟩ ⟨0,b,c⟩) : b<c := by
  have starts : ScaledOrder ⟨3,1110837274059648700+1350851717672992089*v,41142121261468472+50031545098999707*v⟩ := by
    change 1110837274059648700+1350851717672992089*v<3^3*(41142121261468472+50031545098999707*v)
    omega
  simpa only [ScaledOrder,pow_zero,one_mul] using scaled_order_path path starts

theorem merge6 (v : ℕ) :
    shortcutStep^[43] (parent6 (740+2048*v)) =
      shortcutStep^[43] (9*parent6 (740+2048*v)-1) := by
  rw [show parent6 (740+2048*v)=410899158825942122578+2^43*(129140163*v) by unfold parent6; ring,
      show 9*(410899158825942122578+2^43*(129140163*v))-1=3698092429433479103201+2^43*(1162261467*v) by omega]
  exact lift_merge (by decide +kernel) (by decide +kernel) v
#print axioms contacts1
#print axioms strict_at_balance1
#print axioms merge1
#print axioms contacts2
#print axioms strict_at_balance2
#print axioms merge2
#print axioms contacts3
#print axioms strict_at_balance3
#print axioms merge3
#print axioms contacts4
#print axioms strict_at_balance4
#print axioms merge4
#print axioms contacts5
#print axioms strict_at_balance5
#print axioms merge5
#print axioms contacts6
#print axioms strict_at_balance6
#print axioms merge6
end CollatzConjecture.Row314Depth14ShieldContacts
