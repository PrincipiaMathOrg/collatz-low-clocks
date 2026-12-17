import Mathlib

/-! H2 heavy-lock verified core (n-5252bd3054; source records n-7b5f2f04d0).
B=82+576q. Lower lock 2^18 ∣ 112+729q, upper lock 2^27 ∣ 940+6561q.
(1) lock residues, (2) tariff gap 2^576*2^14 < 2^632, (3) the node 4864 gate 7 example
record for every w, (4) decidable checks on the published 32 lower and 43 upper records
[node, gate, parameter intercept, parameter stride]. The header forms of the other
74 records and the Keep gcd tests are payload-blocked and not claimed here. -/
namespace CollatzConjecture.H2HeavyLockCore

theorem lower_lock (q : ℕ) : 2^18 ∣ 112+729*q ↔ q % 262144 = 205328 := by
  rw [show (2:ℕ)^18 = 262144 by norm_num]; omega

theorem upper_lock (q : ℕ) : 2^27 ∣ 940+6561*q ↔ q % 134217728 = 93447124 := by
  rw [show (2:ℕ)^27 = 134217728 by norm_num]; omega

theorem tariff : (2:ℕ)^576*2^14 < 2^632 := by
  rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)

section example_record
variable (w : ℕ)
/-- Parameter, owner and terminal of the lower record [4864,7,886,8192]. -/
def param : ℕ := 886+8192*w
def owner : ℕ := 31780511794+293534171136*w
def terminal : ℕ := 35753075794+330225942528*w

theorem owner_header : owner w = 33529906+35831808*param w := by
  simp only [owner, param]; ring
theorem terminal_header : terminal w = 37721170+40310784*param w := by
  simp only [terminal, param]; ring
theorem slope_ratio : 8*330225942528 = 9*293534171136 := by norm_num
theorem owner_mod : owner w % 2304 = 2098 := by simp only [owner]; omega
theorem terminal_eq : terminal w = 82+576*(62071312+573308928*w) := by
  simp only [terminal]; ring
theorem terminal_lower_lock : 2^18 ∣ 112+729*(62071312+573308928*w) :=
  (lower_lock _).mpr (by omega)
theorem terminal_le : 35753075794 ≤ 2^14*31780511794 ∧ 330225942528 ≤ 2^14*293534171136 ∧
    terminal w ≤ 2^14*owner w := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp only [terminal, owner]; rw [show (2:ℕ)^14 = 16384 by norm_num]; omega
end example_record

/-- The three Floor127 prerequisite source forms lie on 82 mod 288 with stride 0 mod 288. -/
theorem floor127_sources :
    10561291583122 % 288 = 82 ∧ 37572373905408 % 288 = 0 ∧
    88751601368722 % 288 = 82 ∧ 89060441849856 % 288 = 0 ∧
    14301639904362130 % 288 = 82 ∧ 19237055439568896 % 288 = 0 := by decide

def lower : List (ℕ×ℕ×ℕ×ℕ) := [(3246,7,43948,65536),(4236,11,48772,65536),(591,12,31041,65536),(3273,9,20523,65536),(3476,7,106296,196608),(3821,3,58482,65536),(412,3,36843,131072),(646,1,47216,65536),(2734,3,45906,131072),(2589,5,46913,65536),(2887,5,91610,131072),(2864,4,80756,131072),(4778,9,12540,131072),(4009,4,9534,32768),(3760,1,60797,65536),(3842,13,16190,65536),(2643,5,91361,131072),(2179,3,42960,196608),(770,5,36327,65536),(4555,7,174519,196608),(2200,9,43894,131072),(231,8,5160,65536),(216,8,92542,196608),(3921,4,57380,131072),(2995,4,116386,131072),(2640,3,89221,131072),(1457,3,72526,131072),(2796,4,125852,131072),(1462,2,17702,131072),(2831,2,5651,32768),(4864,7,886,8192),(160,3,17280,65536)]

def upper : List (ℕ×ℕ×ℕ×ℕ) := [(3246,7,28438653,33554432),(4236,11,10944269,33554432),(591,12,13547978,33554432),(3273,9,30118068,33554432),(3476,7,17282235,100663296),(3821,3,32987293,33554432),(2021,5,16719036,16777216),(412,3,49891565,67108864),(646,1,17837211,33554432),(2734,3,8612948,67108864),(2589,5,20569594,33554432),(2887,5,26206268,67108864),(2864,4,17214106,67108864),(4778,9,51805806,67108864),(3760,1,21805926,33554432),(2630,1,4199619,16777216),(3842,13,32593089,33554432),(2643,5,53222883,67108864),(2179,3,55142763,100663296),(770,5,1155946,33554432),(4555,7,70576704,100663296),(2200,9,62612600,67108864),(231,8,24324523,33554432),(216,8,13139713,100663296),(3921,4,65080106,67108864),(2995,4,49577892,67108864),(4058,11,9553438,16777216),(2640,3,50514859,67108864),(1457,3,61461584,67108864),(2052,8,2940838,4194304),(2796,4,61740706,67108864),(2803,7,38260153,50331648),(1462,2,23801212,67108864),(3693,2,10969320,16777216),(4545,2,16561725,16777216),(2429,2,5376914,16777216),(2428,2,12833455,16777216),(2427,2,549548,16777216),(2426,2,6141953,16777216),(3692,2,11734358,16777216),(2425,2,7241049,16777216),(3691,2,10538338,16777216),(160,3,30955779,33554432)]

def key (r : ℕ×ℕ×ℕ×ℕ) : ℕ×ℕ := (r.1, r.2.1)
def inUpper (r : ℕ×ℕ×ℕ×ℕ) : Bool := upper.any (fun u => key u == key r)
def inLower (r : ℕ×ℕ×ℕ×ℕ) : Bool := lower.any (fun u => key u == key r)

theorem counts : lower.length = 32 ∧ upper.length = 43 := by decide

theorem overlaps : (lower.filter inUpper).length = 29 := by decide +kernel

theorem stride_ratio : ∀ r ∈ lower, ∀ u ∈ upper, key r = key u → u.2.2.2 = 512*r.2.2.2 := by
  decide +kernel

theorem lower_only : (lower.filter (fun r => !inUpper r)).map key = [(4009,4),(2831,2),(4864,7)] := by
  decide +kernel

theorem upper_only : (upper.filter (fun r => !inLower r)).map key =
    [(2021,5),(2630,1),(4058,11),(2052,8),(2803,7),(3693,2),(4545,2),(2429,2),(2428,2),
     (2427,2),(2426,2),(3692,2),(2425,2),(3691,2)] := by
  decide +kernel

theorem example_listed : ((4864,7,886,8192) : ℕ×ℕ×ℕ×ℕ) ∈ lower := by decide +kernel

#print axioms lower_lock
#print axioms upper_lock
#print axioms terminal_le
#print axioms stride_ratio
end CollatzConjecture.H2HeavyLockCore
