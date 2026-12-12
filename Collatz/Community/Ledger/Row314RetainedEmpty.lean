import Collatz.Community.Ledger.Row314RetainedBuyer
import Collatz.Community.Ledger.Row314RetainedSourcesA
import Collatz.Community.Ledger.Row314RetainedSourcesB
import Collatz.Community.Ledger.Row314RetainedSourcesC
import Collatz.Community.Ledger.Row314MiddleFloorFive

/-!
Retained emptiness on the 25 Floor Kept classes (`Row314MiddleFloorFive.FloorClass`).
For every `v q` with `FloorClass v q`, the caller is clause-2, `B v q = 36658+82944*t`; its partner
`A_t = 65170+147456*t` is `Foot` and not `Shield`; and `B v q` is not `LowDonors`, not
`SixDonor` and not `FiveDonor`.  So the retained disjunction
`Shield(A_t) ∨ LowDonors(B_t) ∨ SixDonor(B_t) ∨ FiveDonor(B_t)` of note n-0aae403719 is empty
on every one of these classes, with `Foot(A_t)` holding.

`not_shield_i`: no DirectImages ray and no ConditionalInterior.Transition gate meets the partner
progression.  Exactly one `Row314CarrySix.Book` (book, gate) pair meets it, and the resulting
companion-six source lies on a progression shown not `CheapSix` in `Row314RetainedSourcesA/B/C`.
-/

namespace CollatzConjecture.Row314RetainedEmpty
open ThreeHeightSixGateCertificates
open Original54Crossed (B)
open Row314P2ShieldFree (avoids avoids_sound)
open Row314MiddleFloorFive (FloorClass)
set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- Partner-side avoidance: the whole line `65170 mod 147456`, or each of the 25 partners. -/
def aAvoid (a s' : ℕ) : Bool :=
  avoids 65170 147456 a s' || Row314RetainedBuyer.partners.all (fun p => avoids p.1 p.2 a s')

private theorem partners_shape :
    Row314RetainedBuyer.partners.all (fun p => p.1 % 147456 == 65170 && p.2 % 147456 == 0) = true := by
  decide +kernel

theorem aAvoid_sound {a s' : ℕ} (h : aAvoid a s' = true) {c s : ℕ} (mem : (c,s) ∈ Row314RetainedBuyer.partners)
    (k t : ℕ) : c+s*k ≠ a+s'*t := by
  unfold aAvoid at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · have sh := List.all_eq_true.1 partners_shape (c,s) mem
    simp only [Bool.and_eq_true,beq_iff_eq] at sh
    obtain ⟨c',rfl⟩ : ∃ c', c = 65170+147456*c' := ⟨c/147456,by omega⟩
    obtain ⟨s'',rfl⟩ : ∃ s'', s = 147456*s'' := ⟨s/147456,by omega⟩
    have := avoids_sound h (c'+s''*k) t
    intro e
    exact this (by rw [← e]; ring)
  · exact avoids_sound (List.all_eq_true.1 h (c,s) mem) k t

/-- The five (book, gate) pairs of `Row314CarrySix.Book` whose gate meets some partner line. -/
def meeting : List (ℕ × ℕ × ℕ × ℕ) := [(3609010,3359232,14031830674,13060694016),(13184434,10077696,21625767442,16529940864),(2056114,1119744,15176431954,8264970432),(34187698,30233088,6230707858,5509980288),(150115762,90699264,492454744210,297538935552)]

private theorem book_ok {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) :
    gs.all (fun g => aAvoid g.form.constant g.form.slope ||
      meeting.contains (f.constant,f.slope,g.form.constant,g.form.slope)) = true := by
  cases h <;> decide +kernel

private theorem registered_ok {f : Form} {rs : List Row314FootInterior.Receipt}
    (h : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => aAvoid r.gate.form.constant r.gate.form.slope) = true := by
  cases h <;> decide +kernel

private theorem direct_ok : Row314P2ShieldFree.directRays.all (fun p => aAvoid p.1 p.2) = true := by
  decide +kernel

private theorem direct_mem {x : ℕ} (h : Row314RepriceLower.DirectImages x) :
    ∃ a s, (a,s) ∈ Row314P2ShieldFree.directRays ∧ ∃ t, x = a+s*t := by
  cases h <;> exact ⟨_,_,by decide +kernel,_,rfl⟩

theorem not_direct {c s : ℕ} (mem : (c,s) ∈ Row314RetainedBuyer.partners) (k : ℕ) :
    ¬Row314RepriceLower.DirectImages (c+s*k) := by
  intro h
  obtain ⟨a,s',ms,t,e⟩ := direct_mem h
  exact aAvoid_sound (List.all_eq_true.1 direct_ok (a,s') ms) mem k t e

theorem not_transition {c s : ℕ} (mem : (c,s) ∈ Row314RetainedBuyer.partners) (b k : ℕ) :
    ¬Row314ConditionalInterior.Transition b (c+s*k) := by
  rintro ⟨_,f,rs,reg,r,mr,t,_,e⟩
  exact aAvoid_sound (List.all_eq_true.1 (registered_ok reg) r mr) mem k t e

theorem edge_0 {b s : ℕ} (edge : Row314CarrySix.Edge b (3204429187268242+438244169232678912*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 3204429187268242+438244169232678912*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 245348+33554432*s := by
      have e : 13060694016*t = 13060694016*(245348+33554432*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 824184461746+112717121716224*s := by rw [hb]; ring
    exact Row314RetainedSourcesA.source_clean (c:=824184461746) (s:=112717121716224) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 3204429187268242 438244169232678912 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 3204429187268242 438244169232678912 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 3204429187268242 438244169232678912 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 3204429187268242 438244169232678912 492454744210 297538935552 = true) s t hc

theorem not_shield_0 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (3204429187268242+438244169232678912*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_0 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_1 {b s : ℕ} (edge : Row314CarrySix.Edge b (6434424686543257234+11832592569282330624*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 6434424686543257234+11832592569282330624*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 6434424686543257234 11832592569282330624 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 6434424686543257234 11832592569282330624 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 6434424686543257234 11832592569282330624 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 1167776352+2147483648*s := by
      have e : 5509980288*t = 5509980288*(1167776352+2147483648*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 35305485248522674+64925062108545024*s := by rw [hb]; ring
    exact Row314RetainedSourcesA.source_clean (c:=35305485248522674) (s:=64925062108545024) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 6434424686543257234 11832592569282330624 492454744210 297538935552 = true) s t hc

theorem not_shield_1 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (6434424686543257234+11832592569282330624*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_1 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_2 {b s : ℕ} (edge : Row314CarrySix.Edge b (9956987812809686674+35497777707846991872*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 9956987812809686674+35497777707846991872*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 9956987812809686674 35497777707846991872 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 602360763+2147483648*s := by
      have e : 16529940864*t = 16529940864*(602360763+2147483648*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 6070408665026482+21641687369515008*s := by rw [hb]; ring
    exact Row314RetainedSourcesA.source_clean (c:=6070408665026482) (s:=21641687369515008) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 9956987812809686674 35497777707846991872 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 9956987812809686674 35497777707846991872 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 9956987812809686674 35497777707846991872 492454744210 297538935552 = true) s t hc

theorem not_shield_2 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (9956987812809686674+35497777707846991872*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_2 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_3 {b s : ℕ} (edge : Row314CarrySix.Edge b (27686818969127894674+35497777707846991872*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 27686818969127894674+35497777707846991872*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 27686818969127894674 35497777707846991872 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 27686818969127894674 35497777707846991872 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 3349899335+4294967296*s := by
      have e : 8264970432*t = 8264970432*(3349899335+4294967296*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 3751029683026354+4809263859892224*s := by rw [hb]; ring
    exact Row314RetainedSourcesA.source_clean (c:=3751029683026354) (s:=4809263859892224) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 27686818969127894674 35497777707846991872 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 27686818969127894674 35497777707846991872 492454744210 297538935552 = true) s t hc

theorem not_shield_3 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (27686818969127894674+35497777707846991872*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_3 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_4 {b s : ℕ} (edge : Row314CarrySix.Edge b (74358334940858957458+319479999370622926848*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 74358334940858957458+319479999370622926848*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 74358334940858957458 319479999370622926848 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 74358334940858957458 319479999370622926848 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 74358334940858957458 319479999370622926848 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 74358334940858957458 319479999370622926848 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 249911274+1073741824*s := by
      have e : 297538935552*t = 297538935552*(249911274+1073741824*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 22666768767218098+97387593162817536*s := by rw [hb]; ring
    exact Row314RetainedSourcesA.source_clean (c:=22666768767218098) (s:=97387593162817536) (by decide) s (hq ▸ cheap)

theorem not_shield_4 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (74358334940858957458+319479999370622926848*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_4 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_5 {b s : ℕ} (edge : Row314CarrySix.Edge b (172664755739464007314+448762029294263205888*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 172664755739464007314+448762029294263205888*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 13220182290+34359738368*s := by
      have e : 13060694016*t = 13060694016*(13220182290+34359738368*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 44409659398010290+115422332637413376*s := by rw [hb]; ring
    exact Row314RetainedSourcesA.source_clean (c:=44409659398010290) (s:=115422332637413376) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 172664755739464007314 448762029294263205888 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 172664755739464007314 448762029294263205888 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 172664755739464007314 448762029294263205888 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 172664755739464007314 448762029294263205888 492454744210 297538935552 = true) s t hc

theorem not_shield_5 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (172664755739464007314+448762029294263205888*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_5 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_6 {b s : ℕ} (edge : Row314CarrySix.Edge b (10563291565965146816146+12116574790945106558976*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 10563291565965146816146+12116574790945106558976*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 10563291565965146816146 12116574790945106558976 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 10563291565965146816146 12116574790945106558976 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 10563291565965146816146 12116574790945106558976 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 1917119665376+2199023255552*s := by
      have e : 5509980288*t = 5509980288*(1917119665376+2199023255552*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 57960447549877348786+66483263599150104576*s := by rw [hb]; ring
    exact Row314RetainedSourcesA.source_clean (c:=57960447549877348786) (s:=66483263599150104576) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 10563291565965146816146 12116574790945106558976 492454744210 297538935552 = true) s t hc

theorem not_shield_6 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (10563291565965146816146+12116574790945106558976*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_6 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_7 {b s : ℕ} (edge : Row314CarrySix.Edge b (2443720272581487984274+36349724372835319676928*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 2443720272581487984274+36349724372835319676928*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2443720272581487984274 36349724372835319676928 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2443720272581487984274 36349724372835319676928 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 295671992135+4398046511104*s := by
      have e : 8264970432*t = 8264970432*(295671992135+4398046511104*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 331076939163269554+4924686192529637376*s := by rw [hb]; ring
    exact Row314RetainedSourcesA.source_clean (c:=331076939163269554) (s:=4924686192529637376) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2443720272581487984274 36349724372835319676928 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2443720272581487984274 36349724372835319676928 492454744210 297538935552 = true) s t hc

theorem not_shield_7 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (2443720272581487984274+36349724372835319676928*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_7 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_8 {b s : ℕ} (edge : Row314CarrySix.Edge b (10164505981735814004370+36349724372835319676928*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 10164505981735814004370+36349724372835319676928*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 10164505981735814004370 36349724372835319676928 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 614914842427+2199023255552*s := by
      have e : 16529940864*t = 16529940864*(614914842427+2199023255552*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 6196924847880392626+22161087866383368192*s := by rw [hb]; ring
    exact Row314RetainedSourcesA.source_clean (c:=6196924847880392626) (s:=22161087866383368192) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 10164505981735814004370 36349724372835319676928 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 10164505981735814004370 36349724372835319676928 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 10164505981735814004370 36349724372835319676928 492454744210 297538935552 = true) s t hc

theorem not_shield_8 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (10164505981735814004370+36349724372835319676928*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_8 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_9 {b s : ℕ} (edge : Row314CarrySix.Edge b (136884978190461930274450+327147519355517877092352*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 136884978190461930274450+327147519355517877092352*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 136884978190461930274450 327147519355517877092352 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 136884978190461930274450 327147519355517877092352 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 136884978190461930274450 327147519355517877092352 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 136884978190461930274450 327147519355517877092352 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 460057363370+1099511627776*s := by
      have e : 297538935552*t = 297538935552*(460057363370+1099511627776*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 41726864255589675442+99724895398725156864*s := by rw [hb]; ring
    exact Row314RetainedSourcesB.source_clean (c:=41726864255589675442) (s:=99724895398725156864) (by decide) s (hq ▸ cheap)

theorem not_shield_9 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (136884978190461930274450+327147519355517877092352*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_9 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_10 {b s : ℕ} (edge : Row314CarrySix.Edge b (183498906236212952722+224381014647131602944*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 183498906236212952722+224381014647131602944*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 14049705628+17179869184*s := by
      have e : 13060694016*t = 13060694016*(14049705628+17179869184*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 47196220739766706+57711166318706688*s := by rw [hb]; ring
    exact Row314RetainedSourcesB.source_clean (c:=47196220739766706) (s:=57711166318706688) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 183498906236212952722 224381014647131602944 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 183498906236212952722 224381014647131602944 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 183498906236212952722 224381014647131602944 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 183498906236212952722 224381014647131602944 492454744210 297538935552 = true) s t hc

theorem not_shield_10 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (183498906236212952722+224381014647131602944*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_10 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_11 {b s : ℕ} (edge : Row314CarrySix.Edge b (2272028174518026452626+6058287395472553279488*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 2272028174518026452626+6058287395472553279488*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2272028174518026452626 6058287395472553279488 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2272028174518026452626 6058287395472553279488 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2272028174518026452626 6058287395472553279488 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 412347786336+1099511627776*s := by
      have e : 5509980288*t = 5509980288*(412347786336+1099511627776*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 12466546910935673266+33241631799575052288*s := by rw [hb]; ring
    exact Row314RetainedSourcesB.source_clean (c:=12466546910935673266) (s:=33241631799575052288) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2272028174518026452626 6058287395472553279488 492454744210 297538935552 = true) s t hc

theorem not_shield_11 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (2272028174518026452626+6058287395472553279488*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_11 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_12 {b s : ℕ} (edge : Row314CarrySix.Edge b (6269031672079474179730+18174862186417659838464*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 6269031672079474179730+18174862186417659838464*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 6269031672079474179730 18174862186417659838464 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 6269031672079474179730 18174862186417659838464 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 758506243143+2199023255552*s := by
      have e : 8264970432*t = 8264970432*(758506243143+2199023255552*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 849332814723971506+2462343096264818688*s := by rw [hb]; ring
    exact Row314RetainedSourcesB.source_clean (c:=849332814723971506) (s:=2462343096264818688) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 6269031672079474179730 18174862186417659838464 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 6269031672079474179730 18174862186417659838464 492454744210 297538935552 = true) s t hc

theorem not_shield_12 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (6269031672079474179730+18174862186417659838464*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_12 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_13 {b s : ℕ} (edge : Row314CarrySix.Edge b (13989817381233800199826+18174862186417659838464*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 13989817381233800199826+18174862186417659838464*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 13989817381233800199826 18174862186417659838464 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 846331967931+1099511627776*s := by
      have e : 16529940864*t = 16529940864*(846331967931+1099511627776*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 8529076287903551410+11080543933191684096*s := by rw [hb]; ring
    exact Row314RetainedSourcesB.source_clean (c:=8529076287903551410) (s:=11080543933191684096) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 13989817381233800199826 18174862186417659838464 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 13989817381233800199826 18174862186417659838464 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 13989817381233800199826 18174862186417659838464 492454744210 297538935552 = true) s t hc

theorem not_shield_13 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (13989817381233800199826+18174862186417659838464*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_13 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_14 {b s : ℕ} (edge : Row314CarrySix.Edge b (49835978657871617277586+163573759677758938546176*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 49835978657871617277586+163573759677758938546176*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 49835978657871617277586 163573759677758938546176 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 49835978657871617277586 163573759677758938546176 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 49835978657871617277586 163573759677758938546176 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 49835978657871617277586 163573759677758938546176 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 167493973738+549755813888*s := by
      have e : 297538935552*t = 297538935552*(167493973738+549755813888*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 15191580142622044594+49862447699362578432*s := by rw [hb]; ring
    exact Row314RetainedSourcesB.source_clean (c:=15191580142622044594) (s:=49862447699362578432) (by decide) s (hq ▸ cheap)

theorem not_shield_14 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (49835978657871617277586+163573759677758938546176*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_14 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_15 {b s : ℕ} (edge : Row314CarrySix.Edge b (23524471194372210322+28047626830891450368*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 23524471194372210322+28047626830891450368*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 1801165478+2147483648*s := by
      have e : 13060694016*t = 13060694016*(1801165478+2147483648*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 6050532714601906+7213895789838336*s := by rw [hb]; ring
    exact Row314RetainedSourcesB.source_clean (c:=6050532714601906) (s:=7213895789838336) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 23524471194372210322 28047626830891450368 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 23524471194372210322 28047626830891450368 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 23524471194372210322 28047626830891450368 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 23524471194372210322 28047626830891450368 492454744210 297538935552 = true) s t hc

theorem not_shield_15 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (23524471194372210322+28047626830891450368*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_15 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_16 {b s : ℕ} (edge : Row314CarrySix.Edge b (541386636946264489618+757285924434069159936*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 541386636946264489618+757285924434069159936*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 541386636946264489618 757285924434069159936 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 541386636946264489618 757285924434069159936 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 541386636946264489618 757285924434069159936 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 98255639520+137438953472*s := by
      have e : 5509980288*t = 5509980288*(98255639520+137438953472*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 2970571396138625458+4155203974946881536*s := by rw [hb]; ring
    exact Row314RetainedSourcesB.source_clean (c:=2970571396138625458) (s:=4155203974946881536) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 541386636946264489618 757285924434069159936 492454744210 297538935552 = true) s t hc

theorem not_shield_16 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (541386636946264489618+757285924434069159936*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_16 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_17 {b s : ℕ} (edge : Row314CarrySix.Edge b (899886977151000837778+2271857773302207479808*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 899886977151000837778+2271857773302207479808*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 899886977151000837778 2271857773302207479808 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 54439818299+137438953472*s := by
      have e : 16529940864*t = 16529940864*(54439818299+137438953472*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 548627939125743538+1385067991648960512*s := by rw [hb]; ring
    exact Row314RetainedSourcesC.source_clean (c:=548627939125743538) (s:=1385067991648960512) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 899886977151000837778 2271857773302207479808 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 899886977151000837778 2271857773302207479808 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 899886977151000837778 2271857773302207479808 492454744210 297538935552 = true) s t hc

theorem not_shield_17 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (899886977151000837778+2271857773302207479808*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_17 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_18 {b s : ℕ} (edge : Row314CarrySix.Edge b (2266532361205504736914+2271857773302207479808*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 2266532361205504736914+2271857773302207479808*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2266532361205504736914 2271857773302207479808 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2266532361205504736914 2271857773302207479808 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 274233571655+274877906944*s := by
      have e : 8264970432*t = 8264970432*(274233571655+274877906944*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 307071396461312434+307792887033102336*s := by rw [hb]; ring
    exact Row314RetainedSourcesC.source_clean (c:=307071396461312434) (s:=307792887033102336) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2266532361205504736914 2271857773302207479808 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 2266532361205504736914 2271857773302207479808 492454744210 297538935552 = true) s t hc

theorem not_shield_18 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (2266532361205504736914+2271857773302207479808*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_18 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_19 {b s : ℕ} (edge : Row314CarrySix.Edge b (14027470520766743117458+20446719959719867318272*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 14027470520766743117458+20446719959719867318272*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 14027470520766743117458 20446719959719867318272 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 14027470520766743117458 20446719959719867318272 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 14027470520766743117458 20446719959719867318272 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 14027470520766743117458 20446719959719867318272 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 47144991274+68719476736*s := by
      have e : 297538935552*t = 297538935552*(47144991274+68719476736*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 4276016009988338098+6232805962420322304*s := by rw [hb]; ring
    exact Row314RetainedSourcesC.source_clean (c:=4276016009988338098) (s:=6232805962420322304) (by decide) s (hq ▸ cheap)

theorem not_shield_19 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (14027470520766743117458+20446719959719867318272*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_19 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_20 {b s : ℕ} (edge : Row314CarrySix.Edge b (49301883724645187218+112190507323565801472*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 49301883724645187218+112190507323565801472*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 3774828784+8589934592*s := by
      have e : 13060694016*t = 13060694016*(3774828784+8589934592*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 12680525649342898+28855583159353344*s := by rw [hb]; ring
    exact Row314RetainedSourcesC.source_clean (c:=12680525649342898) (s:=28855583159353344) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 49301883724645187218 112190507323565801472 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 49301883724645187218 112190507323565801472 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 49301883724645187218 112190507323565801472 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 49301883724645187218 112190507323565801472 492454744210 297538935552 = true) s t hc

theorem not_shield_20 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (49301883724645187218+112190507323565801472*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_20 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_21 {b s : ℕ} (edge : Row314CarrySix.Edge b (1464688108065063878290+3029143697736276639744*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 1464688108065063878290+3029143697736276639744*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 1464688108065063878290 3029143697736276639744 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 1464688108065063878290 3029143697736276639744 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 1464688108065063878290 3029143697736276639744 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 265824564064+549755813888*s := by
      have e : 5509980288*t = 5509980288*(265824564064+549755813888*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 8036697437942737330+16620815899787526144*s := by rw [hb]; ring
    exact Row314RetainedSourcesC.source_clean (c:=8036697437942737330) (s:=16620815899787526144) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 1464688108065063878290 3029143697736276639744 492454744210 297538935552 = true) s t hc

theorem not_shield_21 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (1464688108065063878290+3029143697736276639744*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_21 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_22 {b s : ℕ} (edge : Row314CarrySix.Edge b (7124189919308284346002+9087431093208829919232*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 7124189919308284346002+9087431093208829919232*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 7124189919308284346002 9087431093208829919232 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 430987017915+549755813888*s := by
      have e : 16529940864*t = 16529940864*(430987017915+549755813888*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 4343356146507108274+5540271966595842048*s := by rw [hb]; ring
    exact Row314RetainedSourcesC.source_clean (c:=4343356146507108274) (s:=5540271966595842048) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 7124189919308284346002 9087431093208829919232 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 7124189919308284346002 9087431093208829919232 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 7124189919308284346002 9087431093208829919232 492454744210 297538935552 = true) s t hc

theorem not_shield_22 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (7124189919308284346002+9087431093208829919232*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_22 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_23 {b s : ℕ} (edge : Row314CarrySix.Edge b (8490835303362788245138+9087431093208829919232*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 8490835303362788245138+9087431093208829919232*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 8490835303362788245138 9087431093208829919232 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 8490835303362788245138 9087431093208829919232 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 1027327970887+1099511627776*s := by
      have e : 8264970432*t = 8264970432*(1027327970887+1099511627776*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 1150344331434949042+1231171548132409344*s := by rw [hb]; ring
    exact Row314RetainedSourcesC.source_clean (c:=1150344331434949042) (s:=1231171548132409344) (by decide) s (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 8490835303362788245138 9087431093208829919232 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 8490835303362788245138 9087431093208829919232 492454744210 297538935552 = true) s t hc

theorem not_shield_23 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (8490835303362788245138+9087431093208829919232*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_23 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

theorem edge_24 {b s : ℕ} (edge : Row314CarrySix.Edge b (70232644475572591181458+81786879838879469273088*s)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.or_eq_true] at ok
  rcases ok with av | sp
  · exact aAvoid_sound av (by decide) s t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := by
    first
    | exact List.mem_of_elem_eq_true sp
    | simpa using sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 70232644475572591181458+81786879838879469273088*s = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 70232644475572591181458 81786879838879469273088 14031830674 13060694016 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 70232644475572591181458 81786879838879469273088 21625767442 16529940864 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 70232644475572591181458 81786879838879469273088 15176431954 8264970432 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    exact avoids_sound (by decide +kernel : avoids 70232644475572591181458 81786879838879469273088 6230707858 5509980288 = true) s t hc
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have ht : t = 236045223274+274877906944*s := by
      have e : 297538935552*t = 297538935552*(236045223274+274877906944*s) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    subst ht
    have hq : b = 21409128021817586098+24931223849681289216*s := by rw [hb]; ring
    exact Row314RetainedSourcesC.source_clean (c:=21409128021817586098) (s:=24931223849681289216) (by decide) s (hq ▸ cheap)

theorem not_shield_24 (s : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (70232644475572591181458+81786879838879469273088*s) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct (by decide) s dir
    · exact edge_24 edge cheap
  | next _ step => exact not_transition (by decide) _ s step

private theorem pack {v : Fin 36} {q : ℕ} (s : ℕ) {B0 B1 A0 A1 : ℕ} (hB : B v q = B0+B1*s)
    (foot : Row314FootRank.Foot (A0+A1*s))
    (shield : ¬Row314TwoFamilyIndependentFootprints.Shield (A0+A1*s))
    (low : ¬Row314LocalizedFootprints.LowDonors (B0+B1*s))
    (six : ¬Row314MiddleFootprints.SixDonor (B0+B1*s))
    (five : ¬Row314MiddleOwnOne.FiveDonor (B0+B1*s))
    (t0 ts : ℕ) (hb : B0+B1*s = 36658+82944*(t0+ts*s)) (ha : A0+A1*s = 65170+147456*(t0+ts*s)) :
    ∃ t, B v q = 36658+82944*t ∧ Row314FootRank.Foot (65170+147456*t) ∧
      ¬Row314TwoFamilyIndependentFootprints.Shield (65170+147456*t) ∧
      ¬Row314LocalizedFootprints.LowDonors (B v q) ∧ ¬Row314MiddleFootprints.SixDonor (B v q) ∧
      ¬Row314MiddleOwnOne.FiveDonor (B v q) := by
  refine ⟨t0+ts*s,by rw [hB,hb],?_,?_,?_,?_,?_⟩
  · rw [← ha]; exact foot
  · rw [← ha]; exact shield
  · rw [hB]; exact low
  · rw [hB]; exact six
  · rw [hB]; exact five

/-- Retained is empty on every Floor Kept class, and the partner is `Foot`. -/
theorem retained_empty (v : Fin 36) (q : ℕ) (h : FloorClass v q) :
    ∃ t, B v q = 36658+82944*t ∧ Row314FootRank.Foot (65170+147456*t) ∧
      ¬Row314TwoFamilyIndependentFootprints.Shield (65170+147456*t) ∧
      ¬Row314LocalizedFootprints.LowDonors (B v q) ∧ ¬Row314MiddleFootprints.SixDonor (B v q) ∧
      ¬Row314MiddleOwnOne.FiveDonor (B v q) := by
  rcases h with ⟨rfl,c⟩|⟨rfl,c⟩|⟨rfl,c⟩|⟨rfl,c⟩|⟨rfl,c⟩
  · rcases c with c|c|c|c|c
    · obtain ⟨s,rfl⟩ : ∃ s, q = 11657+1594323*s := ⟨q/1594323,by omega⟩
      have hB : B 18 (11657+1594323*s) = 1802491417838386+246512345193381888*s := by
        show (Original54Crossed.cell 18).b+(Original54Crossed.cell 18).bs*(11657+1594323*s) = _
        rw [show (Original54Crossed.cell 18).b = 99802137394 from rfl,show (Original54Crossed.cell 18).bs = 154618822656 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=3204429187268242) (a1:=438244169232678912) (by decide) _) (not_shield_0 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 21731426237 2972033482752 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 23408300+43046721*s := ⟨q/43046721,by omega⟩
      have hB : B 18 (23408300+43046721*s) = 3619363886180582194+6655833320221310976*s := by
        show (Original54Crossed.cell 18).b+(Original54Crossed.cell 18).bs*(23408300+43046721*s) = _
        rw [show (Original54Crossed.cell 18).b = 99802137394 from rfl,show (Original54Crossed.cell 18).bs = 154618822656 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=6434424686543257234) (a1:=11832592569282330624) (by decide) _) (not_shield_1 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 43636235124669 80244904034304 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 36223310+129140163*s := ⟨q/129140163,by omega⟩
      have hB : B 18 (36223310+129140163*s) = 5600805644705448754+19967499960663932928*s := by
        show (Original54Crossed.cell 18).b+(Original54Crossed.cell 18).bs*(36223310+129140163*s) = _
        rw [show (Original54Crossed.cell 18).b = 99802137394 from rfl,show (Original54Crossed.cell 18).bs = 154618822656 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=9956987812809686674) (a1:=35497777707846991872) (by decide) _) (not_shield_2 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 67525145214909 240734712102912 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 100724060+129140163*s := ⟨q/129140163,by omega⟩
      have hB : B 18 (100724060+129140163*s) = 15573835670134440754+19967499960663932928*s := by
        show (Original54Crossed.cell 18).b+(Original54Crossed.cell 18).bs*(100724060+129140163*s) = _
        rw [show (Original54Crossed.cell 18).b = 99802137394 from rfl,show (Original54Crossed.cell 18).bs = 154618822656 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=27686818969127894674) (a1:=35497777707846991872) (by decide) _) (not_shield_3 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 187763257982909 240734712102912 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 270514046+1162261467*s := ⟨q/1162261467,by omega⟩
      have hB : B 18 (270514046+1162261467*s) = 41826563404233163570+179707499645975396352*s := by
        show (Original54Crossed.cell 18).b+(Original54Crossed.cell 18).bs*(270514046+1162261467*s) = _
        rw [show (Original54Crossed.cell 18).b = 99802137394 from rfl,show (Original54Crossed.cell 18).bs = 154618822656 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=74358334940858957458) (a1:=319479999370622926848) (by decide) _) (not_shield_4 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 504274732400573 2166612408926208 (by ring) (by ring)
  · rcases c with c|c|c|c|c
    · obtain ⟨s,rfl⟩ : ∃ s, q = 613428+1594323*s := ⟨q/1594323,by omega⟩
      have hB : B 20 (613428+1594323*s) = 97123925103448504114+252428641478023053312*s := by
        show (Original54Crossed.cell 20).b+(Original54Crossed.cell 20).bs*(613428+1594323*s) = _
        rw [show (Original54Crossed.cell 20).b = 69595762341682 from rfl,show (Original54Crossed.cell 20).bs = 158329674399744 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=172664755739464007314) (a1:=448762029294263205888) (by decide) _) (not_shield_5 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 1170957816158474 3043362286338048 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 37528350+43046721*s := ⟨q/43046721,by omega⟩
      have hB : B 20 (37528350+43046721*s) = 5941851505855395084082+6815573319906622439424*s := by
        show (Original54Crossed.cell 20).b+(Original54Crossed.cell 20).bs*(37528350+43046721*s) = _
        rw [show (Original54Crossed.cell 20).b = 69595762341682 from rfl,show (Original54Crossed.cell 20).bs = 158329674399744 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=10563291565965146816146) (a1:=12116574790945106558976) (by decide) _) (not_shield_6 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 71636905693665546 82170781731127296 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 8681838+129140163*s := ⟨q/129140163,by omega⟩
      have hB : B 20 (8681838+129140163*s) = 1374592653327086991154+20446719959719867318272*s := by
        show (Original54Crossed.cell 20).b+(Original54Crossed.cell 20).bs*(8681838+129140163*s) = _
        rw [show (Original54Crossed.cell 20).b = 69595762341682 from rfl,show (Original54Crossed.cell 20).bs = 158329674399744 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=2443720272581487984274) (a1:=36349724372835319676928) (by decide) _) (not_shield_7 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 16572538740922634 246512345193381888 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 36111579+129140163*s := ⟨q/129140163,by omega⟩
      have hB : B 20 (36111579+129140163*s) = 5717534614726395377458+20446719959719867318272*s := by
        show (Original54Crossed.cell 20).b+(Original54Crossed.cell 20).bs*(36111579+129140163*s) = _
        rw [show (Original54Crossed.cell 20).b = 69595762341682 from rfl,show (Original54Crossed.cell 20).bs = 158329674399744 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=10164505981735814004370) (a1:=36349724372835319676928) (by decide) _) (not_shield_8 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 68932467866589450 246512345193381888 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 486313134+1162261467*s := ⟨q/1162261467,by omega⟩
      have hB : B 20 (486313134+1162261467*s) = 76997800232134835779378+184020479637478805864448*s := by
        show (Original54Crossed.cell 20).b+(Original54Crossed.cell 20).bs*(486313134+1162261467*s) = _
        rw [show (Original54Crossed.cell 20).b = 69595762341682 from rfl,show (Original54Crossed.cell 20).bs = 158329674399744 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=136884978190461930274450) (a1:=327147519355517877092352) (by decide) _) (not_shield_9 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 928310670236965130 2218611106740436992 (by ring) (by ring)
  · rcases c with c|c|c|c|c
    · obtain ⟨s,rfl⟩ : ∃ s, q = 1303838+1594323*s := ⟨q/1594323,by omega⟩
      have hB : B 28 (1303838+1594323*s) = 103218134757869785906+126214320739011526656*s := by
        show (Original54Crossed.cell 28).b+(Original54Crossed.cell 28).bs*(1303838+1594323*s) = _
        rw [show (Original54Crossed.cell 28).b = 11752863077170 from rfl,show (Original54Crossed.cell 28).bs = 79164837199872 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=183498906236212952722) (a1:=224381014647131602944) (by decide) _) (not_shield_10 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 1244431601536817 1521681143169024 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 16143731+43046721*s := ⟨q/43046721,by omega⟩
      have hB : B 28 (16143731+43046721*s) = 1278015848166389879602+3407786659953311219712*s := by
        show (Original54Crossed.cell 28).b+(Original54Crossed.cell 28).bs*(16143731+43046721*s) = _
        rw [show (Original54Crossed.cell 28).b = 11752863077170 from rfl,show (Original54Crossed.cell 28).bs = 79164837199872 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=2272028174518026452626) (a1:=6058287395472553279488) (by decide) _) (not_shield_11 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 15408177181790001 41085390865563648 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 44544149+129140163*s := ⟨q/129140163,by omega⟩
      have hB : B 28 (44544149+129140163*s) = 3526330315544704226098+10223359979859933659136*s := by
        show (Original54Crossed.cell 28).b+(Original54Crossed.cell 28).bs*(44544149+129140163*s) = _
        rw [show (Original54Crossed.cell 28).b = 11752863077170 from rfl,show (Original54Crossed.cell 28).bs = 79164837199872 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=6269031672079474179730) (a1:=18174862186417659838464) (by decide) _) (not_shield_12 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 42514591960174385 123256172596690944 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 99403631+129140163*s := ⟨q/129140163,by omega⟩
      have hB : B 28 (99403631+129140163*s) = 7869272276944012612402+10223359979859933659136*s := by
        show (Original54Crossed.cell 28).b+(Original54Crossed.cell 28).bs*(99403631+129140163*s) = _
        rw [show (Original54Crossed.cell 28).b = 11752863077170 from rfl,show (Original54Crossed.cell 28).bs = 79164837199872 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=13989817381233800199826) (a1:=18174862186417659838464) (by decide) _) (not_shield_13 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 94874521085841201 123256172596690944 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 354105926+1162261467*s := ⟨q/1162261467,by omega⟩
      have hB : B 28 (354105926+1162261467*s) = 28032737995052784718642+92010239818739402932224*s := by
        show (Original54Crossed.cell 28).b+(Original54Crossed.cell 28).bs*(354105926+1162261467*s) = _
        rw [show (Original54Crossed.cell 28).b = 11752863077170 from rfl,show (Original54Crossed.cell 28).bs = 79164837199872 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=49835978657871617277586) (a1:=163573759677758938546176) (by decide) _) (not_shield_14 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 337971860472762161 1109305553370218496 (by ring) (by ring)
  · rcases c with c|c|c|c|c
    · obtain ⟨s,rfl⟩ : ∃ s, q = 1337211+1594323*s := ⟨q/1594323,by omega⟩
      have hB : B 31 (1337211+1594323*s) = 13232515046834368306+15776790092376440832*s := by
        show (Original54Crossed.cell 31).b+(Original54Crossed.cell 31).bs*(1337211+1594323*s) = _
        rw [show (Original54Crossed.cell 31).b = 3657224613682 from rfl,show (Original54Crossed.cell 31).bs = 9895604649984 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=23524471194372210322) (a1:=28047626830891450368) (by decide) _) (not_shield_15 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 159535530560792 190210142896128 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 30774267+43046721*s := ⟨q/43046721,by omega⟩
      have hB : B 31 (30774267+43046721*s) = 304529983282273775410+425973332494163902464*s := by
        show (Original54Crossed.cell 31).b+(Original54Crossed.cell 31).bs*(30774267+43046721*s) = _
        rw [show (Original54Crossed.cell 31).b = 3657224613682 from rfl,show (Original54Crossed.cell 31).bs = 9895604649984 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=541386636946264489618) (a1:=757285924434069159936) (by decide) _) (not_shield_16 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 3671513108630808 5135673858195456 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 51152652+129140163*s := ⟨q/129140163,by omega⟩
      have hB : B 31 (51152652+129140163*s) = 506186424647437971250+1277919997482491707392*s := by
        show (Original54Crossed.cell 31).b+(Original54Crossed.cell 31).bs*(51152652+129140163*s) = _
        rw [show (Original54Crossed.cell 31).b = 3657224613682 from rfl,show (Original54Crossed.cell 31).bs = 9895604649984 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=899886977151000837778) (a1:=2271857773302207479808) (by decide) _) (not_shield_17 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 6102749139750168 15407021574586368 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 128837448+129140163*s := ⟨q/129140163,by omega⟩
      have hB : B 31 (128837448+129140163*s) = 1274924453178096414514+1277919997482491707392*s := by
        show (Original54Crossed.cell 31).b+(Original54Crossed.cell 31).bs*(128837448+129140163*s) = _
        rw [show (Original54Crossed.cell 31).b = 3657224613682 from rfl,show (Original54Crossed.cell 31).bs = 9895604649984 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=2266532361205504736914) (a1:=2271857773302207479808) (by decide) _) (not_shield_18 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 15370906312428824 15407021574586368 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 797369382+1162261467*s := ⟨q/1162261467,by omega⟩
      have hB : B 31 (797369382+1162261467*s) = 7890452167931293003570+11501279977342425366528*s := by
        show (Original54Crossed.cell 31).b+(Original54Crossed.cell 31).bs*(797369382+1162261467*s) = _
        rw [show (Original54Crossed.cell 31).b = 3657224613682 from rfl,show (Original54Crossed.cell 31).bs = 9895604649984 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=14027470520766743117458) (a1:=20446719959719867318272) (by decide) _) (not_shield_19 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 95129872780807448 138663194171277312 (by ring) (by ring)
  · rcases c with c|c|c|c|c
    · obtain ⟨s,rfl⟩ : ∃ s, q = 700621+1594323*s := ⟨q/1594323,by omega⟩
      have hB : B 34 (700621+1594323*s) = 27732309595112917810+63107160369505763328*s := by
        show (Original54Crossed.cell 34).b+(Original54Crossed.cell 34).bs*(700621+1594323*s) = _
        rw [show (Original54Crossed.cell 34).b = 35893207157554 from rfl,show (Original54Crossed.cell 34).bs = 39582418599936 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=49301883724645187218) (a1:=112190507323565801472) (by decide) _) (not_shield_20 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 334349797394783 760840571584512 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 20814469+43046721*s := ⟨q/43046721,by omega⟩
      have hB : B 34 (20814469+43046721*s) = 823887060786598431538+1703893329976655609856*s := by
        show (Original54Crossed.cell 34).b+(Original54Crossed.cell 34).bs*(20814469+43046721*s) = _
        rw [show (Original54Crossed.cell 34).b = 35893207157554 from rfl,show (Original54Crossed.cell 34).bs = 39582418599936 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=1464688108065063878290) (a1:=3029143697736276639744) (by decide) _) (not_shield_21 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 9933051948140895 20542695432781824 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 101240827+129140163*s := ⟨q/129140163,by omega⟩
      have hB : B 34 (101240827+129140163*s) = 4007356829610909944626+5111679989929966829568*s := by
        show (Original54Crossed.cell 34).b+(Original54Crossed.cell 34).bs*(101240827+129140163*s) = _
        rw [show (Original54Crossed.cell 34).b = 35893207157554 from rfl,show (Original54Crossed.cell 34).bs = 39582418599936 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=7124189919308284346002) (a1:=9087431093208829919232) (by decide) _) (not_shield_22 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 48314004986628447 61628086298345472 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 120662026+129140163*s := ⟨q/129140163,by omega⟩
      have hB : B 34 (120662026+129140163*s) = 4776094858141568387890+5111679989929966829568*s := by
        show (Original54Crossed.cell 34).b+(Original54Crossed.cell 34).bs*(120662026+129140163*s) = _
        rw [show (Original54Crossed.cell 34).b = 35893207157554 from rfl,show (Original54Crossed.cell 34).bs = 39582418599936 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=8490835303362788245138) (a1:=9087431093208829919232) (by decide) _) (not_shield_23 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 57582162159307103 61628086298345472 (by ring) (by ring)
    · obtain ⟨s,rfl⟩ : ∃ s, q = 998065906+1162261467*s := ⟨q/1162261467,by omega⟩
      have hB : B 34 (998065906+1162261467*s) = 39505862517509582539570+46005119909369701466112*s := by
        show (Original54Crossed.cell 34).b+(Original54Crossed.cell 34).bs*(998065906+1162261467*s) = _
        rw [show (Original54Crossed.cell 34).b = 35893207157554 from rfl,show (Original54Crossed.cell 34).bs = 39582418599936 from rfl]
        ring
      exact pack s hB (Row314RetainedBuyer.foot (a0:=70232644475572591181458) (a1:=81786879838879469273088) (by decide) _) (not_shield_24 _)
        (Row314RetainedBuyer.not_low (by decide) _) (Row314RetainedBuyer.not_six (by decide) _)
        (Row314RetainedBuyer.not_five (by decide) _) 476295603268585823 554652776685109248 (by ring) (by ring)

#print axioms retained_empty
end CollatzConjecture.Row314RetainedEmpty
