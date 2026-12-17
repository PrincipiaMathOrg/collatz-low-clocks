-- Helper opt shard (sample), part think-c0e610304b44. UNTESTED against landed
-- modules (no local copy); generic bodies compile in abstract.lean (mirror).
-- 40 sample opts, all 5 occurring combos of the 7,851 needed opts:
-- legacy/ticket 14, wide/ticket 14, legacy/siximages 5,
-- legacy/edge-cheapsix 4, direct-alone 3 (no wide/siximages,
-- wide/edge-cheapsix, or seed:direct occurs). Per opt: A = D0 + Ds*r,
-- B = Ds*m, conclusion Shield (A + B*j) on subclass k = r + m*j.
-- Imports: landed-comp's 6 corrected imports + defining modules for
-- WideSix.Chosen/Needed/book<i> (Row314WideSixData), DirectImages
-- (Row314RepriceLower), SixImages (Row314TwoFamilyLower), Seed/Shield
-- (Row314RebookedFootprints), CarrySixShield.direct (Row314CarrySixShield),
-- replace* lists (Row314IndependentOwnOne). Namespace stem is a placeholder.
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314RebookCompSixCore
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks
import Collatz.Community.Ledger.Row314JointOwnOne
import Collatz.Community.Ledger.Row314IndependentOwnOne
import Collatz.Community.Ledger.Row314WideSixData
import Collatz.Community.Ledger.Row314RepriceLower
import Collatz.Community.Ledger.Row314TwoFamilyLower
import Collatz.Community.Ledger.Row314RebookedFootprints
import Collatz.Community.Ledger.Row314CarrySixShield
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314OptShardSample
set_option exponentiation.threshold 2048
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

/-- Affine subclass value from exact-division data. -/
theorem affine_eq {A B c m α β : Nat} (hA : A = c + m * α) (hB : B = m * β) (j : Nat) :
    A + B * j = c + m * (α + β * j) := by
  rw [hA, hB, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem affine_src_eq {fc fs tc ts α β γ δ : Nat}
    (h0 : fc + fs * α = tc + ts * γ) (h1 : fs * β = ts * δ) (j : Nat) :
    fc + fs * (α + β * j) = tc + ts * (γ + δ * j) := by
  have h := congrArg (· * j) h1
  have e1 : fc + fs * (α + β * j) = (fc + fs * α) + (fs * β) * j := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have e2 : tc + ts * (γ + δ * j) = (tc + ts * γ) + (ts * δ) * j := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [e1, e2, h0, h]

theorem mod576_affine {A B : Nat} (hA : A % 576 = 82) (hB : B % 576 = 0) (j : Nat) :
    (A + B * j) % 576 = 82 := by
  have h : (B * j) % 576 = 0 := by rw [Nat.mul_mod, hB]; simp
  omega

theorem mod946_src {fc fs α β : Nat}
    (h0 : (fc + fs * α) % 4608 = 946) (h1 : (fs * β) % 4608 = 0) (j : Nat) :
    (fc + fs * (α + β * j)) % 4608 = 946 := by
  have e1 : fc + fs * (α + β * j) = (fc + fs * α) + (fs * β) * j := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have h : ((fs * β) * j) % 4608 = 0 := by rw [Nat.mul_mod, h1]; simp
  omega

theorem cong_affine {A B c m α β : Nat} (hA : A = c + m * α) (hB : B = m * β) (j : Nat) :
    (A + B * j) % m = c % m := by
  rw [affine_eq hA hB j]; exact Nat.add_mul_mod_self_left c m (α + β * j)

/-- Edge from a CarrySix gate: src j = fc + fs * (α + β * j). -/
theorem edge_of_gate {Gl : List ThreeHeightSixGateCertificates.Gate}
    {g : ThreeHeightSixGateCertificates.Gate} {gc gs fc fs A B : Nat} (α β : Nat)
    (hBook : Row314CarrySix.Book ⟨fc, fs⟩ Gl) (hg : g ∈ Gl) (hform : g.form = ⟨gc, gs⟩)
    (hA : A = gc + gs * α) (hB : B = gs * β) :
    ∀ j, Row314CarrySix.Edge (fc + fs * (α + β * j)) (A + B * j) :=
  fun j => ⟨⟨fc, fs⟩, Gl, hBook, g, hg, α + β * j, rfl,
    by rw [hform]; exact affine_eq hA hB j⟩

/-- Legacy seed (seed gate may differ from the edge gate). -/
theorem seed_legacy {Gl : List ThreeHeightSixGateCertificates.Gate}
    {g : ThreeHeightSixGateCertificates.Gate} {lc ls A B : Nat} (α β : Nat)
    (hComp : Row314FootRank.CompanionBook Gl)
    (hSeeds : Row314RebookCompSix.seeds Gl ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28)
    (hg : g ∈ Gl) (hform : g.form = ⟨lc, ls⟩)
    (hA : A = lc + ls * α) (hB : B = ls * β)
    (h576 : A % 576 = 82) (h576s : B % 576 = 0) :
    ∀ j, Row314RebookedFootprints.Seed (A + B * j) :=
  fun j => Or.inl ⟨mod576_affine h576 h576s j, Gl, hComp, hSeeds, g, hg,
    by rw [hform]; exact cong_affine hA hB j⟩

/-- Wide seed: Needed = residue + Foot congruence + wide gate value. -/
theorem seed_wide {Wl Fl : List ThreeHeightSixGateCertificates.Gate}
    {w f : ThreeHeightSixGateCertificates.Gate} {wc wm gc gs A B : Nat}
    (αw βw αf βf : Nat)
    (hChosen : Row314WideSix.Chosen Wl) (hw : w ∈ Wl) (hwform : w.form = ⟨wc, wm⟩)
    (hComp : Row314FootRank.CompanionBook Fl) (hf : f ∈ Fl) (hfform : f.form = ⟨gc, gs⟩)
    (hAw : A = wc + wm * αw) (hBw : B = wm * βw)
    (hAf : A = gc + gs * αf) (hBf : B = gs * βf)
    (h576 : A % 576 = 82) (h576s : B % 576 = 0) :
    ∀ j, Row314RebookedFootprints.Seed (A + B * j) :=
  fun j => Or.inr (Or.inl ⟨mod576_affine h576 h576s j,
    ⟨Fl, hComp, f, hf, by rw [hfform]; exact cong_affine hAf hBf j⟩,
    Wl, hChosen, w, hw, αw + βw * j, by rw [hwform]; exact affine_eq hAw hBw j⟩)

/-- DirectImages on a subclass from one ray constructor. -/
theorem direct_of_ray {c m A B : Nat} (t0 δ : Nat)
    (hray : ∀ t, Row314RepriceLower.DirectImages (c + m * t))
    (hA : A = c + m * t0) (hB : B = m * δ) :
    ∀ j, Row314RepriceLower.DirectImages (A + B * j) :=
  fun j => by rw [affine_eq hA hB j]; exact hray (t0 + δ * j)

/-- Direct seed (does not occur as seed+edge in the 7,851; included for
    completeness of the Seed disjunction). -/
theorem seed_direct {c m A B : Nat} (t0 δ : Nat)
    (hray : ∀ t, Row314RepriceLower.DirectImages (c + m * t))
    (hA : A = c + m * t0) (hB : B = m * δ) :
    ∀ j, Row314RebookedFootprints.Seed (A + B * j) :=
  fun j => Or.inr (Or.inr (direct_of_ray t0 δ hray hA hB j))

/-- Ticket src: CheapSix via SixDonor (first disjunct). -/
theorem cheap_ticket {Tl : List Row314FootOne.Ticket} {r : Row314FootOne.Ticket}
    {fc fs α β tc ts : Nat} (γ δ : Nat)
    (hUsed : Row314TwoFamilyIndependentOne.Used Tl) (hr : r ∈ Tl)
    (hform : r.gate.form = ⟨tc, ts⟩)
    (h0 : fc + fs * α = tc + ts * γ) (h1 : fs * β = ts * δ)
    (h946 : (fc + fs * α) % 4608 = 946) (h946s : (fs * β) % 4608 = 0) :
    ∀ j, Row314TwoFamilyIndependentFootprints.CheapSix (fc + fs * (α + β * j)) :=
  fun j => Or.inl ⟨mod946_src h946 h946s j, Tl, hUsed, r, hr, γ + δ * j,
    by rw [hform]; exact affine_src_eq h0 h1 j⟩

/-- SixImages src: CheapSix third disjunct (ray takes the %4608 proof). -/
theorem cheap_siximages {fc fs α β c m : Nat} (γ δ : Nat)
    (hray : ∀ t, (c + m * t) % 4608 = 946 → Row314TwoFamilyLower.SixImages (c + m * t))
    (h0 : fc + fs * α = c + m * γ) (h1 : fs * β = m * δ)
    (h946 : (fc + fs * α) % 4608 = 946) (h946s : (fs * β) % 4608 = 0) :
    ∀ j, Row314TwoFamilyIndependentFootprints.CheapSix (fc + fs * (α + β * j)) :=
  fun j => Or.inr (Or.inr (by
    rw [affine_src_eq h0 h1 j]
    exact hray (γ + δ * j) (by rw [← affine_src_eq h0 h1 j]; exact mod946_src h946 h946s j)))

/-- Edge-cheapsix src: CheapSix middle disjunct, existential a = fc2 + fs2 * (γ + δ * j). -/
theorem cheap_edge {Gl : List ThreeHeightSixGateCertificates.Gate}
    {g : ThreeHeightSixGateCertificates.Gate} {fc fs α β fc2 fs2 gc gs : Nat} (γ δ : Nat)
    (hBook : Row314CarrySix.Book ⟨fc2, fs2⟩ Gl) (hg : g ∈ Gl) (hform : g.form = ⟨gc, gs⟩)
    (h0 : fc + fs * α = gc + gs * γ) (h1 : fs * β = gs * δ)
    (h946 : (fc + fs * α) % 4608 = 946) (h946s : (fs * β) % 4608 = 0) :
    ∀ j, Row314TwoFamilyIndependentFootprints.CheapSix (fc + fs * (α + β * j)) :=
  fun j => Or.inr (Or.inl ⟨mod946_src h946 h946s j, fc2 + fs2 * (γ + δ * j),
    ⟨⟨fc2, fs2⟩, Gl, hBook, g, hg, γ + δ * j, rfl,
      by rw [hform]; exact affine_src_eq h0 h1 j⟩⟩)

/-- Assembly: seed + edge + cheap src (the seed+edge route). Argument
    order is load-bearing: edge pins src (hence fc/fs/α/β) before the
    cheap constructor's `decide` hypotheses are elaborated. -/
theorem shield_of_seed_cheap_edge {A B : Nat} {src : Nat → Nat}
    (hseed : ∀ j, Row314RebookedFootprints.Seed (A + B * j))
    (hedge : ∀ j, Row314CarrySix.Edge (src j) (A + B * j))
    (hcheap : ∀ j, Row314TwoFamilyIndependentFootprints.CheapSix (src j))
    (h576 : A % 576 = 82) (h576s : B % 576 = 0) :
    ∀ j, Row314TwoFamilyIndependentFootprints.Shield (A + B * j) ∧ (A + B * j) % 576 = 82 :=
  fun j => ⟨Row314CarrySixShield.Shield.seed
      (Row314RebookedFootprints.Shield.seed (hseed j))
      (Or.inr ⟨src j, hcheap j, hedge j⟩), mod576_affine h576 h576s j⟩

/-- Direct-alone route: DirectImages plays both seed roles. -/
theorem shield_direct_alone {A B : Nat}
    (hdir : ∀ j, Row314RepriceLower.DirectImages (A + B * j))
    (h576 : A % 576 = 82) (h576s : B % 576 = 0) :
    ∀ j, Row314TwoFamilyIndependentFootprints.Shield (A + B * j) ∧ (A + B * j) % 576 = 82 :=
  fun j => ⟨Row314CarrySixShield.direct (hdir j), mod576_affine h576 h576s j⟩

-- shared facts against landed lists (decide +kernel; untested)
theorem gate_b81_37_0 : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338, 663552⟩ ∧ Row314FootRank.b81_37[0]'(by decide) ∈ Row314FootRank.b81_37 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_37 : Row314RebookCompSix.seeds Row314FootRank.b81_37 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_replace729_707_10 : (Row314IndependentOwnOne.replace729_707[10]'(by decide)).gate.form = ⟨847071154, 429981696⟩ ∧ Row314IndependentOwnOne.replace729_707[10]'(by decide) ∈ Row314IndependentOwnOne.replace729_707 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b729_386_9 : (Row314FootRank.b729_386[9]'(by decide)).form = ⟨64965394, 42467328⟩ ∧ Row314FootRank.b729_386[9]'(by decide) ∈ Row314FootRank.b729_386 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_386 : Row314RebookCompSix.seeds Row314FootRank.b729_386 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_replace729_713_0 : (Row314IndependentOwnOne.replace729_713[0]'(by decide)).gate.form = ⟨7876018, 3981312⟩ ∧ Row314IndependentOwnOne.replace729_713[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_713 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b81_19_0 : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882, 663552⟩ ∧ Row314FootRank.b81_19[0]'(by decide) ∈ Row314FootRank.b81_19 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_19 : Row314RebookCompSix.seeds Row314FootRank.b81_19 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_replace729_335_0 : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634, 3981312⟩ ∧ Row314IndependentOwnOne.replace729_335[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_335 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b243_89_10 : (Row314FootRank.b243_89[10]'(by decide)).form = ⟨20665810, 15116544⟩ ∧ Row314FootRank.b243_89[10]'(by decide) ∈ Row314FootRank.b243_89 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_89 : Row314RebookCompSix.seeds Row314FootRank.b243_89 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_81_14 : (Row314FootRank.b243_81[14]'(by decide)).form = ⟨11951506, 8957952⟩ ∧ Row314FootRank.b243_81[14]'(by decide) ∈ Row314FootRank.b243_81 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_81 : Row314RebookCompSix.seeds Row314FootRank.b243_81 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_replace729_36_0 : (Row314IndependentOwnOne.replace729_36[0]'(by decide)).gate.form = ⟨59430322, 56623104⟩ ∧ Row314IndependentOwnOne.replace729_36[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_36 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b243_65_4 : (Row314FootRank.b243_65[4]'(by decide)).form = ⟨19172818, 15116544⟩ ∧ Row314FootRank.b243_65[4]'(by decide) ∈ Row314FootRank.b243_65 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_65 : Row314RebookCompSix.seeds Row314FootRank.b243_65 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_replace729_146_0 : (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442, 3981312⟩ ∧ Row314IndependentOwnOne.replace729_146[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_146 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b2187_2160_4 : (Row314FootRank.b2187_2160[4]'(by decide)).form = ⟨854695378, 429981696⟩ ∧ Row314FootRank.b2187_2160[4]'(by decide) ∈ Row314FootRank.b2187_2160 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b2187_2160 : Row314RebookCompSix.seeds Row314FootRank.b2187_2160 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_replace2187_1542_10 : (Row314IndependentOwnOne.replace2187_1542[10]'(by decide)).gate.form = ⟨1544805298, 905969664⟩ ∧ Row314IndependentOwnOne.replace2187_1542[10]'(by decide) ∈ Row314IndependentOwnOne.replace2187_1542 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b729_329_13 : (Row314FootRank.b729_329[13]'(by decide)).form = ⟨39009682, 26873856⟩ ∧ Row314FootRank.b729_329[13]'(by decide) ∈ Row314FootRank.b729_329 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_329 : Row314RebookCompSix.seeds Row314FootRank.b729_329 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_replace2187_1876_5 : (Row314IndependentOwnOne.replace2187_1876[5]'(by decide)).gate.form = ⟨199711666, 107495424⟩ ∧ Row314IndependentOwnOne.replace2187_1876[5]'(by decide) ∈ Row314IndependentOwnOne.replace2187_1876 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b2187_492_13 : (Row314FootRank.b2187_492[13]'(by decide)).form = ⟨263376658, 214990848⟩ ∧ Row314FootRank.b2187_492[13]'(by decide) ∈ Row314FootRank.b2187_492 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b2187_492 : Row314RebookCompSix.seeds Row314FootRank.b2187_492 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_251_11 : (Row314FootRank.b729_251[11]'(by decide)).form = ⟨36134290, 26873856⟩ ∧ Row314FootRank.b729_251[11]'(by decide) ∈ Row314FootRank.b729_251 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_251 : Row314RebookCompSix.seeds Row314FootRank.b729_251 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_tickets729_223_1 : (Row314JointOwnOne.tickets729_223[1]'(by decide)).gate.form = ⟨21299061682, 16307453952⟩ ∧ Row314JointOwnOne.tickets729_223[1]'(by decide) ∈ Row314JointOwnOne.tickets729_223 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b243_172_0 : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362, 1990656⟩ ∧ Row314FootRank.b243_172[0]'(by decide) ∈ Row314FootRank.b243_172 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_172 : Row314RebookCompSix.seeds Row314FootRank.b243_172 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_replace729_27_17 : (Row314IndependentOwnOne.replace729_27[17]'(by decide)).gate.form = ⟨778642354, 382205952⟩ ∧ Row314IndependentOwnOne.replace729_27[17]'(by decide) ∈ Row314IndependentOwnOne.replace729_27 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b81_42_10 : (Row314FootRank.b81_42[10]'(by decide)).form = ⟨5232198034, 3439853568⟩ ∧ Row314FootRank.b81_42[10]'(by decide) ∈ Row314FootRank.b81_42 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_42 : Row314RebookCompSix.seeds Row314FootRank.b81_42 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_replace729_547_31 : (Row314IndependentOwnOne.replace729_547[31]'(by decide)).gate.form = ⟨14165938, 18874368⟩ ∧ Row314IndependentOwnOne.replace729_547[31]'(by decide) ∈ Row314IndependentOwnOne.replace729_547 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b729_174_9 : (Row314FootRank.b729_174[9]'(by decide)).form = ⟨4261856914, 3439853568⟩ ∧ Row314FootRank.b729_174[9]'(by decide) ∈ Row314FootRank.b729_174 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b81_64_0 : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522, 663552⟩ ∧ Row314FootRank.b81_64[0]'(by decide) ∈ Row314FootRank.b81_64 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_64 : Row314RebookCompSix.seeds Row314FootRank.b81_64 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem ticket_replace729_547_30 : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050, 1769472⟩ ∧ Row314IndependentOwnOne.replace729_547[30]'(by decide) ∈ Row314IndependentOwnOne.replace729_547 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book48_0 : (Row314WideSix.book48[0]'(by decide)).form = ⟨42961042, 11943936⟩ ∧ Row314WideSix.book48[0]'(by decide) ∈ Row314WideSix.book48 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b81_37_16 : (Row314FootRank.b81_37[16]'(by decide)).form = ⟨220350610, 150994944⟩ ∧ Row314FootRank.b81_37[16]'(by decide) ∈ Row314FootRank.b81_37 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace2187_2059_13 : (Row314IndependentOwnOne.replace2187_2059[13]'(by decide)).gate.form = ⟨2134362034, 725594112⟩ ∧ Row314IndependentOwnOne.replace2187_2059[13]'(by decide) ∈ Row314IndependentOwnOne.replace2187_2059 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book48_1 : (Row314WideSix.book48[1]'(by decide)).form = ⟨24165586, 6718464⟩ ∧ Row314WideSix.book48[1]'(by decide) ∈ Row314WideSix.book48 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b81_28_1 : (Row314FootRank.b81_28[1]'(by decide)).form = ⟨111826, 82944⟩ ∧ Row314FootRank.b81_28[1]'(by decide) ∈ Row314FootRank.b81_28 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book71_1 : (Row314WideSix.book71[1]'(by decide)).form = ⟨26073298, 6718464⟩ ∧ Row314WideSix.book71[1]'(by decide) ∈ Row314WideSix.book71 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_92_0 : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530, 3981312⟩ ∧ Row314IndependentOwnOne.replace729_92[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_92 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book2_1 : (Row314WideSix.book2[1]'(by decide)).form = ⟨20350162, 6718464⟩ ∧ Row314WideSix.book2[1]'(by decide) ∈ Row314WideSix.book2 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_40_0 : (Row314IndependentOwnOne.replace729_40[0]'(by decide)).gate.form = ⟨79654834, 75497472⟩ ∧ Row314IndependentOwnOne.replace729_40[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_40 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book37_1 : (Row314WideSix.book37[1]'(by decide)).form = ⟨23253202, 6718464⟩ ∧ Row314WideSix.book37[1]'(by decide) ∈ Row314WideSix.book37 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book22_1 : (Row314WideSix.book22[1]'(by decide)).form = ⟨22009042, 6718464⟩ ∧ Row314WideSix.book22[1]'(by decide) ∈ Row314WideSix.book22 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book41_1 : (Row314WideSix.book41[1]'(by decide)).form = ⟨23584978, 6718464⟩ ∧ Row314WideSix.book41[1]'(by decide) ∈ Row314WideSix.book41 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book76_1 : (Row314WideSix.book76[1]'(by decide)).form = ⟨26488018, 6718464⟩ ∧ Row314WideSix.book76[1]'(by decide) ∈ Row314WideSix.book76 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_44_1 : (Row314IndependentOwnOne.replace729_44[1]'(by decide)).gate.form = ⟨1080931762, 1019215872⟩ ∧ Row314IndependentOwnOne.replace729_44[1]'(by decide) ∈ Row314IndependentOwnOne.replace729_44 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book45_1 : (Row314WideSix.book45[1]'(by decide)).form = ⟨23916754, 6718464⟩ ∧ Row314WideSix.book45[1]'(by decide) ∈ Row314WideSix.book45 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book65_0 : (Row314WideSix.book65[0]'(by decide)).form = ⟨45467794, 11943936⟩ ∧ Row314WideSix.book65[0]'(by decide) ∈ Row314WideSix.book65 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b81_28_0 : (Row314FootRank.b81_28[0]'(by decide)).form = ⟨198802, 147456⟩ ∧ Row314FootRank.b81_28[0]'(by decide) ∈ Row314FootRank.b81_28 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book50_1 : (Row314WideSix.book50[1]'(by decide)).form = ⟨24331474, 6718464⟩ ∧ Row314WideSix.book50[1]'(by decide) ∈ Row314WideSix.book50 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_645_0 : (Row314IndependentOwnOne.replace729_645[0]'(by decide)).gate.form = ⟨1707725746, 905969664⟩ ∧ Row314IndependentOwnOne.replace729_645[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_645 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book61_1 : (Row314WideSix.book61[1]'(by decide)).form = ⟨25243858, 6718464⟩ ∧ Row314WideSix.book61[1]'(by decide) ∈ Row314WideSix.book61 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book66_1 : (Row314WideSix.book66[1]'(by decide)).form = ⟨25658578, 6718464⟩ ∧ Row314WideSix.book66[1]'(by decide) ∈ Row314WideSix.book66 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book33_1 : (Row314WideSix.book33[1]'(by decide)).form = ⟨22921426, 6718464⟩ ∧ Row314WideSix.book33[1]'(by decide) ∈ Row314WideSix.book33 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_514_6 : (Row314IndependentOwnOne.replace729_514[6]'(by decide)).gate.form = ⟨153462040498, 32614907904⟩ ∧ Row314IndependentOwnOne.replace729_514[6]'(by decide) ∈ Row314IndependentOwnOne.replace729_514 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_book38_1 : (Row314WideSix.book38[1]'(by decide)).form = ⟨23336146, 6718464⟩ ∧ Row314WideSix.book38[1]'(by decide) ∈ Row314WideSix.book38 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_tickets81_24_0 : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978, 4718592⟩ ∧ Row314JointOwnOne.tickets81_24[0]'(by decide) ∈ Row314JointOwnOne.tickets81_24 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b243_27_0 : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866, 4718592⟩ ∧ Row314FootRank.b243_27[0]'(by decide) ∈ Row314FootRank.b243_27 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_27 : Row314RebookCompSix.seeds Row314FootRank.b243_27 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_143_11 : (Row314FootRank.b729_143[11]'(by decide)).form = ⟨32152978, 26873856⟩ ∧ Row314FootRank.b729_143[11]'(by decide) ∈ Row314FootRank.b729_143 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_143 : Row314RebookCompSix.seeds Row314FootRank.b729_143 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_0_0 : (Row314FootRank.b243_0[0]'(by decide)).form = ⟨510039442, 509607936⟩ ∧ Row314FootRank.b243_0[0]'(by decide) ∈ Row314FootRank.b243_0 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_0 : Row314RebookCompSix.seeds Row314FootRank.b243_0 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_11_28 : (Row314FootRank.b243_11[28]'(by decide)).form = ⟨22745904274, 21743271936⟩ ∧ Row314FootRank.b243_11[28]'(by decide) ∈ Row314FootRank.b243_11 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_11 : Row314RebookCompSix.seeds Row314FootRank.b243_11 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_459_12 : (Row314FootRank.b729_459[12]'(by decide)).form = ⟨43802002, 26873856⟩ ∧ Row314FootRank.b729_459[12]'(by decide) ∈ Row314FootRank.b729_459 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_459 : Row314RebookCompSix.seeds Row314FootRank.b729_459 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b59049_41366_14 : (Row314FootRank.b59049_41366[14]'(by decide)).form = ⟨129020338, 47775744⟩ ∧ Row314FootRank.b59049_41366[14]'(by decide) ∈ Row314FootRank.b59049_41366 := ⟨by decide +kernel, List.getElem_mem _⟩

-- per-opt Shield packages (landed names; untested)
-- h_idx=2 opt=0 seed+edge/seed:legacy/ticket r=19 m=27
theorem shield_opt_h2_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (39293908659222097315474 + 53790705718937052512256 * j) ∧ (39293908659222097315474 + 53790705718937052512256 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 59217527276267868 81064793292668928 .of81_37 seeds_b81_37 gate_b81_37_0.2 gate_b81_37_0.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 59217527276267868 81064793292668928 .b81_37 gate_b81_37_0.2 gate_b81_37_0.1 (by decide) (by decide))
    (cheap_ticket 51404103538425 70368744177664 .breplace729_707 ticket_replace729_707_10.2 ticket_replace729_707_10.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=3 opt=0 seed+edge/seed:legacy/ticket r=3 m=9
theorem shield_opt_h3_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (9890579866469314546450 + 23906980319527578894336 * j) ∧ (9890579866469314546450 + 23906980319527578894336 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 232898567728802 562949953421312 .of729_386 seeds_b729_386 gate_b729_386_9.2 gate_b729_386_9.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 232898567728802 562949953421312 .b729_386 gate_b729_386_9.2 gate_b729_386_9.1 (by decide) (by decide))
    (cheap_ticket 196508166521176 474989023199232 .breplace729_713 ticket_replace729_713_0.2 ticket_replace729_713_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=5 opt=0 seed+edge/seed:legacy/ticket r=0 m=9
theorem shield_opt_h5_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (3843172853253605533330 + 47813960639055157788672 * j) ∧ (3843172853253605533330 + 47813960639055157788672 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 5791818656644249 72057594037927936 .of81_19 seeds_b81_19 gate_b81_19_0.2 gate_b81_19_0.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 5791818656644249 72057594037927936 .b81_19 gate_b81_19_0.2 gate_b81_19_0.1 (by decide) (by decide))
    (cheap_ticket 542982999060397 6755399441055744 .breplace729_335 ticket_replace729_335_0.2 ticket_replace729_335_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=6 opt=0 seed+edge/seed:legacy/ticket r=314 m=729
theorem shield_opt_h6_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (1881021524542825214077138 + 4357047163233901253492736 * j) ∧ (1881021524542825214077138 + 4357047163233901253492736 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 124434627686250587 288230376151711744 .of243_89 seeds_b243_89 gate_b243_89_10.2 gate_b243_89_10.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 124434627686250587 288230376151711744 .b243_89 gate_b243_89_10.2 gate_b243_89_10.1 (by decide) (by decide))
    (cheap_ticket 34997239036757976 81064793292668928 .breplace729_713 ticket_replace729_713_0.2 ticket_replace729_713_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=7 opt=0 seed+edge/seed:legacy/ticket r=15 m=81
theorem shield_opt_h7_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (125299660877518284959122 + 645488468627244630147072 * j) ∧ (125299660877518284959122 + 645488468627244630147072 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 13987534302206383 72057594037927936 .of243_81 seeds_b243_81 gate_b243_81_14.2 gate_b243_81_14.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 13987534302206383 72057594037927936 .b243_81 gate_b243_81_14.2 gate_b243_81_14.1 (by decide) (by decide))
    (cheap_ticket 276608954706717 1424967069597696 .breplace729_36 ticket_replace729_36_0.2 ticket_replace729_36_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=8 opt=1 seed+edge/seed:legacy/ticket r=326 m=729
theorem shield_opt_h8_1 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (3905484931002815906670802 + 8714094326467802506985472 * j) ∧ (3905484931002815906670802 + 8714094326467802506985472 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 258358321254039011 576460752303423488 .of243_65 seeds_b243_65 gate_b243_65_4.2 gate_b243_65_4.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 258358321254039011 576460752303423488 .b243_65 gate_b243_65_4.2 gate_b243_65_4.1 (by decide) (by decide))
    (cheap_ticket 72663277852698471 162129586585337856 .breplace729_146 ticket_replace729_146_0.2 ticket_replace729_146_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=9 opt=0 seed+edge/seed:legacy/ticket r=208 m=243
theorem shield_opt_h9_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (3326630789534251753971154 + 3872930811763467780882432 * j) ∧ (3326630789534251753971154 + 3872930811763467780882432 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 7736680004011731 9007199254740992 .of2187_2160 seeds_b2187_2160 gate_b2187_2160_4.2 gate_b2187_2160_4.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 7736680004011731 9007199254740992 .b2187_2160 gate_b2187_2160_4.2 gate_b2187_2160_4.1 (by decide) (by decide))
    (cheap_ticket 86060176436225 100192997081088 .breplace2187_1542 ticket_replace2187_1542_10.2 ticket_replace2187_1542_10.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=10 opt=0 seed+edge/seed:legacy/ticket r=554 m=729
theorem shield_opt_h10_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (11788232333207039890742674 + 15491723247053871123529728 * j) ∧ (11788232333207039890742674 + 15491723247053871123529728 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 438650573003257882 576460752303423488 .of729_329 seeds_b729_329 gate_b729_329_13.2 gate_b729_329_13.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 438650573003257882 576460752303423488 .b729_329 gate_b729_329_13.2 gate_b729_329_13.1 (by decide) (by decide))
    (cheap_ticket 13707830406351807 18014398509481984 .breplace2187_1876 ticket_replace2187_1876_5.2 ticket_replace2187_1876_5.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=11 opt=0 seed+edge/seed:legacy/ticket r=29 m=729
theorem shield_opt_h11_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (631641517427503075020562 + 15491723247053871123529728 * j) ∧ (631641517427503075020562 + 15491723247053871123529728 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 2937992585747198 72057594037927936 .of2187_492 seeds_b2187_492 gate_b2187_492_13.2 gate_b2187_492_13.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 2937992585747198 72057594037927936 .b2187_492 gate_b2187_492_13.2 gate_b2187_492_13.1 (by decide) (by decide))
    (cheap_ticket 522899559328541 12824703626379264 .breplace729_36 ticket_replace729_36_0.2 ticket_replace729_36_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=14 opt=0 seed+edge/seed:legacy/ticket r=60 m=243
theorem shield_opt_h14_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (1935617462681727853862290 + 7745861623526935561764864 * j) ∧ (1935617462681727853862290 + 7745861623526935561764864 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 72026041319925500 288230376151711744 .of729_251 seeds_b729_251 gate_b729_251_11.2 gate_b729_251_11.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 72026041319925500 288230376151711744 .b729_251 gate_b729_251_11.2 gate_b729_251_11.1 (by decide) (by decide))
    (cheap_ticket 14836907315352 59373627899904 .btickets729_223 ticket_tickets729_223_1.2 ticket_tickets729_223_1.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=15 opt=1 seed+edge/seed:legacy/ticket r=10 m=27
theorem shield_opt_h15_1 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (455758366284296648525458 + 1147535055337323786928128 * j) ∧ (455758366284296648525458 + 1147535055337323786928128 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 228948832085652491 576460752303423488 .of243_172 seeds_b243_172 gate_b243_172_0.2 gate_b243_172_0.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 228948832085652491 576460752303423488 .b243_172 gate_b243_172_0.2 gate_b243_172_0.1 (by decide) (by decide))
    (cheap_ticket 670748531500933 1688849860263936 .breplace729_27 ticket_replace729_27_17.2 ticket_replace729_27_17.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=16 opt=0 seed+edge/seed:legacy/ticket r=698 m=729
theorem shield_opt_h16_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (29696651628213139955581330 + 30983446494107742247059456 * j) ∧ (29696651628213139955581330 + 30983446494107742247059456 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 8633115055964247 9007199254740992 .of81_42 seeds_b81_42 gate_b81_42_10.2 gate_b81_42_10.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 8633115055964247 9007199254740992 .b81_42 gate_b81_42_10.2 gate_b81_42_10.1 (by decide) (by decide))
    (cheap_ticket 170723222542261 178120883699712 .breplace729_547 ticket_replace729_547_31.2 ticket_replace729_547_31.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=44 opt=0 seed+edge/seed:legacy/ticket r=23 m=243
theorem shield_opt_h44_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (12099302937360541812704914 + 123933785976430968988237824 * j) ∧ (12099302937360541812704914 + 123933785976430968988237824 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 18234144328342830421 186773283746309210112 .of81_64 seeds_b81_64 gate_b81_64_0.2 gate_b81_64_0.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 3517388952226625 36028797018963968 .b729_174 gate_b729_174_9.2 gate_b729_174_9.1 (by decide) (by decide))
    (cheap_ticket 6677543088992735 68398419340689408 .breplace729_547 ticket_replace729_547_30.2 ticket_replace729_547_30.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=595 opt=0 seed+edge/seed:legacy/ticket r=193 m=243
theorem shield_opt_h595_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (8431099866696297036185225362 + 10575683069988776020329627648 * j) ∧ (8431099866696297036185225362 + 10575683069988776020329627648 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 55836968068919559558 70039981404865953792 .of81_37 seeds_b81_37 gate_b81_37_16.2 gate_b81_37_16.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 705889571636711468995 885443715538058477568 .w48 gate_book48_0.2 gate_book48_0.1 (by decide) (by decide))
    (cheap_ticket 29412065484862977872 36893488147419103232 .breplace2187_2059 ticket_replace2187_2059_13.2 ticket_replace2187_2059_13.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=0 opt=0 seed+edge/seed:wide/ticket r=275 m=729
theorem shield_opt_h0_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (137327372202285946267858 + 363087263602825104457728 * j) ∧ (137327372202285946267858 + 363087263602825104457728 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 20440292930390923 54043195528445952 1655663727361665053 4377498837804122112 .b48 gate_book48_1.2 gate_book48_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 20440292930390923 54043195528445952 .w48 gate_book48_1.2 gate_book48_1.1 (by decide) (by decide))
    (cheap_ticket 851678872099619 2251799813685248 .breplace2187_2059 ticket_replace2187_2059_13.2 ticket_replace2187_2059_13.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=1 opt=0 seed+edge/seed:wide/ticket r=7 m=729
theorem shield_opt_h1_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (5128976113231507698898 + 484116351470433472610304 * j) ∧ (5128976113231507698898 + 484116351470433472610304 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 763414987894775 72057594037927936 61836614019477088 5836665117072162816 .b71 gate_book71_1.2 gate_book71_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 763414987894775 72057594037927936 .w71 gate_book71_1.2 gate_book71_1.1 (by decide) (by decide))
    (cheap_ticket 5797182564325976 547187354725515264 .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=31 opt=0 seed+edge/seed:wide/ticket r=8 m=729
theorem shield_opt_h31_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (1483023078370572826974418 + 123933785976430968988237824 * j) ∧ (1483023078370572826974418 + 123933785976430968988237824 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 220738412585164229 18446744073709551616 17879811419398302793 1494186269970473680896 .b2 gate_book2_1.2 gate_book2_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 220738412585164229 18446744073709551616 .w2 gate_book2_1.2 gate_book2_1.1 (by decide) (by decide))
    (cheap_ticket 88395063779984284 7387029288794456064 .breplace729_40 ticket_replace729_40_0.2 ticket_replace729_40_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=71 opt=0 seed+edge/seed:wide/ticket r=17 m=729
theorem shield_opt_h71_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (24104558550562702734865618 + 991470287811447751905902592 * j) ∧ (24104558550562702734865618 + 991470287811447751905902592 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 3587807949936578169 147573952589676412928 290612443944862831968 11953490159763789447168 .b37 gate_book37_1.2 gate_book37_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 3587807949936578169 147573952589676412928 .w37 gate_book37_1.2 gate_book37_1.1 (by decide) (by decide))
    (cheap_ticket 27244916619830890496 1120639702477855260672 .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=140 opt=0 seed+edge/seed:wide/ticket r=0 m=243
theorem shield_opt_h140_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (5903113502597520260248786 + 1982940575622895503811805184 * j) ∧ (5903113502597520260248786 + 1982940575622895503811805184 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 878640341393139896 295147905179352825856 71169867652844331840 23906980319527578894336 .b22 gate_book22_1.2 gate_book22_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 878640341393139896 295147905179352825856 .w22 gate_book22_1.2 gate_book22_1.1 (by decide) (by decide))
    (cheap_ticket 6672175092454156109 2241279404955710521344 .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=180 opt=0 seed+edge/seed:wide/ticket r=1 m=27
theorem shield_opt_h180_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (31642566266241639844099282 + 495735143905723875952951296 * j) ∧ (31642566266241639844099282 + 495735143905723875952951296 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 4709791742017467061 73786976294838206464 381493131103414832224 5976745079881894723584 .b41 gate_book41_1.2 gate_book41_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 4709791742017467061 73786976294838206464 .w41 gate_book41_1.2 gate_book41_1.1 (by decide) (by decide))
    (cheap_ticket 35764981040945140520 560319851238927630336 .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=184 opt=1 seed+edge/seed:wide/ticket r=22 m=729
theorem shield_opt_h184_1 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (494476260574319792320758994 + 15863524604983164030494441472 * j) ∧ (494476260574319792320758994 + 15863524604983164030494441472 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 73599599636809811334 2361183241434822606848 5961567570581594718372 191255842556220631154688 .b76 gate_book76_1.2 gate_book76_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 73599599636809811334 2361183241434822606848 .w76 gate_book76_1.2 gate_book76_1.1 (by decide) (by decide))
    (cheap_ticket 2183191248992283221 70039981404865953792 .breplace729_44 ticket_replace729_44_1.2 ticket_replace729_44_1.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=201 opt=0 seed+edge/seed:wide/ticket r=7 m=729
theorem shield_opt_h201_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (168066289278370042914485458 + 15863524604983164030494441472 * j) ∧ (168066289278370042914485458 + 15863524604983164030494441472 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 25015582323336114161 2361183241434822606848 2026262168190225247328 191255842556220631154688 .b45 gate_book45_1.2 gate_book45_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 25015582323336114161 2361183241434822606848 .w45 gate_book45_1.2 gate_book45_1.1 (by decide) (by decide))
    (cheap_ticket 189962078267833616936 17930235239645684170752 .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=224 opt=0 seed+edge/seed:wide/ticket r=0 m=27
theorem shield_opt_h224_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (23612454010390149783554194 + 881306922499064668360802304 * j) ∧ (23612454010390149783554194 + 881306922499064668360802304 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 1976940768134570525 73786976294838206464 160132202218900212832 5976745079881894723584 .b65 gate_book65_0.2 gate_book65_0.1 .of81_28 gate_b81_28_0.2 gate_b81_28_0.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 1976940768134570525 73786976294838206464 .w65 gate_book65_0.2 gate_book65_0.1 (by decide) (by decide))
    (cheap_ticket 15012393958021894952 560319851238927630336 .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=236 opt=0 seed+edge/seed:wide/ticket r=2 m=729
theorem shield_opt_h236_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (118525931026106598431826130 + 31727049209966328060988882944 * j) ∧ (118525931026106598431826130 + 31727049209966328060988882944 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 17641819771023049079 4722366482869645213696 1428987401452866975691 382511685112441262309376 .b50 gate_book50_1.2 gate_book50_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 17641819771023049079 4722366482869645213696 .w50 gate_book50_1.2 gate_book50_1.1 (by decide) (by decide))
    (cheap_ticket 588724667956961185 157589958160948396032 .breplace729_645 ticket_replace729_645_0.2 ticket_replace729_645_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=249 opt=0 seed+edge/seed:wide/ticket r=31 m=729
theorem shield_opt_h249_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (1380644486703779600508531922 + 31727049209966328060988882944 * j) ∧ (1380644486703779600508531922 + 31727049209966328060988882944 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 205500020049788106401 4722366482869645213696 16645501624032836618784 382511685112441262309376 .b61 gate_book61_1.2 gate_book61_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 205500020049788106401 4722366482869645213696 .w61 gate_book61_1.2 gate_book61_1.1 (by decide) (by decide))
    (cheap_ticket 1560515777253078433010 35860470479291368341504 .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=258 opt=0 seed+edge/seed:wide/ticket r=58 m=729
theorem shield_opt_h258_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (2555720383369199253550609618 + 31727049209966328060988882944 * j) ∧ (2555720383369199253550609618 + 31727049209966328060988882944 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 380402482378293498860 4722366482869645213696 30812601072641773407968 382511685112441262309376 .b66 gate_book66_1.2 gate_book66_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 380402482378293498860 4722366482869645213696 .w66 gate_book66_1.2 gate_book66_1.1 (by decide) (by decide))
    (cheap_ticket 2888681350560166256996 35860470479291368341504 .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=282 opt=0 seed+edge/seed:wide/ticket r=8 m=729
theorem shield_opt_h282_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (759307816125732934225070290 + 63454098419932656121977765888 * j) ∧ (759307816125732934225070290 + 63454098419932656121977765888 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 113018067243604034226 9444732965739290427392 9154463446731926772581 765023370224882524618752 .b33 gate_book33_1.2 gate_book33_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 113018067243604034226 9444732965739290427392 .w33 gate_book33_1.2 gate_book33_1.1 (by decide) (by decide))
    (cheap_ticket 104764520035536877 8754997675608244224 .breplace729_514 ticket_replace729_514_6.2 ticket_replace729_514_6.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=794 opt=0 seed+edge/seed:wide/ticket r=32 m=729
theorem shield_opt_h794_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (356041454052476534427796690 + 7931762302491582015247220736 * j) ∧ (356041454052476534427796690 + 7931762302491582015247220736 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_wide 52994472256229479596 1180591620717411303424 4292552252754587847556 95627921278110315577344 .b38 gate_book38_1.2 gate_book38_1.1 .of81_28 gate_b81_28_1.2 gate_b81_28_1.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 52994472256229479596 1180591620717411303424 .w38 gate_book38_1.2 gate_book38_1.1 (by decide) (by decide))
    (cheap_ticket 339547590305782827784 7564317991725523009536 .btickets81_24 ticket_tickets81_24_0.2 ticket_tickets81_24_0.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=52 opt=0 seed+edge/seed:legacy/siximages r=0 m=1
theorem shield_opt_h52_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (491926125216459936239506 + 680020773533228910772224 * j) ∧ (491926125216459936239506 + 680020773533228910772224 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 104252735819596170 144115188075855872 .of243_27 seeds_b243_27 gate_b243_27_0.2 gate_b243_27_0.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 104252735819596170 144115188075855872 .b243_27 gate_b243_27_0.2 gate_b243_27_0.1 (by decide) (by decide))
    (cheap_siximages 1832567621828837 2533274790395904 (fun t ht => Row314TwoFamilyLower.SixImages.ray0 t ht) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=129 opt=0 seed+edge/seed:legacy/siximages r=85 m=243
theorem shield_opt_h129_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (466349535004327350673792402 + 1321960383748597002541203456 * j) ∧ (466349535004327350673792402 + 1321960383748597002541203456 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 52059838566262394648 147573952589676412928 .of243_81 seeds_b243_81 gate_b243_81_14.2 gate_b243_81_14.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 52059838566262394648 147573952589676412928 .b243_81 gate_b243_81_14.2 gate_b243_81_14.1 (by decide) (by decide))
    (cheap_siximages 915114349797581154 2594073385365405696 (fun t ht => Row314TwoFamilyLower.SixImages.ray0 t ht) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=254 opt=2 seed+edge/seed:legacy/siximages r=90 m=729
theorem shield_opt_h254_2 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (3948402927565252056423341458 + 31727049209966328060988882944 * j) ∧ (3948402927565252056423341458 + 31727049209966328060988882944 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 146923572395612005080 1180591620717411303424 .of729_143 seeds_b729_143 gate_b729_143_11.2 gate_b729_143_11.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 146923572395612005080 1180591620717411303424 .b729_143 gate_b729_143_11.2 gate_b729_143_11.1 (by decide) (by decide))
    (cheap_siximages 6537309831323312480 52529986053649465344 (fun t ht => Row314TwoFamilyLower.SixImages.ray1 t ht) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=274 opt=0 seed+edge/seed:legacy/siximages r=0 m=1
theorem shield_opt_h274_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (53128021523377441185633682 + 73442243541588722363400192 * j) ∧ (53128021523377441185633682 + 73442243541588722363400192 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 104252735819595715 144115188075855872 .of243_0 seeds_b243_0 gate_b243_0_0.2 gate_b243_0_0.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 104252735819595715 144115188075855872 .b243_0 gate_b243_0_0.2 gate_b243_0_0.1 (by decide) (by decide))
    (cheap_siximages 1832567621828829 2533274790395904 (fun t ht => Row314TwoFamilyLower.SixImages.ray0 t ht) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=402 opt=0 seed+edge/seed:legacy/siximages r=5 m=9
theorem shield_opt_h402_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (1992719356355892393172726930 + 3133535724441118820838408192 * j) ∧ (1992719356355892393172726930 + 3133535724441118820838408192 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 91647630688763896 144115188075855872 .of243_11 seeds_b243_11 gate_b243_11_28.2 gate_b243_11_28.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 91647630688763896 144115188075855872 .b243_11 gate_b243_11_28.2 gate_b243_11_28.1 (by decide) (by decide))
    (cheap_siximages 33562364754184 52776558133248 (fun t ht => Row314TwoFamilyLower.SixImages.ray9 t ht) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=718 opt=0 seed+edge/seed:legacy/edge-cheapsix r=208 m=243
theorem shield_opt_h718_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (13306523158137006731398546 + 15491723247053871123529728 * j) ∧ (13306523158137006731398546 + 15491723247053871123529728 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 495147520256750899 576460752303423488 .of729_459 seeds_b729_459 gate_b729_459_12.2 gate_b729_459_12.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 495147520256750899 576460752303423488 .b729_459 gate_b729_459_12.2 gate_b729_459_12.1 (by decide) (by decide))
    (cheap_edge 34815060018052795 40532396646334464 .b59049_41366 gate_b59049_41366_14.2 gate_b59049_41366_14.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=748 opt=0 seed+edge/seed:legacy/edge-cheapsix r=551 m=729
theorem shield_opt_h748_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (750366744684051176393903506 + 991470287811447751905902592 * j) ∧ (750366744684051176393903506 + 991470287811447751905902592 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 27921811618103899059 36893488147419103232 .of729_459 seeds_b729_459 gate_b729_459_12.2 gate_b729_459_12.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 27921811618103899059 36893488147419103232 .b729_459 gate_b729_459_12.2 gate_b729_459_12.1 (by decide) (by decide))
    (cheap_edge 1963252379397930400 2594073385365405696 .b59049_41366 gate_b59049_41366_14.2 gate_b59049_41366_14.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=1015 opt=0 seed+edge/seed:legacy/edge-cheapsix r=151 m=243
theorem shield_opt_h1015_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (38690648598275258961464722 + 61966892988215484494118912 * j) ∧ (38690648598275258961464722 + 61966892988215484494118912 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 1439713325779346995 2305843009213693952 .of729_459 seeds_b729_459 gate_b729_459_12.2 gate_b729_459_12.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 1439713325779346995 2305843009213693952 .b729_459 gate_b729_459_12.2 gate_b729_459_12.1 (by decide) (by decide))
    (cheap_edge 101229843218860333 162129586585337856 .b59049_41366 gate_b59049_41366_14.2 gate_b59049_41366_14.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=1074 opt=0 seed+edge/seed:legacy/edge-cheapsix r=462 m=729
theorem shield_opt_h1074_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (10069168751922182884337487250 + 15863524604983164030494441472 * j) ∧ (10069168751922182884337487250 + 15863524604983164030494441472 * j) % 576 = 82 :=
  shield_of_seed_cheap_edge
    (seed_legacy 374682693541343039283 590295810358705651712 .of729_459 seeds_b729_459 gate_b729_459_12.2 gate_b729_459_12.1 (by decide) (by decide) (by decide) (by decide))
    (edge_of_gate 374682693541343039283 590295810358705651712 .b729_459 gate_b729_459_12.2 gate_b729_459_12.1 (by decide) (by decide))
    (cheap_edge 26344876889625682447 41505174165846491136 .b59049_41366 gate_b59049_41366_14.2 gate_b59049_41366_14.1 (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=30 opt=1 direct-alone r=171 m=243
theorem shield_opt_h30_1 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (29193869599849650903636178 + 41311261992143656329412608 * j) ∧ (29193869599849650903636178 + 41311261992143656329412608 * j) % 576 = 82 :=
  shield_direct_alone
    (direct_of_ray 203686830426262964 288230376151711744 (fun t => Row314RepriceLower.DirectImages.ray0 t) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=540 opt=0 direct-alone r=14 m=243
theorem shield_opt_h540_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (2503054238670415583107282 + 41311261992143656329412608 * j) ∧ (2503054238670415583107282 + 41311261992143656329412608 * j) % 576 = 82 :=
  shield_direct_alone
    (direct_of_ray 17463912501082944 288230376151711744 (fun t => Row314RepriceLower.DirectImages.ray1 t) (by decide) (by decide))
    (by decide) (by decide)

-- h_idx=577 opt=0 direct-alone r=13 m=27
theorem shield_opt_h577_0 : ∀ j, Row314TwoFamilyIndependentFootprints.Shield (149315138898374971439138962 + 293768974166354889453600768 * j) ∧ (149315138898374971439138962 + 293768974166354889453600768 * j) % 576 = 82 :=
  shield_direct_alone
    (direct_of_ray 586000053572065923 1152921504606846976 (fun t => Row314RepriceLower.DirectImages.ray2 t) (by decide) (by decide))
    (by decide) (by decide)

end CollatzConjecture.Row314OptShardSample
