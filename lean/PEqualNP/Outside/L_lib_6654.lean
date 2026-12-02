import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6654

def Tab : Nat := (4135009615 : Nat) + (4019309062 : Nat) * 4294967296

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def dq (q : Nat) : Fin 6 → Bool := fun i => Nat.testBit q (i : Nat)

def PM : List Nat := [15, 1285, 3084, 4352, 196611, 327685, 3342336, 4456516, 5570560, 67372036, 572653568, 805318656, 808452096, 1145307136, 1347420160, 4026531840, 8589934594, 17179869188, 2207613190144, 8796093024256, 4785074605195264, 72339069014638592, 720586935495557120, 1080863910568919040, 2449958197859975168, 4899916395719950336, 9259400833873739776, 9799982322739576832, 11529215048752824320, 12249790986447749120, 13835058058503389184, 13835269161514696704, 14699749183737298944]

def OC : List (Nat × Nat × List Nat) :=
  [(6, 4456516, [4456516]),
  (13, 805318656, [805318656]),
  (34, 17179869188, [17179869188]),
  (46, 13835269161514696704, [13835269161514696704]),
  (52, 4785074605195264, [4785074605195264]),
  (55, 9259400833873739776, [9259400833873739776]),
  (3, 3087, [15, 3084]),
  (8, 5381, [1285, 4352]),
  (11, 8796093025292, [3084, 8796093024256]),
  (12, 805318912, [4352, 805318656]),
  (25, 2449958197862203392, [572653568, 2449958197859975168]),
  (33, 2207613190146, [8589934594, 2207613190144]),
  (41, 720586944085491712, [2207613190144, 720586935495557120]),
  (47, 14411738709911142400, [9799982322739576832, 13835269161514696704]),
  (48, 76842668643123200, [4785074605195264, 72339069014638592]),
  (56, 1081145385545629696, [72339069014638592, 1080863910568919040]),
  (1, 8590131215, [15, 196611, 8589934594]),
  (10, 67374349, [1285, 3084, 67372036]),
  (17, 573767683, [196611, 3342336, 572653568]),
  (21, 842203136, [3342336, 572653568, 808452096]),
  (26, 4899916395724407812, [67372036, 1145307136, 4899916395719950336]),
  (31, 16140901068522389504, [4026531840, 11529215048752824320, 13835058058503389184]),
  (43, 9944099709838690304, [8796093024256, 720586935495557120, 9799982322739576832]),
  (58, 14915921966991933440, [1080863910568919040, 4899916395719950336, 14699749183737298944]),
  (61, 12249790989165658112, [2449958197859975168, 11529215048752824320, 12249790986447749120]),
  (0, 460047, [15, 1285, 196611, 327685]),
  (22, 1414856772, [4456516, 5570560, 1145307136, 1347420160]),
  (28, 4033884160, [805318656, 808452096, 1347420160, 4026531840]),
  (57, 12610089952324091904, [720586935495557120, 1080863910568919040, 2449958197859975168, 12249790986447749120]),
  (62, 14699960293258166272, [4899916395719950336, 13835058058503389184, 13835269161514696704, 14699749183737298944]),
  (16, 4785074611879943, [196611, 327685, 3342336, 5570560, 4785074605195264]),
  (18, 1146422341, [327685, 4456516, 5570560, 67372036, 1145307136]),
  (20, 4785076490928128, [3342336, 5570560, 808452096, 1347420160, 4785074605195264]),
  (30, 14123288435533021184, [1145307136, 1347420160, 4026531840, 4899916395719950336, 13835058058503389184]),
  (59, 17221916707669409792, [720586935495557120, 1080863910568919040, 9799982322739576832, 12249790986447749120, 14699749183737298944]),
  (29, 11673330238207700992, [572653568, 805318656, 808452096, 4026531840, 2449958197859975168, 11529215048752824320]),
  (2, 17251503439, [15, 1285, 3084, 327685, 4456516, 67372036, 17179869188]),
  (63, 17185956084129464320, [9259400833873739776, 9799982322739576832, 11529215048752824320, 12249790986447749120, 13835058058503389184, 13835269161514696704, 14699749183737298944])]

def LT : List Nat := [6148914691236517205, 12297829382473034410, 18446744073709551615, 3689348814741910323, 14757395258967641292, 18446744073709551615, 1085102592571150095, 17361641481138401520, 18446744073709551615, 71777214294589695, 18374966859414961920, 18446744073709551615, 281470681808895, 18446462603027742720, 18446744073709551615, 4294967295, 18446744069414584320, 18446744073709551615]

def lit (i : Fin 6) (v : Fin 3) : Nat := LT.getD (3 * (i : Nat) + (v : Nat)) 0

def cmv (a0 a1 a2 a3 a4 a5 : Fin 3) : Nat :=
  lit 0 a0 &&& lit 1 a1 &&& lit 2 a2 &&& lit 3 a3 &&& lit 4 a4 &&& lit 5 a5

def cm (c : Fin 6 → Fin 3) : Nat := cmv (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)

def subB (m p : Nat) : Bool := m &&& p == m

def pick (c : Fin 6 → Fin 3) : Nat := (PM.find? (fun p => subB (cm c) p)).getD 0

def gr : List (Nat × Nat × List Nat) → Nat → Nat
  | [], _ => 0
  | e :: t, w => bif Nat.testBit w e.1 then gr t (w ^^^ (w &&& e.2.1)) + 1 else gr t w

def first (u : Nat) : List (Nat × Nat × List Nat) → Option (List Nat)
  | [] => none
  | e :: t => bif Nat.testBit u e.1 then some e.2.2 else first u t

def nc : Nat → Nat → Bool
  | 0, u => decide (0 < gr OC u)
  | b + 1, u => decide (b + 1 < gr OC u) ||
      (match first u OC with
        | none => false
        | some ps => ps.all (fun p => nc b (u ^^^ (u &&& p))))

theorem search : nc 13 Tab = true := by
  decide +kernel

theorem oc_ok : ∀ e ∈ OC, e.1 < 64 ∧ ∀ p ∈ PM, Nat.testBit p e.1 = true → p ∈ e.2.2 ∧ subB p e.2.1 = true := by
  decide +kernel

theorem chk : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, subB (cmv a0 a1 a2 a3 a4 a5) Tab = true →
    PM.any (fun p => subB (cmv a0 a1 a2 a3 a4 a5) p) = true := by
  decide +kernel

theorem lit_x : ∀ x : Fin 6 → Bool, ∀ i : Fin 6, ∀ v : Fin 3,
    (Nat.testBit (lit i v) (code x) = true ↔ (v = (2 : Fin 3) ∨ v = (if x i then 1 else 0))) := by
  decide +kernel

theorem lit_lt : ∀ v : Fin 3, lit 5 v < 2 ^ 64 := by
  decide +kernel

theorem dq_code : ∀ q < 64, code (dq q) = q := by
  decide +kernel

theorem sub_iff (m p : Nat) : subB m p = true ↔ ∀ r, Nat.testBit m r = true → Nat.testBit p r = true := by
  unfold subB
  rw [beq_iff_eq]
  constructor
  · intro h r hr
    have h2 := congrArg (fun z => Nat.testBit z r) h
    simp only [Nat.testBit_and, hr, Bool.true_and] at h2
    exact h2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and]
    cases hr : Nat.testBit m r
    · rfl
    · rw [h r hr]
      rfl

theorem cm_spec (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :
    Nat.testBit (cm c) (code x) = true ↔ ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0) := by
  simp only [cm, cmv, Nat.testBit_and, Bool.and_eq_true, lit_x]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro h
    exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

theorem cm_lt (c : Fin 6 → Fin 3) : cm c < 2 ^ 64 :=
  Nat.and_lt_two_pow _ (lit_lt (c 5))

theorem inside (c : Fin 6 → Fin 3)
    (h : ∀ x : Fin 6 → Bool, (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)) →
      Nat.testBit Tab (code x) = true) :
    subB (cm c) Tab = true := by
  rw [sub_iff]
  intro q hb
  by_cases hq : q < 64
  · have hx := dq_code q hq
    have hm := (cm_spec c (dq q)).mp (by rw [hx]; exact hb)
    have ht := h (dq q) hm
    rw [hx] at ht
    exact ht
  · have hb' : Nat.testBit (cm c) q = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (cm_lt c) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hb'] at hb
    exact absurd hb (by decide)

theorem pick_spec (c : Fin 6 → Fin 3) (h : subB (cm c) Tab = true) :
    pick c ∈ PM ∧ subB (cm c) (pick c) = true := by
  have hany := chk (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) h
  rw [List.any_eq_true] at hany
  obtain ⟨p, hp, hpp⟩ := hany
  have hs : (PM.find? (fun p => subB (cm c) p)).isSome := List.find?_isSome.mpr ⟨p, hp, hpp⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  unfold pick
  rw [hr]
  exact ⟨List.mem_of_find?_eq_some hr, List.find?_some hr⟩

theorem zero_iff (p w : Nat) : (p &&& w == 0) = true ↔ ∀ r, Nat.testBit p r = true → Nat.testBit w r = false := by
  rw [beq_iff_eq]
  constructor
  · intro h r hr
    have h2 := congrArg (fun z => Nat.testBit z r) h
    simp only [Nat.testBit_and, hr, Bool.true_and, Nat.zero_testBit] at h2
    exact h2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hr : Nat.testBit p r
    · rfl
    · rw [h r hr]
      rfl

theorem gr_le (S : Finset Nat) (hP : ∀ p ∈ S, p ∈ PM) :
    ∀ l : List (Nat × Nat × List Nat), (∀ e ∈ l, e.1 < 64 ∧ ∀ p ∈ PM, Nat.testBit p e.1 = true →
      p ∈ e.2.2 ∧ subB p e.2.1 = true) →
    ∀ w : Nat, (∀ q < 64, Nat.testBit w q = true → ∃ p ∈ S, Nat.testBit p q = true) →
    gr l w ≤ (S.filter (fun p => (p &&& w == 0) = false)).card := by
  intro l
  induction l with
  | nil =>
    intro _ w _
    exact Nat.zero_le _
  | cons e t ih =>
    intro hl w hw
    have he := hl e (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ e' ∈ t, e'.1 < 64 ∧ ∀ p ∈ PM, Nat.testBit p e'.1 = true → p ∈ e'.2.2 ∧ subB p e'.2.1 = true :=
      fun e' h' => hl e' (List.mem_cons.mpr (Or.inr h'))
    cases hb : Nat.testBit w e.1
    · rw [gr, hb]
      exact ih ht w hw
    · rw [gr, hb]
      have hw' : ∀ q < 64, Nat.testBit (w ^^^ (w &&& e.2.1)) q = true → ∃ p ∈ S, Nat.testBit p q = true := by
        intro q hq h'
        apply hw q hq
        rw [Nat.testBit_xor, Nat.testBit_and] at h'
        revert h'
        cases Nat.testBit w q <;> simp
      obtain ⟨p0, hp0, hq0⟩ := hw e.1 he.1 hb
      have hnb := (sub_iff p0 e.2.1).mp (he.2 p0 (hP p0 hp0) hq0).2
      have hss : S.filter (fun p => (p &&& (w ^^^ (w &&& e.2.1)) == 0) = false) ⊂
          S.filter (fun p => (p &&& w == 0) = false) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p0, Finset.mem_filter.mpr ⟨hp0, ?_⟩, ?_⟩
          · cases hs : (p0 &&& w == 0)
            · rfl
            · have h4 := (zero_iff p0 w).mp hs e.1 hq0
              rw [hb] at h4
              exact absurd h4 (by decide)
          · intro hmem
            have h2 := (Finset.mem_filter.mp hmem).2
            have h3 : (p0 &&& (w ^^^ (w &&& e.2.1)) == 0) = true := by
              rw [zero_iff]
              intro r hr
              rw [Nat.testBit_xor, Nat.testBit_and, hnb r hr]
              cases Nat.testBit w r <;> rfl
            rw [h3] at h2
            exact absurd h2 (by decide)
        · intro p hp
          rw [Finset.mem_filter] at hp ⊢
          refine ⟨hp.1, ?_⟩
          cases hs : (p &&& w == 0)
          · rfl
          · have h3 : (p &&& (w ^^^ (w &&& e.2.1)) == 0) = true := by
              rw [zero_iff]
              intro r hr
              rw [Nat.testBit_xor, Nat.testBit_and, (zero_iff p w).mp hs r hr]
              rfl
            rw [h3] at hp
            exact absurd hp.2 (by decide)
      have h1 := ih ht (w ^^^ (w &&& e.2.1)) hw'
      have h2 := Finset.card_lt_card hss
      show gr t (w ^^^ (w &&& e.2.1)) + 1 ≤ _
      omega

theorem first_spec (u : Nat) (ps : List Nat) : ∀ l : List (Nat × Nat × List Nat), first u l = some ps →
    ∃ e ∈ l, Nat.testBit u e.1 = true ∧ e.2.2 = ps := by
  intro l
  induction l with
  | nil =>
    intro h
    exact absurd h (by simp [first])
  | cons e t ih =>
    intro h
    cases hc : Nat.testBit u e.1
    · rw [first, hc] at h
      obtain ⟨e', he', h1, h2⟩ := ih h
      exact ⟨e', List.mem_cons.mpr (Or.inr he'), h1, h2⟩
    · rw [first, hc] at h
      have h' : some e.2.2 = some ps := h
      exact ⟨e, List.mem_cons.mpr (Or.inl rfl), hc, Option.some.inj h'⟩

theorem nc_sound (b : Nat) : ∀ (u : Nat) (S : Finset Nat), S.card ≤ b → (∀ p ∈ S, p ∈ PM) →
    (∀ q < 64, Nat.testBit u q = true → ∃ p ∈ S, Nat.testBit p q = true) → nc b u = false := by
  induction b with
  | zero =>
    intro u S hS hP hcov
    have h := gr_le S hP OC oc_ok u hcov
    have h2 := Finset.card_filter_le S (fun p => (p &&& u == 0) = false)
    rw [nc]
    exact decide_eq_false (by omega)
  | succ b ih =>
    intro u S hS hP hcov
    have h := gr_le S hP OC oc_ok u hcov
    have h2 := Finset.card_filter_le S (fun p => (p &&& u == 0) = false)
    have h1 : ¬ (b + 1 < gr OC u) := by omega
    rw [nc, decide_eq_false h1, Bool.false_or]
    cases hf : first u OC with
    | none => rfl
    | some ps =>
      obtain ⟨e, he, hq, hps⟩ := first_spec u ps OC hf
      have hok := oc_ok e he
      obtain ⟨p, hp, hbit⟩ := hcov e.1 hok.1 hq
      have hpps : p ∈ ps := by
        rw [← hps]
        exact (hok.2 p (hP p hp) hbit).1
      show ps.all (fun p => nc b (u ^^^ (u &&& p))) = false
      rw [List.all_eq_false]
      refine ⟨p, hpps, ?_⟩
      have hrec := ih (u ^^^ (u &&& p)) (S.erase p) ?_ ?_ ?_
      · rw [hrec]
        decide
      · rw [Finset.card_erase_of_mem hp]
        omega
      · intro r hr
        exact hP r (Finset.mem_of_mem_erase hr)
      · intro r hr hu
        rw [Nat.testBit_xor, Nat.testBit_and] at hu
        have hur : Nat.testBit u r = true := by
          cases h1 : Nat.testBit u r
          · rw [h1] at hu
            simp at hu
          · rfl
        have hpr : Nat.testBit p r = false := by
          cases h2 : Nat.testBit p r
          · rfl
          · rw [hur, h2] at hu
            simp at hu
        obtain ⟨p', hp', hb'⟩ := hcov r hr hur
        refine ⟨p', Finset.mem_erase.mpr ⟨?_, hp'⟩, hb'⟩
        rintro rfl
        rw [hpr] at hb'
        exact Bool.false_ne_true hb'

theorem main (cover : Finset (Fin 6 → Fin 3))
    (hiff : ∀ x : Fin 6 → Bool, (Nat.testBit Tab (code x) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) :
    13 < cover.card := by
  by_contra hle
  have hle' : cover.card ≤ 13 := Nat.not_lt.mp hle
  have hin : ∀ c ∈ cover, subB (cm c) Tab = true := by
    intro c hc
    apply inside c
    intro x hx
    exact (hiff x).mpr ⟨c, hc, hx⟩
  have hs := nc_sound 13 Tab (cover.image pick) (le_trans Finset.card_image_le hle') ?_ ?_
  · rw [search] at hs
    exact absurd hs (by decide)
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    exact (pick_spec c (hin c hc)).1
  · intro q hq hb
    have hx := dq_code q hq
    obtain ⟨c, hc, hm⟩ := (hiff (dq q)).mp (by rw [hx]; exact hb)
    refine ⟨pick c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
    have h1 := (cm_spec c (dq q)).mpr hm
    rw [hx] at h1
    exact (sub_iff _ _).mp (pick_spec c (hin c hc)).2 q h1

end PEqualNP.Outside.L_lib_6654

theorem PEqualNP.Outside.L_lib_6654 :
¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4135009615 : Nat) + (4019309062 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  exact absurd hcard (Nat.not_le.mpr (PEqualNP.Outside.L_lib_6654.main cover hiff))
