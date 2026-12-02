import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6368

abbrev Pt := Fin 6 → Bool
abbrev Cube := Fin 6 → Fin 3

def sub1 (c : Fin 3) (b : Bool) : Bool := c == 2 || c == (if b then 1 else 0)

def le1 (pc cc : Fin 3) : Bool := pc == 2 || pc == cc

def inCube (c : Cube) (x : Pt) : Bool :=
  sub1 (c 0) (x 0) && sub1 (c 1) (x 1) && sub1 (c 2) (x 2) && sub1 (c 3) (x 3) && sub1 (c 4) (x 4) && sub1 (c 5) (x 5)

theorem sub1_iff : ∀ (c : Fin 3) (b : Bool), sub1 c b = true ↔ (c = (2 : Fin 3) ∨ c = (if b then 1 else 0)) := by
  decide

theorem sub1_mono : ∀ (pc cc : Fin 3) (b : Bool), le1 pc cc = true → sub1 cc b = true → sub1 pc b = true := by
  decide

theorem inCube_iff (c : Cube) (x : Pt) :
    inCube c x = true ↔ ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0) := by
  simp only [inCube, Bool.and_eq_true, sub1_iff]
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

def onB (x : Pt) : Bool := Nat.testBit ((1084696380 : Nat) + (1842775659 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)

def primes : List Cube := [![0, 1, 0, 0, 1, 2], ![0, 1, 0, 0, 2, 0], ![0, 1, 0, 1, 0, 2], ![0, 1, 0, 1, 2, 1], ![0, 1, 0, 2, 0, 0], ![0, 1, 1, 0, 2, 1], ![0, 1, 1, 1, 1, 2], ![0, 1, 2, 2, 1, 1], ![0, 2, 0, 0, 1, 0], ![0, 2, 0, 1, 0, 0], ![0, 2, 0, 1, 1, 1], ![0, 2, 1, 0, 1, 1], ![1, 0, 0, 0, 1, 2], ![1, 0, 0, 0, 2, 1], ![1, 0, 0, 1, 0, 2], ![1, 0, 0, 2, 0, 1], ![1, 0, 1, 0, 0, 2], ![1, 0, 1, 0, 2, 0], ![1, 0, 1, 1, 1, 1], ![1, 0, 1, 2, 0, 0], ![1, 0, 2, 0, 0, 1], ![1, 0, 2, 0, 1, 0], ![1, 0, 2, 1, 0, 0], ![1, 1, 0, 0, 0, 2], ![1, 1, 1, 0, 1, 2], ![1, 1, 1, 1, 0, 1], ![1, 2, 0, 0, 0, 1], ![1, 2, 1, 0, 1, 0], ![2, 0, 0, 0, 0, 1], ![2, 0, 0, 0, 1, 0], ![2, 0, 0, 1, 0, 0], ![2, 0, 1, 0, 0, 0], ![2, 1, 0, 0, 0, 0], ![2, 1, 0, 1, 1, 1], ![2, 1, 1, 0, 1, 1]]

def pts : List Pt := [![false, false, true, false, false, false], ![false, true, true, true, true, false], ![false, false, false, false, false, true], ![false, true, true, false, false, true], ![true, true, true, true, false, true], ![false, false, true, false, true, true], ![false, false, false, true, true, true], ![true, true, false, true, true, true], ![true, false, true, true, true, true], ![true, true, false, false, false, false], ![false, false, false, true, false, false], ![true, false, true, true, false, false], ![false, false, false, false, true, false], ![true, true, true, false, true, false], ![true, true, false, false, false, true], ![true, false, true, false, false, true], ![true, false, false, true, false, true], ![false, true, false, true, false, true], ![true, false, false, false, true, true], ![false, true, false, false, true, true], ![true, true, true, false, true, true], ![false, true, true, true, true, true], ![false, true, false, false, false, false], ![true, false, false, true, false, false], ![false, true, false, true, false, false], ![true, false, false, false, true, false], ![false, true, false, false, true, false], ![true, false, true, false, true, false], ![true, false, true, false, false, false], ![false, true, true, false, true, true], ![false, true, false, true, true, true], ![true, false, false, false, false, true]]

def offs : List Pt := [![false, false, false, false, false, false], ![true, false, false, false, false, false], ![false, true, true, false, false, false], ![true, true, true, false, false, false], ![true, true, false, true, false, false], ![false, false, true, true, false, false], ![false, true, true, true, false, false], ![true, true, true, true, false, false], ![true, true, false, false, true, false], ![false, false, true, false, true, false], ![false, true, true, false, true, false], ![false, false, false, true, true, false], ![true, false, false, true, true, false], ![false, true, false, true, true, false], ![true, true, false, true, true, false], ![false, false, true, true, true, false], ![true, false, true, true, true, false], ![true, true, true, true, true, false], ![false, true, false, false, false, true], ![false, false, true, false, false, true], ![true, true, true, false, false, true], ![false, false, false, true, false, true], ![true, true, false, true, false, true], ![false, false, true, true, false, true], ![true, false, true, true, false, true], ![false, true, true, true, false, true], ![false, false, false, false, true, true], ![true, true, false, false, true, true], ![true, false, true, false, true, true], ![true, false, false, true, true, true], ![false, false, true, true, true, true], ![true, true, true, true, true, true]]

def search : Nat → List Pt → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | b + 1, x :: rest => primes.all (fun p => !(inCube p x) || search b ((x :: rest).filter (fun y => !(inCube p y))))

theorem offs_off : offs.all (fun y => !(onB y)) = true := by
  decide +kernel

theorem dom : ∀ c0 c1 c2 c3 c4 c5 : Fin 3,
    offs.any (fun y => sub1 c0 (y 0) && sub1 c1 (y 1) && sub1 c2 (y 2) && sub1 c3 (y 3) && sub1 c4 (y 4) && sub1 c5 (y 5)) = true ∨
    primes.any (fun p => le1 (p 0) c0 && le1 (p 1) c1 && le1 (p 2) c2 && le1 (p 3) c3 && le1 (p 4) c4 && le1 (p 5) c5) = true := by
  decide +kernel

theorem dom' (c : Cube) (hc : ∀ y : Pt, inCube c y = true → onB y = true) :
    ∃ p ∈ primes, ∀ y : Pt, inCube c y = true → inCube p y = true := by
  rcases dom (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) with h | h
  · obtain ⟨y, hy, hin⟩ := List.any_eq_true.mp h
    have h1 : onB y = true := hc y hin
    have h2 := List.all_eq_true.mp offs_off y hy
    rw [h1] at h2
    exact absurd h2 (by decide)
  · obtain ⟨p, hp, hle⟩ := List.any_eq_true.mp h
    refine ⟨p, hp, fun y hy => ?_⟩
    simp only [inCube, Bool.and_eq_true] at hy hle ⊢
    obtain ⟨⟨⟨⟨⟨l0, l1⟩, l2⟩, l3⟩, l4⟩, l5⟩ := hle
    obtain ⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, y4⟩, y5⟩ := hy
    exact ⟨⟨⟨⟨⟨sub1_mono _ _ _ l0 y0, sub1_mono _ _ _ l1 y1⟩, sub1_mono _ _ _ l2 y2⟩, sub1_mono _ _ _ l3 y3⟩, sub1_mono _ _ _ l4 y4⟩, sub1_mono _ _ _ l5 y5⟩

theorem search_sound : ∀ (b : Nat) (U : List Pt), search b U = true →
    ∀ S : Finset Cube, S.card ≤ b → (∀ c ∈ S, ∀ y : Pt, inCube c y = true → onB y = true) →
      (∀ x ∈ U, ∃ c ∈ S, inCube c x = true) → False := by
  intro b
  induction b with
  | zero =>
    intro U h S hS _ hcov
    cases U with
    | nil => simp [search] at h
    | cons x rest =>
      obtain ⟨c, hc, _⟩ := hcov x (by simp)
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      rw [hS0] at hc
      simp at hc
  | succ b ih =>
    intro U h S hS hval hcov
    cases U with
    | nil => simp [search] at h
    | cons x rest =>
      obtain ⟨c, hc, hcx⟩ := hcov x (by simp)
      obtain ⟨p, hp, hpy⟩ := dom' c (hval c hc)
      have hall : primes.all (fun p => !(inCube p x) || search b ((x :: rest).filter (fun y => !(inCube p y)))) = true := by
        rw [search] at h; exact h
      have hp' := List.all_eq_true.mp hall p hp
      have hpx : inCube p x = true := hpy x hcx
      rw [hpx] at hp'
      simp only [Bool.not_true, Bool.false_or] at hp'
      refine ih _ hp' (S.erase c) ?_ ?_ ?_
      · rw [Finset.card_erase_of_mem hc]; omega
      · intro c' hc'; exact hval c' (Finset.mem_of_mem_erase hc')
      · intro y hy
        have hy' := List.mem_filter.mp hy
        obtain ⟨c', hc', hc'y⟩ := hcov y hy'.1
        refine ⟨c', Finset.mem_erase.mpr ⟨?_, hc'⟩, hc'y⟩
        intro hcc
        rw [hcc] at hc'y
        have h3 := hpy y hc'y
        rw [h3] at hy'
        simp at hy'

theorem pts_on : pts.all onB = true := by
  decide +kernel

theorem search_ok : search 20 pts = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_6368

theorem PEqualNP.Outside.L_lib_6368 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 20 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1084696380 : Nat) + (1842775659 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  have h' : ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 20 ∧ ∀ x : Fin 6 → Bool,
      (Nat.testBit ((1084696380 : Nat) + (1842775659 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
        ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := h
  obtain ⟨cover, hcard, hcov⟩ := h'
  refine PEqualNP.Outside.L_lib_6368.search_sound 20 PEqualNP.Outside.L_lib_6368.pts PEqualNP.Outside.L_lib_6368.search_ok cover hcard ?_ ?_
  · intro c hc y hy
    exact (hcov y).mpr ⟨c, hc, (PEqualNP.Outside.L_lib_6368.inCube_iff c y).mp hy⟩
  · intro x hx
    have hon : PEqualNP.Outside.L_lib_6368.onB x = true := List.all_eq_true.mp PEqualNP.Outside.L_lib_6368.pts_on x hx
    obtain ⟨c, hc, hcx⟩ := (hcov x).mp hon
    exact ⟨c, hc, (PEqualNP.Outside.L_lib_6368.inCube_iff c x).mpr hcx⟩
