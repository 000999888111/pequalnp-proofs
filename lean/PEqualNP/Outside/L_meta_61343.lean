import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_meta_61343

abbrev Pt := Fin 5 × Fin 5
abbrev Sig := Set Pt
abbrev Gate := Sig × Sig × Bool

def gateOut (g : Gate) : Sig := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set Sig) (g : Gate) : Set Sig :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = gateOut g}

def Preserves (S : Finset Sig) (p q : Pt) : Prop := ∀ t ∈ S, p ∈ t → q ∈ t

lemma mono_gate (g : Gate) {p q : Pt} (h₁ : p ∈ g.1 → q ∈ g.1)
    (h₂ : p ∈ g.2.1 → q ∈ g.2.1) : p ∈ gateOut g → q ∈ gateOut g := by
  unfold gateOut
  split
  · exact fun h => ⟨h₁ h.1,h₂ h.2⟩
  · exact Or.imp h₁ h₂

theorem slice (gs : List Gate) (A : Set Sig) (F : Finset Sig)
    (h : ∀ t ∈ F, t ∈ gs.foldl step A) :
    ∃ B : Finset Sig, (∀ t ∈ B, t ∈ A) ∧ B.card ≤ F.card + gs.length ∧
      ∀ p q, Preserves B p q → Preserves F p q := by
  classical
  induction gs generalizing A with
  | nil => exact ⟨F,h,by simp,fun _ _ hh => hh⟩
  | cons g gs ih =>
    obtain ⟨B,hs,hsize,hm⟩ := ih (step A g) h
    by_cases hb : ∀ t ∈ B, t ∈ A
    · exact ⟨B,hb,by simp only [List.length_cons]; omega,hm⟩
    · push Not at hb
      obtain ⟨t,ht,hn⟩ := hb
      obtain ⟨h₁,h₂,rfl⟩ := (hs t ht).resolve_left hn
      let D := B.erase (gateOut g)
      let I := insert g.1 (insert g.2.1 D)
      have hD : ∀ t ∈ D, t ∈ A := by
        intro z hz
        obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hz
        exact (hs z hB).elim id (fun hbad => (hne hbad.2.2).elim)
      refine ⟨I,?_,?_,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact h₁
        · rcases Finset.mem_insert.mp hz with rfl|hz
          · exact h₂
          · exact hD z hz
      · have hcard := Finset.card_erase_add_one ht
        have h0 := Finset.card_insert_le g.2.1 D
        have h1 := Finset.card_insert_le g.1 (insert g.2.1 D)
        change (insert g.1 (insert g.2.1 D)).card ≤ F.card + (g::gs).length
        change D.card + 1 = B.card at hcard
        simp only [List.length_cons]; omega
      · intro p q hp
        apply hm
        intro z hz
        by_cases he : z = gateOut g
        · subst z
          exact mono_gate g (hp _ (Finset.mem_insert_self ..))
            (hp _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
        · exact hp z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hz⟩)))

def RowSig (t : Sig) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}
def ColSig (t : Sig) : Prop := ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}




private def packThree (b : Fin 3 → Bool) : Fin 8 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0), by
    have bound (x : Bool) (n : ℕ) : (if x then n else 0) ≤ n := by cases x <;> simp
    have h0 := bound (b 0) 1
    have h1 := bound (b 1) 2
    have h2 := bound (b 2) 4
    omega⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem packThree_mono :
    ∀ a b : Fin 3 → Bool, (packThree a).val &&& (packThree b).val = (packThree a).val →
      ∀ k : Fin 3, a k = true → b k = true := by
  decide +kernel

theorem encodeThree {α : Type*} [DecidableEq α] (S : Finset α) (small : S.card ≤ 3)
    (holds : Fin 5 → α → Prop) :
    ∃ f : Fin 5 → Fin 8, ∀ i j, (f i).val &&& (f j).val = (f i).val →
      ∀ s ∈ S, holds i s → holds j s := by
  classical
  have hcard : Fintype.card ↥S ≤ Fintype.card (Fin 3) := by simpa using small
  obtain ⟨embed⟩ : Nonempty (↥S ↪ Fin 3) := Function.Embedding.nonempty_of_card_le hcard
  let bits (i : Fin 5) (k : Fin 3) : Bool :=
    decide (∃ t : ↥S, embed t = k ∧ holds i t)
  refine ⟨fun i => packThree (bits i), ?_⟩
  intro i j h s hs hi
  let t : ↥S := ⟨s, hs⟩
  have hb : bits i (embed t) = true := by
    exact decide_eq_true ⟨t, rfl, hi⟩
  have hc := packThree_mono (bits i) (bits j) h (embed t) hb
  obtain ⟨u, hu, hj⟩ := of_decide_eq_true hc
  have he : u = t := embed.injective hu
  simpa [he, t] using hj


def hit (i j : Fin 5) : Bool := Nat.testBit 30256321 (5*i.val+j.val)
def target : Sig := {p | hit p.1 p.2 = true}
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem rowCheck : ∀ a b c d e : Fin 8, ¬ (¬ (a.val &&& b.val = a.val) ∧ ¬ (a.val &&& e.val = a.val) ∧ ¬ (b.val &&& a.val = b.val) ∧ ¬ (b.val &&& c.val = b.val) ∧ ¬ (b.val &&& d.val = b.val) ∧ ¬ (b.val &&& e.val = b.val) ∧ ¬ (c.val &&& a.val = c.val) ∧ ¬ (c.val &&& b.val = c.val) ∧ ¬ (c.val &&& e.val = c.val) ∧ ¬ (d.val &&& a.val = d.val) ∧ ¬ (d.val &&& b.val = d.val) ∧ ¬ (d.val &&& c.val = d.val) ∧ ¬ (d.val &&& e.val = d.val) ∧ ¬ (e.val &&& a.val = e.val) ∧ ¬ (e.val &&& b.val = e.val) ∧ ¬ (e.val &&& c.val = e.val) ∧ ¬ (e.val &&& d.val = e.val)) := by decide +kernel

private theorem rowBound (f : Fin 5 → Fin 8)
    (h : ∀ i j, (f i).val &&& (f j).val = (f i).val →
      ∀ k : Fin 5, hit i k = true → hit j k = true) : False := by
  have sep (i j k : Fin 5) (y : hit i k = true)
      (n : hit j k = false) : ¬ ((f i).val &&& (f j).val = (f i).val) := by
    intro e
    have hh := h i j e k y
    simp [n] at hh
  exact rowCheck (f 0) (f 1) (f 2) (f 3) (f 4) ⟨sep 0 1 0 rfl rfl,
    sep 0 4 0 rfl rfl,
    sep 1 0 1 rfl rfl,
    sep 1 2 2 rfl rfl,
    sep 1 3 2 rfl rfl,
    sep 1 4 1 rfl rfl,
    sep 2 0 1 rfl rfl,
    sep 2 1 0 rfl rfl,
    sep 2 4 0 rfl rfl,
    sep 3 0 1 rfl rfl,
    sep 3 1 0 rfl rfl,
    sep 3 2 4 rfl rfl,
    sep 3 4 0 rfl rfl,
    sep 4 0 2 rfl rfl,
    sep 4 1 3 rfl rfl,
    sep 4 2 2 rfl rfl,
    sep 4 3 2 rfl rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem colCheck : ∀ a b c d e : Fin 8, ¬ (¬ (a.val &&& b.val = a.val) ∧ ¬ (a.val &&& c.val = a.val) ∧ ¬ (a.val &&& d.val = a.val) ∧ ¬ (a.val &&& e.val = a.val) ∧ ¬ (b.val &&& a.val = b.val) ∧ ¬ (b.val &&& c.val = b.val) ∧ ¬ (b.val &&& d.val = b.val) ∧ ¬ (b.val &&& e.val = b.val) ∧ ¬ (c.val &&& a.val = c.val) ∧ ¬ (c.val &&& b.val = c.val) ∧ ¬ (c.val &&& d.val = c.val) ∧ ¬ (c.val &&& e.val = c.val) ∧ ¬ (d.val &&& a.val = d.val) ∧ ¬ (d.val &&& b.val = d.val) ∧ ¬ (d.val &&& c.val = d.val) ∧ ¬ (d.val &&& e.val = d.val) ∧ ¬ (e.val &&& a.val = e.val) ∧ ¬ (e.val &&& b.val = e.val) ∧ ¬ (e.val &&& c.val = e.val)) := by decide +kernel

private theorem colBound (f : Fin 5 → Fin 8)
    (h : ∀ i j, (f i).val &&& (f j).val = (f i).val →
      ∀ k : Fin 5, hit k i = true → hit k j = true) : False := by
  have sep (i j k : Fin 5) (y : hit k i = true)
      (n : hit k j = false) : ¬ ((f i).val &&& (f j).val = (f i).val) := by
    intro e
    have hh := h i j e k y
    simp [n] at hh
  exact colCheck (f 0) (f 1) (f 2) (f 3) (f 4) ⟨sep 0 1 0 rfl rfl,
    sep 0 2 0 rfl rfl,
    sep 0 3 0 rfl rfl,
    sep 0 4 0 rfl rfl,
    sep 1 0 1 rfl rfl,
    sep 1 2 2 rfl rfl,
    sep 1 3 1 rfl rfl,
    sep 1 4 1 rfl rfl,
    sep 2 0 1 rfl rfl,
    sep 2 1 4 rfl rfl,
    sep 2 3 1 rfl rfl,
    sep 2 4 1 rfl rfl,
    sep 3 0 4 rfl rfl,
    sep 3 1 4 rfl rfl,
    sep 3 2 2 rfl rfl,
    sep 3 4 2 rfl rfl,
    sep 4 0 4 rfl rfl,
    sep 4 1 4 rfl rfl,
    sep 4 2 3 rfl rfl⟩

theorem lowerBound : ¬ ∃ gs : List Gate, gs.length ≤ 6 ∧ target ∈ gs.foldl step {t | RowSig t ∨ ColSig t} := by
  classical
  rintro ⟨gs,hlen,hT⟩
  obtain ⟨B,hs,hcount,hord⟩ := slice gs _ {target} (by simpa using hT)
  have hm (p q : Pt) (hp : Preserves B p q) : p ∈ target → q ∈ target :=
    hord p q hp target (by simp)
  let R := B.filter RowSig
  let C := B \ R
  have hr : ∀ s ∈ R, RowSig s := fun _ h => (Finset.mem_filter.mp h).2
  have hc : ∀ s ∈ C, ColSig s := by
    intro s h
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp h
    exact (hs s hb).resolve_left (fun h => hn (Finset.mem_filter.mpr ⟨hb,h⟩))
  have split (s : Sig) (h : s ∈ B) : s ∈ R ∨ s ∈ C := by
    by_cases e : s ∈ R
    · exact Or.inl e
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨h,e⟩)
  have hR : 4 ≤ R.card := by
    by_contra! low
    obtain ⟨f, hf⟩ := encodeThree R (by omega) (fun n s => (n, 0) ∈ s)
    apply rowBound f
    intro i j eq k hitI
    have sub := hf i j eq
    apply hm (i, k) (j, k) _ hitI
    intro s hs'
    rcases split s hs' with hl|hrr
    · obtain ⟨a,ha⟩ := hr s hl
      simpa [ha] using sub s hl
    · obtain ⟨a,ha⟩ := hc s hrr
      simp [ha]
  have hC : 4 ≤ C.card := by
    by_contra! low
    obtain ⟨f, hf⟩ := encodeThree C (by omega) (fun n s => (0, n) ∈ s)
    apply colBound f
    intro i j eq k hitI
    have sub := hf i j eq
    apply hm (k, i) (k, j) _ hitI
    intro s hs'
    rcases split s hs' with hl|hrr
    · obtain ⟨a,ha⟩ := hr s hl
      simp [ha]
    · obtain ⟨a,ha⟩ := hc s hrr
      simpa [ha] using sub s hrr
  have hcard : C.card + R.card = B.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  simp only [Finset.card_singleton] at hcount
  omega

end PEqualNP.Outside.L_meta_61343

theorem PEqualNP.Outside.L_meta_61343 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30256321 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  exact PEqualNP.Outside.L_meta_61343.lowerBound
