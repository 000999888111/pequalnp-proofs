import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61313

abbrev I := Fin 5
abbrev P := I × I
abbrev S := Set P
abbrev G := S × S × Bool

def row (a : Set I) : S := {p | p.1 ∈ a}
def col (a : Set I) : S := {p | p.2 ∈ a}
def free : Set S := {s | (∃ a, s = row a) ∨ (∃ a, s = col a)}
def move (A : Set S) (g : G) : Set S :=
  A ∪ {s | g.1 ∈ A ∧ g.2.1 ∈ A ∧ s = if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1}

private theorem support (gs : List G) (A : Set S) (want : Finset S)
    (hw : ∀ s ∈ want, s ∈ gs.foldl move A) :
    ∃ inp : Finset S, (∀ s ∈ inp, s ∈ A) ∧ inp.card ≤ want.card + gs.length ∧
      ∀ p q : P, (∀ s ∈ inp, p ∈ s → q ∈ s) → ∀ s ∈ want, p ∈ s → q ∈ s := by
  classical
  induction gs generalizing A want with
  | nil => exact ⟨want, hw, by simp, fun _ _ h => h⟩
  | cons g tail ih =>
    obtain ⟨u, hu, hc, hm⟩ := ih (move A g) want hw
    by_cases old : ∀ s ∈ u, s ∈ A
    · exact ⟨u, old, by simp only [List.length_cons]; omega, hm⟩
    push Not at old
    obtain ⟨v, hv, hnew⟩ := old
    obtain oldv | ⟨ha, hb, he⟩ := hu v hv
    · exact (hnew oldv).elim
    let V := insert g.1 (insert g.2.1 (u.erase v))
    refine ⟨V, ?_, ?_, ?_⟩
    · intro s h
      simp only [V, Finset.mem_insert, Finset.mem_erase] at h
      rcases h with rfl | rfl | ⟨hne, hin⟩
      · exact ha
      · exact hb
      · rcases hu s hin with h | ⟨_, _, e⟩
        · exact h
        · exact (hne (e.trans he.symm)).elim
    · have h1 := Finset.card_insert_le g.1 (insert g.2.1 (u.erase v))
      have h2 := Finset.card_insert_le g.2.1 (u.erase v)
      rw [Finset.card_erase_of_mem hv] at h2
      have hp := Finset.card_pos.mpr ⟨v, hv⟩
      dsimp [V]
      omega
    · intro p q H
      apply hm p q
      intro s hs
      by_cases eq : s = v
      · rw [eq, he]
        have h1 := H g.1 (by simp [V])
        have h2 := H g.2.1 (by simp [V])
        cases g.2.2
        · exact Or.imp h1 h2
        · exact fun h => ⟨h1 h.1, h2 h.2⟩
      · exact H s (by simp [V, hs, eq])

private theorem partitionInputs (xs : List S) (h : ∀ s ∈ xs, s ∈ free) :
    ∃ r c : List (Set I), r.length + c.length = xs.length ∧
      ∀ s ∈ xs, (∃ a ∈ r, s = row a) ∨ (∃ a ∈ c, s = col a) := by
  induction xs with
  | nil => exact ⟨[], [], by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨r,c,hl,hm⟩ := ih (fun s hs => h s (by simp [hs]))
    rcases h x (by simp) with ⟨a, hx⟩ | ⟨a, hx⟩
    · refine ⟨a::r,c,by simp; omega, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hin
      · exact Or.inl ⟨a, by simp, hx⟩
      · rcases hm s hin with ⟨b,hb,e⟩ | H
        · exact Or.inl ⟨b, by simp [hb], e⟩
        · exact Or.inr H
    · refine ⟨r,a::c,by simp; omega, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hin
      · exact Or.inr ⟨a, by simp, hx⟩
      · rcases hm s hin with H | ⟨b,hb,e⟩
        · exact Or.inl H
        · exact Or.inr ⟨b, by simp [hb], e⟩

def opts : List (BitVec 25) := [0,30,928,924,27648,26650,26400,25368,753664,720918,688800,656020,642048,608274,575008,541200,15728640,14680078,13631904,12583308,11545600,10496010,9446688,8397064,7569408,6488070,5406880,4325508,3247104,2164738,1082400,0]
def sep (a : BitVec 5) : BitVec 25 := opts.getD a.toNat 0
def can : Nat → BitVec 25 → BitVec 25 → Bool
  | 0, acc, goal => (acc &&& goal) == goal
  | n+1, acc, goal => (acc &&& goal) == goal || opts.any (fun s => can n (acc ||| s) goal)


noncomputable def encode (a : Set I) : BitVec 5 := by
  classical
  exact BitVec.ofBoolListLE [decide (0 ∈ a), decide (1 ∈ a), decide (2 ∈ a),
    decide (3 ∈ a), decide (4 ∈ a)]

private theorem encBit (a : Set I) (i : I) :
    (encode a).getLsbD i.val = true ↔ i ∈ a := by
  classical
  unfold encode
  rw [BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> exact decide_eq_true_iff

private theorem sepBit : ∀ (a : BitVec 5) (i j : I),
    (sep a).getLsbD (5*i.val+j.val) = (a.getLsbD i.val && !a.getLsbD j.val) := by decide +kernel
private theorem avail : ∀ a : BitVec 5, sep a ∈ opts := by decide +kernel

noncomputable def accum : List (Set I) → BitVec 25
  | [] => 0
  | a::as => sep (encode a) ||| accum as

private theorem present (ls : List (Set I)) (a : Set I) (i j : I)
    (h : a ∈ ls) (hi : i ∈ a) (hj : j ∉ a) :
    (accum ls).getLsbD (5*i.val+j.val) = true := by
  induction ls with
  | nil => simp at h
  | cons b bs ih =>
    rw [accum, BitVec.getLsbD_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · left
      have e := (encBit a i).mpr hi
      have f : (encode a).getLsbD j.val = false := by
        cases h' : (encode a).getLsbD j.val with
        | false => rfl
        | true => exact (hj ((encBit a j).mp h')).elim
      rw [sepBit, e, f]; rfl
    · exact Or.inr (ih h)

private theorem covered (ls : List (Set I)) (need : BitVec 25)
    (h : ∀ i j : I, need.getLsbD (5*i.val+j.val) = true →
      ∃ a ∈ ls, i ∈ a ∧ j ∉ a) : accum ls &&& need = need := by
  apply BitVec.eq_of_getLsbD_eq
  intro v hv
  let i : I := ⟨v/5, by omega⟩
  let j : I := ⟨v%5, by omega⟩
  have e : 5*i.val+j.val = v := by dsimp [i,j]; omega
  cases hh : need.getLsbD v with
  | false => simp [BitVec.getLsbD_and, hh]
  | true =>
    obtain ⟨a,ha,hi,hj⟩ := h i j (e.symm ▸ hh)
    have yes := present ls a i j ha hi hj
    rw [e] at yes
    simp [BitVec.getLsbD_and, hh, yes]

private theorem can_of (k : Nat) (ls : List (Set I)) (acc need : BitVec 25)
    (hl : ls.length ≤ k) (hc : (acc ||| accum ls) &&& need = need) : can k acc need = true := by
  induction k generalizing ls acc with
  | zero =>
    cases ls with
    | nil => simpa [can, accum] using hc
    | cons a as => simp at hl
  | succ k ih =>
    rw [can, Bool.or_eq_true]
    cases ls with
    | nil => left; simpa [accum] using hc
    | cons a as =>
      right
      apply List.any_eq_true.mpr
      refine ⟨sep (encode a), avail _, ih as _ (by simpa using hl) ?_⟩
      simpa only [accum, BitVec.or_assoc] using hc

def target : S := {p | Nat.testBit 29079649 (5*p.1.val+p.2.val) = true}
def point (side : Bool) (i t : I) : P := if side then (t,i) else (i,t)
def need (side : Bool) : BitVec 25 := if side then 13297598 else 16510116
private theorem witness : ∀ (side : Bool) (i j : I),
    (need side).getLsbD (5*i.val+j.val) = true →
    ∃ t : I, (point side i t ∈ target ∧ point side j t ∉ target) := by
  unfold target
  change ∀ _ _ _, _ → ∃ _ : I, _ = true ∧ ¬ _ = true
  decide +kernel

private theorem bound (side : Bool) (ls : List (Set I)) (n : Nat)
    (bad : can n 0 (need side) = false)
    (hm : ∀ i j : I, (∀ a ∈ ls, i ∈ a → j ∈ a) → ∀ t : I,
       point side i t ∈ target → point side j t ∈ target) : n < ls.length := by
  by_contra! le
  have hc := covered ls (need side) (by
    intro i j h
    obtain ⟨t, yes, no⟩ := witness side i j h
    by_contra! H
    exact no (hm i j H t yes))
  have hh := can_of n ls 0 (need side) le (by simpa using hc)
  exact Bool.noConfusion (bad.symm.trans hh)

private theorem finish (gs : List G) (len : gs.length ≤ 6) (hit : target ∈ gs.foldl move free) : False := by
  classical
  obtain ⟨u,hu,hc,hm⟩ := support gs free {target} (by simpa using hit)
  obtain ⟨r,c,hl,assigned⟩ := partitionInputs u.toList (by simpa using hu)
  simp only [Finset.card_singleton] at hc
  simp only [Finset.length_toList] at hl
  have order (p q : P) (h : ∀ s ∈ u, p ∈ s → q ∈ s) := hm p q h target (by simp)
  have R : 4 ≤ r.length := by
    apply bound false r 3 (by decide +kernel)
    intro i j H t
    apply order
    intro s hs
    rcases assigned s (Finset.mem_toList.mpr hs) with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact H a ha
    · exact id
  have C : 4 ≤ c.length := by
    apply bound true c 3 (by decide +kernel)
    intro i j H t
    apply order
    intro s hs
    rcases assigned s (Finset.mem_toList.mpr hs) with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact id
    · exact H a ha
  omega

end PEqualNP.Outside.L_meta_61313

theorem PEqualNP.Outside.L_meta_61313 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29079649 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, len, hit⟩
  exact PEqualNP.Outside.L_meta_61313.finish gs len hit
