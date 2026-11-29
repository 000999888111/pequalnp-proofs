import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61495

abbrev I := Fin 5
abbrev P := I × I
abbrev S := Set P
abbrev G := S × S × Bool

def row (a : Set I) : S := {p | p.1 ∈ a}
def col (a : Set I) : S := {p | p.2 ∈ a}
def free : Set S := {s | (∃ a, s = row a) ∨ (∃ a, s = col a)}
def move (A : Set S) (g : G) : Set S :=
  A ∪ {s | g.1 ∈ A ∧ g.2.1 ∈ A ∧ s = if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1}

inductive Trace : Nat → Finset S → Finset S → Prop where
  | done (u) : Trace 0 u u
  | step {n : Nat} (rest : Finset S) (a b v : S) (t : Bool) (want : Finset S)
      (diff : a ≠ b) (ha : a ∉ rest) (hb : b ∉ rest)
      (out : v = if t then a ∩ b else a ∪ b)
      (later : Trace n (insert v rest) want) :
      Trace (n+1) (insert a (insert b rest)) want
private theorem support (gs : List G) (A : Set S) (want : Finset S)
    (hw : ∀ s ∈ want, s ∈ gs.foldl move A) :
    ∃ inp : Finset S, (∀ s ∈ inp, s ∈ A) ∧ inp.card ≤ want.card + gs.length ∧
      (inp.card = want.card + gs.length → Trace gs.length inp want) ∧
      ∀ p q : P, (∀ s ∈ inp, p ∈ s → q ∈ s) → ∀ s ∈ want, p ∈ s → q ∈ s := by
  classical
  induction gs generalizing A want with
  | nil => exact ⟨want, hw, by simp, fun _ => Trace.done _, fun _ _ h => h⟩
  | cons g tail ih =>
    obtain ⟨u, hu, hc, ht, hm⟩ := ih (move A g) want hw
    by_cases old : ∀ s ∈ u, s ∈ A
    · exact ⟨u, old, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, hm⟩
    push Not at old
    obtain ⟨v, hv, hnew⟩ := old
    obtain oldv | ⟨ha, hb, he⟩ := hu v hv
    · exact (hnew oldv).elim
    let V := insert g.1 (insert g.2.1 (u.erase v))
    refine ⟨V, ?_, ?_, ?_, ?_⟩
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
    · intro tight
      let rest := u.erase v
      have ep : rest.card + 1 = u.card := Finset.card_erase_add_one hv
      change (insert g.1 (insert g.2.1 rest)).card = _ at tight
      simp only [List.length_cons] at tight
      have h1 := Finset.card_insert_le g.1 (insert g.2.1 rest)
      have h2 := Finset.card_insert_le g.2.1 rest
      have hna : g.1 ∉ insert g.2.1 rest := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      have hnb : g.2.1 ∉ rest := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight h1
        omega
      simp only [Finset.mem_insert, not_or] at hna
      apply Trace.step rest g.1 g.2.1 v g.2.2 want hna.1 hna.2 hnb he
      rw [show insert v rest = u from Finset.insert_erase hv]
      apply ht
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

def target : S := {p | Nat.testBit 27700417 (5*p.1.val+p.2.val) = true}
def point (side : Bool) (i t : I) : P := if side then (t,i) else (i,t)
def need (side : Bool) : BitVec 25 := if side then 6025150 else 16510898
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

def mask : Nat := 27700417
def negative : Nat := 5854014
def positive : List Nat := [0,6,7,10,11,13,15,17,18,21,23,24]
def compatible (ws : List Nat) : Bool := positive.all fun p =>
  ws.foldl (fun remaining w => if w.testBit p then remaining &&& w else remaining) negative == 0

def choose (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  match ws with
  | [] => false
  | x::xs => f x xs || choose xs (fun y rest => f y (x::rest))

def pairs (ws : List Nat) (f : Nat → Nat → List Nat → Bool) : Bool :=
  match ws with
  | [] => false
  | x::xs => choose xs (fun y rest => f x y rest) || pairs xs (fun a b rest => f a b (x::rest))

def explore : Nat → List Nat → Bool
  | 0, ws => compatible ws
  | k+1, ws => compatible ws && pairs ws (fun a b rest =>
      explore k ((a &&& b)::rest) || explore k ((a ||| b)::rest))

def den (w : Nat) : S := {p | w.testBit (5*p.1.val + p.2.val) = true}
def represents (ws : List Nat) (u : Finset S) := ∀ s ∈ u, ∃ w ∈ ws, den w = s
def monotoneOn (u : Finset S) (z : S) :=
  ∀ p q : P, (∀ s ∈ u, p ∈ s → q ∈ s) → p ∈ z → q ∈ z

private theorem traceMono {n u v} (h : Trace n u v) (z : S) (hz : z ∈ v) : monotoneOn u z := by
  classical
  induction h with
  | done u => exact fun _ _ f => f z hz
  | step rest a b w op want _ _ _ eq next ih =>
    intro p q f
    apply ih hz p q
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [eq]
      have h1 := f a (by simp)
      have h2 := f b (by simp)
      cases op
      · exact Or.imp h1 h2
      · exact fun h => ⟨h1 h.1,h2 h.2⟩
    · exact f x (by simp [hx])

private theorem chooseYes {xs : List Nat} (f : Nat → List Nat → Bool) (w : Nat)
    (hw : w ∈ xs) (h : ∀ ys, (∀ x ∈ xs, x ≠ w → x ∈ ys) → f w ys = true) :
    choose xs f = true := by
  induction xs generalizing f with
  | nil => simp at hw
  | cons x xs ih =>
    rw [choose, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | hw
    · left; apply h; intro y hy ne; exact (List.mem_cons.mp hy).resolve_left ne
    · right
      apply ih _ hw
      intro ys keep
      apply h
      intro y hy ne
      rcases List.mem_cons.mp hy with rfl | yy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (keep y yy ne)

private theorem pairsYes {xs : List Nat} (f : Nat → Nat → List Nat → Bool) (a b : Nat)
    (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b)
    (h : ∀ ys, (∀ x ∈ xs, x ≠ a → x ≠ b → x ∈ ys) → f a b ys = true ∧ f b a ys = true) :
    pairs xs f = true := by
  induction xs generalizing f with
  | nil => simp at ha
  | cons x xs ih =>
    rw [pairs, Bool.or_eq_true]
    by_cases ea : x = a
    · subst x
      left
      apply chooseYes _ b ((List.mem_cons.mp hb).resolve_left ne.symm)
      intro ys hy
      apply (h ys ?_).1
      intro w hw wa wb
      exact hy w ((List.mem_cons.mp hw).resolve_left wa) wb
    by_cases eb : x = b
    · subst x
      left
      apply chooseYes _ a ((List.mem_cons.mp ha).resolve_left ne)
      intro ys hy
      apply (h ys ?_).2
      intro w hw wa wb
      exact hy w ((List.mem_cons.mp hw).resolve_left wb) wa
    · right
      apply ih _ ((List.mem_cons.mp ha).resolve_left (Ne.symm ea))
        ((List.mem_cons.mp hb).resolve_left (Ne.symm eb))
      intro ys hy
      apply h
      intro w hw wa wb
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hy w hw wa wb)
private theorem keepBit (ws : List Nat) (rem p q : Nat)
    (h : (ws.foldl (fun r w => if w.testBit p then r &&& w else r) rem).testBit q = true) :
    rem.testBit q = true ∧ ∀ w ∈ ws, w.testBit p = true → w.testBit q = true := by
  induction ws generalizing rem with
  | nil => exact ⟨h, by simp⟩
  | cons w ws ih =>
    obtain ⟨keep,tail⟩ := ih _ h
    cases e : w.testBit p <;> simp only [e, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_and, Bool.and_eq_true] at keep
    · exact ⟨keep, by intro v hv; rcases List.mem_cons.mp hv with rfl | hx
                      · simp [e]
                      · exact tail v hx⟩
    · exact ⟨keep.1, by intro v hv; rcases List.mem_cons.mp hv with rfl | hx
                        · exact fun _ => keep.2
                        · exact tail v hx⟩

def pix (i : Nat) (hi : i < 25) : P := (⟨i/5, by omega⟩, ⟨i%5,by omega⟩)
private theorem unpix (i : Nat) (hi : i < 25) : 5*(pix i hi).1.val+(pix i hi).2.val = i := by
  dsimp [pix]; omega

private theorem validCore {u ws} (rep : represents ws u) (m : monotoneOn u (den mask)) :
    compatible ws = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hpos : ∀ p ∈ positive, p < 25 ∧ mask.testBit p = true := by decide +kernel
  obtain ⟨hp25,py⟩ := hpos p hp
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Nat.zero_testBit]
  cases hq : (ws.foldl (fun r w => if w.testBit p then r &&& w else r) negative).testBit q with
  | false => rfl
  | true =>
    obtain ⟨nq, keep⟩ := keepBit ws negative p q hq
    have hq25 : q < 25 := by
      by_contra! H
      have lb : 2^25 ≤ 2^q := Nat.pow_le_pow_right (by decide) H
      have small : negative < 2^25 := by decide
      rw [Nat.testBit_lt_two_pow (by omega)] at nq
      contradiction
    have neg : ∀ q : Fin 25, negative.testBit q.val = true → mask.testBit q.val = false := by decide +kernel
    have no := neg ⟨q,hq25⟩ nq
    have yes := m (pix p hp25) (pix q hq25) (by
      intro s hs
      obtain ⟨w,hw,rfl⟩ := rep s hs
      change w.testBit _ = true → w.testBit _ = true
      rw [unpix,unpix]
      exact keep w hw) (by change mask.testBit _ = true; rwa [unpix])
    change mask.testBit _ = true at yes
    rw [unpix, no] at yes
    contradiction

private theorem traceYes {n u v} (h : Trace n u v) (hz : den mask ∈ v) (ws : List Nat)
    (rep : represents ws u) : explore n ws = true := by
  classical
  have ok := validCore rep (traceMono h _ hz)
  induction h generalizing ws with
  | done => exact ok
  | @step n rest a b w t want ne na nb eq later ih =>
    obtain ⟨x,hx,ex⟩ := rep a (by simp)
    obtain ⟨y,hy,ey⟩ := rep b (by simp)
    rw [explore, ok, Bool.true_and]
    apply pairsYes _ x y hx hy (by rintro rfl; exact ne (ex.symm.trans ey))
    intro ys keep
    have repRest : represents ys rest := by
      intro s hs
      obtain ⟨z,hz',ez⟩ := rep s (by simp [hs])
      refine ⟨z,keep z hz' ?_ ?_,ez⟩
      · rintro rfl; exact na (ex ▸ ez.symm ▸ hs)
      · rintro rfl; exact nb (ey ▸ ez.symm ▸ hs)
    let z := if t then x &&& y else x ||| y
    have denz : den z = w := by
      rw [eq, ← ex, ← ey]
      ext p
      cases t <;> simp [z,den, Nat.testBit_or, Nat.testBit_and]
    have rep' : represents (z::ys) (insert w rest) := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨z,by simp,denz⟩
      · obtain ⟨v,hv,e⟩ := repRest s hs
        exact ⟨v,by simp [hv],e⟩
    have sub := ih hz (z::ys) rep' (validCore rep' (traceMono later _ hz))
    cases t <;> simp_all only [z, Bool.false_eq_true, ite_false, ite_true, Nat.and_comm y x, Nat.or_comm y x,
      Bool.or_true, Bool.true_or, and_self]
abbrev B := BitVec 5
def raw : List B := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
def signature : List B → BitVec 25
  | [] => 0
  | a::as => sep a ||| signature as

def families : List B → Nat → BitVec 25 → BitVec 25 → List (List B)
  | [], _, acc, goal => if acc &&& goal = goal then [[]] else []
  | _::_, 0, acc, goal => if acc &&& goal = goal then [[]] else []
  | x::xs, k+1, acc, goal =>
    (families xs k (acc ||| sep x) goal).map (x::·) ++ families xs (k+1) acc goal

private theorem listed {xs ys : List B} (sub : ys.Sublist xs) (k : Nat) (acc goal : BitVec 25)
    (hl : ys.length ≤ k) (hc : (acc ||| signature ys) &&& goal = goal) :
    ys ∈ families xs k acc goal := by
  induction sub generalizing k acc with
  | slnil => simpa [families, signature] using hc
  | @cons l₁ l₂ x h ih =>
    cases k with
    | zero =>
      have e : l₁ = [] := List.length_eq_zero_iff.mp (by omega)
      subst l₁
      simpa [families, signature] using hc
    | succ k =>
      exact List.mem_append_right _ (ih _ _ hl hc)
  | @cons_cons l₁ l₂ x h ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨_,ih _ _ (by simpa using hl) (by simpa [signature, BitVec.or_assoc] using hc), rfl⟩

private theorem sigBit (ls : List B) (x : B) (h : x ∈ ls) (v : Nat)
    (bit : (sep x).getLsbD v = true) : (signature ls).getLsbD v = true := by
  induction ls with
  | nil => simp at h
  | cons a as ih =>
    rw [signature,BitVec.getLsbD_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl bit
    · exact Or.inr (ih h)

private theorem canonical (ls : List (Set I)) (g : BitVec 25) (hl : ls.length ≤ 4)
    (H : ∀ i j : I, g.getLsbD (5*i.val+j.val) = true → ∃ a ∈ ls, i ∈ a ∧ j ∉ a) :
    ∃ ms ∈ families raw 4 0 g, ∀ a ∈ ls, encode a ∈ ms := by
  classical
  let all := ls.map encode
  let ms := raw.filter (· ∈ all)
  have allRaw : ∀ b : B, b ∈ raw := by decide +kernel
  have noRep : raw.Nodup := by decide +kernel
  have mem (a : Set I) (ha : a ∈ ls) : encode a ∈ ms :=
    List.mem_filter.mpr ⟨allRaw _, by simpa [all] using List.mem_map_of_mem (f := encode) ha⟩
  refine ⟨ms,listed (List.filter_sublist ..) _ _ _ ?_ ?_,mem⟩
  · have le := (List.subperm_of_subset (noRep.filter _) (show ms ⊆ all from
         fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)).length_le
    simpa [all] using le.trans (by simpa [all] using hl)
  · change ((0#25) ||| signature ms) &&& g = g
    rw [BitVec.zero_or]
    apply BitVec.eq_of_getLsbD_eq
    intro v hv
    cases hvv : g.getLsbD v with
    | false => simp [BitVec.getLsbD_and,hvv]
    | true =>
      let i : I := ⟨v/5,by omega⟩
      let j : I := ⟨v%5,by omega⟩
      have e : 5*i.val+j.val = v := by dsimp [i,j]; omega
      obtain ⟨a,ha,hi,hj⟩ := H i j (e.symm ▸ hvv)
      have nb : (encode a).getLsbD j.val = false := by
        cases h : (encode a).getLsbD j.val with
        | false => rfl
        | true => exact (hj ((encBit a j).mp h)).elim
      have b := sigBit ms _ (mem a ha) v (by rw [← e,sepBit,(encBit a i).mpr hi,nb]; rfl)
      simp [BitVec.getLsbD_and,hvv,b]

def wire (side : Bool) (x : B) : Nat := if side then x.toNat * 1082401 else
  [0,1,2,3,4].foldl (fun s i => if x.getLsbD i then s ||| (31 <<< (5*i)) else s) 0

private theorem wireBit : ∀ (side : Bool) (b : B) (i j : I),
    (wire side b).testBit (5*i.val+j.val) = b.getLsbD (if side then j.val else i.val) := by decide +kernel

private theorem denRow (a : Set I) : den (wire false (encode a)) = row a := by
  ext p
  exact (congrArg (· = true) (wireBit false (encode a) p.1 p.2)).to_iff.trans (encBit a p.1)
private theorem denCol (a : Set I) : den (wire true (encode a)) = col a := by
  ext p
  exact (congrArg (· = true) (wireBit true (encode a) p.1 p.2)).to_iff.trans (encBit a p.2)
def rs : List (List B) := [[2,13,20,24],[2,13,20,26],[2,13,22,24],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,10,18,28],[5,10,19,28],[5,10,22,24],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,24],[5,14,18,25],[5,14,19,24],[6,9,18,28],[6,9,19,28],[6,9,20,26],[6,9,21,26],[6,10,13,16],[6,11,17,28],[6,11,21,24],[6,13,16,26],[6,13,17,26],[6,13,18,24],[6,13,19,24],[6,13,20,26],[6,13,21,26],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,13,20,26],[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]]
private theorem rsRest32 : families [] 4 0 16510898 = [] := rfl
private theorem rsPick31 : families [] 3 (0 ||| sep 31) 16510898 = [] := by decide +kernel
private theorem rsRest31 : families [31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((31 : B)::·) ++ r) rsPick31 rsRest32
private theorem rsPick30 : families [31] 3 (0 ||| sep 30) 16510898 = [] := by decide +kernel
private theorem rsRest30 : families [30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((30 : B)::·) ++ r) rsPick30 rsRest31
private theorem rsPick29 : families [30,31] 3 (0 ||| sep 29) 16510898 = [] := by decide +kernel
private theorem rsRest29 : families [29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((29 : B)::·) ++ r) rsPick29 rsRest30
private theorem rsPick28 : families [29,30,31] 3 (0 ||| sep 28) 16510898 = [] := by decide +kernel
private theorem rsRest28 : families [28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((28 : B)::·) ++ r) rsPick28 rsRest29
private theorem rsPick27 : families [28,29,30,31] 3 (0 ||| sep 27) 16510898 = [] := by decide +kernel
private theorem rsRest27 : families [27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((27 : B)::·) ++ r) rsPick27 rsRest28
private theorem rsPick26 : families [27,28,29,30,31] 3 (0 ||| sep 26) 16510898 = [] := by decide +kernel
private theorem rsRest26 : families [26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((26 : B)::·) ++ r) rsPick26 rsRest27
private theorem rsPick25 : families [26,27,28,29,30,31] 3 (0 ||| sep 25) 16510898 = [] := by decide +kernel
private theorem rsRest25 : families [25,26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((25 : B)::·) ++ r) rsPick25 rsRest26
private theorem rsPick24 : families [25,26,27,28,29,30,31] 3 (0 ||| sep 24) 16510898 = [] := by decide +kernel
private theorem rsRest24 : families [24,25,26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((24 : B)::·) ++ r) rsPick24 rsRest25
private theorem rsPick23 : families [24,25,26,27,28,29,30,31] 3 (0 ||| sep 23) 16510898 = [] := by decide +kernel
private theorem rsRest23 : families [23,24,25,26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((23 : B)::·) ++ r) rsPick23 rsRest24
private theorem rsPick22 : families [23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 22) 16510898 = [] := by decide +kernel
private theorem rsRest22 : families [22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((22 : B)::·) ++ r) rsPick22 rsRest23
private theorem rsPick21 : families [22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 21) 16510898 = [] := by decide +kernel
private theorem rsRest21 : families [21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((21 : B)::·) ++ r) rsPick21 rsRest22
private theorem rsPick20 : families [21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 20) 16510898 = [] := by decide +kernel
private theorem rsRest20 : families [20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((20 : B)::·) ++ r) rsPick20 rsRest21
private theorem rsPick19 : families [20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 19) 16510898 = [] := by decide +kernel
private theorem rsRest19 : families [19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((19 : B)::·) ++ r) rsPick19 rsRest20
private theorem rsPick18 : families [19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 18) 16510898 = [] := by decide +kernel
private theorem rsRest18 : families [18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((18 : B)::·) ++ r) rsPick18 rsRest19
private theorem rsPick17 : families [18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 17) 16510898 = [] := by decide +kernel
private theorem rsRest17 : families [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((17 : B)::·) ++ r) rsPick17 rsRest18
private theorem rsPick16 : families [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 16) 16510898 = [] := by decide +kernel
private theorem rsRest16 : families [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((16 : B)::·) ++ r) rsPick16 rsRest17
private theorem rsPick15 : families [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 15) 16510898 = [[22,26,29]] := by decide +kernel
private theorem rsRest15 : families [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((15 : B)::·) ++ r) rsPick15 rsRest16
private theorem rsPick14 : families [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 14) 16510898 = [] := by decide +kernel
private theorem rsRest14 : families [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((14 : B)::·) ++ r) rsPick14 rsRest15
private theorem rsPick13 : families [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 13) 16510898 = [] := by decide +kernel
private theorem rsRest13 : families [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((13 : B)::·) ++ r) rsPick13 rsRest14
private theorem rsPick12 : families [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 12) 16510898 = [] := by decide +kernel
private theorem rsRest12 : families [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((12 : B)::·) ++ r) rsPick12 rsRest13
private theorem rsPick11 : families [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 11) 16510898 = [[12,17,22],[12,18,21],[12,22,25],[13,22,24]] := by decide +kernel
private theorem rsRest11 : families [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((11 : B)::·) ++ r) rsPick11 rsRest12
private theorem rsPick10 : families [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 10) 16510898 = [[13,16,22],[13,17,22],[13,18,20],[13,19,20],[13,22,24],[13,22,25]] := by decide +kernel
private theorem rsRest10 : families [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((10 : B)::·) ++ r) rsPick10 rsRest11
private theorem rsPick9 : families [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 9) 16510898 = [[14,18,20],[14,18,21],[14,19,20]] := by decide +kernel
private theorem rsRest9 : families [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((9 : B)::·) ++ r) rsPick9 rsRest10
private theorem rsPick8 : families [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 8) 16510898 = [] := by decide +kernel
private theorem rsRest8 : families [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((8 : B)::·) ++ r) rsPick8 rsRest9
private theorem rsPick7 : families [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 7) 16510898 = [[9,18,28],[9,20,26],[10,17,28],[10,20,25],[12,17,26],[12,18,25],[12,21,26],[13,20,26]] := by decide +kernel
private theorem rsRest7 : families [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,13,20,26],[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((7 : B)::·) ++ r) rsPick7 rsRest8
private theorem rsPick6 : families [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 6) 16510898 = [[9,18,28],[9,19,28],[9,20,26],[9,21,26],[10,13,16],[11,17,28],[11,21,24],[13,16,26],[13,17,26],[13,18,24],[13,19,24],[13,20,26],[13,21,26]] := by decide +kernel
private theorem rsRest6 : families [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[6,9,18,28],[6,9,19,28],[6,9,20,26],[6,9,21,26],[6,10,13,16],[6,11,17,28],[6,11,21,24],[6,13,16,26],[6,13,17,26],[6,13,18,24],[6,13,19,24],[6,13,20,26],[6,13,21,26],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,13,20,26],[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((6 : B)::·) ++ r) rsPick6 rsRest7
private theorem rsPick5 : families [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 5) 16510898 = [[10,18,28],[10,19,28],[10,22,24],[10,22,25],[11,18,28],[11,22,24],[14,18,24],[14,18,25],[14,19,24]] := by decide +kernel
private theorem rsRest5 : families [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[5,10,18,28],[5,10,19,28],[5,10,22,24],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,24],[5,14,18,25],[5,14,19,24],[6,9,18,28],[6,9,19,28],[6,9,20,26],[6,9,21,26],[6,10,13,16],[6,11,17,28],[6,11,21,24],[6,13,16,26],[6,13,17,26],[6,13,18,24],[6,13,19,24],[6,13,20,26],[6,13,21,26],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,13,20,26],[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((5 : B)::·) ++ r) rsPick5 rsRest6
private theorem rsPick4 : families [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 4) 16510898 = [] := by decide +kernel
private theorem rsRest4 : families [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[5,10,18,28],[5,10,19,28],[5,10,22,24],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,24],[5,14,18,25],[5,14,19,24],[6,9,18,28],[6,9,19,28],[6,9,20,26],[6,9,21,26],[6,10,13,16],[6,11,17,28],[6,11,21,24],[6,13,16,26],[6,13,17,26],[6,13,18,24],[6,13,19,24],[6,13,20,26],[6,13,21,26],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,13,20,26],[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((4 : B)::·) ++ r) rsPick4 rsRest5
private theorem rsPick3 : families [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 3) 16510898 = [[12,21,26],[12,22,25],[13,20,26],[13,22,24],[14,20,25],[14,21,24]] := by decide +kernel
private theorem rsRest3 : families [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,10,18,28],[5,10,19,28],[5,10,22,24],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,24],[5,14,18,25],[5,14,19,24],[6,9,18,28],[6,9,19,28],[6,9,20,26],[6,9,21,26],[6,10,13,16],[6,11,17,28],[6,11,21,24],[6,13,16,26],[6,13,17,26],[6,13,18,24],[6,13,19,24],[6,13,20,26],[6,13,21,26],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,13,20,26],[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((3 : B)::·) ++ r) rsPick3 rsRest4
private theorem rsPick2 : families [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 2) 16510898 = [[13,20,24],[13,20,26],[13,22,24]] := by decide +kernel
private theorem rsRest2 : families [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[2,13,20,24],[2,13,20,26],[2,13,22,24],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,10,18,28],[5,10,19,28],[5,10,22,24],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,24],[5,14,18,25],[5,14,19,24],[6,9,18,28],[6,9,19,28],[6,9,20,26],[6,9,21,26],[6,10,13,16],[6,11,17,28],[6,11,21,24],[6,13,16,26],[6,13,17,26],[6,13,18,24],[6,13,19,24],[6,13,20,26],[6,13,21,26],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,13,20,26],[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((2 : B)::·) ++ r) rsPick2 rsRest3
private theorem rsPick1 : families [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 1) 16510898 = [] := by decide +kernel
private theorem rsRest1 : families [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[2,13,20,24],[2,13,20,26],[2,13,22,24],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,10,18,28],[5,10,19,28],[5,10,22,24],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,24],[5,14,18,25],[5,14,19,24],[6,9,18,28],[6,9,19,28],[6,9,20,26],[6,9,21,26],[6,10,13,16],[6,11,17,28],[6,11,21,24],[6,13,16,26],[6,13,17,26],[6,13,18,24],[6,13,19,24],[6,13,20,26],[6,13,21,26],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,13,20,26],[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((1 : B)::·) ++ r) rsPick1 rsRest2
private theorem rsPick0 : families [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 0) 16510898 = [] := by decide +kernel
private theorem rsRest0 : families [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 16510898 = [[2,13,20,24],[2,13,20,26],[2,13,22,24],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,10,18,28],[5,10,19,28],[5,10,22,24],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,24],[5,14,18,25],[5,14,19,24],[6,9,18,28],[6,9,19,28],[6,9,20,26],[6,9,21,26],[6,10,13,16],[6,11,17,28],[6,11,21,24],[6,13,16,26],[6,13,17,26],[6,13,18,24],[6,13,19,24],[6,13,20,26],[6,13,21,26],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,13,20,26],[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,16,22],[10,13,17,22],[10,13,18,20],[10,13,19,20],[10,13,22,24],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24],[15,22,26,29]] := congrArg₂ (fun (l r : List (List B)) => l.map ((0 : B)::·) ++ r) rsPick0 rsRest1
def cs : List (List B) := [[1,6,12,26],[1,6,13,26],[1,7,12,26],[3,4,9,26],[3,4,13,26],[3,5,12,26],[3,5,14,24],[3,6,13,24],[3,6,13,26],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,13,22,26],[3,14,20,25],[3,14,21,24],[4,7,9,26],[5,6,9,26],[5,6,11,24],[5,9,14,18],[5,10,19,28],[5,10,22,25],[5,11,12,18],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[6,13,19,26],[7,9,12,18],[7,9,12,26],[7,9,18,28],[7,9,20,26],[7,9,26,28],[7,10,17,28],[7,10,20,25],[7,10,25,28],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,27,30],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]]
private theorem csRest32 : families [] 4 0 6025150 = [] := rfl
private theorem csPick31 : families [] 3 (0 ||| sep 31) 6025150 = [] := by decide +kernel
private theorem csRest31 : families [31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((31 : B)::·) ++ r) csPick31 csRest32
private theorem csPick30 : families [31] 3 (0 ||| sep 30) 6025150 = [] := by decide +kernel
private theorem csRest30 : families [30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((30 : B)::·) ++ r) csPick30 csRest31
private theorem csPick29 : families [30,31] 3 (0 ||| sep 29) 6025150 = [] := by decide +kernel
private theorem csRest29 : families [29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((29 : B)::·) ++ r) csPick29 csRest30
private theorem csPick28 : families [29,30,31] 3 (0 ||| sep 28) 6025150 = [] := by decide +kernel
private theorem csRest28 : families [28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((28 : B)::·) ++ r) csPick28 csRest29
private theorem csPick27 : families [28,29,30,31] 3 (0 ||| sep 27) 6025150 = [] := by decide +kernel
private theorem csRest27 : families [27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((27 : B)::·) ++ r) csPick27 csRest28
private theorem csPick26 : families [27,28,29,30,31] 3 (0 ||| sep 26) 6025150 = [] := by decide +kernel
private theorem csRest26 : families [26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((26 : B)::·) ++ r) csPick26 csRest27
private theorem csPick25 : families [26,27,28,29,30,31] 3 (0 ||| sep 25) 6025150 = [] := by decide +kernel
private theorem csRest25 : families [25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((25 : B)::·) ++ r) csPick25 csRest26
private theorem csPick24 : families [25,26,27,28,29,30,31] 3 (0 ||| sep 24) 6025150 = [] := by decide +kernel
private theorem csRest24 : families [24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((24 : B)::·) ++ r) csPick24 csRest25
private theorem csPick23 : families [24,25,26,27,28,29,30,31] 3 (0 ||| sep 23) 6025150 = [] := by decide +kernel
private theorem csRest23 : families [23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((23 : B)::·) ++ r) csPick23 csRest24
private theorem csPick22 : families [23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 22) 6025150 = [] := by decide +kernel
private theorem csRest22 : families [22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((22 : B)::·) ++ r) csPick22 csRest23
private theorem csPick21 : families [22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 21) 6025150 = [] := by decide +kernel
private theorem csRest21 : families [21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((21 : B)::·) ++ r) csPick21 csRest22
private theorem csPick20 : families [21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 20) 6025150 = [] := by decide +kernel
private theorem csRest20 : families [20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((20 : B)::·) ++ r) csPick20 csRest21
private theorem csPick19 : families [20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 19) 6025150 = [] := by decide +kernel
private theorem csRest19 : families [19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((19 : B)::·) ++ r) csPick19 csRest20
private theorem csPick18 : families [19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 18) 6025150 = [] := by decide +kernel
private theorem csRest18 : families [18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((18 : B)::·) ++ r) csPick18 csRest19
private theorem csPick17 : families [18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 17) 6025150 = [] := by decide +kernel
private theorem csRest17 : families [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((17 : B)::·) ++ r) csPick17 csRest18
private theorem csPick16 : families [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 16) 6025150 = [] := by decide +kernel
private theorem csRest16 : families [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((16 : B)::·) ++ r) csPick16 csRest17
private theorem csPick15 : families [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 15) 6025150 = [] := by decide +kernel
private theorem csRest15 : families [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((15 : B)::·) ++ r) csPick15 csRest16
private theorem csPick14 : families [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 14) 6025150 = [] := by decide +kernel
private theorem csRest14 : families [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((14 : B)::·) ++ r) csPick14 csRest15
private theorem csPick13 : families [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 13) 6025150 = [] := by decide +kernel
private theorem csRest13 : families [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((13 : B)::·) ++ r) csPick13 csRest14
private theorem csPick12 : families [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 12) 6025150 = [] := by decide +kernel
private theorem csRest12 : families [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [] := congrArg₂ (fun (l r : List (List B)) => l.map ((12 : B)::·) ++ r) csPick12 csRest13
private theorem csPick11 : families [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 11) 6025150 = [[12,17,22],[12,18,21]] := by decide +kernel
private theorem csRest11 : families [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((11 : B)::·) ++ r) csPick11 csRest12
private theorem csPick10 : families [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 10) 6025150 = [[13,17,22],[13,19,20],[13,19,22]] := by decide +kernel
private theorem csRest10 : families [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((10 : B)::·) ++ r) csPick10 csRest11
private theorem csPick9 : families [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 9) 6025150 = [[14,18,21],[14,19,20]] := by decide +kernel
private theorem csRest9 : families [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((9 : B)::·) ++ r) csPick9 csRest10
private theorem csPick8 : families [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 8) 6025150 = [] := by decide +kernel
private theorem csRest8 : families [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((8 : B)::·) ++ r) csPick8 csRest9
private theorem csPick7 : families [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 7) 6025150 = [[9,12,18],[9,12,26],[9,18,28],[9,20,26],[9,26,28],[10,17,28],[10,20,25],[10,25,28],[12,17,26],[12,18,25],[12,25,26],[13,27,30]] := by decide +kernel
private theorem csRest7 : families [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[7,9,12,18],[7,9,12,26],[7,9,18,28],[7,9,20,26],[7,9,26,28],[7,10,17,28],[7,10,20,25],[7,10,25,28],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,27,30],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((7 : B)::·) ++ r) csPick7 csRest8
private theorem csPick6 : families [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 6) 6025150 = [[9,19,28],[9,21,26],[11,17,28],[11,21,24],[13,17,26],[13,19,24],[13,19,26]] := by decide +kernel
private theorem csRest6 : families [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[6,13,19,26],[7,9,12,18],[7,9,12,26],[7,9,18,28],[7,9,20,26],[7,9,26,28],[7,10,17,28],[7,10,20,25],[7,10,25,28],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,27,30],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((6 : B)::·) ++ r) csPick6 csRest7
private theorem csPick5 : families [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 5) 6025150 = [[6,9,26],[6,11,24],[9,14,18],[10,19,28],[10,22,25],[11,12,18],[11,18,28],[11,22,24],[14,18,25],[14,19,24]] := by decide +kernel
private theorem csRest5 : families [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[5,6,9,26],[5,6,11,24],[5,9,14,18],[5,10,19,28],[5,10,22,25],[5,11,12,18],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[6,13,19,26],[7,9,12,18],[7,9,12,26],[7,9,18,28],[7,9,20,26],[7,9,26,28],[7,10,17,28],[7,10,20,25],[7,10,25,28],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,27,30],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((5 : B)::·) ++ r) csPick5 csRest6
private theorem csPick4 : families [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 4) 6025150 = [[7,9,26]] := by decide +kernel
private theorem csRest4 : families [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[4,7,9,26],[5,6,9,26],[5,6,11,24],[5,9,14,18],[5,10,19,28],[5,10,22,25],[5,11,12,18],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[6,13,19,26],[7,9,12,18],[7,9,12,26],[7,9,18,28],[7,9,20,26],[7,9,26,28],[7,10,17,28],[7,10,20,25],[7,10,25,28],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,27,30],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((4 : B)::·) ++ r) csPick4 csRest5
private theorem csPick3 : families [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 3) 6025150 = [[4,9,26],[4,13,26],[5,12,26],[5,14,24],[6,13,24],[6,13,26],[12,21,26],[12,22,25],[13,20,26],[13,22,24],[13,22,26],[14,20,25],[14,21,24]] := by decide +kernel
private theorem csRest3 : families [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[3,4,9,26],[3,4,13,26],[3,5,12,26],[3,5,14,24],[3,6,13,24],[3,6,13,26],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,13,22,26],[3,14,20,25],[3,14,21,24],[4,7,9,26],[5,6,9,26],[5,6,11,24],[5,9,14,18],[5,10,19,28],[5,10,22,25],[5,11,12,18],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[6,13,19,26],[7,9,12,18],[7,9,12,26],[7,9,18,28],[7,9,20,26],[7,9,26,28],[7,10,17,28],[7,10,20,25],[7,10,25,28],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,27,30],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((3 : B)::·) ++ r) csPick3 csRest4
private theorem csPick2 : families [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 2) 6025150 = [] := by decide +kernel
private theorem csRest2 : families [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[3,4,9,26],[3,4,13,26],[3,5,12,26],[3,5,14,24],[3,6,13,24],[3,6,13,26],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,13,22,26],[3,14,20,25],[3,14,21,24],[4,7,9,26],[5,6,9,26],[5,6,11,24],[5,9,14,18],[5,10,19,28],[5,10,22,25],[5,11,12,18],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[6,13,19,26],[7,9,12,18],[7,9,12,26],[7,9,18,28],[7,9,20,26],[7,9,26,28],[7,10,17,28],[7,10,20,25],[7,10,25,28],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,27,30],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((2 : B)::·) ++ r) csPick2 csRest3
private theorem csPick1 : families [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 1) 6025150 = [[6,12,26],[6,13,26],[7,12,26]] := by decide +kernel
private theorem csRest1 : families [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[1,6,12,26],[1,6,13,26],[1,7,12,26],[3,4,9,26],[3,4,13,26],[3,5,12,26],[3,5,14,24],[3,6,13,24],[3,6,13,26],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,13,22,26],[3,14,20,25],[3,14,21,24],[4,7,9,26],[5,6,9,26],[5,6,11,24],[5,9,14,18],[5,10,19,28],[5,10,22,25],[5,11,12,18],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[6,13,19,26],[7,9,12,18],[7,9,12,26],[7,9,18,28],[7,9,20,26],[7,9,26,28],[7,10,17,28],[7,10,20,25],[7,10,25,28],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,27,30],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((1 : B)::·) ++ r) csPick1 csRest2
private theorem csPick0 : families [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 3 (0 ||| sep 0) 6025150 = [] := by decide +kernel
private theorem csRest0 : families [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] 4 0 6025150 = [[1,6,12,26],[1,6,13,26],[1,7,12,26],[3,4,9,26],[3,4,13,26],[3,5,12,26],[3,5,14,24],[3,6,13,24],[3,6,13,26],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,13,22,26],[3,14,20,25],[3,14,21,24],[4,7,9,26],[5,6,9,26],[5,6,11,24],[5,9,14,18],[5,10,19,28],[5,10,22,25],[5,11,12,18],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[6,13,19,26],[7,9,12,18],[7,9,12,26],[7,9,18,28],[7,9,20,26],[7,9,26,28],[7,10,17,28],[7,10,20,25],[7,10,25,28],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,27,30],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21]] := congrArg₂ (fun (l r : List (List B)) => l.map ((0 : B)::·) ++ r) csPick0 csRest1
private theorem search0 (c : List B) (hc : c ∈ cs) : explore 7 (([2,13,20,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search1 (c : List B) (hc : c ∈ cs) : explore 7 (([2,13,20,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search2 (c : List B) (hc : c ∈ cs) : explore 7 (([2,13,22,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search3 (c : List B) (hc : c ∈ cs) : explore 7 (([3,12,21,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search4 (c : List B) (hc : c ∈ cs) : explore 7 (([3,12,22,25].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search5 (c : List B) (hc : c ∈ cs) : explore 7 (([3,13,20,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search6 (c : List B) (hc : c ∈ cs) : explore 7 (([3,13,22,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search7 (c : List B) (hc : c ∈ cs) : explore 7 (([3,14,20,25].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search8 (c : List B) (hc : c ∈ cs) : explore 7 (([3,14,21,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search9 (c : List B) (hc : c ∈ cs) : explore 7 (([5,10,18,28].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search10 (c : List B) (hc : c ∈ cs) : explore 7 (([5,10,19,28].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search11 (c : List B) (hc : c ∈ cs) : explore 7 (([5,10,22,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search12 (c : List B) (hc : c ∈ cs) : explore 7 (([5,10,22,25].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search13 (c : List B) (hc : c ∈ cs) : explore 7 (([5,11,18,28].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search14 (c : List B) (hc : c ∈ cs) : explore 7 (([5,11,22,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search15 (c : List B) (hc : c ∈ cs) : explore 7 (([5,14,18,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search16 (c : List B) (hc : c ∈ cs) : explore 7 (([5,14,18,25].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search17 (c : List B) (hc : c ∈ cs) : explore 7 (([5,14,19,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search18 (c : List B) (hc : c ∈ cs) : explore 7 (([6,9,18,28].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search19 (c : List B) (hc : c ∈ cs) : explore 7 (([6,9,19,28].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search20 (c : List B) (hc : c ∈ cs) : explore 7 (([6,9,20,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search21 (c : List B) (hc : c ∈ cs) : explore 7 (([6,9,21,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search22 (c : List B) (hc : c ∈ cs) : explore 7 (([6,10,13,16].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search23 (c : List B) (hc : c ∈ cs) : explore 7 (([6,11,17,28].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search24 (c : List B) (hc : c ∈ cs) : explore 7 (([6,11,21,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search25 (c : List B) (hc : c ∈ cs) : explore 7 (([6,13,16,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search26 (c : List B) (hc : c ∈ cs) : explore 7 (([6,13,17,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search27 (c : List B) (hc : c ∈ cs) : explore 7 (([6,13,18,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search28 (c : List B) (hc : c ∈ cs) : explore 7 (([6,13,19,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search29 (c : List B) (hc : c ∈ cs) : explore 7 (([6,13,20,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search30 (c : List B) (hc : c ∈ cs) : explore 7 (([6,13,21,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search31 (c : List B) (hc : c ∈ cs) : explore 7 (([7,9,18,28].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search32 (c : List B) (hc : c ∈ cs) : explore 7 (([7,9,20,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search33 (c : List B) (hc : c ∈ cs) : explore 7 (([7,10,17,28].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search34 (c : List B) (hc : c ∈ cs) : explore 7 (([7,10,20,25].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search35 (c : List B) (hc : c ∈ cs) : explore 7 (([7,12,17,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search36 (c : List B) (hc : c ∈ cs) : explore 7 (([7,12,18,25].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search37 (c : List B) (hc : c ∈ cs) : explore 7 (([7,12,21,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search38 (c : List B) (hc : c ∈ cs) : explore 7 (([7,13,20,26].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search39 (c : List B) (hc : c ∈ cs) : explore 7 (([9,14,18,20].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search40 (c : List B) (hc : c ∈ cs) : explore 7 (([9,14,18,21].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search41 (c : List B) (hc : c ∈ cs) : explore 7 (([9,14,19,20].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search42 (c : List B) (hc : c ∈ cs) : explore 7 (([10,13,16,22].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search43 (c : List B) (hc : c ∈ cs) : explore 7 (([10,13,17,22].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search44 (c : List B) (hc : c ∈ cs) : explore 7 (([10,13,18,20].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search45 (c : List B) (hc : c ∈ cs) : explore 7 (([10,13,19,20].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search46 (c : List B) (hc : c ∈ cs) : explore 7 (([10,13,22,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search47 (c : List B) (hc : c ∈ cs) : explore 7 (([10,13,22,25].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search48 (c : List B) (hc : c ∈ cs) : explore 7 (([11,12,17,22].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search49 (c : List B) (hc : c ∈ cs) : explore 7 (([11,12,18,21].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search50 (c : List B) (hc : c ∈ cs) : explore 7 (([11,12,22,25].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search51 (c : List B) (hc : c ∈ cs) : explore 7 (([11,13,22,24].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem search52 (c : List B) (hc : c ∈ cs) : explore 7 (([15,22,26,29].map (wire false)) ++ c.map (wire true)) = false := by
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem exhausted (r c : List B) (hr : r ∈ rs) (hc : c ∈ cs) : explore 7 (r.map (wire false) ++ c.map (wire true)) = false := by
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact search0 c hc
  · exact search1 c hc
  · exact search2 c hc
  · exact search3 c hc
  · exact search4 c hc
  · exact search5 c hc
  · exact search6 c hc
  · exact search7 c hc
  · exact search8 c hc
  · exact search9 c hc
  · exact search10 c hc
  · exact search11 c hc
  · exact search12 c hc
  · exact search13 c hc
  · exact search14 c hc
  · exact search15 c hc
  · exact search16 c hc
  · exact search17 c hc
  · exact search18 c hc
  · exact search19 c hc
  · exact search20 c hc
  · exact search21 c hc
  · exact search22 c hc
  · exact search23 c hc
  · exact search24 c hc
  · exact search25 c hc
  · exact search26 c hc
  · exact search27 c hc
  · exact search28 c hc
  · exact search29 c hc
  · exact search30 c hc
  · exact search31 c hc
  · exact search32 c hc
  · exact search33 c hc
  · exact search34 c hc
  · exact search35 c hc
  · exact search36 c hc
  · exact search37 c hc
  · exact search38 c hc
  · exact search39 c hc
  · exact search40 c hc
  · exact search41 c hc
  · exact search42 c hc
  · exact search43 c hc
  · exact search44 c hc
  · exact search45 c hc
  · exact search46 c hc
  · exact search47 c hc
  · exact search48 c hc
  · exact search49 c hc
  · exact search50 c hc
  · exact search51 c hc
  · exact search52 c hc

private theorem finish (gs : List G) (len : gs.length ≤ 7) (hit : target ∈ gs.foldl move free) : False := by
  classical
  obtain ⟨u,hu,hc,ht,hm⟩ := support gs free {target} (by simpa using hit)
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
  have lens : gs.length = 7 := by omega
  have tr := ht (by simp only [Finset.card_singleton]; omega)
  rw [lens] at tr
  have critical (side : Bool) (ls : List (Set I))
      (m : ∀ i j : I, (∀ a ∈ ls, i ∈ a → j ∈ a) → ∀ t : I,
          point side i t ∈ target → point side j t ∈ target) :
      ∀ i j : I, (need side).getLsbD (5*i.val+j.val) = true → ∃ a ∈ ls, i ∈ a ∧ j ∉ a := by
    intro i j h
    obtain ⟨t,y,n⟩ := witness side i j h
    by_contra! H
    exact n (m i j H t y)
  obtain ⟨rr,hrr,ar⟩ := canonical r (need false) (by omega) (critical false r (by
    intro i j H t
    apply order
    intro s hs
    rcases assigned s (Finset.mem_toList.mpr hs) with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact H a ha
    · exact id))
  obtain ⟨cc,hcc,ac⟩ := canonical c (need true) (by omega) (critical true c (by
    intro i j H t
    apply order
    intro s hs
    rcases assigned s (Finset.mem_toList.mpr hs) with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact id
    · exact H a ha))
  have yes := traceYes tr (by change target ∈ ({target} : Finset S); simp)
    (rr.map (wire false) ++ cc.map (wire true)) (by
      intro s hs
      rcases assigned s (Finset.mem_toList.mpr hs) with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
      · exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨_,ar a ha,rfl⟩),denRow a⟩
      · exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,ac a ha,rfl⟩),denCol a⟩)
  have er : families raw 4 0 (need false) = rs := rsRest0
  have ec : families raw 4 0 (need true) = cs := csRest0
  exact Bool.noConfusion ((exhausted rr cc (er ▸ hrr) (ec ▸ hcc)).symm.trans yes)

end PEqualNP.Outside.L_meta_61495

theorem PEqualNP.Outside.L_meta_61495 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 27700417 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, len, hit⟩
  exact PEqualNP.Outside.L_meta_61495.finish gs len hit
