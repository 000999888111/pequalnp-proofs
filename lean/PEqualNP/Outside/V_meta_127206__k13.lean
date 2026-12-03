import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127206__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def aV (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem aU {u d} (h : aV u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : aV u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases aU h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : aV u d) : aV u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases aU h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def aZ (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), aV u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ aZ u target k (insert (bin d a b) U)
theorem aZ.stop {u} {target : Sig} (hp : proper target) : aZ u target 0 {target} := ⟨rfl, hp⟩
theorem aZ.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : aV u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : aZ u target k (insert (bin d a b) U)) :
    aZ u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem aZ.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), aZ u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (aZ.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : aV u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : aZ u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (aZ.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : aZ u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : aZ u target k S) : ∀ a ∈ S, proper a := by
  induction h using aZ.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma cW {u target k S} (h : aZ u target k S) : S.card ≤ k + 1 := by
  induction h using aZ.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bt (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bM (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma cN (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma cg (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bk {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, cN, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, cN, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def ck (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem ch (i) (d : Bool) (a b : Sig) : bit i (ck d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [ck, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [ck, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (ck d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bk
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ch, ha, hb, cg, cN, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (ck false) one
  | .or => xs.foldr (ck true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def c8 (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bk <;> intro i <;>
    simp only [cg, bt, bM, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma da {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, aV u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : aV u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases aU hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases da ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases aU hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aU hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases da hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases aU hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aU hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bM] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : c8 u w a) (hb : c8 u w b) :
    c8 u w (ck d a b) ∨ witness u w (nrm u (ck d a b)) := by
  cases u
  · have e : ck d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold c8
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold c8
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem cj {u w} {v : Sig} (h : v = zero ∨ v = one) : c8 u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : c8 u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact cj (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : c8 true w a) : c8 true w (neg a) := by
  unfold c8
  rwa [nrm_neg]
def aW (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → aW g = false) :
    c8 u (w.map (nrm u)) (gv w g) ∨ (aW g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : c8 u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (ck d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (ck d) (if d then zero else one))) := by
    have unit (v : Sig) : ck d v (if d then zero else one) = v := by
      apply bk
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ch, bM, Bool.and_true]; simp only [ite_true, ch, bt, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (cj (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact cj (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : aZ u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ aZ u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : aZ u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, aZ.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, aW g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !aW g) ∧ aZ u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, aZ.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if aW g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : aW g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bt _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bM _
    | cons a l ih =>
      change bit i (ck false _ _) = (_ && _)
      rw [ch]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bt _
    | cons a l ih =>
      change bit i (ck true _ _) = (_ || _)
      rw [ch]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [cN, bt]
    | cons a l => exact cN _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev aJ (R : Type) := R → Bool
def inv {R} (a : aJ R) : aJ R := fun r => !(a r)
def aP {R} (isOr : Bool) (a b : aJ R) : aJ R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : aJ R) : aJ R :=
  if d = 0 then aP false a b else if d = 1 then aP true a b else
    if d = 2 then aP false a (inv b) else aP false (inv a) b
def ay {R} (a : aJ R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : aJ R) : Nat := by
  classical exact if ay a then 1 else 0
noncomputable def mass {R} (xs : List (aJ R)) : Nat := (xs.map cost).sum
def ad {R} (u : Bool) (pool : List (aJ R)) (v : aJ R) : Prop :=
  v ∈ pool ∨ ay v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (aJ R)) := ∀ a ∈ xs, ad u pool a
def aM {R} (u : Bool) (roots : List (aJ R)) : Nat → List (aJ R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (aJ R)) (a b : aJ R), aM u roots p bank ∧ ad u bank a ∧
      ad u bank b ∧ c = aP op a b :: bank
theorem aM.start {R u} {roots : List (aJ R)} : aM u roots 0 roots := rfl
theorem aM.two {R u} {roots : List (aJ R)} {p bank a b} (op : Bool) (h : aM u roots p bank)
    (ha : ad u bank a) (hb : ad u bank b) : aM u roots (p + 1) (aP op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem aM.ind {R u} {roots : List (aJ R)} {motive : ∀ p bank, aM u roots p bank → Prop}
    (start : motive 0 roots aM.start)
    (two : ∀ {p bank a b} (op : Bool) (h : aM u roots p bank) (ha : ad u bank a)
      (hb : ad u bank b), motive p bank h →
      motive (p + 1) (aP op a b :: bank) (aM.two op h ha hb))
    {p bank} (h : aM u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : aJ R) : Nat → List (aJ R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : aJ R) (rest : List (aJ R)), aV u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : aJ R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : aJ R} {s : Nat} {xs zs : List (aJ R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : aJ R} {s : Nat} {a b : aJ R} {rest : List (aJ R)} (op : Nat) (hd : aV u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : aJ R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : aV u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cH {R} (a : aJ R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : aJ R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem cf {R} {a : aJ R} (h : ay a) : ay (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem cT {R} (a : aJ R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : aJ R) : cost (inv a) = cost a := by
  have : ay (inv a) ↔ ay a := ⟨fun h => cT a ▸ cf h, cf⟩
  by_cases h : ay a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬ay (inv a) from fun x => h (this.mp x), ite_false]
theorem cZ {R u} {bank : List (aJ R)} {a} (hu : u = true) (h : ad u bank a) : ad u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (cT a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (cf h))
  · exact Or.inl h
theorem both_constant {R} {a b : aJ R} (op) (h : ay a) (g : ay b) : ay (aP op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : aJ R} {bank}
    (h : ay a ∨ ay b) (ha : ad u bank a) (hb : ad u bank b) : ad u bank (aP op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [aP, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [aP, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [aP, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [aP, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [aP, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [aP, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [aP, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [aP, ite_true, Bool.or_true]⟩)
theorem bN {R u} {bank v} (w : aJ R) (h : ad u bank v) : ad u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (aJ R)) {p bank a b} (op) (hp : aM u roots p bank)
    (ha : ad u bank a) (hb : ad u bank b) :
    ∃ q next, aM u roots q next ∧ ad u next (aP op a b) ∧
      (∀ v, ad u bank v → ad u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (aP op a b) := by
  classical
  by_cases c : ay a ∨ ay b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : ay a <;> by_cases cb : ay b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ay a := fun h => c (Or.inl h)
    have cb : ¬ay b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, aM.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => bN _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (aJ R)} {d a b} (hd : aV u d) (ha : ad u bank a) (hb : ad u bank b) :
    ∃ op x y, comb d a b = aP op x y ∧ ad u bank x ∧ ad u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases aU hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, cZ hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, cZ hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (aJ R)) {p bank a b} (d) (hd : aV u d) (hp : aM u roots p bank)
    (ha : ad u bank a) (hb : ad u bank b) :
    ∃ q next, aM u roots q next ∧ ad u next (comb d a b) ∧
      (∀ v, ad u bank v → ad u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : aJ R} (nc : ¬ay goal) {s ws}
    (h : Run u goal s ws) (roots : List (aJ R)) {p bank}
    (hp : aM u roots p bank) (hs : supply u bank ws) :
    ∃ q next, aM u roots q next ∧ ad u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [cH] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [cH, cH]
    omega
def observe (a : Sig) : aJ Row := fun r => bit r a
def table (f : aJ Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bH (f : aJ Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem cB (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bH (observe v) ⟨j, hj⟩
theorem observe_table (f : aJ Row) : observe (table f) = f := by funext r; exact bH f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact cN _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, cg, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem cX {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma cv (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : aZ u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using aZ.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := cX kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := cX ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact cv a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : aJ Row) : table (inv f) = neg (table f) := by
  rw [← cB (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : aJ Row) : table (aP d f g) = ck d (table f) (table g) := by
  apply bk; intro r; rw [bH, ch, bH, bH]; cases d <;> rfl
theorem cD {u} {bank : List (aJ Row)} {a} (h : ad u bank a) :
    c8 u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply cj
    cases b
    · exact Or.inl (bk fun i => (bH _ i).trans (bt i).symm)
    · exact Or.inr (bk fun i => (bH _ i).trans (bM i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (aJ Row)} {p bank}
    (h : aM u roots p bank) {T k S} (run : aZ u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ aZ u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using aM.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (cD ha) (cD hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def ba (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all ba = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [ba, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : ba T = true) (nR : roots.all ba = true)
    (h : aM u (roots.map observe) p bank) (hit : ad u bank (observe T)) :
    ∃ k S, k ≤ p ∧ aZ u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := cD hit
  rw [cB] at hm
  unfold c8 at hm
  rw [nrm_id (by simp only [ba, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (aZ.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, cB, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem bZ {u T k S} (h : aZ u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using aZ.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [cg, cg, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : aZ u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := bZ h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem c6 {u T k S} (h : aZ u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using aZ.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [cg] at hp hn
      subst none
      rcases aU hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, aM u (roots.map observe) p bank → ad u bank (observe T) → L ≤ p
def aq (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬aZ u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : ba T = true) (nR : roots.all ba = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : aq u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem cm {v : Sig} (hv : proper v) : ¬ay (observe v) := by
  rintro ⟨b, h⟩
  have hr : c8 false [] v := by
    apply cj
    cases b
    · exact Or.inl (bk fun i => (congrFun h i).trans (bt i).symm)
    · exact Or.inr (bk fun i => (congrFun h i).trans (bM i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem aD (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem aA (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem bh (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem cP (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cq (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [aA, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [aA, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bk; intro r; rw [cg, aD, aD, aD]
  by_cases h0 : o = 0
  · subst h0; exact aA a b _
  by_cases h1 : o = 1
  · subst h1; exact bh a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cP, aA]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [cP, aA]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, aV u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bk; intro r; rw [aD, bM]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def bv (R : List Nat) : List Sig := R.map fun i => W (xN i)
def cE (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (bv R) (W T) L
def aH (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bv R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ ba (W T) = true ∧ (bv R).Nodup ∧ (bv R).all ba = true ∧
  (∀ a ∈ bv R, Essential (W T) (bv R) a) ∧ proper (W T)
theorem bT {T R E} (h : aH T R E = true) : BaseP T R := by
  simp only [aH, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ bv R, Essential (W T) (bv R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [aD, aD]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [aD, aD]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (aD 0 T).trans h0; simp only [ba, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (aD 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [ba, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bt, bt] at hd; exact hd rfl
      · intro hh; rw [hh, bM, bM] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : aH T R E = true) (h : aq u (W T) K (bv R).toFinset) :
    cE u R T (K + 1) := by
  have b := bT hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : aH T R E = true) (h : K + 2 ≤ R.length) : cE u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := bT hB
  have := cW run
  rw [List.toFinset_card_of_nodup b.2.2.1, bv, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def bq (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, aV u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (bq ws a b d ka kb).length ≤ cap →
      aq u T (cap - 1) (bq ws a b d ka kb).toFinset) :
    aq u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using aZ.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact cv a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := cX kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (bq ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, cX ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (bq ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := cW tail
    have len : (bq ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def bR (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def bj (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem dd (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((bj rest a b z ka kb).map W).toFinset = (bR rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [bj, bR, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (bj rest a b z ka kb).length = (bR rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [bj, bR, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ bj rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [bj, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (bR rest a b z ka kb).Nodup) :
    ((bj rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((bj rest a b z ka kb).map W).toFinset.card = (bR rest a b z ka kb).length := by
    rw [dd, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def ae (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, aq u (W T) k (s.map W).toFinset
theorem aQ (u T k) : ae u T k [] := fun _ h => by cases h
theorem ac {u T k D1 D2} (h1 : ae u T k D1) (h2 : ae u T k D2) : ae u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bG {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem aY {u R T E K W'} (hB : aH T R E = true) (hI : ae u T K W')
    (h : W'.contains (R.map xN) = true) : cE u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [bv, List.map_map, Function.comp_def] using this
def ag {R S : Type} (rows : S → R) (a : aJ R) : aJ S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : aJ R) (ws) :
    (kept k a ws).map (ag rows) = kept k (ag rows a) (ws.map (ag rows)) := by cases k <;> rfl
theorem c9 {R S : Type} (rows : S → R) (d) (a b : aJ R) :
    ag rows (comb d a b) = comb d (ag rows a) (ag rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (ag rows goal) s (ws.map (ag rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, c9] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬ay (ag rows goal)) {roots : List (aJ S)} {p bank L}
    (hp : aM u roots p bank) (hs : supply u bank (ws.map (ag rows)))
    (hl : ∀ q bs, aM u roots q bs → ad u bs (ag rows goal) → L ≤ q) :
    L + mass (ws.map (ag rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev bE := Nat × Nat × List Nat × Bool
def ah (u : Bool) (R : List Nat) (T : Nat) (s : bE) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bv R, ad u (roots.map observe) (ag f (observe a))) ∧
    ¬ay (ag f (observe (W T))) ∧
    ∀ p bank, aM u (roots.map observe) p bank → ad u bank (ag f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem db (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem cG (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, bh, db, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [cG vs _ _ v hv_not, bh, db, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [bh, db, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem aG {u R T E R' E' G d L vs w flip} (_hB : aH T R E = true) (hB' : aH G R' E' = true)
    (hL : cE u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : ah u R T (d, L, vs, flip) := by
  have b' := bT hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := aD _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ bv R, ad u ((bv R').map observe) (ag f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : ag f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, aD, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : ag f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact cG vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, bv R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : ag f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, aD]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact cm b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : ag f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, aD]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => cm b'.2.2.2.2.2 (by rw [← cT (observe (W G))]; exact cf hc)
  · cases flip
    · have obs : ag f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, aD]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : ag f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, aD]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := cZ hu ha
      rw [cT] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : aJ Row := ag f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (aJ Row)) (P : List Nat) : Prop := ∀ v ∈ P, ad u bank (RF f v)
theorem cQ (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := aD _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [aD] at h; rw [cQ, cQ]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [cQ]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [aD] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [cQ, cQ]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : ay (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : ad u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := cZ hu e; rwa [cT] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : aM u roots p bank) (hP : PS u f bank P)
    (ha : ad u bank (RF f a)) (hb : ad u bank (RF f b)) :
    ∃ next, aM u roots (p + 1) next ∧ PS u f next P ∧ ad u next (RF f (nb o a b)) ∧ ∀ v, ad u bank v → ad u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, c9]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, aM.two op hr hx hy, fun v hv => bN _ (hP v hv), ?_, fun v hv => bN _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : ad u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : aM u roots p bank)
    (hP : PS u f bank P) : ∃ next, aM u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, aM u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, aM.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => bN _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev bp := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def bU (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then bU u d P vs (Nat.add acc 1)
    else if avD u d P m then bU u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cY (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : bp) : Bool :=
  match bU u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem df {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    ad u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem de {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), bU u d P l acc = some s0 →
      (∀ v ∈ l, ad u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [bU, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold bU at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := de dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact df dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := de dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact df dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, cH]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (aJ Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((bR rest a b z ka kb).map observe).map (ag f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [bR, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : bp) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (aJ Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬ay (ag f (observe (W T))) ∧ aM u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, aM u (roots.map observe) p bank → ad u bank (ag f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (bR rest a b (nb o a b) ka kb).Nodup)
    (h : cY u k rest a b (nb o a b) ka kb c = true) :
    aq u (W T) k (bR rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cY at h
  cases hr0 : bU u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := de dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', aM u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ ad u bank' (RF f (nb o a b)) ∧
        (∀ v, ad u bank v → ad u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (df dom hP ha') (df dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, df dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((bR rest a b (nb o a b) ka kb).map observe).map (ag f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), ad u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact df dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact df dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, cH] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def cu (u : Bool) (Z : List bE) (c : Nat × List (Nat × Nat × Nat)) : bp :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem bg {u R T} {Z : List bE} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, ah u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (cu u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (aM.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [cu, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bu (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bH _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bk; intro r; simp only [bu, cg]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bu, bu, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bu f zero ⟨j, hj⟩).trans ((bt _).trans (bt ⟨j, hj⟩).symm)
  · exact (bu f one ⟨j, hj⟩).trans ((bM _).trans (bM ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : aZ u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    aZ u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using aZ.ind with
  | stop hp => simp only [Finset.image_singleton]; exact aZ.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact aZ.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def cF (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem dc : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (cF i v) = rename (sig i) (W v) := by
  apply bk; intro r; rw [aD, bu, aD]
  have e : (cF i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold cF; rw [bh, bh, s1, s2, aA, aA, aA]
  rw [e]
  rcases (dc ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def bX (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => cF i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (bX l a) = W (bX l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (cF i a) = W (cF i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bk; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bu, bu, (dc ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (bX l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : aq u (W T) k ((s.map (bX l)).map W).toFinset) : aq u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : aq u (W (bX l T)) k ((s.map (bX l)).map W).toFinset),
      aq u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (bX [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : aq u (W (cF i T)) k ((s.map (cF i)).map W).toFinset := by
        apply ih hl' (cF i T) (s.map (cF i))
        have e1 : (s.map (cF i)).map (bX l) = s.map (bX (i :: l)) := by rw [List.map_map]; rfl
        have e2 : bX l (cF i T) = bX (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (dc ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (cF i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev be (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def be.owns {S T} (H : be S T) : Sig → Row → Row → Prop := H.1
theorem be.total {S T} (H : be S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem be.valid {S T} (H : be S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem be.unique {S T} (H : be S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem be.rect {S T} (H : be S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (be {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : be (insert (bin d a b) U) T) : Nonempty (be (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [cg] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : aZ false T k S) (tight : S.card = k + 1) :
    Nonempty (be S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := cW tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def aR (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def bC (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then bC m1 e1 m2 e2 w ws
      else if Nat.beq a w then bC m1 e1 m2 e2 a ws
      else (false, 0)
    else bC m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := bC q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := bC q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : be ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [aD]; exact tp) (by rw [aD]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [aD] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem cd (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem cK {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem ce (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [aA, hwp, Bool.false_and, cd] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [aA, hwp, Bool.false_and, cd] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [aA, bh]
      by_cases hip : i = p
      · subst hip; rw [hwp, cd]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, cK hip]; rfl
        · rw [cK hip, cK hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [aA, bh, hwq, cd, Bool.or_true, Bool.true_and, cK hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (bC m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (bC m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (bC m1 e1 m2 e2 a ws).2) ∧
    ((bC m1 e1 m2 e2 a ws).2 = 0 ∨ (bC m1 e1 m2 e2 a ws).2 = a ∨ (bC m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold bC at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (bC m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem ct {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (aR q) = true) : aq false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := cW run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast aR at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (ce q.1) (ce q.2.2.2.1) l 0 hr1
  have ho1 := ct hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := ct hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (bC (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (ce q.1) (ce q.2.2.2.2.2) l 0 hr2
    have ho3 := ct hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := ct hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (bC (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [aD, aD] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem c7 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := c7 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem cr {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bV (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [aA, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [bV, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem bY {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def bd (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (bd N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (bd N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [bd, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + bd N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (bd N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * bd N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + bd N m * x * 2 ^ N < 2 ^ N + bd N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = bd N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * bd N m + 1) * 2 ^ N := by rw [Nat.mul_comm (bd N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (bd N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (bd N (m + 1)) = 2 ^ N * Nat.mul x (bd N m) + x := by
      change x * (1 + bd N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (bd N m)]
      rw [Nat.mul_comm (bd N m) x, Nat.mul_comm (x * bd N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def bJ (bn aN : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then bn else 0) (Nat.mul (bJ bn aN w ms) aN)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, bJ, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, bJ, List.length_cons, Nat.succ_mul, cq]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, bJ, bh, cq]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def aK (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (aK w ms) 2)
theorem cR (w : Nat) : ∀ Q : List Nat, aK w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, aK, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := cR w qs
    simp only [List.map_cons, aK, List.length_cons, Nat.pow_succ, cq]
    change ((bif w.testBit q then 1 else 0) ||| (aK w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (aK w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, aK, bh, cq]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (aK w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (aK w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show aK w (qs.map (Nat.pow 2)) * 2 = aK w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (aK w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show aK w (qs.map (Nat.pow 2)) * 2 = aK w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    aq uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := bY hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := c6 run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [aD]; exact hpi.2) (by rw [aD]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aD] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := bZ run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [aD, aD, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [aD, aD]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def af (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ af l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def cw (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : cw (af l) i = some x) : x ∈ l := by
  unfold cw at h
  cases hb : nth (af l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev bP := List bp × List KwD × List (List Nat) × List Nat × List Nat
def bP.cuts (t : bP) : List bp := t.1
def bP.kws (t : bP) : List KwD := t.2.1
def bP.perms (t : bP) : List (List Nat) := t.2.2.1
def bP.mts (t : bP) : List Nat := t.2.2.2.1
def bP.xts (t : bP) : List Nat := t.2.2.2.2
def bD (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match cw cuts i with
    | some c => cY u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match cw aj (Nat.sub i n0) with
      | some q => kwFast (bj rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), cw nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := bj rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (bX l w) s))
    | _, _ => false
def aT : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match aT ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def cc (u : Bool) (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (ab ap : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add aw (Nat.add (bl ka) (bl kb))) || !(Nat.beq m ak) then some hs
  else match hs with
    | p :: hs' => if bD u k n0 n1 nl cuts aj perms nx (ab ++ ap) a b z ka kb p then some hs else
      match hs' with
      | h :: hs2 => if bD u k n0 n1 nl cuts aj perms nx (ab ++ ap) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none
      | [] => none
    | [] => none
def aF (u : Bool) (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM an kz : Nat) (ab ap hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor an kz
  match cc u ak k aw n0 n1 nl cuts aj perms nx ab ap a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match cc u ak k aw n0 n1 nl cuts aj perms nx ab ap a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match cc u ak k aw n0 n1 nl cuts aj perms nx ab ap a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  cc u ak k aw n0 n1 nl cuts aj perms nx ab ap a b z false false m0 hs3
def bc (u : Bool) (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM an : Nat) (ab ap hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else aF true ak k aw n0 n1 nl cuts aj perms nx a b z0 kaM kbM an (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ab ap hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else aF true ak k aw n0 n1 nl cuts aj perms nx a b z1 kaM kbM an (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ab ap hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else aF true ak k aw n0 n1 nl cuts aj perms nx a b z2 kaM kbM an (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ab ap hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else aF true ak k aw n0 n1 nl cuts aj perms nx a b z3 kaM kbM an (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) ab ap hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else aF false ak k aw n0 n1 nl cuts aj perms nx a b z0 kaM kbM an (Nat.land (Nat.land ua ub) (Nat.lor va vb)) ab ap hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else aF false ak k aw n0 n1 nl cuts aj perms nx a b z1 kaM kbM an (Nat.land (Nat.lor ua ub) (Nat.land va vb)) ab ap hs1
def goBK (u : Bool) (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (ab : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: ap, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let an := Nat.lor prefK sfAfter
    match bc u ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM an ab ap hs with
    | none => none
    | some hs' => goBK u ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM (b :: ab) bs ap sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (ab : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM ab as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u ak k aw n0 n1 nl cuts aj perms nx s (a :: ab) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (bn aN bw ak : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := bJ bn aN w PM
  let vw := Nat.mul (aK w QM) bw
  let vw' := bif u then vw else Nat.sub ak vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl bn aN bw ak : Nat) (PM QM : List Nat)
    (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u bn aN bw ak PM QM)
    goAK u ak k (s.length - 2) n0 n1 nl cuts aj perms nx s [] winfo s (aT winfo) 0 hs
def bQ (u : Bool) (T k n0 n1 nl bn aN bw ak : Nat) (PM QM : List Nat)
    (cuts : List (List bp)) (aj : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl bn aN bw ak PM QM cuts aj perms nx s hs with
    | none => false
    | some hs' => bQ u T k n0 n1 nl bn aN bw ak PM QM cuts aj perms nx ss hs'
abbrev bx (u : Bool) (R : List Nat) (T : Nat) (t : bP) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : bP) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem bz {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : bx u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : bx u R T t)
    (hn : ∀ s ∈ next, aq u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (bR rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bj rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : bD u k t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next) rest a b (nb o a b) ja jb i = true) :
    aq u (W T) k (bR rest a b (nb o a b) ja jb).toFinset := by
  unfold bD at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : cw (af next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ bj rest a b (nb o a b) ja jb, mem1 (bX l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← dd]
          apply perm_sound l hsym
          have hsub : (((bj rest a b (nb o a b) ja jb).map (bX l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((bj rest a b (nb o a b) ja jb).map (bX l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (bX l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((bj rest a b (nb o a b) ja jb).map (bX l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : cw (af (t.kws.map aR)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← dd]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (bj rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [bR, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : cw (af t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def az (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : az u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem aX {u P Q m1 m2 l1 l2} (h1 : az u P Q m1 l1) (h2 : az u P Q m2 l2) :
    az u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [bh, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bK {u P Q x} (hx : WInv u P Q x) : az u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (aK w (Q.map (Nat.pow 2))) (bd Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, bJ (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bJ (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bJ (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := bJ (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (aK w (Q.map (Nat.pow 2))) (bd N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (aK w (Q.map (Nat.pow 2))) (cR w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (aK w (Q.map (Nat.pow 2))) (cR w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, aA, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, cP, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    az u P Q ((aT ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := bK (hxs x (List.mem_cons_self ..))
    unfold aT
    cases hs : aT xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [bh, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact aX hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using aX hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    az u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    az u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [aA, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [cP, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem bA (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (bR rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [bR, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : bP} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {ab ap hs hs' : List Nat} {extra : List Nat}
    (ht : bx u R T0 t) (hn : ∀ sx ∈ next, aq u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (bR (ab ++ ap) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bj (ab ++ ap) a b (nb o a b) ja jb, x < 2 ^ 64)
    (cV : s.length - 2 = (ab ++ ap).length) (hfit : (ab ++ ap).length + (bl ja + bl jb) ≤ k)
    (hmc : az u t.mts t.xts m ((ab ++ ap) ++ extra))
    (hefin : (((ab ++ ap) ++ extra).map W).toFinset = (bR (ab ++ ap) a b (nb o a b) ja jb).toFinset)
    (hbr : cc u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next)
      ab ap a b (nb o a b) ja jb m hs = some hs') :
    aq u (W T0) k (bR (ab ++ ap) a b (nb o a b) ja jb).toFinset := by
  unfold cc at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons p hs1 =>
      dsimp only at hbr
      cases hp : bD u k t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next) (ab ++ ap) a b (nb o a b) ja jb p
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs1 with
        | nil => cases hbr
        | cons h hs2 =>
          dsimp only at hbr
          cases hi : bD u k t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next) (ab ++ ap) a b (nb o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hint_sound ht hn ho4 nk sub hi
      · exact hint_sound ht hn ho4 nk sub hp
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [cV] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : bP} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM an kz : Nat} {ab ap hs hs' : List Nat}
    (ht : bx u R T0 t) (hn : ∀ sx ∈ next, aq u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : aV u o)
    (hperm : (a :: b :: (ab ++ ap)).Perm s)
    (hfit : (ab ++ ap).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : az u t.mts t.xts an (ab ++ ap))
    (hka : az u t.mts t.xts kaM [a]) (hkb : az u t.mts t.xts kbM [b])
    (hkz : az u t.mts t.xts kz [nb o a b])
    (hchk : aF u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next)
      a b (nb o a b) kaM kbM an kz ab ap hs = some hs') :
    aq u (W T0) k (bR (ab ++ ap) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (ab ++ ap)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (bR (ab ++ ap) a b z ja jb).Nodup := by
    have n1 := cX jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((ab ++ ap).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, cX ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (ab ++ ap)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bj (ab ++ ap) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aF at hchk
  dsimp only at hchk
  have cV : s.length - 2 = (ab ++ ap).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set ak := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := af t.cuts
  set aj := af (t.kws.map aR)
  set nx := af next
  set m0 := Nat.lor an kz
  cases h1 : cc u ak k (s.length - 2) n0 n1 nl cuts aj t.perms nx ab ap a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : cc u ak k (s.length - 2) n0 n1 nl cuts aj t.perms nx ab ap a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : cc u ak k (s.length - 2) n0 n1 nl cuts aj t.perms nx ab ap a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub cV hfit (aX hkR hkz) (bA (ab ++ ap) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub cV hfit (by have h := aX (aX hkR hkz) hkb; rwa [List.append_assoc] at h) (bA (ab ++ ap) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub cV hfit (by have h := aX (aX hkR hkz) hka; rwa [List.append_assoc] at h) (bA (ab ++ ap) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub cV hfit (by have h := aX (aX hkR hkz) (aX hka hkb); rwa [List.append_assoc] at h) (bA (ab ++ ap) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : bP} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM an o : Nat} {ja jb : Bool}
    {ab ap hs hs_out : List Nat}
    (ht : bx u R T t) (hn : ∀ sx ∈ next, aq u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : aV u o)
    (hperm : (a :: b :: (ab ++ ap)).Perm s) (hfit : (ab ++ ap).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : az u t.mts t.xts an (ab ++ ap))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : bc u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next)
      s a ua va kaM b ub vb kbM an ab ap hs = some hs_out) :
    aq u (W T) k (bR (ab ++ ap) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bK ha) (bK hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bc at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else aF false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next)
          a b (Nat.land a b) kaM kbM an (Nat.land (Nat.land ua ub) (Nat.lor va vb)) ab ap hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := bG hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [aA, aA, bh, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aA, aA]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := bG hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [aA, bh, aA, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bh, bh]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else aF true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next)
          a b (Nat.land a b) kaM kbM an (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ab ap hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else aF true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next)
            a b (Nat.lor a b) kaM kbM an (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ab ap hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aF true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM an (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ab ap hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := bG hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aA, aA]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := bG hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bh, bh]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := bG hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@cr ua ub _ ha.1) (@cr va vb _ ha.2.1) (fun i j hi hj => by
              rw [bV, bV, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cP, aA, cP, aA]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := bG hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@cr ub ua _ hb.1) (@cr vb va _ hb.2.1) (fun i j hi hj => by
              rw [bV, bV, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cP, aA, cP, aA]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {ak k aw n0 n1 nl : Nat} {cuts : List (List bp)} {aj : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs ab : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → az u P Q prefK ab →
    goBK u ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM ab ws wsWs (aT ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (an : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (ab ++ ws.map Prod.fst) ∧
      az u P Q an (pW ++ bW) ∧
      bc u ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 an pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs ab prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : aT tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), aT l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold aT; cases aT tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : aT (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold aT; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : az u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := aX hkP hsf_cov
        cases hpk_eq : bc u ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) ab tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨ab, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : az u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: ab) := by
              have hc := aX (bK hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM (hd.1 :: ab) tl tlWs (aT tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, an, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: ab) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, an, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {ak k aw n0 n1 nl : Nat} {cuts : List (List bp)} {aj : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs ab : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → az u P Q prefK ab →
    goAK u ak k aw n0 n1 nl cuts aj perms nx s ab ws wsWs (aT ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (an : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (ab ++ ws.map Prod.fst) ∧
        az u P Q an (pW ++ bW) ∧
        bc u ak k aw n0 n1 nl cuts aj perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 an pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (an : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (ab ++ ws.map Prod.fst) ∧
        az u P Q an (pW ++ bW) ∧
        bc u ak k aw n0 n1 nl cuts aj perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 an pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs ab prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : aT tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), aT l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold aT; cases aT tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : aT (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold aT; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u ak k aw n0 n1 nl cuts aj perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 ab tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u ak k aw n0 n1 nl cuts aj perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 ab tl tlWs (aT tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, an, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs ab prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, an, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, an, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs ab prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, an, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : az u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: ab) := by
              have hc := aX (bK hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u ak k aw n0 n1 nl cuts aj perms nx s (hd.1 :: ab) tl tlWs (aT tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: ab) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: ab) ++ tl.map Prod.fst).Perm (ab ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, an, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, an, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, an, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, an, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : aH T R E = true) (ht : bx u R T t)
    (hn : ∀ sx ∈ next, aq u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (bd t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (af t.cuts) (af (t.kws.map aR)) t.perms (af next) s hs = some hs_out) :
    aq u (W T) (k + 1) (s.map W).toFinset := by
  have b := bT hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (bd t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next)
        s [] winfo s (aT winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW an hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        az u t.mts t.xts an (pW ++ bW) →
        bc u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (af t.cuts) (af (t.kws.map aR)) t.perms (af next)
          s p1 u1 v1 k1 p2 u2 v2 k2 an pW bW hs' = some hs_r →
        aV u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        aq u (W T) k (bR (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW an hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, an, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, an, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold bq at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (bq (s.map W) (W a) (W c) d ka kb).toFinset = (bR (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold bq bR; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold bq at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (bq (s.map W) (W a) (W c) d ka kb).toFinset = (bR (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold bq bR; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : aH T R E = true) (ht : bx u R T t)
    (hn : ∀ sx ∈ next, aq u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    bQ u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (bd t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (af t.cuts) (af (t.kws.map aR)) t.perms (af next) Ws hs = true →
    ae u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold bQ at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (bd t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (af t.cuts) (af (t.kws.map aR)) t.perms (af next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : bP) (n0 n1 bn M N aN bw ak : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aN (Nat.pow 2 t.xts.length) &&
  Nat.beq bn (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq bw (bd t.xts.length t.mts.length) &&
  Nat.beq ak (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def bF (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : bP)
    (n0 n1 bn M N aN bw ak : Nat) (PM QM : List Nat) (cuts : List (List bp)) (aj : List (List KwM)) : Prop :=
  aH T R E = true ∧ bx u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aN = Nat.pow 2 t.xts.length ∧
  bn = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  bw = bd t.xts.length t.mts.length ∧
  ak = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = af t.cuts ∧ aj = af (t.kws.map aR)
theorem bf {u R T E t n0 n1 bn M N aN bw ak PM QM} (hB : aH T R E = true) (ht : bx u R T t)
    (hc : cfgChk t n0 n1 bn M N aN bw ak PM QM = true) :
    bF u R T E t n0 n1 bn M N aN bw ak PM QM (af t.cuts) (af (t.kws.map aR)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl bn M N aN bw ak PM QM cuts aj nx}
    (hs : List Nat) (hC : bF u R T E t n0 n1 bn M N aN bw ak PM QM cuts aj)
    (hI : ae u T k next) (hnl : nl = next.length) (hnx : nx = af next)
    (h : bQ u T k n0 n1 nl bn aN bw ak PM QM cuts aj t.perms nx Wpart hs = true) :
    ae u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match cw cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def rdK (raw : Bool) (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK raw tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK raw tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK raw tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r =>
        let v := Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z
        rdK raw tab n r ((bif raw then v else get16D tab (Nat.add 585 v)) :: acc)
      | _ => (acc.reverse, [])
def aC (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK true tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK false tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def aB (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def goG : Nat → List Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | n + 1, o :: i :: j :: bs, acc => goG n bs ((o, i, j) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])
def goC : Nat → List Nat → List (Nat × List (Nat × Nat × Nat)) → List (Nat × List (Nat × Nat × Nat))
  | 0, _, acc => acc.reverse
  | n + 1, x :: y :: g :: bs, acc => match goG g bs [] with | (l, r) => goC n r ((Nat.add (Nat.mul 16 x) y, l) :: acc)
  | _ + 1, _, acc => acc.reverse
def decC (n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) := goC n (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def aE : List Sig := bv [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (aE.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => aE.getD i.val zero) = aE := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = aE.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (aD r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (aD r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (aD r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (aD r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (aD r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (aD r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [aD]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates aE).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates aE).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates aE).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : aH (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, aW g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !aW g) ∧ aZ u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k aE.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := bT hB
  have goalEq : (execute C.gates aE).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (aD 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (aD 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bk; intro r; rw [cN, aD, aD]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates aE) C.output
  unfold c8 at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates aE legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold aE at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = aE.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run aE a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : aH T [0, 1, 2, 3, 4, 5] E = true) (low : cE u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬aZ u (W T) k aE.toFinset := by
  intro k small run
  have nd : aE.Nodup := (bT hB).2.2.1
  have steps := list_run run aE nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (cm (bT hB).2.2.2.2.2) steps (aE.map observe) aM.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem bB (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cp (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, aW g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [aW, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP aW = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ aW g = true ∧
      (∀ x ∈ pre, aW x = false) ∧ (∀ x ∈ post, aW x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : aW g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP aW = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : aW x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cU (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma cJ (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma cC (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma cM (gs : List Gate) :
    gs.countP aW + gs.countP (fun q => !aW q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases aW g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : aH Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : cE true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : aH (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP aW := by
    by_contra hlt2
    have hle1 : C.gates.countP aW ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aW) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, aW g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        bB C.gates (cp C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cJ p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP aW = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [aW, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        bB pre (cp pre lgpre hpre) (x p0) (x p1) rfl (cJ p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        bB pre (cp pre lgpre hpre) (x p1) (x p2) rfl (cJ p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        bB pre (cp pre lgpre hpre) (x p2) (x p3) rfl (cJ p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [cU, cU]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [cU, cU]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := cC g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := cC g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply bB post (cp post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := cC g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply bB post (cp post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := cM C.gates
  have lt : C.gates.countP (fun q => !aW q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : (Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 && T.testBit p0 && !(T.testBit p1)) = true)
    (hB : aH Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : cE true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : aH (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP aW := by
    by_contra hlt2
    have h0 : C.gates.countP aW = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, aW g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      bB C.gates (cp C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cJ p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := cM C.gates
  have lt : C.gates.countP (fun q => !aW q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_any {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : aH Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : cE true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : aH (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := cM C.gates
  have lt : C.gates.countP (fun q => !aW q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def memQ (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ ih => bif Nat.beq x z then true else ih) l
theorem memQ_eq (z : Nat) (l : List Nat) : memQ z l = mem1 z l := by
  induction l with
  | nil => rfl
  | cons x l ih => change (bif Nat.beq x z then true else memQ z l) = (Nat.beq x z || mem1 z l); rw [ih]; cases Nat.beq x z <;> rfl
def avQ (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec false (fun x _ ih => bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else ih) P
theorem avQ_eq (d : Nat) (P : List Nat) (m : Nat) : avQ d P m = avD true d P m := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    change (bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else avQ d P m) = ((Nat.beq x m || (true && Nat.beq x (Nat.xor d m))) || avD true d P m)
    rw [ih]; cases Nat.beq x m <;> cases Nat.beq x (Nat.xor d m) <;> rfl
def csQ (m d : Nat) : Bool := bif Nat.beq m 0 then true else Nat.beq m d
theorem csQ_eq (m d : Nat) : csQ m d = (Nat.beq m 0 || Nat.beq m d) := by unfold csQ; cases Nat.beq m 0 <;> rfl
def cutRestQ (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc)
    (fun v _ ih acc => bif csQ (Nat.land v d) d then ih (Nat.add acc 1) else bif avQ d P (Nat.land v d) then ih acc else none) l
theorem cutRestQ_eq (d : Nat) (P l : List Nat) : ∀ acc, cutRestQ d P l acc = bU true d P l acc := by
  induction l with
  | nil => exact fun _ => rfl
  | cons v l ih =>
    intro acc
    change (bif csQ (Nat.land v d) d then cutRestQ d P l (Nat.add acc 1) else bif avQ d P (Nat.land v d) then cutRestQ d P l acc else none) = _
    rw [ih, ih, csQ_eq, avQ_eq]; conv => rhs; unfold bU
    dsimp only
    cases h1 : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases h2 : avD true d P (Nat.land v d) <;> simp
def cutBodyQ (d L p : Nat) (P : List Nat) (k a b z : Nat) (ka kb : Bool) (s0 : Nat) : Bool :=
  bif (bif ka then (bif csQ (Nat.land a d) d then false else !(avQ d P (Nat.land a d))) else false) then false else
  bif (bif kb then (bif csQ (Nat.land b d) d then false else !(avQ d P (Nat.land b d))) else false) then false else
  bif (bif csQ (Nat.land z d) d then true else avQ d P (Nat.land z d)) then
    Nat.blt (Nat.add k p) (Nat.add L (Nat.add s0 (Nat.add (bif csQ (Nat.land z d) d then 1 else 0) (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
  else bif (bif csQ (Nat.land a d) d then true else avQ d P (Nat.land a d)) then
    bif (bif csQ (Nat.land b d) d then true else avQ d P (Nat.land b d)) then
      Nat.blt (Nat.add (Nat.add k p) 1) (Nat.add L (Nat.add s0 (Nat.add 0 (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
    else false
  else false
def cutEvalQ (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : bp) : Bool :=
  Option.rec false (fun s0 => cutBodyQ c.1 c.2.1 c.2.2.1 c.2.2.2 k a b z ka kb s0) (cutRestQ c.1 c.2.2.2 rest 0)
theorem cutEvalQ_eq (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : bp) :
    cutEvalQ k rest a b z ka kb c = cY true k rest a b z ka kb c := by
  unfold cutEvalQ cY; rw [cutRestQ_eq]
  cases bU true c.1 c.2.2.2 rest 0 with
  | none => rfl
  | some s0 =>
    change cutBodyQ _ _ _ _ _ _ _ _ _ _ _ = _
    unfold cutBodyQ
    simp only [csQ_eq, avQ_eq]
    cases ka <;> cases kb <;> cases (Nat.beq (Nat.land a c.1) 0 || Nat.beq (Nat.land a c.1) c.1) <;> cases (Nat.beq (Nat.land b c.1) 0 || Nat.beq (Nat.land b c.1) c.1) <;>
      cases (Nat.beq (Nat.land z c.1) 0 || Nat.beq (Nat.land z c.1) c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land a c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land b c.1) <;>
      cases avD true c.1 c.2.2.2 (Nat.land z c.1) <;> rfl
def nthQ (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ ih n => bif Nat.beq n 0 then some x else ih (Nat.sub n 1)) l
theorem nthQ_eq (l : List α) : ∀ n, nthQ l n = nth l n := by
  induction l with
  | nil => exact fun n => by cases n <;> rfl
  | cons x l ih =>
    intro n
    change (bif Nat.beq n 0 then some x else nthQ l (Nat.sub n 1)) = _
    cases n with
    | zero => rfl
    | succ n => rw [ih]; rfl
def get16Q (cs : List (List α)) (i : Nat) : Option α := Option.rec none (fun blk => nthQ blk (Nat.mod i 16)) (nthQ cs (Nat.div i 16))
theorem get16Q_eq (cs : List (List α)) (i : Nat) : get16Q cs i = cw cs i := by
  unfold get16Q cw; rw [nthQ_eq]
  cases nth cs (Nat.div i 16) with
  | none => rfl
  | some b => exact nthQ_eq b _
def hintQ (k n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16Q cuts i)
  else bD true k n0 n1 nl cuts aj perms nx rest a b z ka kb i
theorem hintQ_eq (k n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintQ k n0 n1 nl cuts aj perms nx rest a b z ka kb i = bD true k n0 n1 nl cuts aj perms nx rest a b z ka kb i := by
  unfold hintQ
  cases h : Nat.blt i n0
  · rfl
  · unfold bD; rw [h, get16Q_eq]
    change (Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (cw cuts i) : Bool) = (match cw cuts i with | some c => cY true k rest a b z ka kb c | none => false)
    cases cw cuts i with
    | none => rfl
    | some c => exact cutEvalQ_eq ..
def appQ (l m : List Nat) : List Nat := List.rec m (fun x _ ih => x :: ih) l
theorem appQ_eq (l m : List Nat) : appQ l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons x l ih => change x :: appQ l m = x :: (l ++ m); rw [ih]
def cA (o : Option (List Nat)) (f : List Nat → Option (List Nat)) : Option (List Nat) := Option.rec none f o
def chkBrQ (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (ab ap : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  bif (bif Nat.blt k (Nat.add aw (Nat.add (bl ka) (bl kb))) then true else !(Nat.beq m ak)) then some hs
  else List.rec none (fun p hs' _ => bif hintQ k n0 n1 nl cuts aj perms nx (appQ ab ap) a b z ka kb p then some (p :: hs') else
    List.rec none (fun h hs2 _ => bif hintQ k n0 n1 nl cuts aj perms nx (appQ ab ap) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none) hs') hs
theorem chkBrQ_eq (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (ab ap : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) :
    chkBrQ ak k aw n0 n1 nl cuts aj perms nx ab ap a b z ka kb m hs = cc true ak k aw n0 n1 nl cuts aj perms nx ab ap a b z ka kb m hs := by
  unfold chkBrQ cc
  simp only [hintQ_eq, appQ_eq]
  cases Nat.blt k (Nat.add aw (Nat.add (bl ka) (bl kb)))
  · cases Nat.beq m ak
    · rfl
    · cases hs with
      | nil => rfl
      | cons p hs' =>
        change (bif bD true k n0 n1 nl cuts aj perms nx (ab ++ ap) a b z ka kb p then some (p :: hs') else _) = (if bD true k n0 n1 nl cuts aj perms nx (ab ++ ap) a b z ka kb p = true then _ else _)
        cases bD true k n0 n1 nl cuts aj perms nx (ab ++ ap) a b z ka kb p
        · cases hs' with
          | nil => rfl
          | cons h hs2 =>
            change (bif bD true k n0 n1 nl cuts aj perms nx (ab ++ ap) a b z ka kb h then _ else none) = (if bD true k n0 n1 nl cuts aj perms nx (ab ++ ap) a b z ka kb h = true then _ else none)
            cases bD true k n0 n1 nl cuts aj perms nx (ab ++ ap) a b z ka kb h <;> rfl
        · rfl
  · rfl
def chkOpQ (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM an kz : Nat) (ab ap hs : List Nat) : Option (List Nat) :=
  cA (chkBrQ ak k aw n0 n1 nl cuts aj perms nx ab ap a b z true true (Nat.lor (Nat.lor an kz) (Nat.lor kaM kbM)) hs) fun hs1 =>
  cA (chkBrQ ak k aw n0 n1 nl cuts aj perms nx ab ap a b z true false (Nat.lor (Nat.lor an kz) kaM) hs1) fun hs2 =>
  cA (chkBrQ ak k aw n0 n1 nl cuts aj perms nx ab ap a b z false true (Nat.lor (Nat.lor an kz) kbM) hs2) fun hs3 =>
  chkBrQ ak k aw n0 n1 nl cuts aj perms nx ab ap a b z false false (Nat.lor an kz) hs3
theorem chkOpQ_eq (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM an kz : Nat) (ab ap hs : List Nat) :
    chkOpQ ak k aw n0 n1 nl cuts aj perms nx a b z kaM kbM an kz ab ap hs = aF true ak k aw n0 n1 nl cuts aj perms nx a b z kaM kbM an kz ab ap hs := by
  unfold chkOpQ aF
  simp only [chkBrQ_eq]
  cases cc true ak k aw n0 n1 nl cuts aj perms nx ab ap a b z true true (Nat.lor (Nat.lor an kz) (Nat.lor kaM kbM)) hs with
  | none => rfl
  | some hs1 =>
    change cA (cc true ak k aw n0 n1 nl cuts aj perms nx ab ap a b z true false (Nat.lor (Nat.lor an kz) kaM) hs1) _ = _
    dsimp only
    cases cc true ak k aw n0 n1 nl cuts aj perms nx ab ap a b z true false (Nat.lor (Nat.lor an kz) kaM) hs1 with
    | none => rfl
    | some hs2 =>
      change cA (cc true ak k aw n0 n1 nl cuts aj perms nx ab ap a b z false true (Nat.lor (Nat.lor an kz) kbM) hs2) _ = _
      dsimp only
      cases cc true ak k aw n0 n1 nl cuts aj perms nx ab ap a b z false true (Nat.lor (Nat.lor an kz) kbM) hs2 with
      | none => rfl
      | some hs3 => rfl
def skipQ (z : Nat) (s : List Nat) : Bool := bif Nat.beq z 0 then true else bif Nat.beq z full then true else memQ z s
theorem skipQ_eq (z : Nat) (s : List Nat) : skipQ z s = (Nat.beq z 0 || Nat.beq z full || mem1 z s) := by
  unfold skipQ; rw [memQ_eq]; cases Nat.beq z 0 <;> cases Nat.beq z full <;> rfl
def zQ (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM an kz : Nat) (ab ap hs : List Nat) : Option (List Nat) :=
  bif skipQ z s then some hs else chkOpQ ak k aw n0 n1 nl cuts aj perms nx a b z kaM kbM an kz ab ap hs
theorem zQ_eq (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM an kz : Nat) (ab ap hs : List Nat) :
    zQ ak k aw n0 n1 nl cuts aj perms nx s a b z kaM kbM an kz ab ap hs =
    (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs else aF true ak k aw n0 n1 nl cuts aj perms nx a b z kaM kbM an kz ab ap hs) := by
  unfold zQ; rw [skipQ_eq, chkOpQ_eq]
  cases (Nat.beq z 0 || Nat.beq z full || mem1 z s) <;> rfl
def pairQ (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM an : Nat) (ab ap hs : List Nat) : Option (List Nat) :=
  cA (zQ ak k aw n0 n1 nl cuts aj perms nx s a b (Nat.land a b) kaM kbM an (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ab ap hs) fun hs1 =>
  cA (zQ ak k aw n0 n1 nl cuts aj perms nx s a b (Nat.lor a b) kaM kbM an (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ab ap hs1) fun hs2 =>
  cA (zQ ak k aw n0 n1 nl cuts aj perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM an (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ab ap hs2) fun hs3 =>
  zQ ak k aw n0 n1 nl cuts aj perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM an (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) ab ap hs3
theorem pairQ_eq (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM an : Nat) (ab ap hs : List Nat) :
    pairQ ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM an ab ap hs = bc true ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM an ab ap hs := by
  unfold pairQ bc
  simp only [zQ_eq, Bool.cond_true]
  cases (if (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = true then some hs else aF true ak k aw n0 n1 nl cuts aj perms nx a b (Nat.land a b) kaM kbM an (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ab ap hs) with
  | none => rfl
  | some hs1 =>
    dsimp only [cA]
    cases (if (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = true then some hs1 else aF true ak k aw n0 n1 nl cuts aj perms nx a b (Nat.lor a b) kaM kbM an (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ab ap hs1) with
    | none => rfl
    | some hs2 =>
      dsimp only
      cases (if (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = true then some hs2 else aF true ak k aw n0 n1 nl cuts aj perms nx a b (Nat.xor a (Nat.land a b)) kaM kbM an (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ab ap hs2) with
      | none => rfl
      | some hs3 => rfl
def goBQ (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x _ ih ab bsW sfs prefK hs => List.rec (some hs) (fun _ ap _ => List.rec (some hs) (fun _ sf' _ =>
      cA (pairQ ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM x.1 x.2.1 x.2.2.1 x.2.2.2 (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) ab ap hs)
        fun hs' => ih (x.1 :: ab) ap sf' (Nat.lor prefK x.2.2.2) hs') sfs) bsW) bs
theorem goBQ_eq (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : ∀ (ab bsW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goBQ ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM bs ab bsW sfs prefK hs = goBK true ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM ab bs bsW sfs prefK hs := by
  induction bs with
  | nil => intro _ _ _ _ _; unfold goBK; rfl
  | cons x bs ih =>
    intro ab bsW sfs prefK hs
    obtain ⟨b, ub, vb, kbM⟩ := x
    cases bsW with
    | nil => unfold goBK; rfl
    | cons w ap =>
      cases sfs with
      | nil => unfold goBK; rfl
      | cons sf sf' =>
        change cA (pairQ ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) ab ap hs)
          (fun hs' => goBQ ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM bs (b :: ab) ap sf' (Nat.lor prefK kbM) hs') = _
        have key : ∀ kR, cA (bc true ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM kR ab ap hs)
            (fun hs' => goBQ ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM bs (b :: ab) ap sf' (Nat.lor prefK kbM) hs') =
            (match bc true ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM kR ab ap hs with
              | none => none
              | some hs' => goBK true ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM (b :: ab) bs ap sf' (Nat.lor prefK kbM) hs') := by
          intro kR
          cases bc true ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM kR ab ap hs with
          | none => rfl
          | some hs' => exact ih ..
        rw [pairQ_eq, key]
        conv => rhs; unfold goBK
        cases sf' <;> rfl
def goAQ (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x xs ih ab asW sfs prefK hs => List.rec (some hs) (fun _ asWs _ => List.rec (some hs) (fun _ sf' _ =>
      cA (goBQ ak k aw n0 n1 nl cuts aj perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 xs ab asWs sf' prefK hs)
        fun hs' => ih (x.1 :: ab) asWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) asW) as_
theorem goAQ_eq (ak k aw n0 n1 nl : Nat) (cuts : List (List bp)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : ∀ (ab asW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goAQ ak k aw n0 n1 nl cuts aj perms nx s as_ ab asW sfs prefK hs = goAK true ak k aw n0 n1 nl cuts aj perms nx s ab as_ asW sfs prefK hs := by
  induction as_ with
  | nil => intro _ _ _ _ _; unfold goAK; rfl
  | cons x xs ih =>
    intro ab asW sfs prefK hs
    obtain ⟨a, ua, va, kaM⟩ := x
    cases asW with
    | nil => unfold goAK; rfl
    | cons w asWs =>
      cases sfs with
      | nil => unfold goAK; rfl
      | cons sf sf' =>
        change cA (goBQ ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM xs ab asWs sf' prefK hs)
          (fun hs' => goAQ ak k aw n0 n1 nl cuts aj perms nx s xs (a :: ab) asWs sf' (Nat.lor prefK kaM) hs') = _
        rw [goBQ_eq]; unfold goAK
        cases goBK true ak k aw n0 n1 nl cuts aj perms nx s a ua va kaM ab xs asWs sf' prefK hs with
        | none => rfl
        | some hs' => exact ih ..
def stQ (T : Nat) (k n0 n1 nl bn aN bw ak : Nat) (PM QM : List Nat)
    (cuts : List (List bp)) (aj : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else goAQ ak k (s.length - 2) n0 n1 nl cuts aj perms nx s (s.map (mkWI true bn aN bw ak PM QM)) [] s (aT (s.map (mkWI true bn aN bw ak PM QM))) 0 hs
theorem stQ_eq (T : Nat) (k n0 n1 nl bn aN bw ak : Nat) (PM QM : List Nat)
    (cuts : List (List bp)) (aj : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) :
    stQ T k n0 n1 nl bn aN bw ak PM QM cuts aj perms nx s hs = stOK true T k n0 n1 nl bn aN bw ak PM QM cuts aj perms nx s hs := by
  unfold stQ stOK; rw [goAQ_eq]
  cases !(asc s && !(mem1 T s)) <;> rfl
def loopQ (T k n0 n1 nl bn aN bw ak : Nat) (PM QM : List Nat)
    (cuts : List (List bp)) (aj : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true)
    (fun s _ ih hs => Option.rec false ih (stQ T k n0 n1 nl bn aN bw ak PM QM cuts aj perms nx s hs)) ss
theorem loopQ_eq (T k n0 n1 nl bn aN bw ak : Nat) (PM QM : List Nat)
    (cuts : List (List bp)) (aj : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : ∀ hs : List Nat,
    loopQ T k n0 n1 nl bn aN bw ak PM QM cuts aj perms nx ss hs = bQ true T k n0 n1 nl bn aN bw ak PM QM cuts aj perms nx ss hs := by
  induction ss with
  | nil => intro _; unfold bQ; rfl
  | cons s ss ih =>
    intro hs
    change (Option.rec false (fun hs' => loopQ T k n0 n1 nl bn aN bw ak PM QM cuts aj perms nx ss hs') (stQ T k n0 n1 nl bn aN bw ak PM QM cuts aj perms nx s hs) : Bool) = _
    rw [stQ_eq]; unfold bQ
    cases stOK true T k n0 n1 nl bn aN bw ak PM QM cuts aj perms nx s hs with
    | none => rfl
    | some hs' => exact ih hs'
theorem au {R T E t k next Wpart n0 n1 nl bn M N aN bw ak PM QM cuts aj nx}
    (hs : List Nat) (hC : bF true R T E t n0 n1 bn M N aN bw ak PM QM cuts aj)
    (hI : ae true T k next) (hnl : nl = next.length) (hnx : nx = af next)
    (h : loopQ T k n0 n1 nl bn aN bw ak PM QM cuts aj t.perms nx Wpart hs = true) :
    ae true T (k + 1) Wpart := levelStep_fast hs hC hI hnl hnx (loopQ_eq .. ▸ h)
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : aH s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List bE := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, ah true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : bP := (s0_C.map (cu true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s0_tp : bx true s0_R s0_T s0_t := bz (bg s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := af s0_t.cuts
def s0_K16 := af (s0_t.kws.map aR)
theorem s0_cfg : bF true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := bf s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := aB s0_W 1 [258]
theorem s0_l_2 : ae true s0_T 2 s0_d_2 := au (nl := 0) (nx := []) (aC s0_P_2 0 []) s0_cfg (aQ true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L : cE true s0_R s0_T 3 := aY s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s1_B : aH s1_T s1_R s1_E = true := by decide +kernel
theorem s1_s_0 : ah true s1_R s1_T (51,3,[0,2],false) := aG (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List bE := [(51,3,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, ah true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s1_t : bP := (s1_C.map (cu true s1_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s1_tp : bx true s1_R s1_T s1_t := bz (bg s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := af s1_t.cuts
def s1_K16 := af (s1_t.kws.map aR)
theorem s1_cfg : bF true s1_R s1_T s1_E s1_t 1 1 31 2 5 32 33 1023 s1_PM s1_QM s1_C16 s1_K16 := bf s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_3 : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := aB s1_W 1 [8451]
theorem s1_l_3 : ae true s1_T 3 s1_d_3 := au (nl := 0) (nx := []) (aC s1_P_3 1 [0]) s1_cfg (aQ true s1_T 2) rfl rfl (by decide +kernel)
theorem s1_L : cE true s1_R s1_T 4 := aY s1_B s1_l_3 (by decide +kernel)
def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : aH s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : ah true s2_R s2_T (85,3,[1,2],false) := aG (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List bE := [(85,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, ah true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s2_t : bP := (s2_C.map (cu true s2_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 100000 in
theorem s2_tp : bx true s2_R s2_T s2_t := bz (bg s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,128]
def s2_C16 := af s2_t.cuts
def s2_K16 := af (s2_t.kws.map aR)
theorem s2_cfg : bF true s2_R s2_T s2_E s2_t 1 1 3 5 2 4 341 1023 s2_PM s2_QM s2_C16 s2_K16 := bf s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P_3 : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := aB s2_W 1 [8451]
theorem s2_l_3 : ae true s2_T 3 s2_d_3 := au (nl := 0) (nx := []) (aC s2_P_3 1 [0]) s2_cfg (aQ true s2_T 2) rfl rfl (by decide +kernel)
theorem s2_L : cE true s2_R s2_T 4 := aY s2_B s2_l_3 (by decide +kernel)
def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : aH s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List bE := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, ah true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s3_t : bP := (s3_C.map (cu true s3_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s3_tp : bx true s3_R s3_T s3_t := bz (bg s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := af s3_t.cuts
def s3_K16 := af (s3_t.kws.map aR)
theorem s3_cfg : bF true s3_R s3_T s3_E s3_t 0 0 15 2 4 16 17 255 s3_PM s3_QM s3_C16 s3_K16 := bf s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_2 : List (List Nat) := []
def s3_d_2 : List (List Nat) := aB s3_W 1 [8451]
theorem s3_l_2 : ae true s3_T 2 s3_d_2 := au (nl := 0) (nx := []) (aC s3_P_2 0 []) s3_cfg (aQ true s3_T 1) rfl rfl (by decide +kernel)
theorem s3_L : cE true s3_R s3_T 3 := aY s3_B s3_l_2 (by decide +kernel)
def s4_T : Nat := 170576438676554334
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s4_B : aH s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : ah true s4_R s4_T (13107,4,[0,3,2],false) := aG (w := 0) s4_B s1_B s1_L (by decide +kernel)
theorem s4_s_1 : ah true s4_R s4_T (255,4,[1,0,2],false) := aG (w := 0) s4_B s2_B s2_L (by decide +kernel)
theorem s4_s_2 : ah true s4_R s4_T (3855,3,[0,1,3],false) := aG (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List bE := [(13107,4,[0,3,2],false),(255,4,[1,0,2],false),(3855,3,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, ah true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [0x201110020010000]
def s4_t : bP := (s4_C.map (cu true s4_Z),[],[[]],[2,3,4,6,9],[0,7,8,10,11,12,13])
set_option maxRecDepth 100000 in
theorem s4_tp : bx true s4_R s4_T s4_t := bz (bg s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,64,512]
def s4_QM : List Nat := [1,128,256,1024,2048,4096,8192]
def s4_C16 := af s4_t.cuts
def s4_K16 := af (s4_t.kws.map aR)
theorem s4_cfg : bF true s4_R s4_T s4_E s4_t 4 4 127 5 7 128 270549121 34359738367 s4_PM s4_QM s4_C16 s4_K16 := bf s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfc00fc00fc00fc,0xfafafafafafafafa]]
def s4_P_3 : List (List Nat) := []
def s4_d_3 : List (List Nat) := aB s4_W 2 [214853300308]
theorem s4_l_3 : ae true s4_T 3 s4_d_3 := au (nl := 0) (nx := []) (aC s4_P_3 0 []) s4_cfg (aQ true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := af s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := by decide +kernel
def s4_P_4 : List (List Nat) := [[4,2,0,3,5]]
def s4_d_4 : List (List Nat) := aB s4_W 3 [0x3204124055172405,1]
theorem s4_l_4 : ae true s4_T 4 s4_d_4 := au (nl := 2) (nx := s4_x_3) (aC s4_P_4 6 [4399120]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := af s4_d_4
theorem s4_n_4 : 3 = s4_d_4.length := by decide +kernel
def s4_P_5 : List (List Nat) := [[0,1,2,4,5,6]]
def s4_d_5 : List (List Nat) := aB s4_W 1 [74756]
theorem s4_l_5 : ae true s4_T 5 s4_d_5 := au (nl := 3) (nx := s4_x_4) (aC s4_P_5 8 [352404256]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
theorem s4_L : cE true s4_R s4_T 6 := aY s4_B s4_l_5 (by decide +kernel)
def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : aH s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List bE := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, ah true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s5_t : bP := (s5_C.map (cu true s5_Z),[],[[]],[2,5,7],[1,4,6])
set_option maxRecDepth 100000 in
theorem s5_tp : bx true s5_R s5_T s5_t := bz (bg s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,32,128]
def s5_QM : List Nat := [2,16,64]
def s5_C16 := af s5_t.cuts
def s5_K16 := af (s5_t.kws.map aR)
theorem s5_cfg : bF true s5_R s5_T s5_E s5_t 0 0 7 3 3 8 73 511 s5_PM s5_QM s5_C16 s5_K16 := bf s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_2 : List (List Nat) := []
def s5_d_2 : List (List Nat) := aB s5_W 1 [8451]
theorem s5_l_2 : ae true s5_T 2 s5_d_2 := au (nl := 0) (nx := []) (aC s5_P_2 0 []) s5_cfg (aQ true s5_T 1) rfl rfl (by decide +kernel)
theorem s5_L : cE true s5_R s5_T 3 := aY s5_B s5_l_2 (by decide +kernel)
def s6_T : Nat := 862452488622050296
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s6_B : aH s6_T s6_R s6_E = true := by decide +kernel
theorem s6_s_0 : ah true s6_R s6_T (21845,4,[2,1,3],false) := aG (w := 0) s6_B s1_B s1_L (by decide +kernel)
theorem s6_s_1 : ah true s6_R s6_T (3855,3,[0,3,1],false) := aG (w := 0) s6_B s5_B s5_L (by decide +kernel)
theorem s6_s_2 : ah true s6_R s6_T (8738,3,[2,3],false) := aG (w := 1) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List bE := [(21845,4,[2,1,3],false),(3855,3,[0,3,1],false),(8738,3,[2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, ah true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [72356661469118496]
def s6_t : bP := (s6_C.map (cu true s6_Z),[],[[]],[3,5,6,8,9,11],[1,2,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s6_tp : bx true s6_R s6_T s6_t := bz (bg s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,256,512,2048]
def s6_QM : List Nat := [2,4,1024,8192,16384,32768]
def s6_C16 := af s6_t.cuts
def s6_K16 := af (s6_t.kws.map aR)
theorem s6_cfg : bF true s6_R s6_T s6_E s6_t 4 4 63 6 6 64 1090785345 68719476735 s6_PM s6_QM s6_C16 s6_K16 := bf s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0xf000f000f000f00]]
def s6_P_4 : List (List Nat) := [[2,3,0]]
def s6_d_4 : List (List Nat) := aB s6_W 3 [0x1306552130524104,2]
theorem s6_l_4 : ae true s6_T 4 s6_d_4 := au (nl := 0) (nx := []) (aC s6_P_4 3 [528]) s6_cfg (aQ true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := af s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := by decide +kernel
def s6_P_5 : List (List Nat) := [[0,1,4,2,5,6]]
def s6_d_5 : List (List Nat) := aB s6_W 1 [135940]
theorem s6_l_5 : ae true s6_T 5 s6_d_5 := au (nl := 3) (nx := s6_x_4) (aC s6_P_5 7 [88285200]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
theorem s6_L : cE true s6_R s6_T 6 := aY s6_B s6_l_5 (by decide +kernel)
def s7_T : Nat := 434041037028460038
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s7_B : aH s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : ah true s7_R s7_T (15,3,[0,1],false) := aG (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List bE := [(15,3,[0,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, ah true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s7_t : bP := (s7_C.map (cu true s7_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxRecDepth 100000 in
theorem s7_tp : bx true s7_R s7_T s7_t := bz (bg s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4]
def s7_QM : List Nat := [1,8,32,64]
def s7_C16 := af s7_t.cuts
def s7_K16 := af (s7_t.kws.map aR)
theorem s7_cfg : bF true s7_R s7_T s7_E s7_t 1 1 15 2 4 16 17 255 s7_PM s7_QM s7_C16 s7_K16 := bf s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s7_P_3 : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := aB s7_W 1 [8451]
theorem s7_l_3 : ae true s7_T 3 s7_d_3 := au (nl := 0) (nx := []) (aC s7_P_3 1 [0]) s7_cfg (aQ true s7_T 2) rfl rfl (by decide +kernel)
theorem s7_L : cE true s7_R s7_T 4 := aY s7_B s7_l_3 (by decide +kernel)
def s8_T : Nat := 169450521589580378
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem s8_B : aH s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : ah true s8_R s8_T (52428,4,[0,2,3],false) := aG (w := 2) s8_B s7_B s7_L (by decide +kernel)
theorem s8_s_1 : ah true s8_R s8_T (51,3,[0,2],false) := aG (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List bE := [(52428,4,[0,2,3],false),(51,3,[0,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, ah true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [16]
def s8_t : bP := (s8_C.map (cu true s8_Z),[],[[]],[3,4,9],[0,2,5,7,8,11,12,13])
set_option maxRecDepth 100000 in
theorem s8_tp : bx true s8_R s8_T s8_t := bz (bg s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,512]
def s8_QM : List Nat := [1,4,32,128,256,2048,4096,8192]
def s8_C16 := af s8_t.cuts
def s8_K16 := af (s8_t.kws.map aR)
theorem s8_cfg : bF true s8_R s8_T s8_E s8_t 2 2 255 3 8 256 65793 16777215 s8_PM s8_QM s8_C16 s8_K16 := bf s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xffa0ffa0ffa0ffa0,0xfa00fa00fa00fa,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa]]
def s8_P_3 : List (List Nat) := []
def s8_d_3 : List (List Nat) := aB s8_W 3 [0x305442017462014]
theorem s8_l_3 : ae true s8_T 3 s8_d_3 := au (nl := 0) (nx := []) (aC s8_P_3 0 []) s8_cfg (aQ true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := af s8_d_3
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_P_4 : List (List Nat) := [[1,0,4,2,3]]
def s8_d_4 : List (List Nat) := aB s8_W 4 [0x1453092015320185,13423170336]
theorem s8_l_4 : ae true s8_T 4 s8_d_4 := au (nl := 3) (nx := s8_x_3) (aC s8_P_4 10 [142275052304]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := af s8_d_4
theorem s8_n_4 : 4 = s8_d_4.length := by decide +kernel
def s8_P_5 : List (List Nat) := [[0,1,2,3,4,5]]
def s8_d_5 : List (List Nat) := aB s8_W 1 [204820]
theorem s8_l_5 : ae true s8_T 5 s8_d_5 := au (nl := 4) (nx := s8_x_4) (aC s8_P_5 9 [273953296]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
theorem s8_L : cE true s8_R s8_T 6 := aY s8_B s8_l_5 (by decide +kernel)
def s9_T : Nat := 200976200024851146
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s9_B : aH s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : ah true s9_R s9_T (43690,3,[3,2,1],true) := aG (w := 1) s9_B s5_B s5_L (by decide +kernel)
theorem s9_s_1 : ah true s9_R s9_T (255,3,[1,0,2],false) := aG (w := 0) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List bE := [(43690,3,[3,2,1],true),(255,3,[1,0,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, ah true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s9_t : bP := (s9_C.map (cu true s9_Z),[],[[]],[3,6,9],[2,4,8,11,13,14])
set_option maxRecDepth 100000 in
theorem s9_tp : bx true s9_R s9_T s9_t := bz (bg s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,512]
def s9_QM : List Nat := [4,16,256,2048,8192,16384]
def s9_C16 := af s9_t.cuts
def s9_K16 := af (s9_t.kws.map aR)
theorem s9_cfg : bF true s9_R s9_T s9_E s9_t 2 2 63 3 6 64 4161 262143 s9_PM s9_QM s9_C16 s9_K16 := bf s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc]]
def s9_P_3 : List (List Nat) := []
def s9_d_3 : List (List Nat) := aB s9_W 2 [69612998724]
theorem s9_l_3 : ae true s9_T 3 s9_d_3 := au (nl := 0) (nx := []) (aC s9_P_3 0 []) s9_cfg (aQ true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := af s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := by decide +kernel
def s9_P_4 : List (List Nat) := [[0,2,1,3]]
def s9_d_4 : List (List Nat) := aB s9_W 1 [135220]
theorem s9_l_4 : ae true s9_T 4 s9_d_4 := au (nl := 2) (nx := s9_x_3) (aC s9_P_4 4 [12816]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
theorem s9_L : cE true s9_R s9_T 5 := aY s9_B s9_l_4 (by decide +kernel)
def s10_T : Nat := 7404497850224218
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,6,22)]
theorem s10_B : aH s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : ah true s10_R s10_T (3435973836,6,[0,3,2,4],false) := aG (w := 2) s10_B s4_B s4_L (by decide +kernel)
theorem s10_s_1 : ah true s10_R s10_T (65535,6,[1,3,0,2],false) := aG (w := 0) s10_B s6_B s6_L (by decide +kernel)
theorem s10_s_2 : ah true s10_R s10_T (858993459,6,[0,4,2,3],false) := aG (w := 0) s10_B s8_B s8_L (by decide +kernel)
theorem s10_s_3 : ah true s10_R s10_T (1431655765,5,[2,1,3,4],false) := aG (w := 0) s10_B s9_B s9_L (by decide +kernel)
theorem s10_s_4 : ah true s10_R s10_T (202116108,3,[0,3,4],false) := aG (w := 2) s10_B s3_B s3_L (by decide +kernel)
theorem s10_s_5 : ah true s10_R s10_T (21845,3,[1,2,3],false) := aG (w := 0) s10_B s5_B s5_L (by decide +kernel)
theorem s10_s_6 : ah true s10_R s10_T (1347440720,3,[4,3,1],true) := aG (w := 4) s10_B s5_B s5_L (by decide +kernel)
theorem s10_s_7 : ah true s10_R s10_T (65280,3,[1,0,2],false) := aG (w := 8) s10_B s3_B s3_L (by decide +kernel)
theorem s10_s_8 : ah true s10_R s10_T (51,3,[0,2],false) := aG (w := 0) s10_B s0_B s0_L (by decide +kernel)
theorem s10_s_9 : ah true s10_R s10_T (204,3,[0,2],false) := aG (w := 2) s10_B s0_B s0_L (by decide +kernel)
theorem s10_s_10 : ah true s10_R s10_T (3342336,3,[0,2],false) := aG (w := 16) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List bE := [(3435973836,6,[0,3,2,4],false),(65535,6,[1,3,0,2],false),(858993459,6,[0,4,2,3],false),(1431655765,5,[2,1,3,4],false),(202116108,3,[0,3,4],false),(21845,3,[1,2,3],false),(1347440720,3,[4,3,1],true),(65280,3,[1,0,2],false),(51,3,[0,2],false),(204,3,[0,2],false),(3342336,3,[0,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, ah true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_10
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 28 [0x700400600900a0,0x3002000005008003,0x1202011000102021,0x202100321110201,0x212020312021110,0x1103231102001202,0x1200220312130211,0x1120021120220043,0x2204332012204332,2105859]
def s10_t : bP := (s10_C.map (cu true s10_Z),[],[[]],[1,3,4,6,9,10,11,14,17,19,20],[0,2,5,7,8,12,13,15,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s10_tp : bx true s10_R s10_T s10_t := bz (bg s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,64,512,1024,2048,16384,131072,524288,1048576]
def s10_QM : List Nat := [1,4,32,128,256,4096,8192,32768,65536,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := af s10_t.cuts
def s10_K16 := af (s10_t.kws.map aR)
theorem s10_cfg : bF true s10_R s10_T s10_E s10_t 28 28 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s10_PM s10_QM s10_C16 s10_K16 := bf s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfff0fff0fff0fff0,0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0x4444444444444444,0xffaaffaaffaaffaa,0x5050505050505050,0xa0a0a0a0a0a0a0a0,0xf000f000f000f0,0xffa0ffa0ffa0ffa0,0xaafaaafaaafaaafa],[0x5550555055505550,0xeeee0000eeee,0xffffaaaaffffaaaa,0xcccc0000cccc,0xaa00aa00aa00aa,0xff000000ff00,0xfa00fa00fa00fa,0xe0e0e0e0e0e0e0e0,0xf0f00000f0f0,0xf0a0f0a0f0a0f0a0,0x5500550055005500,0xfff00000fff0,0xffffa0a0ffffa0a0,0x3300330033003300,0xffe0ffe0ffe0ffe0,0xfffff0f0fffff0f0],[0xf0a0f0a0f0a0f0a,0xb0b0b0b0b0b0b0b0,0xeeee0000eeee0000,0xcc00cc00cc00cc00,0x5a5a5a5a5a5a5a5a,0x3030303030303030,0xff000000ff000000,0xf0faf0faf0faf0fa,0x50005000500050,0xfff00000fff00000,0xffffff00ffffff00,0xbbaabbaabbaabbaa,0xa0f0a0f0a0f0a0f0,0xff0aff0aff0aff0a,0xccc0ccc0ccc0ccc0,0x3330333033303330],[0xffccffccffccffcc,0xfffafffafffafffa,0xbabababababababa,0xf000f000f000f000,0xff50ff50ff50ff50,0xcececececececece,0xecececececececec,0xeee0eee0eee0eee0,0xeeeaeeeaeeeaeeea,0xcc00cc00cc00cc,0xffc0ffc0ffc0ffc0,0xcccc0000cccc0000,0xeeaaeeaaeeaaeeaa,0xf000f000f000f00,0xaaaa0000aaaa,0xaaa0aaa0aaa0aaa0],[0xc0c0c0c0c0c0c0c0,0x4e4e4e4e4e4e4e4e,0xc4c4c4c4c4c4c4c4,0xffaaaaaaffaaaaaa,0xfff0f0f0fff0f0f0,0xaaaafafaaaaafafa,0x5555000055550000,0xbb00bb00bb00bb00,0xcccccc00cccccc00,0xf5f0f5f0f5f0f5f0,0x5f005f005f005f00,0xe4e4e4e4e4e4e4e4,0x3f003f003f003f00,0xffffccccffffcccc,0xaa0aaa0aaa0aaa0a,0xff000000ff0000],[0xbbbabbbabbbabbba,0xee00ee00ee00ee,0xeeeeaaaaeeeeaaaa,0xee00ee00ee00ee00,0xffff00aaffff00aa,0xffff3030ffff3030,0xff44ff44ff44ff44,0x5f5f00005f5f0000,0xff005500ff005500,0xfafa0000fafa,0xf0f00000f0f0000,0xf0f00000f0f00000,0xf0f0a0a0f0f0a0a0,0xeaeaeaeaeaeaeaea,0xfaaafaaafaaafaaa,0xf0f0f000f0f0f0],[0xff00ff00ff00ff0,0xf050f050f050f050,0xff00ffaaff00ffaa,0xffcc0000ffcc,0x4c4c4c4c4c4c4c4c,0xbbb0bbb0bbb0bbb0,0xf0f0fafaf0f0fafa,0xcceecceecceeccee,0xfcfcfcfcfcfcfcfc,0xcfcf0000cfcf0000,0xffcc0000ffcc0000,0x3030f0f03030f0f0,0xf4f4f4f4f4f4f4f4,0xfa00fa00fa00fa00,0x3333000033330000,0xfafaaaaafafaaaaa],[0xff550000ff550000,0xeee00000eee0,0xeeeeeeaaeeeeeeaa,0x3333330033333300,0xa0a0f0f0a0a0f0f0,0xaa00aa00aa00aa00,0xf0f0fff0f0f0fff0,0xaaaaaa00aaaaaa,0xffffb0b0ffffb0b0,0xe0e0e0e0e0e0e0e,0xffff4444ffff4444,0xcccccc00cccccc,0xc0f0c0f0c0f0c0f0,0x55aa55aa55aa55aa,0xa000a000a000a,0xffeaffeaffeaffea],[0xf0f0a0a0f0f0a0a,0xcc44cc44cc44cc44,0xa5a0a5a0a5a0a5a,0xc0c0c0c0c0c0c0c,0x1110111011101110,0xccf0ccf0ccf0ccf0,0xf0f000f0f0f000f0,0xcece0000cece,0xafa0afa0afa0afa,0x4440444044404440,0xffff0a0affff0a0a,0x1010101010101010,0xffaa0000ffaa,0xffccccccffcccccc,0x5555505055555050,0x5f0a5f0a5f0a5f0a],[0xffff00f0ffff00f0,0x2222222222222222,0xeca0eca0eca0eca0,0xaaaaffaaaaaaffaa,88304527626320,0xff003300ff003300,0xaaaaa0a0aaaaa0a0,0x3232323232323232,0xcccc4444cccc4444,0x5454545454545454,0xaaaa0000aaaa0000,0xeeea0000eeea,0x1f001f001f001f00,0xff440000ff44,0xf5a0f5a0f5a0f5a0,0xc0c0ccccc0c0cccc],[0xcece0000cece0000,0xc8c8c8c8c8c8c8c8,0x30f030f030f030f0,0xfffa0000fffa,0xcfcfcccccfcfcccc,0xf500f500f500f500,0xff40ff40ff40ff40,0xffe00000ffe0,0xfafafa00fafafa,0xffffffaaffffffaa,0x8888888888888888,0xfffafafafffafafa,0x50505000505050,0x44cc44cc44cc44cc,0xcccceeeecccceeee,0xafafaaaaafafaaaa],[0xce0ace0ace0ace0a,0x44f444f444f444f4,0x5000500050005000,0x5544554455445544,0x3b0a3b0a3b0a3b0a,0xaeaeaeaeaeaeaeae,0xfaf0faf0faf0faf0,0x1110fff01110fff0,0xeeeeee00eeeeee,0xff00ffccff00ffcc,0xffc00000ffc0,0xffa00000ffa0,0xffff5050ffff5050,0xff30ff30ff30ff30,0xcf00cf00cf00cf00,0xff00cc00ff00cc00],[0xff000f00ff000f00,0xeecceecceecceecc,0xf0a0f000f0a0f0,0xfafaf0f0fafaf0f0,0xcc88cc88cc88cc88,0xaaffaa00aaffaa,0xb000b000b000b0,0xba00ba00ba00ba,0xffb0ffb0ffb0ffb0,0xffffffa0ffffffa0,0xa0a0ffa0a0a0ffa0,0xfafa0000fafa0000,0xfa0afa0afa0afa0a,0xf0f05050f0f05050,0xff00fff0ff00fff0,0xf0ff0f00f0ff0f0],[0xfcfcf0f0fcfcf0f0,0xff55ff00ff55ff00,0xaa00ff00aa00ff00,0x3332333233323332,0xaaf0aaf0aaf0aaf0,0xf5f5f0f0f5f5f0f0,0xafaaafaaafaaafaa,0x4e4a4e4a4e4a4e4a,0xfafaaafafafaaafa,0x5555550055555500,0xa0afafa0a0afafa,0x4f4f00004f4f0000,0xff00f000ff00f000,0xaaaaeeeeaaaaeeee,0xffccff00ffccff00,0x3300ff003300ff00],[0xaaa0aaa0aaa0aaa,0xaaaa0a0aaaaa0a0a,86096914435662,0x4e004e004e004e,0xcece0a0acece0a0a,0xbabafafababafafa,0xffffe0e0ffffe0e0,0xeafaeafaeafaeafa,0xb0a0b0a0b0a0b0a0,0xecececa0ecececa0,0xcc80cc80cc80cc80,0xececa0a0ececa0a0,0xffa0a0a0ffa0a0a0,0xce00ce00ce00ce00,0xce00ce00ce00ce,0xffc4ffc4ffc4ffc4],[0xff500000ff50,0xf0aaf0aaf0aaf0aa,0xff00f000ff00f0,0x5f505f505f505f50,0xfc00fc00fc00fc00,0xff0f0000ff0f0000,0xbfaabfaabfaabfaa,0xccc8ccc8ccc8ccc8,0xff00cc00ff00cc,0xfff0ff00fff0ff00,0xf00ff000f00ff00,0x3322332233223322,0xa0aaa0aaa0aaa0aa,0xf0000000f0,0xffff1010ffff1010,0x1b1a1b1a1b1a1b1a],[0xbba0bba0bba0bba0,0x3232fafa3232fafa,0xffc00000ffc00000,0xffcc3300ffcc3300,0x3b003b003b003b00,0xfafa00fafafa00fa,0xa000a000a000a0,0xffff5500ffff5500,93458488382720,0xaaeeaaeeaaeeaaee,0xffff0f00ffff0f00,0xffffc0c0ffffc0c0,0x44444400444444,0x4444cccc4444cccc,0xfcf0fcf0fcf0fcf0,0xffaa0000ffaa0000],[0xeeeecccceeeecccc,0x50f050f050f050f0,0xfc00fc00fc00fc,0xffeebbaaffeebbaa,0xffff1110ffff1110,0x6666666666666666,0xffe00000ffe00000,0xeeeeee00eeeeee00,0xeeee4444eeee4444,0x4050405040504050,0x40f040f040f040f0,0xbbbbbb00bbbbbb00,0xbbbbbbaabbbbbbaa,0xeeea0000eeea0000,0xcecece0acecece0a,0xffa0f0a0ffa0f0a0],[0xf0a0a0a0f0a0a0a,0x32fa32fa32fa32fa,0xbafabafabafabafa,0xfffffafafffffafa,0xaafafafaaafafafa,0xc8fac8fac8fac8fa,0x30ba30ba30ba30ba,0x30003000300030,0xffffcc00ffffcc00,0xfffff000fffff000,0x5555444455554444,0xfffaaaaafffaaaaa,0xa0a0aaaaa0a0aaaa,0xffeeeeeeffeeeeee,0xf5f50000f5f50000,0xfff0f5f0fff0f5f0],[0xc0e0c0e0c0e0c0e0,0xccfcccfcccfcccfc,0xff0fff00ff0fff00,0xf000ff00f000ff00,0x4450445044504450,0xeeef0000eeef0000,0x4c004c004c004c,0xeea0eea0eea0eea0,0xa0a5a5a0a0a5a5a,75058848482372,0xffe4ffe4ffe4ffe4,0xf5a0f5a0f5a0f5a,0xe000e000e000e0,0xff440000ff440000,0xa0a0f0a0a0a0f0a0,0x5a0a5a0a5a0a5a0a],[0xaa5aaa5aaa5aaa5a,0xffaaf0a0ffaaf0a0,0x44c444c444c444c4,0x4454445444544454,0xf8f8f8f8f8f8f8f8,0x3f2a3f2a3f2a3f2a,0xc0eac0eac0eac0ea,0xeeeee0e0eeeee0e0,0xa0aff0a0a0aff0a,0xaaf0fa00aaf0fa,0xec00ec00ec00ec,0x5f0000005f00,0xffff3300ffff3300,0xfcfc0000fcfc,0xa0faa0faa0faa0fa,0xf0f0a0f0f0f0a0f0],[0xe0a0e0a0e0a0e0a0,0xb0a0b0a0b0a0b0a,0xfafa0a0afafa0a0a,0x4040404040404040,0x3310331033103310,0xe0a0e0a0e0a0e0a,0xfffa0000fffa0000,0xa0f0f000a0f0f0,0xcfcfcececfcfcece,0xa8a8a8a8a8a8a8a8,0xffff0c0cffff0c0c,0xf0a0a0a0f0a0a0a0,0xc000c000c000c0,0xcc0ccc0ccc0ccc0c,0x5050f0f05050f0f0,0xf3f0f3f0f3f0f3f0],[0xaf00af00af00af00,0x4e4e00004e4e0000,0xeeeea0a0eeeea0a0,93802085766480,0x1f0a1f0a1f0a1f0a,0x5f5a5f5a5f5a5f5a,0x1a1a1a1a1a1a1a1a,0x10f010f010f010f0,0xeee00000eee00000,0xee44ee44ee44ee44,0xeeee000eeeee000e,0xff444444ff444444,0xc0cccc00c0cccc,0xbf00bf00bf00bf00,0xffaabbaaffaabbaa,0xff0a0a0aff0a0a0a],[0x7700770077007700,0xf400f400f400f4,0xaaffaaaaaaffaaaa,0xaaaaaafaaaaaaafa,0xdd00dd00dd00dd00,0xec00ec00ec00ec00,0xecec0000ecec,0x1050105010501050,0x33cc33cc33cc33cc,0xff33cc00ff33cc00,0xffff0000ffff00,0xf0f0f0a0f0f0f0a0,0xcc40cc40cc40cc40,0xf500f500f500f50,0x30b030b030b030b0,0x5555aaaa5555aaaa],[0x2222aaaa2222aaaa,0xff88ff88ff88ff88,0x44004400440044,0xff0cff0cff0cff0c,0xff00aa00ff00aa,0xfffffff0fffffff0,0xa0aaaaa0a0aaaaa,0xff22ff22ff22ff22,0xffff00ccffff00cc,0xff33ff00ff33ff00,0xcc00ff00cc00ff00,0x8a8a8a8a8a8a8a8a,0xfff01110fff01110,0xefefa0a0efefa0a0,0xffeca0a0ffeca0a0,0xeeaa0000eeaa],[0xe400e400e400e4,0xe4e0e4e0e4e0e4e0,0xe0e0e4e4e0e0e4e4,0xe0e00000e0e,0xffff000affff000a,0x5540554055405540,0xff00ffe0ff00ffe0,0x44f044f044f044f0,0x5050005050500050,0xcccccc80cccccc80,0x3030fff03030fff0,0x50555000505550,0xefef0000efef0000,0xff500000ff500000,0xccfaccfaccfaccfa,0xe0e0a0a0e0e0a0a0],[0xee0eee0eee0eee0e,0xea00ea00ea00ea,0xff0fff0aff0fff0a,0xf0aafa00f0aafa,0xaaaafffaaaaafffa,0xb3a0b3a0b3a0b3a0,0xfca8fca8fca8fca8,0xffbaffbaffbaffba,0x44ee44ee44ee44ee,0xfff0a0a0fff0a0a0,0x5f5f0a0a5f5f0a0a,0xf5f5a0a0f5f5a0a0,0xfefafefafefafefa,0xfc00f000fc00f0,0xff30fff0ff30fff0,0x80aa80aa80aa80aa],[0xa2a2a2a2a2a2a2a2,0xfe00fe00fe00fe,0x5fa05fa05fa05fa,0xcacacacacacacaca,0xfbfafbfafbfafbfa,0xffff0030ffff0030,0xccccccfcccccccfc,0xcccccc0ccccccc0c,0x5050555050505550,0xaa50aa50aa50aa50,0x3c3c3c3c3c3c3c3c,0x33aa33aa33aa33aa,0xcccccc88cccccc88,0x22aa22aa22aa22aa,0x88aa88aa88aa88aa,0xfafaf0fafafaf0fa],[0xf0fafafaf0fafafa,0x333a333a333a333a,0xcccacccacccaccca,0xffff8888ffff8888,0xf000f0f0f000f0f0,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xffeeffeeffeeffee,0x5050000050500000,0xffaaff00ffaaff00,0x5500ff005500ff00,0xff00aa00ff00aa00,0xf300f300f300f300,0xfefefefefefefefe,0xf0c0f0c0f0c0f0c0,0xf0f03030f0f03030],[0x500050005000500,0xf0000000f00000,0x55000000550000,0xaaaa00aaaaaa00aa,0xeeeeaa00eeeeaa,0xee440000ee44,0xeeeee000eeeee,0xf0f0f4f4f0f0f4f4,0x4a5a4a5a4a5a4a5a,0x1b001b001b001b00,0xffe0ffa0ffe0ffa0,0x1010fafa1010fafa,0xee0aee0aee0aee0a,0xe0e4e0e4e0e4e0e4,0x11aa11aa11aa11aa,0xe0e0eee0e0e0eee0],[0xf4a0f4a0f4a0f4a0,0xececec00ececec00,0x30fff00030fff0,0xffc40000ffc4,0xcecacecacecaceca,0xfffa0a0afffa0a0a,0xcc50cc50cc50cc50,0xbebebebebebebebe,0xeefaeefaeefaeefa,0xaaeaaaeaaaeaaaea,0xeeee00aaeeee00aa,0xf800f800f800f8,0x88f888f888f888f8,0xff0eff0eff0eff0e,0x2a002a002a002a,0xfefefafafefefafa],[0x55005000550050,0xffaafffaffaafffa,0xffaa0f0affaa0f0a,0xe0e0eeeee0e0eeee,0xfff0ffa0fff0ffa0,0xf000fa00f000fa,0xf0005000f00050,0x1010f0f01010f0f0,0xfefef0f0fefef0f0,0xeeee0e0eeeee0e0e,0xaa00fa00aa00fa,0x4a4a4a4a4a4a4a4a,0x3320332033203320,0x54005400540054,0xcf8acf8acf8acf8a,83889301245004],[0xffff5f00ffff5f00,0xa0eca0eca0eca0ec,0x5f5f5f005f5f5f00,0xa0a0ececa0a0ecec,0xfaa0faa0faa0faa0,0xffa00000ffa00000,0x50f0f00050f0f0,0xff5fff00ff5fff00,0xbfa0bfa0bfa0bfa0,0xfeaafeaafeaafeaa,0x3330fff03330fff0,0xccfc00f0ccfc00f0,0xffaaeeaaffaaeeaa,0xafafa0a0afafa0a0,0xf0fff000f0fff0,0xfff000f0fff000f0],[0xffaafaaaffaafaaa,0xfaaafa00faaafa,0xfe00fe00fe00fe00,0xfefe0000fefe,0xa0b0a0b0a0b0a0b0,0xfafa0afafafa0afa,0xffa0ffa0ffa0ffa,0xffaaafaaffaaafaa,0x5544444455444444,0xaaeeeeeeaaeeeeee,0xffffc4c4ffffc4c4,0xf00af00af00af00a,0x33f033f033f033f0,0xffcf0000ffcf0000,0xffafaaaaffafaaaa,0xffcfccccffcfcccc],[0x1010505010105050,0xf0a0ffaaf0a0ffaa,0xfffaf0f0fffaf0f0,0x44cccc0044cccc,0xfff0aaa0fff0aaa0,0xffa0fff0ffa0fff0,0x1414141414141414,0xf0505050f0505050,0x5550505055505050,0x550055005500550,0xaffaaffaaffaaffa,0xffff00a0ffff00a0,0xeeceeeceeeceeece,0xff05ff00ff05ff00,0xeeeececeeeeecece,0xffa0ffaaffa0ffaa],[0xffeeffaaffeeffaa,0x7070707070707070,0xf0fff0f0f0fff0f0,0xffff2222ffff2222,0xbbbb0000bbbb0000,0xffffaa00ffffaa00,0x3a3a3a3a3a3a3a3a,0x404040404040404,0xf030f030f030f030,0xf0f0c0c0f0f0c0c0,0xbbbbaaaabbbbaaaa,0xc0c0f0f0c0c0f0f0,0xf0000000f000,0xf0f0f000f0f0f000,0xafaf0000afaf0000,0x2a2a2a2a2a2a2a2a],[0xccaaccaaccaaccaa,0xfffcfffcfffcfffc,0xa0a0f0a0a0a0f0a,0x2eeeee002eeeee,0xffe0ffeaffe0ffea,0x5a5a0a5a5a5a0a5a,0xeef0eef0eef0eef0,0xa0a5f5a0a0a5f5a,0xaeeea000aeeea,0x4e004e004e004e00,0xffe40000ffe4,0xffffaa00ffffaa,0xe0e0eaeae0e0eaea,0xffe01100ffe01100,0xffffeee0ffffeee0,0xffffffe0ffffffe0],[0xeeeeeee0eeeeeee0,0xffec0000ffec,0xf4e4f4e4f4e4f4e4,0x4e0a4e0a4e0a4e0a,0x1100110011001100,0x3130fff03130fff0,0x7f507f507f507f50,0x1110555011105550,0x5510555055105550,0x333033f0333033f0,0xafffa000afffa,0xe0f0e0f0e0f0e0f0,0xffff00baffff00ba,0xe0e0e0a0e0e0e0a0,0x1010105010101050,0x7272727272727272],[0x10fa10fa10fa10fa,0xece0ece0ece0ece0,0x5454505054545050,0x5555005055550050,0xfaaafafafaaafafa,0xf200f200f200f2,0xd000d000d000d0,0x22f222f222f222f2,0x4f0a4f0a4f0a4f0a,0x40fa40fa40fa40fa,0xbb0abb0abb0abb0a,0x44aa44aa44aa44aa,0xffecffecffecffec,0xb1b0b1b0b1b0b1b0,0x4f4f44444f4f4444,0x8080cccc8080cccc],[0xfca0fca0fca0fca0,0xcca0cca0cca0cca0,0xfffff0a0fffff0a0,0xa0a0fff0a0a0fff0,0x4848484848484848,0x5a005a005a005a00,0x5a005a005a005a,99342593579610,0x5f5f50505f5f5050,0x5050fafa5050fafa,0xfafa5050fafa5050,0xc0fac0fac0fac0fa,0x3700370037003700,0xffff0404ffff0404,0xcd00cd00cd00cd00,0xa0e0a0e0a0e0a0e0],[0xa0a0b0b0a0a0b0b0,0xa0a0e0e0a0a0e0e0,0xfaf0fa00faf0fa,0xffff0500ffff0500,0xff000500ff000500,0x505fafa0505fafa,0xa0a0a0f0a0a0a0f0,0xa0a0afa0a0a0afa,0xffffff0affffff0a,0xff0a0000ff0a,0x3f0a3f0a3f0a3f0a,0x330a330a330a330a,0xff0a0f0aff0a0f0a,0xfff5ff00fff5ff00,0xa00ff000a00ff00,0xf0f00050f0f00050],[0x50f000f050f000f0,0x5450545054505450,0xf5c4f5c4f5c4f5c4,0x3000f0003000f0,0xc0f000f0c0f000f0,0xf030f000f030f0,0xf0c0f000f0c0f0,0x30f000f030f000f0,0x5550000055500000,0xff400000ff40,0xaf50af50af50af50,0xff505050ff505050,0x5050ff505050ff50,0x50a050a050a050a0,0xa050a050a050a050,0xfff05550fff05550],[0x5150515051505150,0xfcf8fcf8fcf8fcf8,0x3070307030703070,0xf0e0f0e0f0e0f0e0,0xffee0000ffee0000,0xffee0000ffee,0xc0d0c0d0c0d0c0d0,0x332a332a332a332a,0xffeeccccffeecccc,0x3333332233333322,0xf0a0f0f0f0a0f0f0,0xffc8ffc8ffc8ffc8,0xaafa00f0aafa00f0,0x3030323230303232,0x3030baba3030baba,0xfbeafbeafbeafbea],[0x2a0a2a0a2a0a2a0a,0xbaba0000baba,0xfebafebafebafeba,0xfaeafaeafaeafaea,0xe0e0a0a0e0e0a0a,0xfafababafafababa,0xaaa0a0a0aaa0a0a0,0xa0a0a000a0a0a,0xeeeceeeceeeceeec,0xccceccceccceccce,0xffff000cffff000c,0xfffaaafafffaaafa,0xcccfcccccccfcccc,0x3030333030303330,0xccecccecccecccec,0xcc4ccc4ccc4ccc4c],[0xff5f0000ff5f0000,0x88a888a888a888a8,0xa0aaaa00a0aaaa,0x88c888c888c888c8,0xeefeeefeeefeeefe,0x2232223222322232,0x4404440444044404,0xaafa0000aafa0000,0xffffaafaffffaafa,0xff00fffaff00fffa,0xaafa0000aafa,0x5505000055050000,0xaabaaabaaabaaaba,0xaafaaaaaaafaaaaa,0xaafa0afaaafa0afa,0xee00aa00ee00aa],[0xe000e000e000e,0xfef0fef0fef0fef0,0xe0e00000e0e0,0xfff4fff4fff4fff4,0xfbf0fbf0fbf0fbf0,0xa000ff00a000ff00,0x505000005050000,0xfa00ff00fa00ff00,0xdcdcdcdcdcdcdcdc,0x8c8c8c8c8c8c8c8c,0x55f055f055f055f0,0xf3a2f3a2f3a2f3a2,0xfaa0faa0faa0faa,0xfffaffaafffaffaa,0xffafffaaffafffaa,0xf0f0f0a0f0f0f0a],[0xf0f000a0f0f000a0,0xf0f000a0f0f000a,0xc4c0c4c0c4c0c4c0,0x3130313031303130,0xf0f0f5f0f0f0f5f0,0xfa00f000fa00f0,0xff0faa0aff0faa0a,0xfff0fffafff0fffa,0xf500f000f500f0,0xc000c000c000c,0xf0000000f0000,0xaa0a0a0aaa0a0a0a,0x5050f0505050f050,0xa0aaa0a0a0aaa0a,0xb1b0fff0b1b0fff0,0xeee40000eee4],[0xf0e0f000f0e0f0,0x5f4a5f4a5f4a5f4a,0xb1a0b1a0b1a0b1a0,0x4e4a00004e4a0000,86079734566474,7318461065330714,0xcece0a00cece0a,0xff60ff60ff60ff60,0xeeeeeea0eeeeeea0,0x1110fffa1110fffa,0x1110ff501110ff50,0xeeee00aeeeee00ae,0x110a110a110a110a,0xeee0eea0eee0eea0,0x444e444e444e444e,0xffea0000ffea],[0xeee4eee4eee4eee4,60129542158,0xff001100ff001100,0xa0a0ffe4a0a0ffe4,0xbbbbbba0bbbbbba0,0x5a5a5a005a5a5a,0xffe0a0a0ffe0a0a0,0x5e5a5e5a5e5a5e5a,0x1a5a1a5a1a5a1a5a,0xffecb3a0ffecb3a0,0xffce3b0affce3b0a,0xceca0000ceca0000,0xceca0000ceca,0x5f5a0a0a5f5a0a0a,0xce0a0000ce0a,0x1e5a1e5a1e5a1e5a],[0x4b5a4b5a4b5a4b5a,0x444a444a444a444a,0x111a111a111a111a,0xeeeceea0eeeceea0,0xeeea000aeeea000a,0xbbbabbfabbbabbfa,0x6636663666366636,0x5505aafa5505aafa,0xeeceee0aeeceee0a,0x4414441444144414,0xf5a5a5a0f5a5a5a,0xfe00fa00fe00fa,0x88fa88fa88fa88fa,0x6060606060606060,0x9090909090909090,0xff66ff66ff66ff66],[0x66006600660066,0x88d888d888d888d8,0xe400e400e400e400,0xffffe4e4ffffe4e4,0xe4e40000e4e4,0xfefe5050fefe5050,0xe0eae0eae0eae0ea,0xee004400ee0044,0xffff000effff000e,0xfef00000fef0,0xaaaaeaeaaaaaeaea,0xaaaaaeaeaaaaaeae,0x44e444e444e444e4,0xeeeeee0eeeeeee0e,0x22fa22fa22fa22fa,0xb3b0b3b0b3b0b3b0],[0xb0bab0bab0bab0ba,0xff4eff4eff4eff4e,0x4f4e4f4e4f4e4f4e,0x40e040e040e040e0,0x4f4f4e4e4f4f4e4e,0xb0b0bbb0b0b0bbb0,0x3f203f203f203f20,0xcf80cf80cf80cf80,0xffffcc80ffffcc80,0xffec0000ffec0000,0xffff3320ffff3320,0xffa0cc80ffa0cc80,0xffa03320ffa03320,0xffa00f00ffa00f00,0xffecccccffeccccc,0x4ccccc004ccccc],[0x3333332033333320,0xcccc4c00cccc4c00,0xcc4ccc00cc4ccc00,0x1212121212121212,0x5a5a00005a5a0000,0x5f5f5f0a5f5f5f0a,0xa0a0f5a0a0a0f5a0,0xefa0efa0efa0efa0,0xffa0eca0ffa0eca0,0xffa0b3a0ffa0b3a0,0xffafa0a0ffafa0a0,0xffa0afa0ffa0afa0,0xf5f5f5a0f5f5f5a0,0xa0a5f0a0a0a5f0a,0xfa50fa00fa50fa,0x3f3a3f3a3f3a3f3a],[0x2fa02fa02fa02fa,0x8fa08fa08fa08fa,0x30fa30fa30fa30fa,0xcfcacfcacfcacfca,0xffc80000ffc8,0x3636363636363636,0x33fa33fa33fa33fa,0xfa32fa00fa32fa,0xfac8fa00fac8fa,0xfafafa0afafafa0a,0xfa0afa00fa0afa,0xfffa0f0afffa0f0a,0xa0afa0a0a0afa0a,0xc4c40000c4c4,0xcecece00cecece00,0x3b3b3b003b3b3b00],[0xcf0acf0acf0acf0a,0xcc0acc0acc0acc0a,0xc0cac0cac0cac0ca,0x303a303a303a303a,0xaf0fa000af0fa,0xfe0afe0afe0afe0a,0xfb0afb0afb0afb0a,0x3afa3afa3afa3afa,0xcafacafacafacafa,0xff0ace0aff0ace0a,0xff0a3b0aff0a3b0a,0x3b3a3b3a3b3a3b3a,0xaca0aca0aca0aca,0xa3a0a3a0a3a0a3a,0xafa0a0a0afa0a0a,0xff0afa0aff0afa0a],[0x3b3b3b0a3b3b3b0a,0xff400000ff400000,0x9c9c9c9c9c9c9c9c,0xaff0aff0aff0aff0,0x50aafa0050aafa,0xffaff0a0ffaff0a0,0x50aa50aa50aa50aa,0xafaf5050afaf5050,0xf0f50500f0f5050,0xf5faf5faf5faf5fa,0x50a050a050a050a,0xf0a5f0a0f0a5f0a,0xf0a0f5a0f0a0f5a0,0xaa55aa00aa55aa,0xf5a0f0a0f5a0f0a0,0x5f0a0f0a5f0a0f0a],[0xf5f5f0a0f5f5f0a0,0x5f5f0f0a5f5f0f0a,0xc0aac0aac0aac0aa,0x30aa30aa30aa30aa,0x3366336633663366,0xccd8ccd8ccd8ccd8,0xf0e4f0e4f0e4f0e4,0xfca8f0a0fca8f0a0,0xcf8a0f0acf8a0f0a,0xfcecf0a0fcecf0a0,0xcfce0f0acfce0f0a,0xaa33aa00aa33aa,0xaaccaa00aaccaa,0xf5f0f0a0f5f0f0a,0xf0f5f0a0f0f5f0a0,0xcfce0000cfce0000],[0xcfce0000cfce,0xaaf0aa00aaf0aa,0xf0aaf0a0f0aaf0a0,0x55ffaa0055ffaa,0xcce0cce0cce0cce0,0x33b033b033b033b0,0xffff3032ffff3032,0xcfcd0000cfcd0000,0x3032f0fa3032f0fa,0xcfcf008acfcf008a,0xfff000a0fff000a0,0xcfcfcccecfcfccce,0xa0fff000a0fff0,0x3faa3faa3faa3faa,0xffff30baffff30ba,0xcfef00aacfef00aa],[0xffee00aaffee00aa,0x30baf0fa30baf0fa,0xcceacceacceaccea,0x33ba33ba33ba33ba,0xfffa00aafffa00aa,0xaafffa00aafffa,0xcceeccaacceeccaa,0xa0a05050a0a05050,0xff55ffaaff55ffaa,0xf0f0ffa0f0f0ffa0,0x3330bbb03330bbb0,0x3330333233303332,0x3330bbba3330bbba,0xea0aea0aea0aea0a,0x2afa2afa2afa2afa,0x3c003c003c003c],[0xba0aba0aba0aba0a,0x8afa8afa8afa8afa,0xbbfabbfabbfabbfa,0xaab0aab0aab0aab0,0xeefeaafaeefeaafa,0x22f2aafa22f2aafa,0xaafeaafaaafeaafa,0xaabaaafaaabaaafa,0xeafaaafaeafaaafa,0x2232aafa2232aafa,0xaafabafaaafabafa,0xffa0ffe0ffa0ffe0,0xaafaeafaaafaeafa,0xf0ccf000f0ccf0,0xbafaaafabafaaafa,0xaa00aa00aa00aa0],[0xa00aa00aa00aa00a,0x555a555a555a555a,0xfffa000afffa000a,0x333c333c333c333c,0xffffbbbaffffbbba,0xbbba0000bbba,0xffff0000ffff0,0xeeeeccceeeeeccce,0xaa3aaa3aaa3aaa3a,0xaacaaacaaacaaaca,0xaa0aaafaaa0aaafa,0xaafa0a0aaafa0a0a,0xeefe0000eefe0000,0xeefe0000eefe,0xb0f0b0f0b0f0b0f0,0xcccceefecccceefe],[0xcccc4404cccc4404,0xddcdccccddcdcccc,0x88c8cccc88c8cccc,0xa0f0f0f0a0f0f0f0,0xa0aaafa0a0aaafa,0xcc3ccc3ccc3ccc3c,0xff0f00f0ff0f00f0,0xeeeeeefeeeeeeefe,0xafaaafa0afaaafa,0xaa0afa0aaa0afa0a,0xafaffafaafaffafa,0x505505005055050,0xff0ffff0ff0ffff0,0xf00f0000f00f0,0xcceeccfecceeccfe,0xfefefefafefefefa],[0xe0e0e0a0e0e0e0a,0xfff8fff8fff8fff8,0xff70ff70ff70ff70,0x70007000700070,0xf7f0f7f0f7f0f7f0,0x80f080f080f080f0,0xd8d8d8d8d8d8d8d8,0x7770777077707770,0x4444eeee4444eeee,0xffff0e0effff0e0e,0xfff2fff2fff2fff2,0xffd0ffd0ffd0ffd0,0xfdf0fdf0fdf0fdf0,0x20f020f020f020f0,0xddd0ddd0ddd0ddd0,0xddddd0d0ddddd0d0],[0x2222f2f22222f2f2,0xffffa000ffffa000,0x5f0000005f0000,0x4c004c004c004c00,0x80cc80cc80cc80cc,0xff00ffa0ff00ffa0,0xff005f00ff005f00,0x5c5c5c5c5c5c5c5c,0xacacacacacacacac,0xafa0afa0afa0afa0,0x50fa50fa50fa50fa,0xfa50fa50fa50fa50,0xffffc8c8ffffc8c8,0xfefe0000fefe0000,0xff04ff04ff04ff04,0xfb00fb00fb00fb00],[0xff32ff32ff32ff32,0xffff3232ffff3232,0xfac8fac8fac8fac8,0xfa32fa32fa32fa32,0xfafac8c8fafac8c8,0xfafa3232fafa3232,0xc8c8fafac8c8fafa,0xfffffa00fffffa00,0xfa000000fa00,0xffff00faffff00fa,0xfa000000fa,0xccfeccfeccfeccfe,0xcc04cc04cc04cc04,0xfffaff00fffaff00,0x500ff000500ff00,0xff00fa00ff00fa00],[0xff00fa00ff00fa,0xcdcdcccccdcdcccc,0xc8c8ccccc8c8cccc,0xfafafa00fafafa00,0xfafafffafafafffa,0xfa00fafafa00fafa,0xcc08cc08cc08cc08,0x3302330233023302,0xfffff500fffff500,0xf5000000f500,0xff00ff0aff00ff0a,0xff00f500ff00f500,0xace0ace0ace0ace,0xf5f5c4c4f5f5c4c4,0xa0acece0a0acece,0xf5f5f500f5f5f500],[0xffff4040ffff4040,0xdc00dc00dc00dc00,0xdc00dc00dc00dc,0xdcdc0000dcdc,0xff10ff10ff10ff10,0xef00ef00ef00ef00,0xffff5000ffff5000,0xffff0050ffff0050,0xffffaf00ffffaf00,0xff50ff00ff50ff00,0xaf00ff00af00ff00,0xff005000ff005000,0xff005000ff0050,0xff00ff50ff00ff50,0xff00af00ff00af00,0xefefccccefefcccc],[0x4040cccc4040cccc,0xffafff00ffafff00,0x5000ff005000ff00,0xdc50dc50dc50dc50,0x7350735073507350,0xdcdc5050dcdc5050,0xf0f0faf0f0f0faf0,0xf0f050f0f0f050f0,0xffaeffaeffaeffae,0xf0e0f0e0f0e0f0e,0xf0f4f0f4f0f4f0f4,0xf0b0f0b0f0b0f0b0,0xf3f2f3f2f3f2f3f2,0x3322ffaa3322ffaa,0xf5f00000f5f0000,0xcfcecfcecfcecfce],[0xc0c4c0c4c0c4c0c4,0xffff0f0affff0f0a,0xf0f50000f0f50000,0xf0affaa0f0affaa,0xffaa00aaffaa00aa,0xf0f0fffaf0f0fffa,0xf0f5f0f0f0f5f0f0,0xc0c8c0c8c0c8c0c8,0x3032303230323032,0xf0fa0000f0fa0000,0xf0fa0000f0fa,0xf0f0f0faf0f0f0fa,0xf0f0f050f0f0f050,0xfc54fc54fc54fc54,0xcae0cae0cae0cae,0xccee00aaccee00aa],[0xf0fa00aaf0fa00aa,0xff55f050ff55f050,0xfaf00aa0faf00aa,0xfffafff0fffafff0,0xff50fff0ff50fff0,0x5000f0005000f0,0xf5f0fff0f5f0fff0,0xa0f000f0a0f000f0,0x5550fff05550fff0,0xfcfca8a8fcfca8a8,0xcfcf8a8acfcf8a8a,0xf000a000f000a,0xf000a000f000a0,0xf0f0aaaaf0f0aaaa,0xc0c0c4c4c0c0c4c4,0xfff0faf0fff0faf0],[0xf050f000f050f0,0xfff0ff50fff0ff50,0xfcfc5454fcfc5454,0xfff5fff0fff5fff0,0xa000f000a000f0,0xfaf0fff0faf0fff0,0xaaa0fff0aaa0fff0,0x55f500f055f500f0,0xaaaaf0f0aaaaf0f0,0xff2aff2aff2aff2a,0xffa8ffa8ffa8ffa8,0xff54ff54ff54ff54,92719754007636,0xae00ae00ae00ae,0xffa2ffa2ffa2ffa2,0xfbaafbaafbaafbaa],[0xffffbabaffffbaba,0xff8aff8aff8aff8a,0xefaaefaaefaaefaa,0xf2faf2faf2faf2fa,0xd050d050d050d050,0x8a0a8a0a8a0a8a0a,0xfaf8faf8faf8faf8,0x5070507050705070,0xf5f4f5f4f5f4f5f4,0xafaeafaeafaeafae,0xa0e0a0e0a0e0a0e,0xfaf2faf2faf2faf2,0x50d050d050d050d0,0x5054505450545054,0xfabafabafabafaba,0xf8faf8faf8faf8fa],[0x7050705070507050,0xf2f2fafaf2f2fafa,0xd0d05050d0d05050,0xff22ffaaff22ffaa,0xfffcfff0fffcfff0,0x8a8a0a0a8a8a0a0a,0xbbaaffaabbaaffaa,0xf3f0fff0f3f0fff0,0xfafaf8f8fafaf8f8,0x5050707050507070,0xf5f5f4f4f5f5f4f4,0xfafaeaeafafaeaea,0xafafaeaeafafaeae,0xfff0fcf0fff0fcf0,0xa0a0e0e0a0a0e0e,0xfafaf2f2fafaf2f2],[0x5050d0d05050d0d0,0x5050545450505454,0xfff0f3f0fff0f3f0,0xb0b0a0a0b0b0a0a0,0xb0b0a0a0b0b0a0a,0xf8f8fafaf8f8fafa,0x7070505070705050,0x5151505051515050,0xeaeafafaeaeafafa,0xeeaaffaaeeaaffaa,0xfcf0fff0fcf0fff0,0xaaaafaaaaaaafaaa,0x444c444c444c444c,0xccc4ccc4ccc4ccc4,0xfff50000fff50000,0xfffc0000fffc0000],[0xfffc0000fffc,0xfff30000fff30000,0xccccccc0ccccccc0,0x3333333033333330,0x5555555055555550,0xaaaa000aaaaa000a,0xccc0ccccccc0cccc,0xaa2aaa2aaa2aaa2a,0xaa8aaa8aaa8aaa8a,0xaa0aaaaaaa0aaaaa,0xaaaaaa0aaaaaaa0a,0xffffa0aaffffa0aa,0xaaaaafaaaaaaafaa,0xfa00aa00fa00aa,0xff0affaaff0affaa,0xafaaffaaafaaffaa],[0xeeeeececeeeeecec,0xffaaffa0ffaaffa0,0x1111101011111010,0xff55ff50ff55ff50,0xeeeefefeeeeefefe,0x2222323222223232,0xffaaff0affaaff0a,0xefefeeeeefefeeee,0x4040444440404444,0xaf00aa00af00aa,0x5f0055005f005500,0x4545444445454444,0xeaeaeeeeeaeaeeee,0xfaaaffaafaaaffaa,0xcceeeeeecceeeeee,0xcc444444cc444444],[0xa0a0a000a0a0a0,0xfafafaf0fafafaf0,0x505050f0505050f0,0xf5f5f5f0f5f5f5f0,0xfafafaaafafafaaa,0xafafafaaafafafaa,0xa0a0aaa0a0a0aaa0,0xc0c0ccc0c0c0ccc0,0xa0f0a0a0a0f0a0a0,0xa0f0a0a0a0f0a0a,0xfaf0fafafaf0fafa,0x50f0505050f05050,0x5055505050555050,0xa000a000a000a000,0xa0a00000a0a0,0xa000a000a000a00],[0xa0a00000a0a,0xaa000000aa00,730144440490,0xaa88aa88aa88aa88,0xf0c0f0c0f0c0f0c,0xaa22aa22aa22aa22,0xf0fcf0fcf0fcf0fc,0xaaaa8888aaaa8888,0xf0f0c0c0f0f0c0c,0xaaaa2222aaaa2222,0xf0f0fcfcf0f0fcfc,0x8888aaaa8888aaaa,0xf3f3f0f0f3f3f0f0,0xf0000000f00,0xaaaaaa00aaaaaa00,0xf0f0f000f0f0f00],[0xaa00aaaaaa00aaaa]]
def s10_P_2 : List (List Nat) := [[0]]
def s10_d_2 : List (List Nat) := aB s10_W 1 [14200066963]
theorem s10_l_2 : ae true s10_T 2 s10_d_2 := au (nl := 0) (nx := []) (aC s10_P_2 1 [0]) s10_cfg (aQ true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := af s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := by decide +kernel
def s10_P_3 : List (List Nat) := [[28,0]]
def s10_d_3 : List (List Nat) := aB s10_W 57 [0xa3025d463d30afe4,0x198c8946199a8c45,0xa9d99d4108ce6d46,0x8c46198c81e4193,0xe46198c99d415a0f,0x431d7d9c94619791,0x1930b8e4120d0e6d,0x5aea08945a30c8e4,0xfe30894eb03b82d4,0x6a0f463d30d8e4b,0x82d45ae8e08945a3,0xc0d1ba094eb07a0f,0xbd1ba09421f8e094,0x598094f2d1820d45,0xd8c4f2d1ba094f2d,0xa9421cfe0942bbd0,0xc41344e3c46a599b,0x42663de8d454e133,0x3d3925d426fb8a0f,0xfb39426fb9a0f466,0xd5434e1fb3942dfe,0xed5426b9d2b426ac,0xd42d5d79e8d40b4b,0x9e8daa0f42ec79e8,0xfa4179e8dba0f417,0xd42104d93d421e8d,0xed796bd4bcd1796b,0xa0f42796bd09e41c,0x216bda1e42796bdc,0x30da0f421b3defe4,0x30ffe434e63d3041,28462854063677]
theorem s10_l_3 : ae true s10_T 3 s10_d_3 := au (nl := 1) (nx := s10_x_2) (aC s10_P_3 4 [1]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := af s10_d_3
theorem s10_n_3 : 57 = s10_d_3.length := by decide +kernel
def s10_P_4 : List (List Nat) := [[1,0,3,25,2,6,29,10,50,66,68,30,31,37,38,24],[40,41,42,44,49,56,57]]
def s10_d_4_0 : List (List Nat) := aB s10_W 250 [0xf30ccd52180a095,0x978a5188a08952ea,0xd739521eb8a05261,0x3052d0d3eb0526d0,0x5525a8309513d25a,0x20954980d525a309,0xd035d525a320d05,0x9525a37bd05232,0x5a3009e5d55adcd3,0xe96909521e9c1d05,0xc895261948c521,0x8955930ded895593,0x5139a94d05619439,0x4039e6d5139a3c39,0x83089518e9a95c51,0xc8952e9aa0d951c,0x89518390d89530d9,0x51c3058951308bd,0x519a47955139a76d,0x514795895140e6d5,0x13ce929514297a89,0x40b1e5139a3c2952,0x95c51d1de90a9526,0x463d9bd37055a30a,0x13c9d08951c30afe,0xa30a95d9d5a30a95,0x9d89525a3fb056a5,0xd52193a0d8c5130a,0x9139a8c521938c80,0x1978c519138c8951,0x8c895619a08c526,0x9d521938c000f561,0x1938ca9d5130a9d9,0xc81e519138c81e52,0xd519138c99d56108,0x4261918c56108c99,0x521918c49526198c,0x1918cfa528b1918c,0xaa0d05213a4d8c52,0x5593080d8955939,0x2593ecd05139aeed,0xa9d8955939aeed05,0x952593fa0f055930,0x3a193780d53a137d,0x3a619741913791e5,0x619764d561791e05,0x80d89521764dfa52,0x9561979a39519339,0x21917c1e56197398,0x18e989517039e6d5,0x131d752187fed599,0x7c952131d7d9528b,0xd59937d9c951831d,0x99137f5d599183f6,0xe9895c5183fcd895,0xd1e8955a83089518,0xd8955a8e90895180,0x2a0de90d958e9035,0xe9089518e9890fd5,0xd951e90d98958b1,0x30d980d89539aa0d,0x700b0f513029e895,0x3089523ecd0d9513,0x1e513074e8951fd1,0xd20d04952120d0e,0xd05220d04980d52a,0x19a20d0495619a20,0xd0498956120d0895,0xd0521720d795120,0x320d0100f5261fd2,0x20d052620d009e51,0x54b39aa0d0521d3d,0x9a39e054b3080d89,0xd054955a30589513,0x55054980d8959aa0,0x95170e6d55179a79,0x5bb1e90895177958,0x372b0f0513701b0f,0x92989521729b1e51,0x51932980d895191e,0x7297a895179a297a,0x29f6d521749e2951,0x751e929b98952193,0x99193f6d4261931d,0x1937c7d599bc1974,0xb1e55a193089599,0x59e5619e90895267,0x51939aeb051939a0,0x349e0895193eb089,0x3b0f5263d3eb051,0xd5193ebf1e0523eb,0x21702fd5193eb082,0x30f6d51930f6df95,0x519da392d0506d19,0xe90c8e519370200f,0xea70525a302e0513,0x37051eae9089525a,0x95b0d137695b0d5a,0x25a384e055a30b98,0xb03b425a00d84e05,0x8953eb01a82d52e,0x951394e0895995a3,0x2134b0f052194e04,0xde9089525a3fcd05,0xf08952bfe37051d1,0x95291d3769513300,0xa30895c591d3e908,0x82d55a341d08955,0xd5d9d5a3089513e9,0x3089a4e55a3e9082,0x8e55a400f3e9055a,0x5a13082d55a3e90d,0xeb082d513eb0e5d5,0xc89525a305b0f513,0x563d5a308955a306,0x706b0f563ddcd370,0x70525a37b0f055a3,0x5a3053d895b4e5a3,0xc4e89523eb0c4e5,0x3055a3ebf1e055a3,0xa3eb082d5500f25a,0x3082d425a3082d55,0xe5d55adcd3eb055a,0x56a5a308955a3eb0,0xe5d895600f5a3089,0xd55a30890fd55a30,0x898b0f55a308982,0xd8e45a400f3045a3,0xd525a3700f055a30,0xde969055a30e5d82,0x2d51e8ee908952a0,0x51e907989561e908,0xaa0d69051e969089,0xe6d5369080d89539,0x5130e6d82d513eb0,0x12eeb053abeb082d,0x3eb0565a3082d513,0x4955a3eb02a50b5a,0xeb04982d53ebf1e0,0xd3eb0513eb025d53,0xb051303fd82d52d5,0x4e3eb082d52d4e3e,0x6d59b0f3eb082d5d,0x525a369e0513cc0f,0x182b8a51369e082d,2]
theorem s10_l_4_0 : ae true s10_T 4 s10_d_4_0 := au (nl := 57) (nx := s10_x_3) (aC s10_P_4 132 [0x462c10fc10f52147,0x9020f29392939291,0xf220f120f2120f43,0xf420f120f220f320,0x9147420f220f4420,0xf392949149414944,0x692595959700f020,0x720f69720f16902,0x7907910401700f01,0x9989899999898979,0x9a9a9b20f3b20f01,0xf6d20f0653035a9a,0x5299e20fe20fe20,0x3050302f20f03032,0x3f20f035d20f030,821237251]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := aB s10_W 250 [0x6c3d8a05262b8a05,0xb4ec552d0d479552,0x9a1d524ec79552b,0x9525939b0955930,0x3009800f5c0d5930,0x3909521ba09ca559,0x521e9d39095c0d18,0x18f9d0952140993d,0x924d5c0d12909552,0x5212909d1e521ba0,0xbbb09555bd129095,0xdd55129095a1d527,0xd05262b095521090,0x21879e09523c3dc1,0xbec8a0528bec8a05,0xe4e52ec8a07952b,0xd0521820d8a5268a,0x25988a095f2d1320,0xaba095f2d5930095,0x955f2d1839095218,0x268a086d5f2d1290,0xd045d526d0d20d05,0x9559300945d51320,0x4fd83095130ab0f0,0x38c52d0d1298c519,0x526d0d08c5219d0d,0xbd0d09551308c45d,0x95512909545d52b,0x194fd32b052d0d79,0xdec052120d01dd5,0xc095526ec08c5262,0x4e52ec7909552bbe,0x120d6909523c1d0e,0x6909525951d30952,0xf525932dd052593,0x5980a09559300910,0x3cc095259809f952,0x952593bb0f05259,0x521ba09f9521abba,0x993d4952130993d,0x93d421690993d521,0xd521f8d390952109,0x8900f09521910993,0x93d5210a0993d521,0xd521922e83521809,0x185fd095219309f5,0x98c0952bb18c0952,0xd09521798c095261,0x21ba09b4d521ba96,0x993d5216fd29095,0xd5210993dfa52129,0x12dd2955212909fe,0x55d09521f4e09552,0x9528b155d0952619,0x210092fd5210a690,0xfd0953c1d0d7d2a5,0xe053a133cdb52137,0x525930ad05259389,0xa130ad053a1389e0,0x933c453a593fc053,0xf53a59305e053a5,0x2593aa9b525934a0,0x9392d05bc5940a95,0xad9b525933dd0525,0xb525939ba9525931,0xa590caa956a25949,0xe0d5230ad010d56,0xd521c40ba5130ad,0x5c0d140ba5240ba3,0x40baa1d5214baa6d,0xfc0ba5214ba09d51,0x39d95210baa2d521,0xf52fc039d9523c4,0x5213ba23d52134cb,0x21464d795213fcba,0x94d9b5db0f1c3405,0xa056a19b39a95213,0x56144e4051344ea,0x3c02d3951394d02d,0x94d051403915e513,0x512d133c39512d13,0x40fb0f5213c4eb0f,0xf130554e13aa0521,0x40526abd039520c0,0x951403999e5654e1,0x52140f8e5267bfb3,0xc3d40395262ad04a,0xad40526fb394a50b,0x513fb4dd3951d2d2,0xfb3949513fb3925d,0x69395215b6939521,0x8d5261cfb3950b14,0x2663dfb395261fbe,0xdd39526fb39b00f5,0x561fb3925d561fb4,0x93932e52165d6939,0xfc053ad134cc5216,0x951da30ad053ad13,0x52140cfe5130ad0c,0x91934f5d52fc05d9,0x90d4531d40d9c959,0x83521c832b5f0d83,0xd52142bf8e52acd1,0x2392d0d952132b8b,0xcb9c79513cb0a9e5,0x76d051c305e3d521,0x55175d479551375d,0x14795e3d5140c00f,0xde3d54b375d4ad05,0x5d4ad054954b305a,0x795505495ade3d57,0x1cb0c00f551cb75d,0xd479551cb795e3d5,0x2b552479bbd5526a,0xf9521ab9cba5269c,0x26ad9c7955219cba,0xb40a9529c79bbd55,0xba52d5d40ba5bc4,0x555bd140ba52442e,0x5213dd29552bb42b,0xf30d5524ba30d5,0x2b5521c30b6d524d,0xd5521c4795521c3,0x5c0d14795524793,0x2d479551302d76d,0x1376d0514015e551,0xf1305214bed5512d,0xd0552acd135521c0,0x1d512d14795526ab,0x55140599e514795a,0x1390db6d50b7b479,0x9d2b5210b6d22d52,0xb55212b22d55213b,0xd552647bd55262c2,0xb55265b2b55264be,0x4a5642b52a560b42,0x52690d4a5526b9d0,0xbc3d40552c3d46c5,0x794a5525b794a550,0xd455214e00f550b4,0x5214f00f551d2d90,0x2652e455207d4795,0xe2c0f052c4d47955,0x513b9e03c0f513b9,0xe0b1479521c5b795,201]
theorem s10_l_4_1 : ae true s10_T 4 s10_d_4_1 := au (nl := 57) (nx := s10_x_3) (aC s10_P_4 77 [0x30f330fb988b9b95,0xf430f51a10f7283,0xf630f530f530f43,0xf630f530f630f43,0xc972730f1700f173,0x9d9d9c9712730fc9,0x1a30f2a30fd90b9d,0xfc30f812b30fb30f,0xff30fe30fd30fc30,0x859c9e30f140f040,0xf340f09109330f69,0x909340f191909340,401]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_2 : List (List Nat) := aB s10_W 120 [0x5d4795521479e8d5,0x4d52104db3d552d,0x52179e8d42179e8d,0x904d552d5d7904d5,0xbd52104d5fa52ec7,0x5bcd147955214796,0x96bdb3d51ced4795,0xb3d5521796bd4217,0xced79b3d55bcd179,0x993d521b3d5a1e51,0xe52144c0f7952147,0x262e1479521479ef,0x44d17955214525e5,0xfc79552179523d52,0x10f552179a2d5521,0xc951da35dd052100,0x135dd75d05135dd0,0x3c295135dd05c0f5,0x9521fbe92951335e,0xfb2925d513fb4dd2,0xd29545e34d9e0513,0x12d133c295133c02,0x190a4599196dd345,0x459930a4c7d599bc,0x913e9e599bc196dd,0xe7d58fd162d34521,0x6341d2b5200d70d0,0x4da95233c9be7d52,0x521406c0f5139bd,0x521407c0f526acd3,0x132bc9d526390d2b,0x42b795262b022d52,0xbed5347bd02a50b3,0x405263fb2b50b340,0x50b355e4050b3f9e,0xd65e4053404a110f,0xc0f521c3fb6c51d2,0x13fb4dd6c5213fb8,0xd9c0f513fb6c25d5,0x52170d6cf9521370,0x1c3fb795213ac0f0,0x4dd79521fbe97952,0x9513fb7925d513fb,0x70dec7952170d8a7,0x7952370d79e7d523,0x2d5d3fb79521fb8a,0x970d79523fbec795,0x95bcd1370d79521e,0x1e9079513ced70d7,0x25d5213fb70d5bcd,0x5663d3025d561e90,0xb210f050b63d3fb0,0x25d523dfefb0526f,0x513fb0e6d5130b3d,0x3fb0ffe534e13fb0,0x25d513fbbc0f051,0x513024d25d513e9,0xd8a02a5f2d6170d,0xd05370dec02a517,0x70d0e7d2a52d5d37,0x70d05f2d1370d053,0x2147dd25e5310f13,0x30dc0f5213cc0f05,0x2d6951340ec0f521,0x52137fd9fd52139,0x1392d50d5213fc0f,0xd0f52130aeafd52,0x8e521341d0f52130,0x5130b8e41392d0b,0x9e392d051392d1ae,0xf513410f064e521,0x510f64e52392d02d,304]
theorem s10_l_4_2 : ae true s10_T 4 s10_d_4_2 := au (nl := 57) (nx := s10_x_3) (aC s10_P_4 45 [0x840f740f640f540f,0x40f640f540f940f4,0x40fc40fb40f940fa,0x40fb40ff40fe40fd,0x50fa40ff40f050fc,0x50f04519109150f0,0x40f50350f16e30f2,0x16350f250f0140f0,296608927609]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := ((s10_d_4_0 ++ s10_d_4_1) ++ s10_d_4_2)
theorem s10_l_4 : ae true s10_T 4 s10_d_4 := (ac (ac s10_l_4_0 s10_l_4_1) s10_l_4_2)
def s10_x_4 := af s10_d_4
theorem s10_n_4 : 620 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[0,1,2,3,4,7,6,10,24,23,16,25,27,26,28,22],[15,224,12,18,298,57,216,299,65,75,284,291,405,31,33,37],[38,51,19,66,118,125,132,184,191,254,277,278,302,304,313,334],[335,366,369,383,413,457,487,492,516,530,36,45,46,49,53,72],[76,91,92,93,107,111,112,113,116,120,121,140,156,157,158,166],[167,172,173,175,179,193,205,212,214,222,238,239,282,287,288,289],[290,292,293,296,297,311,312,338,339,342,343,344,347,373,375,377],[379,389,400,408,420,427,431,447,452,459,472,477,481,494,496,497],[501,506,508,513,517,518,548,569,576,583,610]]
def s10_d_5_0 : List (List Nat) := aB s10_W 250 [0x3009d96219183096,0xa0096213009fa621,0x96213c1d052130,0x6213702ae621369,0x2134690621bfd0a4,0x72ed96213403d0f6,0x2130ccd4d0f62340,0xccd621305d0fccd6,0xccd7d0f626d0f130,0xe62130ccd4962130,0x9134610f6213703a,0xd0f62180a416d621,0x2132d70496213408,0x1878a062137082e6,0x78ab962191378a62,0x37052f7d13706213,0x8a06138a0895f2d1,0x962d0d1373962617,0x9d0d37062d0d1372,0x45d526d0d370621,0x375613d218376137,0x613d213e90613d21,0x2593709525913709,0x8e90096261739096,0x98961839a009621,0xd62183e90961830,0x28b1370962183098,0xb137096213709d96,0x580d6213e9095624,0x4962617095621309,0x21e9029096217095,0x909896139a029096,0x3d52bb1370961302,0x9300980d62129090,0x96219130903d621,0x62137097a6261937,0x320de90621ea3709,0x9625a3e9009621,0xfd625a3009525a13,0xe900935d62130093,0x9496261e9009623,0x624ae13009621e90,0x4980d62100903d49,0x962137c1d0623009,0x213eb00962137790,0x37690962137086d6,0x48c621375e009621,0xa06261408c621913,0x62593700c625937a,0x3eed4062593a0d40,0x1ad0659134089621,0x6259370ded625937,0x93eed406259370a9,0x3408965939a40525,0x1e40559340895259,0x3961913439896139,0x6213794d06261974,0x9aaa039621373c39,0x396130390c89613,0x46614039896619a4,0x1837a95c699218e9,0x1c83706218e945c6,0x7c08962837030d62,0xdd618385d0896183,0x6218e9aa06213708,0x37aa0d961839aaa0,0xd90c618300c8962,0x8bd62183790d6237,0x961832c089621370,0x625a83406218e90a,0x1840d1e62834035d,0x4035d625a8e94062,0xd9628b1e940628e9,0x214003dd9621e940,0xd40d9621340710f6,0x8968b134089623a0,0x626120d4061340d9,0x3a0d4062120d4049,0x89621339e40624b,0xd5621c370564b134,0x6137c05896237030,0x17095d56213776d0,0x50c896139aaa0562,0x35d5625a34056130,0x4962140e1e562340,0x4054980d62a0d405,0xa405496619a40562,0x5498966140589619,0xe940621747956140,0x3d6bb13408962bb1,0x1342989621914290,0xb98962174297a619,0x9621373c29613429,0x9aaa029621e9aa02,0x9896130290c89613,0x21e9029a96132c02,0x3d1370621c193706,0x7c6d621370cfd626,0x621340b1e621913,0x1934059e62619e94,0x340896139a407a62,0xb40613407a896619,0x621eae94062193e,0x1ea3408961ea39a4,0x1ae405b0d13e9406,0x70b962137dfd0613,0xc069925a340621c3,0xd1d370a961d1d372,0xe940621d1de94061,0x613e90a95c6291d3,0x137085e625a3405c,0x7017d51341d08952,0x5ae6263d1c370613,0x7051c3089421c370,0x61c37017d51c9bd3,0x133ce906213eb7c0,0x3810f05139a3c052,0xfe90621379dd0621,0x25a3e9aa06213810,0x3790d061390d0895,0xd8952137c9d066a1,0x525a3e90a9613022,0xd13e90a9625a30a9,0xa956a13e90a96d9,0x625a341d40613efd,0x3e95b0613e940e5d,0x406d9d25a340625a,0xe940e5d65adcd3e9,0xc4e625a3406c65a3,0x625a35b0525a340,0x5adcd34056a25a34,0xe9402a65a340e5d5,0x95b0621e94079613,0x90661e9402a6261e,0x21469003d621e946,0x9080d623a0d46906,0x6d5139a407962346,0x96139a469061340e,0x1346908961340798,0xeb402a6213eb5b06,0xe40513eb4082d613,0x9d521370a9d61312,0xc62191378c613709,0x308c80d6213a0d08,0x8c896139a08c521,531]
theorem s10_l_5_0 : ae true s10_T 5 s10_d_5_0 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 435 [0x10d10f7025907059,0x14a0500fe10f7590,0x3e10f10303030202,0xf5a15a020f024a0,0xf205a32320f61022,0x6a0611c796910e10,0x500f01269357a87a,0x13024a32500f3212,0x6a09720f820f720f,0x1c320f920f091061,0x20f092b20fa20f6a,0x27a1372c0c20f208,0x20f020f20206c20f,0x32c016210119012,0xf20ff20f3433c3c,0xf369353545030f4,0x230f24c3c4c03003,74486699513127081,0x5c34c0430f3f20f,0x30f630f79630f35c,0x30f830f10730f407,0x5ca30fc9a30fc958,0x30f801010730f81c,0xfb30f99b30f9a018,0x6a09101c30f9ac30,0xe30f8d30f07a8301,0x10f30fd30f8f30f0,0x20040f2040f02103,0xf010103aaf9aaf9,0x40f0134c01340f34,0xf09101051410410,0x440f61042440f644,0x540f6091540f5c01,0xf30101640f01030,0x740f1640f0b30f63,0x9aa8a6f901190290,0xc30305c901911901,0xf109940f15036c06,0xa40f940f4a40f540,0x29940f1190410901,0x1a40f4090a631091,0x1424b20f2946a20f,0x30f614d30f102c12,0x1910f30f101e30f4,0x3057c40290129401,0x40fa9e40fd40f030,0xf2a912150f050ff,0xf50353e40f023d4,321196020]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := aB s10_W 250 [0x261708c61308c895,0xca9d621308c000f6,0xd61308c81e521308,0x308c99d521308c99,0x26108c5219138c51,0xb21308c62108c495,0x13729621308cc961,0xd625937a0d06219,0x2137eed062593708,0x1370896591379a06,0x70c961b259370659,0xd625937eed062593,0x59379a05259370a9,0x9370895259370896,0x27d608d25937065,0x3753a21837625937,0x80d63a1913753a18,0x513791e053a1370,0xba53a1704953a617,0x4d6213739d962137,0x937a0d3962191376,0x396219373980d621,0x913739896191379a,0x1973952619173961,0x7396219173949626,0x2191739fa628b191,0xd896139aa0d0396,0x66179a0396130398,0x3ecd039661703989,0x4d3962137018d621,0x6213729d962137a,0x6219370d962180a7,0x621376906218703b,0x92187e9623701ad9,0x379a699218703d69,0xd759918378969918,0x969928b137621831,0x91828d376992137d,0x2d37699183701d69,0xc96991da83762186,0x621837fcd6991837,0x2187e95c69921837,0x37895c618379a5c6,0xb2d62137d95c618,0x1d62137cc062187,0xd625a837061370dc,0x183e908962837035,0xa87e90621870d1e6,0xe906287e9035d625,0x5218e90896218a0d,0x28b17e90618e9089,0x3dd96217e90d96,0xf618341d0896217,0x839aa0d062137071,0xd896237a0d0d961,0x62370d980d618308,0x839a08962137029e,8280272071663713,0x6183790d9a61379a,0x9a029e616ae379a0,0xd968b1379a06137,0x61837890fd61379a,0x370d98968b137089,0x8d370621370f3d61,0xd962137019d6213,0xd961370a5d52137,0x762370d9c961b237,0x621830f6d62ac183,0x1370f5d62187061d,0xbd37062183ecd062,0x20d62183792e621c,0x621fd13706992137,0xa0d20d062137074e,0x521320d080d6213,0x1320d0896139a20d,0x720d061320d08952,0xf0621720d0496261,0x1320d0621320d9d0,0x621320d074e621fd,0x320d0621320d009e,0x320d0bd0f6ad0f21,0xd05213ab20d0621,0x9521320d04962612,0x1320d0f962120d04,0xd0c961b21320d062,0x7624b13729621320,0x4b37a0d069924b13,0x39e0624b37080d62,0x8964b1379a062137,0x69913758964b1370,0x9921754969926175,0x5a37056991375c96,0x905896237035d562,0xd0562170e1e5613e,0x27a0d05496139aa0,0x4980d6130580d896,0x54966179a0562705,0x61375890fd6179a0,0x1705498966170589,0x170f3d4962177955,0x70ffd6213ecd0562,0xe90621d3d7056213,0x96bb1379a062bb17,0x613707ad5bb13708,0x17e929637d1379a0,0x96219172903d6219,0x72980d621937a0d2,0x96191379a2962193,0x910a729619137298,0x97a521917297a621,0xd6219da372962172,0x702e296219372960,0xb96217e929b96213,0x3729b98961379a29,0x989621a0de902961,0x61e902989521e902,0x80d896139aa0d029,0x6139a02989613029,0x1372961cd0f379a0,0x296213029f6d62ac,0x137a4d296213ecd0,0x1377a69926193762,0x3752191331d76992,0x2191348d769919da,0x370b1e625a193706,0x8962193a0de90621,0x26197e9061913e90,0xaa0d0521937059e6,0x521933c080d61939,0x39a3c06193080d89,0x7a6619379a06191,0x966193708961379a,0x21913779613707a8,0x610a70621913eb06,0x37eb061913702a62,0xa7062193eb05219,0x705261970f962619,0x962191376960b193,0x1938ad70621707a4,0x13fb0628b10a7062,0xfa6191370a5d6219,0x6213749e0621707a,0x3709ad621913754d,0x7ae628fd13706219,0x621958d370621370,0x9ae1370628ae1370,2]
theorem s10_l_5_1 : ae true s10_T 5 s10_d_5_1 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 525 [0x350f050f697c3053,0x9350f250f3150f03,0x50f550f3450f132a,0x53850f750f515356,0xa50f950f69550f30,0x50f750f650f450f3,0xf50fe50fac9c8c29,0x39c8ca50f850f235,0xf232060f17ac3272,0x3160f360f260f160,0xf460f7c260f360f,0x3560f53535660f56,0x3235760f660f3695,0x2a60f960f0860f2,0x5a60f303960f02bc,0xf232bc0203c60f0,0x60f02860f30320c6,0xfe40f12d40fe60fd,0xc8af40fa60fcc960,0x50f28ceccc050f0d,0xecdc2bc0d60f9c1,0xf207270fe50f0ac2,0x60f10360fe60ff50,0xf3cc260f7c0138a1,0x3370fdc1250fc60,0x210460f103ec350f,0x90fcfc327590060f,0xd5770fba570f3c,0x2a70f310d770fba6,0xc70f610d00db70f5,0x70f31c0cac70fca3,0xf83f70f2e70f79e,0xcacafc280f180f08,0x80ff70f7931380f,0x280fda580fda180f,0x280f680f0993580f,0x80f780f780f1680f,0xf880f5c9880fc98,0x380f3c9680f01698,0x780f580f1010da10,0xa70f010da80f1060,0x80f505a80fb70f01,0xfe80fd80f220d0b,0x691190f090f505f8,0x390f290f20db80f1,0x80f290f090f8490f,0xf2390f190ff80fe,0xf792690f5590fd8,0x2727790f590f2779,0xfa90f990f5890f21,0xa90f0b90f990fb90,0xf30d6a720f2520d,0xfd80f30d3990382,0xde80f840d990f0b9,0x80f50da90f20d140,0xff90f090f50d7af,0x290f540d190f80a,0x90f250d390f81a0f,0xf890f101a0ff90f4,0x2a0f101033a0f2a0,0xdf95a0f4a0f0103,0x60d08a0faa670d26,0xaa0f270f29a0f70d,0xd2ba0f09a0f8a0f,0x2a0f9931f9380d08,0xf0170daa80d60d3,0xf15ba90d0590d2ba,0x2120b0f0a0d52ea0,0x322b0f5a0f11b0f,0xf23dab0d1b0f60d,0x134b0f4b0f1b0d2b,0xf135b0fdc1370dcc,0xf06b0f3b0dec08a0,0xb0f5b0f129a0f7b0,0x2bb0fab0f9b0fea6,0xaa0fcb0fcb0f1215,31503]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2 : List (List Nat) := aB s10_W 250 [0x30f6d519da370f96,0xc7d62bc19705219,0x6d19da370621937,0x2d061937060d34d6,0x61370c8e5219139,0x921ea37621302ee9,0xdd0f0621ea7e9069,0x8961ea379a062137,0x621ea704961ea370,0x371ae05b0d137e90,0x70b96b0d13704961,0x9613e90b989625a3,0x2137000e6213769b,0xd84e0521384e05,0x76903b626703b521,0x5a370623eb01a521,0x8969913e90896992,0x99213eb06137073d,0x213769626131d706,0xfd06217073d49699,0x69913aae0599137e,0x31d70c962bae1370,0x94e05213794e0613,0xf6d5295e13706213,0x90699bc170599130,0x13fcd0895213fcde,0x300f0621d1d7e906,0x961d1d379a062137,0x1370cae61d1d3708,0x7e906291d3704962,0x91d370ed0f6291d3,0x37089591d379a052,0xc6291d370dae691d,0x3e90895c625a3705,0x7695c621370a5e61,0x5d625a3741d06213,0x1de9089623741d03,0x625a3a0de906134,0xa13e90896213ebe9,0xa3706137e90e5d65,0x625a3ebe906d9d25,0x3e9089525a3e9089,0x5d65adcd37e9065a,0x5a13eb065a37e90e,0x5a130895213eb052,0x70e5d55a1370e5d6,0xa370625a3706c613,0x625a37053d6263d5,0x5a3eb0525a370c4e,0x5a3089425a308952,0xdcd37056a25a3706,0x5d6600f25a37065a,0x5a370e5d525a370e,0x35d8951303fd895,0x5d9d13e908963e9,0x2a0de904952d4e37,0x890fd66a13e90896,0x13e9089a4e613e90,0x1e90895613e90896,0xe902a61e90498956,0xe906217e90796137,0x6617e902a6261eb,0xfd0f13705217e969,0xe0f521769003d6,0x90639aa0d0495137,0x4980d895237a0d6,0xae89523769080d63,0x61379a054d6130e,0xae3790d061379acc,0xd061379a0910f61f,0x1379a07961379ac9,0x370e6d561370e6d6,0x9aeb056139aeb061,0x75e051379a690613,0x95137054d896139a,0x137cc089613efd08,0xe370896130be0895,0x951371e0f08961e8,0x72e0f0896d4e3708,0x82d56137082d613,0x896137079896137,0x89613eb0895613eb,0xd523abeb05137690,0x6137eb02a6237071,0x5a3eb06137eb082d,0x82d6613ebf1e0626,0x6261eb0f96613eb0,0x23eb0495213eb049,0x13eb02a60b13eb05,0x3fbeb0613eb02a52,0x3fd6213eb004d621,0x613ebf1e05213eb0,0xb082d6500f213eb0,0xf9613eb082d5213e,0x6130b3d2a5213eb0,0x513702a51370492a,0x13712e06213700f0,0x5e02a62137b5e066,0x513712e02a6137b,0x1303e0f49613712e,0xa2e0621370a10f62,0x3752134e0f052137,0xe6137068d56a162d,0x1da37cc06213701b,0xaae0f95137cc0c96,0x70f95130f6df9513,0x6d6226dac1376bc1,0x2137bdd062ac1373,0x69e05217bdd061d6,0x370621f8d3706213,0x13009c10f621b10f,0xe0f6213009d10f62,0x23b2e40d96213405,0x40d96213009e10f6,0x62132d40fa62132d,0x2d0ca4962179e340,0xb062132d46906213,0xf2d134056f2d1349,0x91848a6f2d183406,0x2be621848ab9621,0xd6f2d1848a062184,0x188a04a61848a029,0x48a0640d2188a062,0xa062148a0d9628b1,0x21340f10f62bb148,0xea48a06261948a06,0xe0f052132b8a0621,0x796268a04a52136,0x62618a06b62148a,0x6d0d403962148a69,0x45d613403945d62,0x5d626d0d40561834,0x13402945d6134054,0x3407962d0d3407a6,0xc0621347bd062d0d,0x6264ec039625934e,0xb34ec0621340020f,0xec062134120f0628,0x56214ec295624b34,0x6264ec05621401dd,0x340220f62bb34ec0,0x796234ec07a6219,0x626340e4e6234ec,0xd214295613d25934,0x9613d2139b0613,0x25930094a627b593,161384742150]
theorem s10_l_5_2 : ae true s10_T 5 s10_d_5_2 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 611 [0xf50ba0f512db0f0,0xa0d120eb0fdb0fea,0xc0ffaeb0f0b0f12,0xf21c0d010fa0c0f,0x4c0f3c0f5c0d02c,0xf0c0d5c0f104c0f1,0xc0f03c0f2c0f26c0,0x634c0f0c0d7c0f15,0xc0f126c0f7c0f80d,0x21ac0f2109c0f128,0xfbc0f1ac0f211921,0xd3cc0ffc0209cc0,0x1210ec0f3ba90d0d,0xf2d0d500d12fc0f3,0x5ea0f15a70f1ec0,0xf160d0f0212a0d02,0x2d0f1d0f13669c70,0xe0d3d0f1d0f3d0f,98251265402678543,0xf0d62d0f0d0f2e0d,0xa015d0f31d0f3d0f,0xf307d0f09e0df0dc,0x31d93d91199907d0,0xf9d0f129d913191,0xfbd0f13139d0fad,0xf30d7d0f3cd0fad,0x1dad0fdd0f119108,0x1d12891192fd0f0,0xd31319107c0f1b0f,0xf1e0f0fd0f29101,0xf4e0f3e0f10aea2e,0xf7e0f3c0f6e0f5e0,0x6ae0f9e0f31098e0,0xfbe0f39e0fea090a,0xf0f21d11dde0fce0,0xcc0f111d0911f0f0,0xf0f3f0f132f0ff0d,0xfbd0f135f0ff0d4,0xf38f0f7f0f21d6f,0xe0f3e0f2e0f30de7,0xa20f2f0f119ae0f8,0x290f0f9f0f164e0f,0x14f0f11daf0f3f0f,0x29b20f121d29bf0f,79148452218478351,0xcf0f0109d0f3180f,0xdf0f3d0d12f0f313,0x9bd0f15f0f380f01,0xf0fdab0d0b13119d,0x9d9313001f13119f,0x2c10b30b1ff0f212,0x101f2010001fcf0f,0x1fcf0f140d311913,0xc1201f50d3201f10,0x9f90f106c5615136,0xf370f6401f301f2,0x8915b0f63301f10a,0x1010101101f63119,0x90b103010d0ddf0f,0xf1a0f101d9010892,0x6b0f018931989ff0,0x92201f001f103191,0x29601f8912501f11,0xf801f701f29601f1,0x1f0ba01f1301f901,0xf232319213b01f70,0x89801f123b01fa01,0xa6229901f28912,0xd01f020fc01f1ea,0xb0f61e01f1910609,0xce0fa01fbe0f891a,0x11f011f11df01f89,0xe0f1d9bc0fbb0f01,0x1f29e01f21d01dd,0x91010121213b01f5,0xf1211f20130601f2,0x2012012db0f10211,0x3030302411f1311f,0x2b1b134a034901b,0x40145a0206711f2b,0xf04902811f0811f1,0x1d0911f31d802911,185726227]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_3 : List (List Nat) := aB s10_W 250 [0x3009ca6259834096,0x62320f5930096259,0x93009625930093be,0xa62134ba09640d25,0x39b390962183909c,0x96c0d1303909621,0x3909a1d6267b039,0x9096213c5e009613,0x6039094a62133d03,0xa409621469390962,0x96c0d18300962180,0xd183009618302d00,0xb096183009a1d612,0x6213cdd009621832,0xba29096212909ca5,0x5621290924d56214,0x214095fa62bb1409,0x94a5627b1290956,0x640d212909562129,0xd130095626194095,0x5a1d6267b00956c0,0x6213009b6d613009,0x33d009562132b095,0x90956260094a5621,0x962139b290962147,0xe0290965bd130290,0xa627bbb300961335,0x130290962bb30094,0x961302d029096c0d,0x909a1d612d130290,0x962130090dd61302,0x30094be621d5e300,0x96219139b09621,0xe5e13009621947d3,0xc1d062135be00962,0x6213009ddd621934,0x9e7d62139b09b9,0xa6247d3009496213,0x3086dca6213c1d0c,0x96267b3c1d0621,0x62632b0096213f9d,0x33d0096213e9d009,0x4a6263c3d0096263,0x13c1d06b6263c1d0,0x6dedd62634086d62,0x2d132d38a0621308,0x496132d38a029d6f,0x1832d0962132d8a0,0xa62132d009d96219,0x9e300962132d009f,0x62132d690096217,0x1ec8a0296218ec8a,0xd8a062193ec8a062,0x2f7d3ec8a06213c1,0x6ec8a05263ec8a06,0xa029613d2188a062,0x21320d8a0613d218,0xa3909625938a0096,0x6f2d130390962188,0x9b0096219b8a2909,0x139b029d096f2d13,0x300956218a290956,0x62188a0924d6f2d1,0x29096f2d1300924d,0x6f2d18300962188a,0x188a096183029d09,0x962188a09b96219,0xd188a009621802be,0x96188a029d096f2,0x18a009d9628b18a0,0xd096f2d130290962,0xbb18a00961302929,0x29096218a009fa62,0x2929d096f2d18a0,0x962f7d193009618a,0x98a00962130f10f0,0x962138a0f5e6261,0xea8a00962137e0f0,0x7d62181d8a009621,0xa0094962f7d3009d,0x2f7d13c1d062f7d8,0x86d62f7d3009496,0x268a009d7d62138a,0x9d7d6213086dd7d6,0x6268a00949626300,0xa079096261c1d8a0,0x96218a086d496218,0xd1320d06218a6900,0x96259d0d300962d0,0xd03909621fd1300,0x96130390945d626d,0xd30096219d0d830,0xd64fd183009628bd,0xd1308c618300945,0x962d0d4b300962d,0xd129095628e0f130,0x56219d0d309562d0,0x9545d626d0d009,0x962bbd0d3009613,0x290945d64fd13029,0xa6219d0d32b06130,0xfd300952d0d30097,0x9626d0d3c1d06194,0x20dec062d0d30790,0x962137bd0096213,0x39091dd62593ec0,0xc09626ec03909621,0x13009020f621983e,0xc08c628b3ec00962,0x6213120f0096213e,0xc29095624b3ec009,0xd562193ec095621e,0x26ec00956210091d,0x20f0962bb3ec0096,0x23ec0097a6219302,0x1dec062630091dd6,0x9623ec079096263c,0x21320d062630e4e0,0xc613d2593009613d,0x2129095613d21308,0x4e6218320d09613d,0x6120d00962130097,0x30962120d0094962,0x62593ab009625918,0x5930096259300949,0x962593009c961b2,0x37bd009621fd5930,0xa009625983095259,0x62593009fa625930,0x59300962593009f9,0x5259300927d608d2,0x18ab39096213ba09,0x390962183909f962,0x21369390962151d3,0x3909521693909496,0x96213cc390962169,0x3018d0962132dd03,0xfa621d3d03909621,0x62180a0096218309,0x830a0962193009d9,0xa095219180a09621,0x9621918097a62180,0x8309d96219842d30,0x9621851d3096219,0x9830960d6219da83,0xb0962183f5e09621,0x62301a09d9621803,0x9f3d62180b2d09,0x9d62138d30096213,0xb23009d962130091,0x1830623009d9c961,0x1d62ac183096222e,0x13009f5d62180096,0xa4d09621832dd062,0xd621cbd300962183,0x8c81e096213009a9,0x951308c0999d6130,0x19138c09621298c0,0xc0949626108c0962,583880933777672]
theorem s10_l_5_3 : ae true s10_T 5 s10_d_5_3 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 374 [0xd41de11fd11f51a3,0xd10d11f1a7941d51,0x7920b11f79010851,0xb51d71d71d0861d0,0xf91d2581d41d2a11,0xd911f5721f91d621,0x3cb92b1da1d71da1,0xb9e9b9b1d3881d38,0xd5721f231d811fe9,0x10b91b1d581d30a1,0x1de92b1022a06010,0x60c21f6c21f711f6,0xf3b1b70d21f7d21f,0xb3b2b0603b121f21,0x31f231f790131f64,0x231f531f431f1a53,0xf331fc1d431f631f,0x1d631f32c1d10531,0xd339253902d1d35d,0x903bc1d3922a1bc1,0x1d07020f21f5d1d4,0x501012022b4a025d,0x5b24b05b605b5b60,0xf0c31fb31f5a31f7,0x31fb31fd31f5aa31,0x41ff31fe31fe31fc,0xff31f0241f141f50,0x141f041f441f5341,0xf0441f241f541f80,0x1f0641f1441f5341,0x41f2541f05e31f64,0x41f741f61d0841f7,0x41f3231204903b18,0x941fb93a41fb929,0xf1a41ff21fb41fe9,0x1f131fb41f4b0c41,0xfa31f0279231f6c4,0x977b6b592d41f841,0xa431f2151f5051f0,0xf77be1d6bf1de1d1,0x2792551f09f1d451,0x702d5912d02d631f,0xf7b22d106bf1d12d,0xf32da51f7d41f951,0x890f210051f10451,0xd51f222d759c51f0,0x2d061ff51f2ae51f,0x1f2161f59759e1d3,0x61f0161f49172126,0x9f31f231302361f2,0x3561f0041f461f33,0x61f561f0941f141f,35835958]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_4 : List (List Nat) := aB s10_W 250 [0x9549621ab290956,0x952129095f962129,0x2996d095621ba290,0x95fa62bb1095521,0xb4d621095fa52129,0xb212909562129095,0xd30962129095c961,0x5261910956219155,0x1910954962619095,0x9109562130a09562,0x562191095fa628b1,0x217909552151d309,0x49fa621009f3d496,0xd62132dd05621095,0x3a4d0956213009ff,0x909621d3d0095621,0x103b290962151d32,0x2909621369290962,0x62136909fa6210a0,0xd329096210a009fa,0x6210b2d290962162,0xe130296213cc2909,0x9621300936d6222,0x290961d62ac1329,0xe0962132dd029621,0x21913c1d062130f4,0xa00962191379096,0x52193c1d0096261,0x6190a00962193c1d,0x3690960b19300952,0x96210a0094962191,0x38ad0096210097a4,0x9628b10a0096219,0x1d30a09621900f30,0xfa62191370d06215,0x309e0f096210097a,0x9009521922e30521,0x62193009c7d62bc1,0x9496213009ae0f,0x62181d00949621ea,0x3420f052136909b9,0x952100d420f0521,0x6216903b0962603b,0xc1d01a52103b09fa,0xe0f599130520f523,0x2151d309fa62130b,0x971d52651d3095,0x496263c1d0d7d623,0xb13c1d05213c1d0,0xdc1d0613c1d02a5,0x6213c1d0b3d62137,0x86d096213c1d0d7d,0x62136909dbd62630,0x71d49621350d09fa,0x961300968d523009,0x30936d6226dac130,0xd6213bdd00962ac1,0x1d36d621bdd00961,0x21305fd096210096,0x8d30096213ce0f05,0x6d43962134ba521f,0x3956214aad552137,0x552138d3406213fc,0x9621340f3d621479,0x1d3d40562140f3d4,0xb1d62130b1d10e62,0x2593dbaa06261db0,0xc2e4062593db00c6,0x62593db1ad062593,0xdb0a962593db0ded,0xe6259394d4062593,0x13db0a96259340d2,0xc63a13dbaa063a,0xa13db06be63a13db,0xdb4063a134010e63,0x96213db94d063a61,0x3dbc2e062133cdb3,0x62593db010e6259,0x93db0c961b2593db,0x27d608d213db0625,0x593db94d06213db0,0xdb062593db0d2e62,0x93db027d608d2593,0xd2e63a2183db625,0x63a261db063a13db,0xa13db063a21db049,0xdb53a13db0c961b3,0x3a13dbc2e063a183,0x1db053a13db010e6,0xdb063a1db04953a6,0x13db020e608d3a13,0x9e0396213dbba53a,0xb6213db018d62138,0x213db0d96992183d,0xdb02a5213db001d6,0xbcc06213db690613,0xd6259183b1d6213d,0xb1dc961b25930b1,0x1d625983b1d52593,0xb1d27d608d25930b,0xd6213bab1d525930,0x183b1d6213018db1,0x1d62130b1dd96219,0x13c439296213690b,0x403b621fc0392962,0x9626594010d62591,0x3b10d62594010d4,0x3406259403b52594,0x25934020e67be259,0x10dfa625983410d6,0x963a265940625940,0x3a5934063a259404,0x83463a59340c961b,0x63a5934aa063a591,0x65914063a593400c,0x1404963a6594053a,0xfa63a59404953a59,0xd3a5934063a59140,0xd63a5934020e608,0x59134ba65934aa0e,0x8be625933c43962,0x5259140aad625934,0x93409be625940aad,0x83462593fc039625,0x63a59340a963a259,0x34027d63a25940fa,0xad063a5983453a59,0x59340ded63a59341,0xfa53a593406be63a,0x9340e0da963a5940,0xd659340620fe0d65,0x934ba559341ad0e0,0x396259340abe625,0x2598341a6259305e,0x942d34062180a406,0xd40621bbe340625,0x25900d401a625910,0x403b1a625900d405,0xbd6ebd2593406259,0x959340c96259340f,0xd340625934030d69,0x621720f3406259ba,0x9357d4062591349b,0xca6c0d591340625,0x625933c4062593aa,0x340a6d6fdd259340,0xa1d512d593405259,0x6259340cd0659340,0x9342b062134820f0,0x40625934820f0625,0x5967d340630e2593,0x40a96259c4d34062,0x659340c9a9659da3,0x259340625951d340,0x306b525935b050ed,601]
theorem s10_l_5_4 : ae true s10_T 5 s10_d_5_4 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 295 [0xf621f91d12d2702d,0x7761f961f861f761,0xf27a41f341f461f2,0x61f3232d7b61fa61,0xf08b2d61f39861fc,0xc561f278c071ff61,0x590ac72e980f61f9,0x2d51f70071fe50f7,0xf541f661f273f50f,0xfd61f302951f7b41,0x59b9b59728b8b060,0xb9b62120208bd61f,0x71f596be51f271f9,0x20205605161f0172,0x2706260260270920,0x71f0120720236207,0xc20f012371f02023,0x471f7b471f5b6016,0xc51f60361f205017,0xf42d103242d32032,0x32871f52d39a3671,0x62d02323232342d2,0x3871f1671f9a323,0x7303390230923091,0x3272d323a71f2309,0x23c71f2727323232,0xd309272d0d71f093,0x72d2324a71f00952,0x94c71f00952d7273,0x1f3e71f232309275,0xb11f3453242094e7,0x21426bab36942309,3]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_5 : List (List Nat) := aB s10_W 250 [0x593402a50b593405,0x5934695259346906,0xd34061cd25934062,0x626dd1340625939,0xda340f9625977d34,0x934559340c9f9659,0x3d5244d593052ac5,0xd52bc59405259302,0x5934009d62594061,0x930a2d52593fc052,0xa40699259834625,0x406259840f962598,0x5934001d6259bbe3,0xd406995934027d62,0x59340de0f6259341,0xf34062cd25934062,0x25934040e6259720,0x59349b5259349b06,0x34062593ee0f4062,0x5c0d593405c0d259,0x31ad0ca659302d40,0xca625930caa96259,0xf25934066a25940,0xf50f0f593405fe,0xf0f2593406593408,0x4022d525978d4051,0xed66a59342c06259,0x92f0f34062593401,0x34062593449d0625,0xa59340a962593f0f,0xa965934011da966,0x34027da9659cbe34,0x345920f259340659,0x2596dd340625962d,0xf0f340625934cc06,0x659cbe340f962594,0x3b5d055934027df9,0x9305259365d05259,0x259306f0f525f0f5,0x9305e0525940dbe5,0xdba6259307f0f525,0x394d4010d6213410,0x10d6233c43910d62,0x4018d10d623fc039,0x5238f0f03910d623,0x218403b623410dba,0x2146903b626403b5,0x83410d62134050e6,0xd6234010dd96219,0x8403b10d62346901,0x10d6246903b10d62,0xaebe13406234050e,0xe0d63a1834e0d63,0x3a140e0d4963a614,0x340abe63a2134ba6,0x3963a13409be63a1,0xa134018d63a13fc0,0x394d4063a134ba53,0xbe63a133c43963a1,0x1305e03963a13408,0xb5d053a1834dc63a,0x4963a19183463a13,0x53a1340d963a1840,0x3a1349b063a61940,0x3a6404953a1306b5,0x3a6106b506e13405,0xa1346906606e1405,0xdba63a146904963,0x13fc039e0d62134e,0xba5139f0f039e0d6,0x394d40e0d6134e0d,0x20f5133c439e0d61,0x6134690e0d61340a,0x134ba1a6219134ba,0x4badc6992134ba62,0xaca62147c0ba6213,0x9621ab40ba62140b,0x2140baf962140ba4,0x3930d621c840396,0xba6c0d1840396284,0x140bae4d621485d0,0xbad962142d40ba62,0xf62140ba01d62140,0xbaaf0f62140bab20,0x62140bac20f62140,0xae20f62140bad20f,0xa6214aa0ba62140b,0x2140ba0c627b140b,0x2140ba62140ba4a6,0xba62140baa9640d,0x962140bac961b214,0x140398dd62183c43,0x9a6d624aa039d962,0x6184039a1d621843,0xcdd039624039d90c,0x1e5218449d396214,0x61b24039d962140c,0x43909d624039d9c9,0xa2d6218fc0396218,0x21cbd40396218039,0xd34ba6213485dba6,0xba62134bad962142,0x134ba01d62128d34,0x20f62134bab20f62,0x34bad20f62134bac,0xf62134babf0f621,0x134aaba62134bae2,0x42cba62134ba0c62,0x4ba62134baa96213,0x961b2134ba621da3,0x134ba60d62134bac,0x2ad462134398dd62,0x3d623ad183462183,0x13439f5d62183392,0x4064d62183fc3962,0xa628b14064d62619,0x403b64d6214064df,0x64d52614064d621,0x396214064d496264,0x194391a6219100d4,0x9796992619439626,0x2191469396219143,0xcf0f6219140c1e6,0x62100d55d4062134,0x5d401a62155d403b,0x4062155d40fa6265,0x962655d40526155d,0x340df0f62155d404,0x6e4962614016e621,0x6134016ec9621401,0x126e40699134018d,0xc962126e4049626,0x88d4039496126e34,0x9dc624098d394962,0x26141d4396214693,0x3917d6261c40396,0xd61c9bd340396134,0x34fbe061c3403917,0x30d626403930d621,0x6234fbe05234fbe0,0xaa9b396210ce3439,0x3962139b39a96213,0x13ef0f4066a2149b,0x4e405c0d61403962,0x961302daa0396134,0x394d0ca66102d403,0xaa962133c39ca621,0x4039ca2a66a1039c,0x52d627b1394d061,0x13439a00f621394d,0x952d627b133c3962,0x136e3c43962133c3,36542716194402]
theorem s10_l_5_5 : ae true s10_T 5 s10_d_5_5 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 285 [0x2ab535247377b325,0x3181f409081f3095,0xf1a21a309f1d7e1d,0xd11f481f381f3281,0x81f82d381f281f45,0x34532e11f34582d4,0x4ab36982d3430932,0x409081f53532451f,0x210681f41013181f,0x202021210681f09,0xd2021a71f062d303,0x4c71f062d272d042,0x3202bc02860f3053,0x2020232032020202,0x81f0141781f03230,0x1f881f2126021417,0x2d02d741d5a81f98,0x1da81f981f3881f1,0x1fd81fc81fb81f55,0xb81f92d92df81fe8,0x81fd81f191f2c81f,0x1f3291ff81f191fe,0x91f291f2491f3239,0x3a7d60f491f291f3,0xf3a023a020e60f2,72391983668601127,0x40290401691f014,0x1e71f791f0309302,0x2a2d481fa2d381f,0xb91fa91f3991f535,0x3a91fc91f04991f0,0x1c91f0b91f791fbb,0xf39e91fbb82da2d0,0x992d0a1ff91f0d71,3]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_6 : List (List Nat) := aB s10_W 250 [0xc4394962613c4396,0x2e62149dd0396213,0xd13aa0396213039f,0x396203e13039612,0x264039a6d621c3d4,0x39a962abd130396,0xd6612d140396267b,0x7b40aad6614039a1,0x396267b5b039626,0x67b40392a660b7b4,0x3c5e00c654e13405,0x3962132cc5e0621,0x621e9d403962642b,0xc0394a62132ad04a,0x4a626c3d40396262,0x65b0394a62640aad,0x4a2a660b40394a62,0x962612ad40664039,0x132ad406212ad404,0x46e6132ad40c966a,0x256e140396214039,0x403961403922dc96,0x626403969d62659d,0xce403962140391ce,0x61d2d42c0396212,0xce1343962ff0f134,0x34062607d4039623,0x26c4d403962001f1,0xe0a961340f20fa96,0x63ad1340a961344c,0x18da96bc14039a9,0xd61d2d4039a96134,0x51d346fd6213406f,0xd49621403971d621,0x96213fb3952140aa,0x61469396215b0394,0x492a60b140394962,0x626162d439614039,0xfb4396121d40392a,0x396215b0396b6261,0x6261fb395261fb5b,0x396b2a6261c5b039,0x2a5210396b2a6140,0x6263ad140610396b,0x44d1039626ac1439,0x5ce626103923d626,0x6261fc0396214039,0xe140396261039a2d,0x2a622ed61439626c,0x6e0b14060b14039,0x93d62ed60b143966,0x621346993d621340,0xce0496214693911d,0x62165d0394962144,0x1469396214093d49,0x62146993d4962cad,0x14093d521469093d,0x32e62101f1404962,0x3ad1404962103949,0x923d62ac14394962,0x21fc039496210394,0x34396162d3439c96,0xd621340fed627ce1,0xa34cc3962134ccfe,0x3406134cc39c961d,0x3ad1340f962201f1,0xd13406134018df96,0xe61da3fc03961b3a,0x301f340613403913,0x9c961b2130ad0621,0x2130ad039613fc03,0x392d03962130ad05,0x1f62133dd039621,0x21f8d40396213404,0xcb001d6213cb0d96,0x34062139c0d96213,0x2c5d340d9624b42d,0x9501d62142d42956,0xd5621c840562142,0x56c0d18405628403,0x24aa05d9621408dd,0x5d90c618405a1d6,0xcdd05621842b5624,0x9c961b2405d96214,0xd56218fc0562405d,0x621cbd40562180a2,0x32923d62134298dd,0x296213429f5d6218,0x21387d0d962183fc,0x46dd9621918346d6,0x3d623401ad962130,0x9919da8346218344,0xd8346219183f4d6,0xd621914093d6219f,0x184093d6210a4093,0x3e406219340f5d62,0x6992183e1d62182,0xd401ad962100d469,0xd952100d40d96200,0x628b1403b6200d40,0x3b6fd62403b1ad9,0xbd96218406fd6214,0x6ebd2340d9621403,0x1f8d340621860e40,0xaf5d62340d9fbd62,0x1340030fa9623401,0x131d40621840fed6,0xc962131d40d9628b,0x14073dd961831d40,0xf5d699340d9c962,0x6991cbd340699134,0x56d0d9621340501f,0xa96213f4d0d96213,0x184097d61130f340,0x340d96213408ce62,0x96f0d8342c062f0d,0xd84097d6f0d8340a,0xc62f0d3408ce62f0,0x40b2dc9618390d45,0x17d621c8304a618,0x640d21c83061834,0x834017d61c9bd834,0x30f0621834dad61c,0x628b34030d621342,0xdad30d6234030dd9,0x6283466e30d62834,0x7c2b6234230f030d,0x9621340601f62183,0x340701f62bad340d,0xed962134c6dd9621,0x21340801f6213476,0xd40d9621340901f6,0x96c0d8b134062357,0x302daa06c0d1340d,0xf40623aa0cad9618,0x18340b01f6213a01,0xc01f52340330fd96,0x96218385d2b62130,0x40d9ace629ce340d,0x4d6234086e01d613,0xf40d96430f2130e,0x623aa0e4dd962353,0xda5d6130e4d01da9,0x621870e4061340e4,0xd2340d96233c40d9,0x3aa0621830f2e6fd,0xf6203e1830612d18,0x1355e40621340d01,0xbce62355e40d962,0xf62abd183062184,0x340cd0d962184063,0x4f9d0621832b0c62,0xe621842bf9d6218,0x21832c2b621842b8]
theorem s10_l_5_6 : ae true s10_T 5 s10_d_5_6 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 253 [0x4e91f104011a1f0,0x8010104f91f2a1f,0xf0b2db2d63a1f043,0xf357a1f06a1f35a1,0x833a1f135a1f52a1,0xa1f3a1f61d8a1f30,0xd0aa1f309a1fb2d9,0xbbca1f9a1faa1fc2,72341284073381636,0xa1f202a9202101ab,0xd2d0b1f0d2dea1fd,0x7a1f1b1f1b1f0b1f,0xb1f2c2d2b1f03c2d,0xf6b1f5b1f4b1f203,0x30232b1f0d2d7b1,0x278b1f08b1f3222d,0x71da51f79b1f951f,0xb1f304149b1f032d,0x1fcb1fbb1f1ab1fa,0xf04db1f1040104bb,0xf62d681f52d04db1,0x81fa9db1fcb1f781,0xfeb1f10181f79100,0xc1f2e2d0e2d32c51,0x61f7f51fd51f0410,0x12010210c1f261f0,0x770f0ba570f12049,0x1f10d1c1f00d1c1f,0x2c1f240c1fb70f1c,0x403c1f42c1f2410,0x4040103c1f790104,0x2d404092d491a1f2,0x5c1f8a1f2a12490f,29024529706]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_7 : List (List Nat) := aB s10_W 250 [0x8342b4c6268342b6,0xdd04c62634cdd062,0xd6218390d4a6234c,0x18390d4621304a8b,0xc9618390d401d66a,0xa13408bd618390d4,0xcd4d613408bdc966,0x621840730f618342,0x40e01f6267d340d9,0x34621840830f6213,0x21340f01f6252e18,0xd4da9628bc4d3406,0x9618343eda961834,0x34e2da96340d9c9a,0x5da96bc1840a9618,0x61cbd340a961340f,0x1cce340626140f3d,0x40dce62184071d62,0xe406235b0d95213,0x3406340d92a52619,0x2190e4049621011f,0xdced961cd2340d96,0xf6134019dc962340,0xe340c9621340111,0x930f62ece1834619,0x6277d340d9621340,0xd9c9f962211f1340,0x96e62134096e6340,0x6234096e5242d340,0xead0d952842d3fc0,0x5d52130a8d01d623,0xd6214797a5340d9a,0xa8da5d6213ead0a8,0x96130a8da5d51340,0xf2340d96234096ed,0xd62b30f340d96a30,0x3fc0d96340d9c901,0xd95234009dd9628,0x1d61340c30f523fc,0x83401d61340c30f0,0x36183023d01d6ac1,0xc1833cd624edac18,0xde0621830fce62a,0x62134f5d36d62183,0x834013e61da83fc0,0xc0c9621840d30f61,0xd06218392d06183f,0x21340e30f621833d,0x40311f6218405fd6,0xb0626ad13cb06213,0x139c05ad61de213c,0x9c0496261cb9c062,0xd624b34ad40621cb,0x1c3cb0564b1340e3,0x5e3d623cb030d562,0x6213cb76d06137c0,0x5daa05621cb095d5,0x49613050ce3d6137,0x405495ad624ad405,0x4054966175d40562,0x3d661405e3d6175d,0x21cb47956140549e,0xb4ad0624b13cb296,0x24b3cb05ad624b3c,0xe3d64b13cb75d06,0x30f213cb064b13cb,0xe3d6213cb0040f6f,0xd261cb0614d13cb0,0xc9614d21cb049614,0x213cbba514d13cb0,0x54961375d4ad056,0x3055ade3d62cb4ad,0xd0562cb05495ad61,0xcb75d0549661cb75,0xd613cb0e3d411f61,0x549e3d661cb05e3,0x9552138d3cb061cb,0x6213cb0f3d621cb7,0xb019d621cb0f3d49,0xd6213511f056213c,0xd3dcb056213cb0ff,0x2a521913cb29621,0xc06213cb690613cb,0x24b340bbd6213cbc,0x6ad405621349cba6,0xbbd5613405a9e626,0x56c0d139c0562640,0x39c05a1d6267b9c0,0xc2b562139c0b6d61,0x56219c33d0562139,0x2149c7956269c04a,0xbbd626ad4b39c06,0x562139cba524b39c,0x9c295f9621ab9c29,0xa9e6266ad9c05621,0x269c0bbd56139c05,0x9c79552138d39c06,0xd4962139c0f3d621,0x139c019d6219c0f3,0xffd62130611f562,0x621d3d9c0562139c,0x130a9c062139c0fa,0xd4062139c69062,0x6264bc5d40624b1,0x4b134ba614d264b4,0x40f3d624b1479562,0xd624b1403b624b1,0x1340140f624b3403,0x7d40624b134c6d62,0x6213711f40624b35,0x40240f6c0d4b1340,0x4062134811f06213,0x4bc4d340624b67d3,0xb34054bda340a962,0xe4062132de4060b4,0x24b39d340624b32d,0xf1340624b77d3406,0x54bda340f962340,0x2134911f062bc4b4,0xa11f6234030d53d6,0xc0d134053d621340,0xd34ba621340b11f6,0xa621c5d4795621c5,0xd214795614d2134b,0x7956215ed34ba614,0x440f405496215ed4,0x29562405540f4962,0x621c4029562141d4,0x49b29562402930d5,0x2956c0d140295621,0x62146929562151d4,0x40baa0e6214cc295,0x96d62140ba24d621,0x62140bafa62140ba,0xba1a2962140bab4d,0xbe699214ba296214,0xd5d4029562140292,0x9d1e62442e029562,0x65bd140295621402,0xb141a5621406fd29,0xb4056992bb14562b,0x3d62bb404a5627bb,0x14093dfa62140299,0x1a5fa6214695fa62,0xfed6992145fa6214,0x1464d1a296214029,0x142956214791a562,0x96214295fbd6ebd2,0x140e2e569914295c,0x5a1d6214a6d29562,0x62140cd295614029,0x142b295621400dd5,0xd29562141ed29562,136201]
theorem s10_l_5_7 : ae true s10_T 5 s10_d_5_7 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 205 [0x346c1f3f2d49080,0x2d02424249101049,0xd191f497c1f4249e,0x1f07c1f1401012e2,0x101cb8c1f5361feb,0x3dac1f3993ac1f0,0xc1f8cc1f180103d6,0x1fcc1fcb08ec1f0d,0xdfc1f0d1ffc1f2ec,0x3d351a900d1f103,80255010796978673,0xd1f2d1f2d1f10d1f,0xd1f1051d1f84d1f3,0x1f3d1fcb22d1f085,0xc1f6d1f01012a95d,0xfcb13d13d7d1f818,0xd1f29d1f57d1f6d1,0x1fbd1f0ad1f9d1fa,0x1fcb2cd1f13d018c,0xd692027107cd1fbd,0x1010601223d42523,0xda81f981f39881f2,0xd50e1ffd1fed1f81,0x1f392861f761f791,0xf0e1f621f7fd1fed,0x1f233da1d961f721,0x393a3ac61fb61fa6,0xdc81fb81f391a1f2,0xd81f33db98a1fb1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_8 : List (List Nat) := aB s10_W 250 [0x29a2d5621fc02956,0xba562140f4e56210,0x9621ab4ba562147c,0x14a6e2956214ba5f,0x30d552142930d562,0x962cd21429562429,0x142c295621376d42,0x29566a14295a966a,0xed21429562138d4,0xd429561cd2142956,0x562142919d562139,0xa4295f962177d429,0x429614295c9f961d,0x21329523d6262e13,0x955d406213fc2956,0xb5628b155d406261,0x6261941a56219143,0x1914795699261945,0xf40562191469562,0x62100d4064d62164,0x60e4056264064d1a,0x549699214795621,0x62140740f56288d4,0x4dc795624098d549,0xc405621c304a5621,0x17d621c405496261,0x640d21c305613405,0x40517d61c9bd3405,0xd562134dad561c3,0x340140f30d626403,0xd56234dad30d562,0x33d030d5623466e3,0x2b562137c0b6d624,0x962147c79562137c,0x405d5f9621405d54,0x340621c11f340621,0x247d40549621d11f,0x614056257d405496,0x56c0d1405496c0d,0x6102d40561302daa,0x6d0ca6102d405496,0x566a10ca5a962137,0x140ca52a621479ca,0xd052d627b1376d06,0x56214840f5521376,0x149dd0562140e11f,0x3aa0562130f2e562,0x956203e1305612d1,0x621403de56214aa7,0x940f405621c3d405,0x130562640a6d5626,0x956267b05a962abd,0x6612d1405627b147,0x67b46c5661405a1d,0xb5b056267b479562,0x52a660b7b4056267,0x612d140549667b40,0xb6d0c6140549a1d,0x50c62132b50c6213,0xd62640b6d5621479,0x6340b6d62132c0b6,0x2b0562340b6d4c62,0xd5621b6e42b56264,0x2132c2b562142b0d,0x26142b5626342b56,0x2142b54962642b55,0x433d0562342b4c56,0xf0562433d04c5626,0x621e9d4056214f11,0x90d4a56213b9d04a,0xa562104a22d56213,0x6214794a56262c04,0x646c4a5626c3d405,0xb04a56264794a562,0x52a660b404a56265,0x96261b9d4066404a,0x13b9d40621b9d404,0xd45613b9d40c966a,0x62190d4549626190,0xd45c966a1390d45,0x2d562140546e6139,0x6256e140566a1402,0x22d5c9621405a40f,0xf0562659d4056140,0x6264069d56214b40,0x1401ce562142c795,0x42c056212ce40562,0x9640d21479561d2d,0x5fad496267d4054,0x40f62021f1340624,0x62607d405621405c,0x2e134562121f1340,0x405621405d40f625,0x96214795a9626c4d,0xd2d405a96bc1405a,0x52d562140e40f561,0x5621ab4795621479,0x214795496214071d,0x795f962121d47956,0x5496213b9e05214,0x4962130221f5215b,0x62106b5f962106b5,0x405492a60b140549,0x52a62640f3d4961,0x552145b7956121d4,0x5214796b56215b79,0x20b14795621796b5,0x147952a60b147955,0x14c1e55147952a52,0x904d56214c1e7952,0xd56217904d552147,0x2179b3d5521479b3,0x9f40f56214795fa6,0x56214795a1e62147,0x1b214795621da479,0x79560d6214795c96,0xb056215b06b56214,0xa61406b52a6261c5,0x6106b52a52106b52,0x26ac14562662e140,0x10523d62644d1056,0xfc056214055ce626,0x40562610a2d56261,0xa62c9e6140626ce1,0x9e60b14060b14052,0xd549620bd405496c,0x6258d4054962401b,0x5d0549621466d549,0x4962165d0549621b,0x4afd54962140321f,0x4962140421f49621,0xde1405496c6e1405,0xf4962140521f4964,0x1d6e054962140e30,0x4549621e6e054962,0x626de10549625de1,0xe14049621054932e,0x54962ac145496262,0x21054923d6244d10,0xa2d549621fc05496,0x4562621f13406210,0x61da3fc0562ece13,0x2135dd061340513e,0xdd05613fc05c961b,0xd0562135dd052135,0x62130721f5621392,0x4f6e5c962133dd05,143066551585]
theorem s10_l_5_8 : ae true s10_T 5 s10_d_5_8 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 265 [0x1f2e1ff81f39e81f,0xd1f9d1f3e1f38beb,0x34e1f3933e1f239a,0xf61f491f391f2339,0x1f01723a0717071f,0x4016018db6e1f5e,0x95e1f3138e1f1029,0x9e1f08e1fdb6e1f9,0xfae1feb8be1fae1f,0x12de1f0ebbe1f9e1,0xfe1f83843d1de1f0,0xf2f1f63d63d53d01,0xf1f14f1f82f1f3f1,0x1ffe1f873d73ddb3,0x3d5c1fe9837f1f6f,0xd9f1f53d08f1fb93,0x8013d83843d08183,0x83ddf1f93dbf1fe9,0xf8f1f381ff1fef1f,0x3d53d6f1f002ffe1,0x3d0002f9f1f7f1fa,0x2f93d43d2a3d63d8,0xd202fbf1f302f820,0x1ffbdf1f1b3dfb93,0x2fff1fb3d302fef,0x30702f30c3da3d40,0x2fc3dc3d20eb802f,0xfa02f1902f01eb70,0xb02f902fb02fa02,0xd02fc02f20123d01,0xf02ffbe02f2fbdb0,0x1d112f012fb3d73d,0x12f0c412f312f0c3,0x12f812f712f612f5,0xcc12fb12f0ca12f9,0x22ff12fe12fd12f0,0x12f222f122f712f0,0x622f522fd3d322ff,0x28e02f08822f722f,0x622f522fd3d0322f,0xf822f922f722fd3d,0xb22f614a22f18f02,0xa22fd22fc22fb22f,38353849987631]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_9 : List (List Nat) := aB s10_W 250 [0xed3d40621cce4056,0xf621f8d405621cc,0x1f34029613402905,0xd34029050f6d5d82,0x21f52bb3442e06d5,0x6210ce3429621309,0x3aa9b2962bb1349b,0x34062139b29a9621,0x335eaa02965bdbb1,0xda96134024d7ad61,0x3c2924d637d13024,0x3b52bb1403b6213,0x52134150f062bb4,0x234a21f05234150f,0x3fb2952bb131d406,0x3b1a62134007e621,0x6234007e1a62bb40,0xbb134062bb34030d,0xe062bb340a6d6c0d,0x62bb342b062134d9,0x33e04a62bb34d9e0,0x6bb45e3404a62bb3,0xe0b0e6bb3404a7ad,0x1340b0e7ad621333,0x4d3406130b0e7ad5,0x3e52134043e62bbc,0xa6210a4690623404,0xd40fa6213046df,0x21f6214073dfa621,0x213f4d0fa621340b,0xf134062f0d340fa6,0x6219340d21f62c21,0xd29c96162d3429c9,0x96134e21f05140b2,0x340f21f527ce1342,0x29c961da34cc2961,0x131d4029c96134cc,0x3d2962191387d296,0x62141a297a621344,0xda3429699214297a,0x62191356d2969919,0x3b796219f0d3429,0x96f0d342c0296214,0x2997d6f0d34029a,0x613402917d62f0d4,0x2917d61c9bd34029,0x340d00f30d61c340,0x9ca61302daa02962,0x27b133c2962133c2,0xe42962133c2952d6,0x13c429c0e6213c70,0x29f2e621429c0e52,0x612d13aa02962130,0xd130296203e13029,0x29613407dec962ab,0xf1340a9623ce134,0xa9613429e2da9625,0x40350fa96bc14029,0x329621402971d613,0xc13293cd624edac1,0x2962130fce2962a,0x1da3fc02962130de,0x29c9613402913e6,0x9621392d029613fc,0x387d69062133dd02,0x46d62130a046d621,0x21d6d0a406213690,0xe3406219d6d0a406,0x6234043d496219bb,0x469c2d621934b8d0,0xa6230a4043d62193,0x43d450f6234043df,0x2340550f43d62340,0xa443d621934007e6,0xf6213443d7a62130,0x3443d6213443d450,0x3443d131f621031f,0x62134550f43d621,0x9ea341a62130a83d,0xa40621ea0a40621,0x672d130a406b0d13,0x19ea34621938ad40,0x406219ea0a406992,0x934dfd061972d30a,0xddd62340cfdb9621,0x219349bb96219340,0xe6c0d19340b96,0x62100d0a40621934,0x9403b6219100d479,0x93b621403b7a6261,0x6260a401a6219146,0x7d0a4062130a04cd,0x406261931d40621a,0x1340231f699138de,0x19405213331f4062,0x69919340c7d699bc,0xa30a46219340431f,0xa62ac130a469919d,0xc1347a69919da347,0xc194499bc193452a,0x346991934c7d599b,0x30af4d06999de191,0xa40621d1d0a40621,0x626ed19405291d30,0xd30a462f0d30a40,0x5219f0d347a6219f,0x31f34062650f1934,0x4d621340631f6215,0x8d30a4061340b2d3,0x3406230a4098d628,0x21340831f621731f,0x3407a68fd1340dc6,0xa621934931f0621c,0xcfd5ae6234030d7,0x17e626340cfd6234,0x21d5e37c06219130,0xba3d621913c6dca6,0x19349be7d6219139,0x49b621913b7d9b62,0x219340a31f626193,0x3407a6c0d6193406,0x61302d407a6c0d1,0x91349dd6215cd0a4,0x27e6214095d7a621,0x612d13407a626340,0x34750f613407aa1d,0xa621433d07a62191,0x850f0a40626404a7,0x1f52140950f7a621,0x3a50fb7d062130b3,0xf406213c31f40621,0x50f13407a6213d31,0x7a613407ac50f6b,0x6402bd7a6214d50f,0xa40621390d47a62,0x621e31f34062178d,0x22d7a6213f31f40,0x40621041f3406214,0x9340241f6213141f,0x7a6207d3407a621,0x19340341f62c4d34,0x40a961934e2da952,0x96bc1940a95bc193,0x34071d619340c7da,0x4d6210a40796219,0x91379b3d62191379,0xa4062130a5b0621,0x3e6130a402a60b13,0xb1934795210a404,0x5b06b626340e50f6,0x52635b0e50f62193,0xb19306b50b1935b0,0xa40621934043e60,0x2190a4043e60b193,0x34694c62146907a6,0xd062140dce7a6219,0x213402fd62130aea,0x40a5d6d0e130a406,9299945028195082]
theorem s10_l_5_9 : ae true s10_T 5 s10_d_5_9 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 197 [0x4e22f01021202010,0xf02020102e22ff96,0x217132f032f2f22,0x6232f33d3030101,0x30279b202306232f,0x2f4e1f0102691052,0xa1f2432f02332f33,0x51010120404432f0,0x3120216210702e1f,0xf202a0d02090d21,0x732f632f532f400b,0x2532f024632f0210,0x4732f02042832f0,0x402420216020202,0x3e3de3de3d616424,0x1010690140213131,0x6142420210401010,68289122]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_10 : List (List Nat) := aB s10_W 250 [0x30a4e2d621402fd5,0x4062196dd3406219,0x30a40c7d62bc190a,0xde630a4060d34d62,0x9de10a4062130a0a,0x441f62130a37e062,0x621541f340621340,0xa4e2d62130a65d0,0x4062130a023d6213,0x62130afc062bc10a,0xf1307a621402fd7a,0xe621307aade62f50,0x337e07a621407adb,0x7a62130060f7a621,0x7a741f613641f40,0x7a626ad3407a6134,0x1307a23d6244d130,0xc07a621407a61d62,0xd62130a2d7a6213f,0x162d346162d34034,0x619134068d66a19,0xa34cc068fd1321d4,0x96219340841f619d,0xc1940f95138de40f,0x140619340c7df96b,0x40f14061d62bc6dd,0xdd40619da3fc0523,0x19da337e052bc196,0x200f519da323e406,0x2193941f40619340,0xa41f56cd1323e406,0x13160f4034d61340,0x7ed0621383d7ed06,0xb0d1347ed0621ea4,0x3e1d6213e1ddfd06,0xeae1d7ed069921ea,0x6b0d13e1d7ed0621,0xb41f05213e1d000e,0x690613e1d02a5213,0x213e1dcc06213e1d,0xd0ddd621ea4053e6,0x21383d9bb9621383,0x53e621ea83d053e6,0x30c41f52181d83d0,0xa34621383d690621,0x1ea40e0e69972d1e,0xe672d1ea40e0e62,0xea3443d672d13400,0x3b1a621ea403b621,0x6234050e1a62ea40,0xcea340621ea40b2d,0x34062ea34030d621,0x1ea302d406c0d1ea,0xa34062260fea3406,0xea3e41f406d41f1e,0xa340621ea4095d61,0x61ea340a1d612d1e,0xea404a621ea433d0,0x41f621ea390d4626,0x259dea340621340f,0x2de4062ea34069d6,0x3062ac1ea34621ea,0x1ea3023d6244d1ea,0x3fc0621ea4061d62,0x4621ea30a2d621ea,0x40e0e69972d1381d,0x381d443d672d181d,0x23d62ac1381d4621,0x1381dfc0621381d0,0xddd6b0d1340e0e62,0xd1349bb96b0d1340,0xd05b0d1340b2d6b0,0xd1349b06b0d13b5,0x1306b513051f405b,0x6906151f13405b0d,0xd13251f05b0d134,0x3469061340351f5b,0x96214050e3b672d1,0xd4043d5214693bb,0x43d523403b43d620,0x24050e3b1a62403b,0x1fb96263d34dfd06,0x234dad0b96234045,0xf405551f1340ddd6,0x621349ddb9613651,0x1f1340523c3d40b9,0x1f0521340851f675,0x52130a51f521395,0x1340c51f5b51f134,0xf61d621346907e6,0x6213d51f05214093,0xd4b8d0521392d0b9,0xd052100dfb05200,0x264b8d03b62100d7,0x65b03b52646903b6,0xb403b52603b6b52,0xd60e4066403b2a56,0x2a5235bb8d0521f8,0x6137cd02a534b8d0,0x6904cd62137cd690,0xe6991a7d40496213,0x4063e61340e51f63,0x134063e496f51f13,0x4079699134360f06,0x626131d06b62131d,0x1370d062bde1306b,0x90660b131d406992,0x1469073d62131d46,0x40621f0e073d4962,0xd31d4051061f331d,0xd6295e13f0e061d2,0xe140513f0e073de3,0xf521356d6906bc06,0x13f4d69062130161,0xfa961d1d30caa962,0x390d4061d1d30460,0x51d1d3449d061d1d,0x1d346906291d306b,0x61f5291d349b0629,0x26ed40495291d302,0x469097d6264097d5,0xd4052f0d34690621,0x26ed4097d5f0d390,0xdfa62f0d469097d6,0x40dca5e62f0d4097,0x95c6130560fa9513,0x62130361f5139b0a,0xb2dc9621c8d4690,0x61340b2d2a6cde34,0x690b2d62140b2d79,0x61340a20fb2d6214,0x69098d6288d34690,0xde621341d05d5234,0x2130dde521341d0d,0x41d2b521341d2b06,0x621660f341d06213,0x41d46c626341d04a,0x40621341d4796213,0x1340561f6213461f,0xc3406c621c32b052,0x4690621c34079621,0x521c34050d621c3,0x634dad0663d9bd34,0x930d623406c30d62,0x623469030d623407,0xd066e6234050d30d,0x23e9d4030d6234da,0x9e05234030d760f6,0x6213017edde6213e,0x32b06213017e661f,0x62637c2b0621660f,0x46901e6263c3d7c0,0x5d62134cc01e6213,0x134cc05d62134690,0x139b062139bc6d52,0x6213e9e9b0611e2,0x9b0e7d6310f1349b,0x139b0a9860f623aa,0x133c9b52133c9b06,2]
theorem s10_l_5_10 : ae true s10_T 5 s10_d_5_10 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 204 [0x32f4532f271fcb0f,0x2fa32f14040732f6,0x832f40fa202620a3,0x414040100c0f40fa,0x5151242702101401,0x2120472156c0f020,0x720202040150127,0x32f1012106202021,0x21016212026120b,0x502304021070102,0x2012121e0d20501,0x7212120152c1f052,0x2fc32f0302101012,0x10916e1f3c1f02c3,0xf1031314640f03db,0xf6032e3d320168e1,0x101d32f019961c32,54063]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_11 : List (List Nat) := aB s10_W 250 [0xb0a9621960f39b06,0x9621349b6c66a139,0x1349b02a621349b7,0x9bd4d62134761f06,0xf621349b54d62134,0x7d34690621340861,0x6c62357d4690624,0xc0d1340796c0d134,0x4050d6c0d1346906,0x96133c02d05c0d13,0x134015e51302d407,0xf33c061302d46906,0x130d4dcaa9621960,0xe70e40612d133c05,0xe626170e4062136,0x40c0e4962140e2ec,0xc47962133c46c621,0xd62133c46962133,0x213f9e4062133c45,0x961f0621346947e6,0xce521340bed62134,0x52634a61f062640b,0x626abd3052acd130,0x134079613406ca1d,0x9e5134079a1d612d,0x627b35b06c613409,0xb3407967b3406c2a,0x3406267b3fb060b7,0x12d134690626a60f,0xda1d6134690a1d6,0x21b6e4f9d0613405,0x4f9d062642bf9d06,0xe621400dd80e6261,0x4080e4962642b080,0xd2b521390d2b0621,0x62acd132b0621390,0x32c2b062132b022d,0x2b79621342b6c626,0x79626342b6c62134,0x626347bd0626342b,0x635b2b0626340bed,0x2b02a660b342b062,0x50d621342b696634,0x21346957e621342b,0x9d404c6263e9d406,0xd062635b33d0623e,0x3433d02a660b3433,0x4a62acd1390d066,0x213c9d04a626390d,0x3f9e4062604a22d5,0x53d623c3d406c626,0x63c3d5b0623c3d40,0x3d40560b3c3d4062,0xa663c3d402a60b3c,0x6c4a2a6235b06c4,0xb04a626355e40634,0x68b0b3404a628b35,0x4a53d626340240f,0x63404a53d2a6235b,0x40794a6235b0794a,0x3405263fb04a60b3,0xc9626165e406219e,0x40b60f4961365e40,0x469621340e00f621,0x213b61f40621390d,0xc61f61d2d390d406,0x621346973e621340,0x34c9d062134d61f0,0xf6134c9d0c966a1,0x134e61f0621340f0,0x22d6134015e22d62,0x13f61f4061d2d340,0x42c0621340071f62,0x6267d346906167e3,0x4171f06234690fad,0x34062271f3405213,0x7d3407966a1c60f,0x371f062652e34062,0xf62c4d3407962134,0x7e340a9626340471,0x96177e34e2da9617,0x60fa9613ede4e2da,0x6dbc140a96bc140d,0xa96bc140e60fa962,0x7e340a96bc140fde,0x46962134571f0616,0x151d3450d62151d3,0x46c6251d34071d62,0x2151d347962151d3,0x46979d6213400ee6,0xd52146979d496213,0x521341ee06234071,0x306b71d5235b071d,0x71d2a50b34071d52,0xe62341ee071d6340,0x6c71d6234071d0e,0x1f621407971d6214,0xee071d6214071d67,0x6214071d0ee62141,0xf02a52140771f71d,0xc62134871f513f60,0x13fb5b6c6213fb46,0x35b06c6213fb6c52,0x6b6213470d6c621c,0x1370d6c521370d6c,0x696c62106c6bf962,0x6c62134cc6c62134,0x21306ca2d6213fc0,0x5b087e62134087e6,0x97e06213087e5213,0x521397e06b62134,0x51306ba5d521397e,0x340110f5130a8d2a,0xf02a5971f134051,0xb06b4e1306b51307,0x13087e6b621397e5,0xb5b796213fb47962,0x796213fb795213f,0x213470d79621c35b,0xd79521370d796b6,0x960b14079f962137,0x2ed1347962134697,0x7962ed0b1347962,0x13004db3d62d5d34,0x4d6213fb7904d62,0xd307904d6218a079,0xa623ec07904d62d5,0xd1340796213004df,0xb3d613ced40796bc,0x9079b3d621370d79,0x6bcd13079b3d621e,0xda1e613ced079b3d,0x2162d347962130b3,0x34025e62134cc796,0x307962ac13479621,0x621307923d6244d1,0x3fc079621407961d,0x6b6213079a2d621,0x62130a71f5213fb,0x61c3fb062135b70d,0xd3fb06261fbe9062,0x6263fb0b00f62663,0xfb4dd06213fb0b3d,0x496613fb025d6613,0xa50b13fb05213fb0,0x951306b2a513fb02,0x2135b69060b35b04,0xfb024d6213fbe906,0x5e6263d13fb06213,0x13fb4dd05213fb08,0xf1306b513fb025d5,0x2a613470d02a6170,0x170d8a061370d06b,42017898628646]
theorem s10_l_5_11 : ae true s10_T 5 s10_d_5_11 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 476 [0x10401236e32fa2d1,0x91f69e1f1030e32f,0xbbb014be1f1332fc,0x32ff91fe32f6101e,73785610560549620,0x53df2d063030343d,0xf3d63db2d01f3d01,0x102f1f1030101401,0x14f1f6a1f0143f1f,0xf01016017a1f73d0,0x101018142f038142,0x1f342f10101242f0,0x3d083d242f442f9f,0xbf1f542f121442ff,0x842f04d93d642f09,0x4d542fef1f16df1f,0x2f06642fff1f2960,0xf1342f01a3df3d24,0x616202f942f14442,0x1302faa1f04d942f,0x42f49642f1092916,0xb42f6b42fa42f01a,0x842fb3d542f04dfb,0x3d14c42f04561c2d,0x2f24c42f702f030c,0xf1902f0140910380,72340175777131010,0x2010123d010101ab,0x2f02101010201201,0x52ff42f0e42f2d4,0x2f152f2d42f19019,0x3040352f3252f025,0x52f02042b42f4240,0x2f652f2552f02024,0x121e02f452f01075,0xa52f952f852f212,0x26112f0302121241,0xd52fc52fb52f20c3,0x2f0c52f34bb52f20,0x712f612f4bd52f51,0xe52f2a12f16912f1,0x2fe52f21062ff52f,0xd12f1162ff52f016,0x2f12fe12f1062f6,0xf10522f10210d3d1,0x22f0722f13102622,0xf194014d201214d8,0x6019452fd42f02b1,0x4b1f362f10552f20,0x42f562f0a462fea0,0xd615b1f762f662f8,0x42f6b1f862f16014,0xa62f01962f6652ff,0x362f752f052f7b1f,0x2d2d862fc01f462f,0x2c62f02b62f562f6,0xf0af22f020b1f026,0x60e62f60d00fd62,0xea1f060032fda1f6,0x4012e62fd62f132f,0x2f0f62f852f40201,99582553863]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_12 : List (List Nat) := aB s10_W 162 [0x4d626370d0e7d6,0x26170d0f9621370d,0x370d0521370d0496,0x2a521370d02a60b1,0x62136906b61370d0,0xd0a0e621370d8a0,0x62e5e1370d062137,0x370d0621370d0e7d,0x370d0c71f6b71f21,0x6b621370d0f9621,0xa60b1346906213cc,0x264690f961346902,0x5d02a5162d3402a6,0x1e4626121e40613b,0x26ac147dd626ac12,0x392d062ac13425e6,0x34062130010f5261,0x2ed13402a62270f1,0x70f02a51340d71f5,0x2a513e71f02a5133,0x3570f6906130470f,0x906213670f690621,0xf13469062ee1346,0x97fd6213407fd677,0x90621347fd521346,0x136909fd62133ee6,0x870f621340f71f62,0x213469afd6213469,0x3469062134081f06,0xf64de1346906c6e1,0xbd34690621340181,0x6906213d6e690620,0x258d346906213e6e,0x9970f625de134696,0x626de13690621346,0x69061d621369032e,0x1d623469071d6214,0x4693bd4962146907,0xd496214050e49621,0x4281f049621469d4,0x6213b70f0a70f621,0x9086e621210f4690,0x613381f469062346,0xfc70f6134690481f,0x4581f69062130d70,0xa8d6213ead690621,0xd0e1346906213690,0xe70f06134690a5d6,0x160e46906f70f134,0x6906213681f69062,0x80f346906213781f,0x61340280f180f620,0x981f6213881f690,0x214690a81f621369,0xd8d69624ee346906,0xf62134693bd62134,0x46901bd621340b81,0x54d6213469d4d623,0x277d346906213469,0x693ed6213466d696,0x6213b5d69062134,0xac13469621365d69,0x36906213469e2d62,0x621369023d6244d1,0x13fc69062bc14690,0xfdfa6213690a2d62,0x21347fd50d621309,0xafd621350d9fdfa6,0xe134050d6213450d,0xd6213d6e050d6c6,0x50d71d6213e6e05,0x2d6213fc050d6214,0x8ed0ae06213050da,0x31e6213c81f05213,0x41e380f062130afd,0x574d134480f06213,0x162d3406d81f1340,0x6cad134a2e0674d,0xf81f6213e81fa2e,0x621340091f62134,0x580f04962134580f,0x34621407dd496214,0x121e44962270fac1,0xd62ac147dd4962ac,0x92d049621348cee2,0x6134191f068d6213,0x68d6134068d291f,0x68d491f6391f134,0x8d62135eecc06134,0x3591fcc06134cc06,0x30a406bc14cc0521,0x6226d4ed130626ee,0x6d3cd6226d1303cd,0x26d4edac13621303,0xcd624edac1336d62,0x36d3cd6226dac133,0x226d1321e462ac13,0x401d6226d13436d6,0x347dd36d626dac13,0xd0c951da392d0521,0x21392d410f061392,0x91f621691f392d06,0x2d0510f621392d07,0x627ee1392d062139,0xd9a0521392d0680f,5509448301089682]
theorem s10_l_5_12 : ae true s10_T 5 s10_d_5_12 := au (nl := 620) (nx := s10_x_4) (aC s10_P_5 169 [0x4d372f49a52f272f,0x210252f490272f21,0xf1372f172f072f21,0x1f572f1272f99472,0xf1672f021012041b,0xf3772f013fc0f672,0x71f3210120121922,0xb1f1430101737374,0x872f1010872f209,0x1972f03972f2012,0x72f04018b1f04201,0x1b72f7b72f3704a,0x3d72fc72f0130101,0xf72ff72ff72fe72f,0xf04010140319e72f,73471703924275826,0x182ffa0082f082f5,0x582f482f382f282f,0x10d00f0682f1110f,0xf582f0101010782f,1922]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5 : List (List Nat) := ((((((((((((s10_d_5_0 ++ s10_d_5_1) ++ s10_d_5_2) ++ s10_d_5_3) ++ s10_d_5_4) ++ s10_d_5_5) ++ s10_d_5_6) ++ s10_d_5_7) ++ s10_d_5_8) ++ s10_d_5_9) ++ s10_d_5_10) ++ s10_d_5_11) ++ s10_d_5_12)
theorem s10_l_5 : ae true s10_T 5 s10_d_5 := (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac s10_l_5_0 s10_l_5_1) s10_l_5_2) s10_l_5_3) s10_l_5_4) s10_l_5_5) s10_l_5_6) s10_l_5_7) s10_l_5_8) s10_l_5_9) s10_l_5_10) s10_l_5_11) s10_l_5_12)
def s10_x_5 := af s10_d_5
theorem s10_n_5 : 3162 = s10_d_5.length := by decide +kernel
set_option maxRecDepth 16384 in
def s10_P_6 : List (List Nat) := [[0,2,1,3,4,7,6,10,5,12,13,15,14,18,19,17],[16,23,22,20,21,36,24,26,30,27,1132,1353,25,9,1690,2322],[1129,1243,1352,1354,1675,1697,28,29,31,32,33,290,335,350,356,391],[602,691,2012,817,8,992,1131,2404,73,194,785,826,828,831,908,1197],[1202,2016,67,78,79,87,125,143,187,196,233,234,346,798,813,829],[835,842,1001,1128,1130,1196,1200,1245,1251,1355,1475,1500,1686,1729,1945,1972],[2011,2055,2069,2326,2344,2400,3014,59,65,66,74,75,76,80,83,85],[88,89,94,102,105,218,267,342,377,479,592,804,836,841,847,852],[861,878,909,1027,1035,1058,1059,1127,1134,1141,1149,1194,1195,1198,1203,1217],[1363,1364,1365,1384,1474,1477,1591,1607,1652,1653,1654,1655,1656,1659,1661,1665],[1666,1669,1671,1862,1863,1869,1921,1946,1984,1987,1989,1990,1991,2013,2018,2054],[2058,2225,2239,2387,2411,2412,2416,2513,2581,2591,2600,2675,37,48,50,51],[52,56,57,58,60,62,63,68,69,70,71,72,77,81,82,84],[86,90,96,97,99,100,112,121,123,131,145,152,157,162,188,191],[192,208,219,227,228,229,319,320,321,331,333,347,348,352,353,367],[378,383,386,433,434,435,438,468,469,485,488,504,511,513,517,524],[526,528,534,552,585,618,689,690,709,718,719,723,725,737,743,744],[757,761,762,774,784,787,791,800,802,805,806,807,808,810,815,837],[844,855,869,874,886,891,901,907,920,945,970,982,983,994,1002,1003],[1028,1029,1030,1037,1038,1040,1041,1042,1043,1046,1054,1055,1056,1057,1060,1061],[1062,1064,1068,1070,1076,1077,1083,1091,1095,1126,1155,1205,1212,1213,1242,1255],[1260,1267,1274,1276,1277,1278,1279,1280,1281,1284,1288,1291,1356,1358,1376,1385],[1396,1470,1476,1478,1481,1505,1519,1537,1550,1553,1582,1584,1585,1586,1587,1589],[1640,1658,1660,1663,1664,1677,1679,1688,1689,1694,1698,1702,1714,1720,1722,1728],[1741,1743,1796,1804,1819,1830,1831,1853,1885,1942,1953,1956,1968,1974,2019,2020],[2024,2030,2039,2040,2047,2048,2056,2057,2068,2070,2076,2088,2096,2113,2140,2147],[2152,2164,2166,2192,2196,2198,2200,2201,2203,2241,2243,2270,2288,2289,2295,2296],[2314,2320,2321,2323,2325,2329,2330,2334,2335,2336,2339,2341,2343,2363,2376,2386],[2405,2415,2418,2419,2430,2432,2439,2455,2477,2499,2504,2520,2521,2565,2597,2607],[2617,2629,2718,2720,2729,2747,2748,2757,2795,2863,2867,2870,2873,2875,2917,2974],[2975,2979,3015,3046,3085,3177]]
def s10_d_6_0 : List (List Nat) := aB s10_W 212 [0x1302909621830096,0x1300962191300962,0xd370621300949626,0x40296218340621bf,0x972191bfd3407213,0x1f1340621bfd3404,0x621bfd3402ae7289,0x91f13406213402ae,0x8ee621340a91f629,0x21913408ee721370,0xe183407283e13706,0x6283e1340297283,0x62683e3406219134,0x40c91f621b91f340,0x29721834072e7213,0x634072e62134072e,0x183407a7e2137062,0x5a7e21340297a7e2,0x37016d4972130ccd,0x16d721340610f621,0x34016dd972191834,0xdfa7213d91f40621,0x30a4016d72134016,0xe49721340e91f621,0x213403ae6213403a,0xd3706213469016d7,0x370621378a062132,0x9613d2137062d0d1,0x2183700972137390,0x2137095621837096,0x7290962137029097,0x962191370097213,0x6213709b96219137,0x300903d6213e9009,0x9521300980d621,0x9713009895139a,0x6213700949726137,0x2137094962613709,0x59137407213408c6,0xa137406259374062,0xa039721913743973,0x721370390c72137a,0xd403972137039a9,0x6213403980d7213a,0x34039897139a4039,0x4039713403989621,0x5c79921837472617,0x7218377c07218374,0x837aa072183785d0,0x72c072183700c721,0x407218370a972183,0xd6218e94062183e9,0x18341d4072184003,0x80d72183a0d4072,0x8971839a40621834,0x718340896218340,0x213740d9728b1374,0xb13740721320d406,0x7c05799213745724,0xc72137aa0572137,0x7213705a97213705,0x3a0d4057213e9405,0x405621340580d721,0x896213405897139a,0x4972617405713405,0x72bb137407217405,0x7429b97219137429,0xc72137aa0297213,0x1372c02972137029,0x402962137029a972,0x9721402903d621e9,0x2980d7213a0d402,0x897139a402962134,0x1340298962134029,0x70a3d72191377c07,0x219137b7d0721913,0xe9407219137093e7,0x219134003d721913,0x4080d62193a0d406,0x6219133c4072193,0x19134089619139a4,0x37407a7261937407,0x3740621ea3740721,0x9721377c0b97b0d1,0x39a40b96213e940b,0x3e94071340b98961,0x7992134003d79921,0x1d3740721374073d,0x5c6291d3740621d,0xc71370a95c61372c,0x13741d06213e9405,0x21c370521c137062,0xcd213706237030d5,0xc08952137c003d62,0x6d06261377c07137,0x62a3e137062137c,0x13e90a3d611e2137,0x5cd370621373c062,0x9aa062137095d621,0xc895139aaa05213e,0x706213790d061300,0x52137022d62178d3,0x6a1372c06132c089,0x1370a96213e90a96,0x40721341de94076a,0x25a3e940625a13e9,0x625a340525a13406,0xe94035d6213403fd,0x3e9407234035d523,0x62613e9407d9d21,0x721e940496261e94,0xae134066a213e940,0x3d621340780f624,0x6214003d49626140,0x340e1e621880f340,0x80d623a0d4049621,0x966139a406234049,0x661340896139a404,0x1374079713404989,0x3eb407261375b072,0x402a7213eb406261,0x6907137402a66137,0xd721375e40621374,557269076]
theorem s10_l_6_0 : ae true s10_T 6 s10_d_6_0 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 2039 [0x69602ea10da11909,0xda028102f9101691,72252212153131272,0x10702010f91b1061,0x109102220f100910,0x42320f1024310240,89105548672303361,0x30641210170220f4,0x16023131703031c9,0x310128013142123,72412807198413828,0x70231c9320164041,0x131620f037d10103,0x2060312502010318,0x2820f1720f850210,0x20f10850a20f920f,0x43b20f13c20f602b,0x20fd20fdad20f102,0x91620f4ea0337d0e,0x2fa7f9f20f102426,0x2101e20f0320f30,0x71b317c20f03c91,0x47d129818129021,0x7d031232102130f1,0x32530f3877d67d35,0xd730f030323630f0,0x202e1da7d97d0387,0xc7dd30f02031b7d0,0x82960326040f2d7d,0x3202df1d35997d1,0x7d3820357d19c323,0x9319108df7d2191e,0xd091918d0919c7d0,0x829832012dfb2828,0x49d7d3120222d809,0x1210bcac38d2932d,0x58d48d142d802193,0x369a7d3691692120,0x2e1d68d320252d30,0x678d267d02062d68,0x82d802872dfb3cc0,0xd80202177d016083,0x159040f259159188,0x42d32d18de7d032d,0x92dd50fc50fb50f2,0x981a8d98d606f50f,0x68d1491202260f14,0xd62192d020b8d78d,0x7d562c8d62d38d28,0x8d99730f020648df,0xf102b7d87d1058d0,0xa2dfb80ccac9c560,0x20621760f79198d,0xf292d8b2d303860f,0x6b8da8dbc347da60,0x203023032010c8d,0xb60f850323403803,0xc60f349353493493,0xf3020e60fd60ff1d,0x8170f404d8d34f60,0x35370f270f302d89,0x3670f434570f470f,0x3030308870f770f,0xda70f59b60fe8d03,0x20d60f4901c70ff8,0xf4959102e70f31dc,0xf49102f70f60e60,0xf60f01d8d0252047,0x2532040214031592,0x523670f432e8d563,0x1023080f53e70f53,0x302320520770f62,0x870f170f30329953,0xff70f399a70f3990,0xf3f8d9c0c60f180,0x390280f190180f08,0x29339480f09d0193,0xf13780f1680f580f,0xf20a80f980f10880,0xfd80f210c80fb80,0x219d090f101ece8,0x23920290f09d2119,0x490f390f291318d0,0x9480f280f31e7d09,0x29290fa80f091210,0xf29d790f690f590f,0x1319a90f12101990,0x90f0b90f12012109,0x39f7d09428d2101c,0x539b80f09393535,0xd092019d20210104,0x9939908d09202019,0xf090880f09780f3,0x21fbe90f39d099d8,0x2020239d4210129d,0x990fe80fc80f12d0,0x598e90f4c90fa90f,0x5929529592959291,0xa0ff90f60242029,0x4049d41a0f20222d,0x4a0f359094903a0f,0x5907a0f16a0f5a0f,0xf591029a0f8a0f1,0x95925995949102aa,0x2ca0fba0f1332d0,0xfda0f11a0f0149d,0xfa0f38d0402140ea,0xa0f5350400956525,0x21021b0f0b0f5299,0x9929952920205206,0x3990993a0f009990,0xf2b0faa0f296a0f,0xfd94b0fac0f90f3b,0xa0fbc0a0f2b0f0b0,0x52d3b0f1b0ffa0fe,0xf4210315b0f2103,0xf8b0f7b0f69026b,0x1fc20310ab0f109b,0xeb0f69210db0f59d,0x79d20202169d6031,0x142d5b0f323093a9,0x68d31312179d59d3,0x3136930312017b0f,0xa93548d3043a9309,0x269d6020313db0f,0x6b0f323030969d3,0xfab0f8b0f39958d3,0x3c0f0c021c0f0eb0,0x20e1d2423030800d,0xd6c0f5c0f0304259,0x17b0f78d30120329,0x2437c0f010201023,0x6462102032462d24,0xfa70f028c0f43242,0x39d39c0f020998b0,0xc0f2f8dcc990ac0f,0x20239c0f4bc0f216,0x8c0f9b0f72d59010,0x1cc0f21082dac0f,0x210108ec0fdc0f21,0x11d0f89d021fc0f0,0xf3101592022d0f60,0x89d46242fc0fcc0,0xc0f30202543dc0f4,0x20ab0f990299399e,0x50503d0f592280f0,0xf21050592102501,0x3921616d0f5d0f4d,0x20217d0f02101080,0x69925204d0f650b9,0xf29909d020205d0f,0xd0f6d0f3060598d0,0x9d0f8d0f2480f027,0x90120c2d0c212030,0x10c2d0f1c0f99d00,0xd0f0202379020790,0xfdd0f64a0f580f3c,0x79fd0f0790320ed0,0xf3021e0f0e0f602,0x20232606025a0f68,0xf780f399d031310,0xf31279fd0f0206a,0x302130300d10202e,0x3131321036063030,0xb9da9d2313fcdc0,0x216e0f32c9d12121,0xa80f59a9d28a0f30,0x8e0f21c9d7e0f59d,0xf9a0fb80fe70fb9d,0xa0fd80ff70f20db0,0x23130525ec0eb0fa,0xbe0f321020d10d25,0x10d23ce0f2502321,0x520dce0f069d19d5,0xd290f02159259232,0xfee0fde0f8d0f279,0xf990230200f0ffe0,0x935921f0f020f0,0x938e0f20902f0f12,0xb50f33f0f2379235,0xf379690fba0f2f0f,0x79235f0f2de0f4f0,0x1242c50f7f0f6f0f,0x9204242420479204,0xfba0f390f3d50f7,0x99d0f3d0f9f0f48f,0x43bf0f2ee0faf0f7,0x27923210df0fcf0f,0xa0f03f50f279392d,0xf490f302323790fc,0x2025f0f1fe0f2ca0,0x98def0f232425931,0xf21ff0f29d26c0f1,0x201f101f23279001,0xf0f23237a8d2323,0x3031260f202bf0f1,0x1212131204101214,0xb8d230371301f312,0x3021319102301201,0x3027903401f0da0f,0x8d501f342120ea0f,0x40b0f080f62fa0fc,0x701f42679601f452,0xf3624625801f3242,0x2b0f180f020241b0,0x920901f39d999c0f,0x2099a01f30303207,0xd02020303b0f3023,0xf601f1ff0f4b0fa2,0x1d2d791001f79901,0x27921d2d7902042,72468876377464611,0x22e0f120d2d2bc0f,0x320d01f279279279,0x3a1101f2103a0240,0x1010e01f2021c01f,0x2020b2d21ef0f210,0x1f401f301f201f0,0x31a60f2a01f801f5,45367698208]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1 : List (List Nat) := aB s10_W 195 [0x374cc07213efd406,0x708c62130be40621,0x37029621308c5213,0x5937052591370621,0xa213706237010d52,0x1370e0d53a137053,0x1913739621837396,0x80d72137a0d03972,0x1379a03962137039,0x398962137039897,0x3949626170396137,0x971b213703972170,0x218372962137039c,0x83701a7219183707,0x1837699218370721,0x70dc7218375c6992,0x90621837e9072183,0x72187003d62187e,0x837a0d072183741d,0x9a0721837080d721,0x89718379a0621837,0x718370896218370,0x2183704972183ab7,0x370f97218321d707,0x70621842d3707218,0x96218370d9728b13,0x21828d370721370d,0x37001d7add213706,0x37072137001d6218,0x971b218370721da8,0x1837060d7218370c,0x320d05213720d062,0x4b13706218370621,0x37295614d2137062,0x7e90579921375621,0xd72137a0d057213,0x71379a0562137058,0x1370589621370589,0x2617056213ab7057,0x1705496213705497,0x137057213705f972,0x3706213705c971b2,0x370621370fa62bb1,0x9721370b4d637d21,0x1913729621913702,0x1a297213729b962,0x9799213702972137,0x17e9029621370dc2,0xd029721702903d62,0x13702980d72137a0,0xa029621379a02972,0x9621370298971379,0x1da3702971370298,0x29c971b213702972,0x213702960d721370,0x1d6d37062130f5e5,0x913707213708cd62,0x5c69921913769921,0x219137e907219137,0xa0d06219137003d7,0x721937080d621937,0x1379a062191373c0,0x1370719137089619,0x497261937062619,0x72193704c6219137,0x130a706219130a70,0x70fa728b19137072,0x621913707a721913,0xa21913707213707a,0xa37062191370f976,0x721937060d6219d,0xd21370606d219137,0x4d6219137034d706,0x5213702e06213703,0x621ea370621302e0,0x2191370621381d70,0xd13705b0d213706,0x2137b9672d13705b,0xb962137e90b9799,0x971370b98961379a,0x370b9f972137049b,0xd7052100d370621,0x703b5213703b6210,0xf91f5263701a621,0x51e621a7d3706213,0x7992137e90721370,0x379a06992137003d,0x3707991370896991,0x6992137049799261,0x137011d66a991370,0x73d621331d70699,0xc96991da37062137,0x621370b3e6991370,0x213fcd052137fcd0,0x348d70621d1d3706,0xd3705291d1370621,0x137062f0d3705291,0x5c62137e905c7992,0x71370895c61379a0,0xc8d370621370495c,0x70dc621370b2d621,0x6213741de9076a13,0x137e907213e9003d,0x370625a37e90625a,0x3fd625a370525a1,0xd5237e9035d62137,0x9d2137e907237035,0x980f6d9d213706d,0x96213a0de9062137,0x713e90895213e908,638811792]
theorem s10_l_6_1 : ae true s10_T 6 s10_d_6_1 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 2136 [0x39020301f0f21202,0x1f30349820232020,0x1f38382011f032f0,0x11f5311f211f3811,0x38711f611f511f34,0x1f3a11f5911f811f,0x11f13d11f8c11fb1,0xf021f53131f11f3e,0x832b131023131121,0x521f421f3321ff1d,0x3131721f621ff01f,0xd820921f821f5131,0xc21f5b21fa21f302,0x5313131e21fd21f3,0x31f02802031ff21f,0x8050503020505081,0x5431f303331f231f,0x3631f13011f0531f,0xf13286205030731f,0xf1313231f131f831,0x822bd11f111f8931,0x1fb31f8331f0a31f,0xd1e31fd31f59dcc3,0x341f241ff9de9dd9,0xc2321f211f0521f5,0xf01f2441f3b31f1d,0x431f2421f311f591,0x32531f53541fc31f,0x5352c21f621f411f,0x41f3441f535d31f3,0x520d21f511f2026,0x11f3995011f30232,0x3993992e21f721f6,0x1741f541f399e31f,0x1631f012e11f711f,0x1f641f13e9dd9d9c,0xf11f37173231374,0x21f37f9d37731f03,0x1f3841f2020821f0,0x21f121f3a41f1094,0x2b8da0ad13183209,0xe41f1311ad21c41f,0xf102058051f03b10,0x451f351f0251f151,0x2d53551f531819ec,0x30d951f851f751fe,0x4bd51f13ad2ad232,0x261f15ad4ad0f51f,0x61f55b12361f14b2,0x1761f661f2918d35,0x51f309e7d313861f,0xa61f961f291f51f1,0xfd61fc61f091b61f,0x121091071f6ade61,0x93171f109251f109,0x71f10271f1210931,0xd571f471f20c61f3,0xc771f671f28d20c2,0xd871f124ad351f1e,0xadc71fb71f7ad2f2,0x209f2d353509f7d4,0x25471f09e71fd71f,0x51f210191081f8ad,0xd20f2d20d61f5ad4,0xd202009f2d181f5a,0x861f093993990908,0x9671f99d271fe61f,0x81f481f381f9ad09,0x16b5681f3130d735,0x1214a14a6ade2dfb,0x81f0126b19ad8ad2,0x20c2d233b170ad28,0x931f712dea202101,0x1f751f051f1ad0ad,0x1f571f171f071f26,0xf981f1381f081f77,0xad1010851f30da81,0x1951f23101204a07,0xf561f0210620105b,0xf092ad1b81f01b71,0x2e81f10d81f1c81,0x1f120981f209f81f,0x1191f0a81f23ad09,0x2128291f38598012,0x29188d20491f391f,0xf29791f5691f591f,0x8b91fa91f991f891,0x1fd91fc91f29188d,0xf1a1f0a1f5f91fe9,0x5a1f4a1f3a1f12a1,0x18a1f7a1f56a1f15,0x81026b101094b109,0xfba1faa1f9a1f22d,0xea1f491f2da1fca1,0x505050512101fa1f,0x1f13831f10505020,0x1f4b291f5313139a,0x31badaad490b1faa,0xb1f32d388d09cad5,0x1f0da1f1dad5b1f4,0xf8b1f7b1f1ba1f59,0xca1f691f491f29b1,0x1f295bb1fab1f38d,0x352952ea1f509579,0x1fcb1f298b1f5295,0xf202891f491020db,0xeb1f9920205990b1,0xf00999991f299935,0xdad3992999099fa1,0x1f0c1ffb1fab1f29,0xa1fa91f173581f2a,0x9aad1c1fac102103,0x481f17fb1fcb1f1d,0x91f7172c1f134a1f,0x9b1fbadbc705a1fb,0x681f0c1fdb1fbb1f,0x3c1f2017a1f6a1f3,0x8a1f5c1f14c1f029,0x1036c1f52d1cad20,0x1318c1f7c1f21210,0x920213b319c1f012,0x3060ac1f1010373f,0x8131010303035b01,0xc1f021010800d013,0x9fcec1fdc1fcc1fb,0x1f1d1f10d1ffc1f6,0x6d1ffadead3d1f2d,0x1f8d1f17d1f0102b,0x50214b832b13109d,0xd316c1f323093101,0x1fad1f7d1fbc1f42,0x8d31312131cd1fbd,0xf1fc3203131cc1f6,0x91210dd1fad1fdc1,0xc1f231ed1fec1f36,0x360e1f309303d23a,0xffc1f35348d27c1f,0x202021dd1f03d8d1,0x903d302003dbd1f,0x99358d08c1f32303,0xd1fcd1f9d1f0d1f3,0x1f3ead11e1f0231e,0xe1f3133e1f10312e,0x102828fad0120214,0x2d0bd20580210212,0xbd0807e1f206e1fe,81110843665686561,0x1f0c32ae1fbc1f08,0xe1fde1fa9dce1fbe,0xf78d3031800d6ade,0xdc1fb31f01231cc1,0xf1f20ce1ffe1f212,0xc1fc31f62d212130,0x1f212032f1f1f1fe,0xc1fd31f623f1f01f,0xfb9d3f1f0f1f252f,0x1f0255f1f8ad34f1,0x1fde1f29920d1fe3,0x7f1f9ad326f1f02f,0x29f1f2bd82d9d992,0xcc1bf1f23181af1f,0xf1f2ee1f0bd12e9d,0x1f6f1f4f1fdf1f1c,0xd1002f218183bdef,0x81202f3f9d83184b,0xd1f0812102302f12,0x12fa3402fef1f181,0xfaf1f320218c41f3,0xd1402f25bd2bd241,0x341f14bd602f231a,0x2f12d1f3182702f3,0xd120281802f21270,0x1f5f1f6e1f3d1f72,0x2f21902f80202f7f,0x2d02f6bd0b02fa0,0x5028bd3bdf02f7bd,0x51112f21bd508ead,0x2412f312f8bd212f,0xbd512f2fad505801,0x324a026025412f9,0x803102512f02801,0x2310106d1f80202,0xd1080621812f712f,0xb12fa12f912f1882,0x10e12f1d12fc12f2,0x803102313131026b,0x505025021313122b,0x2f0022f521f12f80,0x2860505122f1271,0x3b12f1051208912f,0xf012f12fa12f812f,0x22f5322f2222f7d1,0xd1f56253c12f5620,0x9d12f302712f9928,0x22f29d1f99029939,0x2122f3e12f036b13,0x2102010522f7422f,0x3b3722f2102622f1,0xabd2123e41f70231,0xd12120abd27922f3,0x812a22f121012ab,0x151f802162121608,0x8592c22f5050b22f,0x125351f0251f5010,0xf02020257ad36252,0x10d0c22f20b1f451,0xe2d0bdaadd22f032,0x50502f22f12e22f8,0x32f30bad5050032f,81960904078524673,81351779567147010,0x2f357e1f551f3525,0x532f53f22f185243,0x52832f732f632f12,0x52ad0132f1d22f50,0xa32f51932f1bd258,0x2f2cad3ad0801210,0xd51f025080132053,0x21b32f6231306828,0x2fd32f1068c32f26,0x42f10042ff32f2e3,0x23139e1f18131021,0xf80310242f128010,0xf542f442f2021342,0x8280202742f10642,0x32f0503125284b02,0x2342fd32fb32f3e,0x565bbd2842ff51f1,0x4ad05542f253f32f,0x3042f0c32f202025,0xd2995ad0202642f0,0xf2242f063a42f0bb,0xf621215b32167b42,0x3210121202123361,0x2f09d42fc42f1359,0xd3f42f23131321e4,0xf3252f2379152f13,0x2a61fb50f4b1fc42,0xf552f452f323352f,0x50f852f752f79652,0x9200c1222fae1f2c,0x2379b52f27b952f7,0xd50f79d52fc52f23,0x52fe52f4b1f661f3,0x2fb22f2162f062ff,0x462f362f262f7984,0xf762f662f23562f2,0x2792314a1962f862,0xfd42f32793cbd92d,0x2f232b61ff50f5b1,0x52f25b1f761f30b6,0x232601201c62f203,0x9d0320d62f2314a0,0x3dce1fad1fc61f2a,0x9e62f2321f42f7b1,0x2bd1fd61f0212125,0xf362f552fbbdc22f,0x2fbbd23f62f23c62,0xf3172f23172f2307,0xf861f30dad99de42,0xfde1f2cd1fdade61,0xfb52f652f152f322,0x272fb62f2cbd3462,0xd312792472f3372f,5991247064851]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_2 : List (List Nat) := aB s10_W 185 [0x17e904962617e906,0x137066a2137e9072,0x621370780f624ae,0x1370a4e60a1f2137,0x3d4962617003d62,0xe621880f37062170,0x139aa0d0521370e1,0x80d895237a0d0496,0x70623704980d6130,0x521370eae621fae3,0x6a1379a06139a089,0x90d9a061379a0f96,0xae61fae379a06137,0x661379a061379a0e,0xa13708961379a049,0x890fd61370f98966,0x6137089980f61370,0x1370896137089a4e,0x1d37061370498966,0xab70621370496215,0x7eb0721370796263,0xeb062137eb062613,0xb3d6213eb052613,0x4962613704972613,0xf976a26170626370,0x626170f96261370,0x7060b1370560b137,0x62613702a7c3e213,0x5213702a6613702a,0x213769049713702a,0x7050d49721376906,0x3706213775e06213,0x674d21370497261,0x213704bd674d2137,0x137049723704c496,0x9f966a21704966a2,0xd52137d8d0621704,0x621373bd52137d8,0x52162d3752162d37,0x621370f962137d3e,0x37054d66a1321d70,0xd066a2137efd0721,0x66a1370f962137ef,0x37cc0f97213709ad,0x89df972137cc0621,0x621370be0621370,0x66a213706258d137,0xa370f96137011df9,0x66d061370c9f961d,0x3706213aae052137,0x7e2d52ac13752ac1,0x137062130f6d5213,0x7061d62bc17052bc,0xecd05217061d5213,0x37062137a4d06213,0x6213d3d70621d2d,0x219ee3706213792e,0x7e30096213b7e706,0x72191c7e340721c,0x1f134069921c7e34,0x9621340c10f621a,0x913d7e407213d7e0,0x40699213d7e40721,0x1340d10f622a1f13,0x834072e3e1300962,0x2e3e13402972e3e1,0x3b2e40726e3e3406,0x6213b2e40297218,0x3404a1f6213a1f34,0x83407263b2e40621,0xaee21340297aee21,0x84d721300984d497,0x34084dd979921834,0x62191342984d721,0x4084d2a62135a1f4,0x84d721340e10f613,0x136a1f4062134690,0x84d7213407a1f62,0x621832d4062134cc,0x32d34072132d4029,0x62132d30ca62191,0x32d34049726132d4,0x34062132d4049621,0x32d34082e72a80f1,0xb8a072134082e621,0x721348a05721349,0x621848a06218348a,0x91348a072148a029,0x8a0621348a0b9721,0xf7d1348a0721f1d3,0x40d7d62f7d134062,0x405f2d1348a06213,0x61348a029d6f2d13,0xd2138a062138a04a,0x48a06261348a0740,0x3972148a0496261,0xd0d1834072d0d134,0x402972d0d1340572,0x219d0d34062d0d13,0x34045d526d0d3406,0x4ec072134ec03971,0x2972134ec0572183,0x21934ec062134ec0,0x401dd621b80f3406,0x403972634ec06213,0x13d218340713d213,0x34029713d2134057,89264061054795041]
theorem s10_l_6_2 : ae true s10_T 6 s10_d_6_2 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1580 [0x672f6adee1f298d1,0xf23372f772f27901,0x3a8d72323972f872,0xf20562f472fe62f2,0x12130312260f1f62,81383270203340722,0x1212121021203601,0x30371b72f3121212,0x32127b121210b8d2,0x30216e0f3c72f212,0x471f441fb9d27b1f,0xd72f0f1fdd1f8b1f,0x29b1f3037923e72f,0xbd20d72f2e62f321,0xd1fab1f671f541fc,0x82f323f72f2f1fe,0x1216f72f2bb1fc8d,0x82f2562321be0f32,0x203df2d510d26231,0x282f7ad5020d182f,0x65210235382f3232,0x6482f10d2525c71f,0x71f56482f23d71f5,0x235682f3232582fd,0x1f641f623182f256,0x2782f8ad524f1fcb,0x2fa82f79982f882f,0x82f325c82f3232b8,0x23d72f2db1f362d,0xf62fe82f09902302,0x99092f0202f82f02,0xf010d202030192f3,0xeb1f181f02603292,0x92f399392f02072f,0x99592f030492f21,0xf2172f02020f82f2,0xfb1f741f0792f692,0xf2892f9ad9926f1f,0x2f992f279372f272,0xbd399b92f32323a9,0xf2472f0c1f30232c,0x13b3213132303f72,0xf13c92f121037023,0xd102310121210d92,0x82f672f2bd1c1fa2,0x72f692f2792892f7,0x23992fa82f217917,0x1f2760f014a1e92f,0xd792ff92f27921cf,0x2fb82f2792792113,0x2f790a2f772f13a9,0xa2f3a2f1212a2f1a,0xf7a2f16a2f25a2f4,0x10aa2f14a9a2f8a2,0x22fa22f2df1f9f1f,0x262f952f2113d21e,0xfda2fca2f279ba2f,0x4a2f1c92ffa2fea2,0x7b12120b2f125a2f,0x4a2fdbd212121212,0x135a2f1313121ebd,0x2f20212012121013,0xa2f23bd02102030b,0x126a2f1212160233,0x210002f2168b1212,0x207a2f28b024b2f0,0x72f10205b2f692f1,0xbd128a2f1e92f3a8,72638596542877965,0xf2792f017b2f0202,0xbf1f102109b2f8b2,0x37313ebd121572f2,0x422f4bd3737b2d1b,0x922f024ab42f032f,0x2f972f2026b10712,0x2fc82f082fe72fb7,0x60f037ab2f33b1b9,0x27b1210d82f2323a,0x2f0120208b212121,0xb2f321cb2f0232bb,0x6101212d92f1320d,0x1020203037232720,0x32330d5628021212,0x86eb2f2530d32101,0xeb2f310120215b02,0x26bd101202fb2f1,0xe82f282f0902f101,0x3202232f04a13032,81117720509689633,0x301012a02f026bd,0x200c2f7bd212024a,0xc2f1c2f1092f382f,0x192f2323203105b2,0x232017bdd02f023,0xc2f2fb2f1301218b,0x4c2f28bd021c2f03,81103014084984065,0xc2f332f210216216,0x132021e1fb81f503,0x27c2f6c2f526253,0x2f22e1fc81f52028,0xd212104c2f932f11,0xa32f21212f2021fb,0xd81f50218c2f3fbd,0x1f24a20259c2f323,0xf03e1f3c1ff81f84,0x1210231324e1fa41,0xc2f108b21212ac2f,0x1325191f025c1f3b,0x119231cc2f021020,0x504013602dc2f10,0xf230c94042420121,0x1020cd1016937dc2,0x1201215031813040,0x2170cd230c940424,0x140140400cd12180,0x2f01cd1012421212,0x370231c93201310d,0xf502102020232012,0x41cd4bb20f0cd1d2,84391980124030640,0xf203c90218b20201,0x20213bf20f371d2,0x102d2f1011915b02,0x4d2f2cd10102cd10,72340184851714066,72846412816305409,0x64021013cd0747d,0x1913010130f40121,0x2f53190319127d2f,0x57d1399d2f49138d,0x49191bd2fad2f319,0xf191ed2fdd2fcd2f,0x302e2f4cd0e2ffd2,0x36931303e2f36919,0x40ad2f67d269369,0x4cd5e2f3604e2f23,0xf77d26036e2f0312,0x340303130120bd2,0x3024024104530f03,0x2f30303604031240,0x3603dd2f08d2f7d,0x3608d2f9d2f3630f,0x35cd6363ed2f6352,0x2f03603fd2f206cd,0x303603630e2f29e,0x5e2f087d10630312,0x9e2f60301ae2f4cd,0x70303ce2f063be2f,0x597d204040260303,0xf3902041ee2fde2f,0x2f0f2f5040402fe2,0xd2f2fa9a7d12041f,0xb9403f2f404040e1,0xf4020f2fde2fb7d0,0x2fd30f04040404f2,0xcd2f2f1f2ffe2fee,0x97f2f3126f2f0217,0x9cd8cd208f2f1010,0x2f1cf2f29bf2f021,0xfff2f20310ef2fdf,0xcd02003f01021cf2,0x2313091201103f8,0x2f7f2f02790df2f3,0x2303f03203f8cdef,0xc7d1202403f02020,0x3fd7d20202106120,0x2acd503f10320150,1181216]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_3 : List (List Nat) := aB s10_W 250 [0x3400962591340097,0xca72183439097259,0x1303909721303909,0x97213039094a727b,0x3909740d2130390,0x7214039094972614,0x83429097218349b0,0x9b97219183409721,0x2183009ca7218340,0x300972183009e4d7,0x721830094a727b18,0x952d740d2183009,0x728b134009721830,0x13400972134009d9,0x956213429095724b,0x2191340957214290,0x300957213009ca57,0x572130094a5727b1,0x140095740d213009,0x24d7214009549726,0xb134009721302909,0x9ca72134009fa72b,0xb130290972130290,0x97213029094a727,0x90952d740d213029,0x72191342b0721302,0x9ca72191f1d3009,0x7e19130097219130,0x97219130092bd72e,0x30a4009726193400,0x9721340097a721,0x1381d4009721ea34,0xd096213009cab972,0xf1d3009497213005,0x962130099cd621,0x5247d1300962139b,0x302d0095c0d13009,0xca4972613009ca71,0x5267b30096213009,0x3009a1d512d13009,0xe300962132b00961,0xa621333d00962161,0x6134c1d072630094,0x790972134c1d062,0x9726130096b72134,0x4086d49726340094,0x972134086d6213,0x38ed009497213469,0x621300949edd721,0x832d00962132d38a,0x972132d02909621,0x32d0096219132d30,0x62132d3009497261,0x1300962132d00949,0x32d300982e72a80f,0x8a0621300982e621,0x713d2138a06213ec,0x8a00972138a03909,0x72138a009572139b,0xa00972138a00924d,0x972188a009621838,0xa0290962138a0290,0x97219138a0097218,0x38a00972138a009b,0x72f7d1300962f7d1,0x9d7d62138a009d7d,0xf2d138a009621300,0x29d096f2d130095,0x9713029d095138a,0x2618a009626138a0,0x94962138a009497,0xd0d13039097218a0,0x9572d0d18300972,0xd130290972d0d130,0x96219d0d300962d0,0xfd13009526d0d300,0x390971300945d54,0x72183ec0097213ec,0xc029097213ec0095,0x962193ec0096213e,0x91dd621b80f300,0x9097263ec0096213,0x2183009713d21303,0x9713d2130095713d,0xee009713d2130290,0x13bee0290972183b,0x3009621320d00962,0xd095259300952591,0x953a13009523010,0x7218339096130e0d,0x39096213ab03909,0x9621303909497261,0x3909f9721039094,0x971b213039097213,0x39b009721303909c,0x97218329096218,0x6219183096219183,0x8301a097218309b9,0xc097992183009721,0x2183ab009721830d,0x1d00972183009497,0x72183009f9721832,0x13009621842d3009,0xd962183009d9728b,0x1828d30097213009,0x97218300901d72,0x1b2183009721da83,0x960d72183009c97,0x9621308c09621830,0x21329095624b1300,0x1913095621290955,0x956213ab009572,0x4962130095497261,0x2130095f97210095,0x95c971b21300957,0x21302996d0972130,0x2909fa72bb130096,0x97213009fa62130,0x909b4d7213029f7e,0x2191302909721302,0x2909721301a29097,0x130dc29097992130,0x9497213ab0290972,0x21d0290972130290,0x9721302909f97213,0x302909721da30290,0x721302909c971b21,0x300962130290960d,0x721308cd09621d6d,0x130097219132b009,0x4972619300962619,0x930094c621913009,0x96219130a009721,0x8b191300972130a0,0x97a721913009fa72,0x2130097a62191300,0x960d6219da30096,0x62130f5e09621930,0x381d009621ea3009,0x30095b0d13009521,0x621300949b9772d1,0xd00952100d3009,0x3b09521303b09621,0x9626301a096210,0x213051e09621a7d3,0xd0096991300911d6,0x621300973d621331,0x48d009621d1d3009,0x95291d30095213,0x621c8d300962f0d3,0x30dc0962130b2d09,0x952151d300966a1,0x62130979d52151d3,0x613004d6263ab009,0x962613c1d00972,0x52613c1d06213c1d,0x213079096213c1d0,0x94962613009497,0x9560b130096263,2835]
theorem s10_l_6_3 : ae true s10_T 6 s10_d_6_3 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 2181 [0x9f1d7cd406f2f489,0x1313202803f703f8,0x8589403f903f4893,0xb03f189a03f802d3,0x15e03fd03fc03f89,0x91bcda03ff03f093,0x20b03f29213f51c6,0xccd2020703f29bcd,0x9613f10513f413f5,0xe03f29dcd20803f2,0x7f2fde2ff90f6060,0xa0f813fdcdccd9c0,0x8109310119130930,0x90913f092092ad2f,0x3fa13f49092bd2f0,0xf120091009bcd1b1,0xf13f1040dd13fc13,0x1606200e2f20fd2f,0x10fb2108cd44cd10,0xd2e2f2d2fe920202,0x22d9cd40bf2f412,0xd10a29313f03f202,0xfcf2f0a1123f83ec,0xa23d323ffcd1503,0x92b60f52dd1dd0dd,0x923f2931923d3dd2,0x4dd290dd0203ecd5,0xf150d30c23fb23f5,0x2dd60135dd1dde23,0xddacef2f0f2fc60f,0xc323d5dd4dd033f3,0x1333f233f42dab0b,0xff2f43e2f1fcd09,0x33f433f323f52d21,0x23d32cd020202105,0xcd733f633f1ab012,0xf833f0dd020433fe,0x31dd0533f32c1933,0xf2021025012dd606,0xc20e33f860d3cb33,0xf14062d6260043f4,0x3ddcc143f17925e2,0x202913f030296879,0xd103f3f2f0201308,0x21082d2106e2f172,0x21243f210831210,0x1023c101250170d2,0xcd21210203c21030,0x1070d60dab1c219a,0x4ce33f202033d4c6,0xa13f213f0206dd21,0xfb13f562633f923f,0x643f62160796733,0x43f023cd66dd743f,0x6790790794ddccd8,0xf020833fc13f5020,0x2933fb23fd13f413,0x2c143d50d40d5cd0,0x10206cd1010180d0,0xd0e23f613f2cb43f,0x3d43f7dd80d7dd7d,0xdddcde43f69e2f30,0xd1e43f843f030105,0x3f0560f121210653,0x210643f10253d114,0x20203f4f2fae2f1,0x4be2f1079033fa2d,0x1793053f0253d102,0x3f0123053f153f03,0x2053f743f860f15,0x813fb2dce2f6d2f2,0x53f66dd037903020,0x3d1353f253f01791,0x553f11911911906,0x8dd16916910653f1,0x53f8dd182553f810,0x3d010101010103c8,0xd47d018dd953f016,0x10106100b1010763,0xcd201130f01013c2,0x3dc53fb53fa53f05,0x3ff53f016e53f0b7,0x60263f163f2acd06,0xf692363f01606060,0x3663f9dd51c60463,0x63f863f1763f21c1,0x63fadd2913193199,0x63fc63f29605915b,0x3f4983d9dd09132d,0x1910157d19073ff6,0xc63f9dd1163fa53f,0xf49273f173f83d69,0x3fbdd573f473f373,0xfadd83dab1021077,0xf69136910973f873,0xf1691983d263fb53,0xfadd763f80cdda73,0xd0c53f67dd73fc73,0xd0e73f173f860d5c,0xd083f60f73f24c43,0xf2283f1183fcddbd,0x170d77d60483f383,0xddd73de53f60273f,0xb783f530f683f60,0xddd883f024c1e73f,0xdda83f60ddd6983f,0x35c036ddd01bb1e,0x863f663f253f253f,0xc73f473fd63fb63f,0x3ff63f663f630f06,0x53f353f636873fb6,0x73f573f2963f5603,0xf16973f073f5626d,0x7d093d65c73d0f53,0x83f1e83f063f018,0x93d6a83ff83fbdd0,0x93d6883f63d983f0,0x393dcdd193f093f,0x7d293f6683f0763d,0x593f601493f393f9,0xfdd109793f693f5,0xb93fa93f993f33d1,0xfe93f01d93f0c93f,0x7d1a3f0a3f529f93,0xa3fe93f02102a3fa,0x793f5a3fe1d4a3f3,0x106a3ffdd101f93f,0x593f8a3fb7d7a3f0,0x5c9a3ffdd6790a3f,0xf03a3f993f50205c,0xfa93f693fd30f7a3,0x1ba3faa3f4a3f1a3,0xfea3fda3f12ca3f0,0xf10fa3f140d20a53,0x13b3f2b3f00ed0b3,0xb3f5b3f150d4b3f0,0x1b53f208b3f7b3f6,0xc53f05b3f29b3f2c,0x3f016b3ffa3f0102,0xb10101bb3f0edab,0xf02cb3f02cb43f10,0x53f62cb3f7b3fda3,0xea3f80ddb3f063ff,0xfcb3feb3f0ed8b3f,0xd6061c3f0c3f0fb3,0x2c3f10acd163fc7,0x6263f23c3fd7d606,0x59129502013c3f60,0xfaa3f293f59363f1,0x3f2594c3f82950c3,0x7c3f6c3f205c3f49,0x3fca3f393f898f1d,0x19c3f88c3fba3f49,0xcc3fbc3f5f9fa1ed,0xf89463f18902d820,0xc3f851c3fec3fdc3,0x2d3f151d3f10d3ff,0x8080204d3f3d3f5,0xc9dd14c3f6862608,0x2edfc3f8c3f5d3f1,0xf29c3f0fa2a1f3ed,0x3a1f16c3f2ed78d3,0x171010ea3f593f9c,0x1ed4a1f19d3ff90,0x1bd3fad3f7070176,0x67070735a1f77c3f,0x602d3f6a1fcd3f10,0xc3fdd3f597a1f3ed,0x1ffd3f1ed3f2020b,0x9ab0910920cc3f8a,0xcb10ab83d1091011,0x53ff914ed011e3f8,0xa3f793f60d2173f5,0x4e3f3e3f1840d09f,0xf07e3f6e3fcb5e3f,0xf6ed5ed1cb90d8e3,0x1da070d273fdace3,0x4bee3f081b10de3f,0xd02012fe3f10505,0x71f3fcb0f3f2ed19,0x7e3f190d3ed52f3f,72319268609194986,0xcb1016ea1bb1bb1,0xf91b033d20178e3f,0xf653f6b12d202101,0x3f1ee3f4ed7e9773,0x195f3f12104f3f3f,0x3f107f3f5ed16f3f,0x3f3f29f3f19028f,0x4f3f2bf3f10af3f1,0x93f4931316ed0120,0x61084952c3f2b3fb,0xf3f0df3fcf3fd93f,0x4f8004fff3f382e,0x4b3fc93f22d204f1,0x51010183b3fd93f0,0xadd10a295d3f1320,0xf89ed158ed7eda3d,0xf0afcd10a704fff3,0x804f53c3f5b3fe93,0x4f15b3da04f904f1,0x1f004f8bedaed5c0,0xff93f0f04f80dad1,0xddedced150d296b3,0x514fa3d414ffedee,0x7ed70fd1f3f35b3d,0xf1ac010e11f104f1,0x14fdedced8b3f0a3,0x18ed73a3d0f3f177,0x4f71b3d914f7814f,0xf3feed7bc0f11f20,0x4f49201021f9ed32,0xfc14f1b14f0aeda1,0xfdf9bed20121fd14,0xa73f52d804f12fd1,0x121210109b3f2a3f,0x4fd3fd2016f9904f,0xbc3d0bb0a04f17cb,0xdd8dd32021fad3d1,0xd5fd01b3da3dcb7c,0xda2bc04f17fd516f,0x2fdf91014fd8f910,0xdf91086fd1050218,0xed1713fd0f97ed1f,0xd17fd21055fd1028,0x5028fd1069724f9e,0x2b24f69a24f1924f,0x12bed029fd1aed20,0xa3f2010101010250,0x1afd8cedd24f0105,0x83f1cc06f918f24f,0xd134f034f180d790,0x518180234f1010de,0xeed8f918bfd1334f,0x20734f10634fcfd,0x4f234f14e3f80101,91155238869613955,0xe3f1e3f0fed1a34f,0xf9d3d4fdfed5e3f3,0xfdf24f1202180d3f,0x834fafd414fdfd0c,0x514f1bfd06f94ed1,0x6e3ffa108c34fd3d,0x2d202810d34fc34f,0x2634fbb3f6a3f17,0x34f5150855ede34f,0x2066ed5016044f0f,0xe3f21144f0183f10,0x83f10383f182d08c,0x2103102ea10244f2,0xd102f910818483f1,0xf9ea1686208080ef,0x27444f60efd244f2,0x1644f02010544f10,0xde3f7010f91b1020,0x844f702ffd0102fd,0xa44f101ffd0944f,0x6161620610ffd101,0x3162061b44f6161,72554912613204229,0x208080101010101,0xf616501626161608,0x2616101616fdfe3,0x1fa1fd0fd90d8d3f,0xfdd44f90da34f0f9,0xe44f0101082e44f0,72252212147187969,0xdb3f8a3fe83f1061,0x73d101560f05c610,0xe83f10034f21bb10,0x54f01010054fdb3f,0x4f1354f01254f611,0xfd24f12554f1bb45,0xf6173d60a44f6134,0x6154f160654f783,0xff83f1a2d2121016,0x102f91010eb3f9a3,0x54f0154f6afd714f,0xf1621093d13015c7,0x334f616201610254]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_4 : List (List Nat) := aB s10_W 220 [0x30092a56130092a6,0x96213086d094971,0x949d7d7213086d,0x721300949dbd7213,0x6900962136900949,0x9721300949fa7213,0x94c496213050d094,0x96213d8d00962300,0x321d00962162d300,0x96213054d0966a1,0x300911df96213cc0,0x6d00962130520f51,0x96222e13052136,0x2d52ac130952ac13,0x52bc13009621309e,0x1300961d62bc1009,0x32dd052100961d52,0x96213a4d009621,0x213d3d009621d2d3,0x2134295621834396,0x3950c72134aa3957,0x562134395a972134,0x7214395496261439,0x4395c971b2134395,0xb405724b13406213,0x54972614056213a,0x5f97214054962134,0x971b213405721340,0x13db0b1d6213405c,0xdb40625913db4072,0x63a213db4072593,0x3dbaa03973a13db4,0xa97213db0390c721,0xc2e40397213db039,0xe7213403910e7213,0xdb403972134039d2,0xdb06213db0296261,0xd52593db0525913,0x53a213db0623db01,0x13db0e0d53a13db0,0xc2e03972183db396,0x13db03910e7213db,0x396213db039d2e72,0x21db039496261db0,0x39c971b213db0397,0x62183db06213db0,0x99213db0621913db,0x13db04962613db06,0xdb0f966a213db062,0xd62591340b1d7213,0x4039b1d7259340b1,0x1d6213029b1d6261,0x25930b1d5259130b,0x30b1d523010db1d5,0x1d6130e0db1d53a1,0x61039b1d6218339b,0xb1d721039b1d4962,0x39b1dc971b213039,0x1d621830b1d62130,0x26130b1d6219130b,0x3402972130b1d496,0x2972593402962591,0x4010d2962134010d,0x2963a2134029723,0x61340e0d2963a134,0xbb14039621843929,0x39297214039fa62,0x214039290c7214aa,0x3929721403929a97,0x1403929c971b2140,0xbb13406218342962,0x134029721340fa62,0x297213401a297219,0xb213402979921340,0x8cd62134029c971,0x3405234010d52134,0x259134010d78a1f1,0x91340725934010d6,0xd63a59134063a25,0x591834397591340e,0x90c725934aa03972,0x6591403972593403,0x394972659403962,0x6259403949625914,0x914039fa72614039,0xc971b25934039725,0x2134039725934039,0x6213403927d708d,0x63a5934053a25934,0x340e0d5259340e0d,0xd039725983439659,0x34039ded7259341a,0xa625934039a97259,0x593403972594039f,0x2593403927d708d2,0x9593406259183407,0x1a625913401a721,0x7992591340725934,0xf1d34072591347c0,0x72591340a3d72591,0x134aa072591340ca,0x340625934aa06259,0xa72593400c627b59,0x593404a625913404,0x3be72591341ad072,0xd259134072591340,0xb4072591340a9740,0x62593ab40625913a,0x2593404962659340,0x3404c625913404c7,0x406259130a407259,0x340726134062130a,0x2591340f976a2591,0x2593406259da3406,0x60d6259340c961b,0x4062598340625934,0x6259340dc6992593,0x9f1d3406259347c0,0xca6259340a3d625,0x6259341ad0625934,0x40ded62320f59340,0x62593403be62593,0xd2593406259342c,0x4052d6259340a964,0xfa625930a4062593,0x259321d406259340,0x9340f966a2593406,0x340625934011d625,0x8d2593406259cbe,0x9a1f625934027d6,0x621381d40625934,0x4052593405259134,0x2134aa0dbd72ee13,2281715784343]
theorem s10_l_6_4 : ae true s10_T 6 s10_d_6_4 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1958 [0xb01010354f101060,0xdd093f754fedd018,0xf01bb21983f860fe,0xff95cedd6883f754,0x7854f601edefdab2,0x2d70ad3f1c3d854f,0x193f953fbb0203bb,0xfdbd3f9d3f7c3df9,0x710844f444fbfd3,0x54fc3dcfd1202ea1,0x54f73954f1b914f9,0x2610102101f44f0a,0x601016101065fd56,0x3f5b0101010b54f1,0xb54f60102167fdcd,0x16162b44f6162061,0x2e34f0724f5f3f56,0x150924f6f3f50260,0xd54fc54f50208fd,0xf34f020606101082,0x50208fde54f50601,0x4ff54f50a24f7f3f,0x4f9f3fdd3f202006,0xfc14faf3f0b24fa1,0x264f10109fd1164,0xf9fd364f10206061,0x64f464f10d14ffd3,0xe1031564f03134,0x313e3d071731313,0x73a0d02414012408,0x2b0d171d97a10101,0x23023970717db130,0x2021a10402949206,0xf303855932593238,0x74ff64ff3d305d64,0x45934174f3592590,0x74f35374f274f380,0x4f35674f343404d4,0x74f3850505592577,0x74f30a74f35974f8,0x64f0214dc74f305b,0x159231e74f874f2f,97145800716481776,0x4f01590774f2474f,0x4d64f21023159217,0x2674f021620b74f2,0x131231313c74ff3d,0x5914d084f3f74f83,0x84f184f513131313,0x4f584f38484f10e2,0xf5313131684f3537,0x3984f5282884f784,0x84fb84f35925a84f,0xee84fd84f531531c,0x4f094f3f84f85210,0x4f3294f1a74f3519,0x2594f494f5313139,0xf84f984f694f1328,0x4f094f2f74f0214d,0x84fd64f259231e7,0xf2684f015921194f,0x94fb84f12f3d1a84,0x4f72371732313132,0xd84f2184f0394fc8,0x12894f3794f2110e,0xf1091e84f2284f03,0x4f12a94f12109994,0x2994f821313128b9,0x12c9d12125313125,0x31d94f3c94f21212,0x21e94f3212123702,0x9389302348921201,0x8934348938303038,0x3d38935389389385,0x389810631013130f,0x13138f94f3030389,0x8501a4f0a4f51303,0xa4f8389353893893,0xa4f3a4f531313132,0x3686860808080804,0xf3d2a4ff94f5a4f1,0x731730313101013,0xf60600a4f3592303,0x1913601a4f2316a4,0x86058a4f107a4f1,0xd101013131087a4f,0x319a4f30610106c,0x1431313014303702,0x1830310313131313,0x1505038131031310,0x431a953181030313,0x3107173031313131,0x318031334d0124d,0x43c9404241212101,0x1310132b04017f93,0x1041369102502183,0x44d6c1c0d0828212,0x3fa4f16c38938980,0x2054d87c1b4f4d0d,0x20e2024b4f36c030,0xc48b4f7b4f506b4f,0x3ab4f9b4f8205057,0x340e30e13030bb4f,0xf330e031fb4feb4f,0x84502c4f64d510c4,0x4f14314346343c4f,0x4d9b4f54d4c4ff9,0xf3c4fab4f0f64f89,0x9074f146c4f315c4,0xe7c4f06c4bb4f08,0xe20e8c4f106c133,0xb4f044d3c0d13134,0xf6b4f44d717d0d3e,0xfc0d131310101fb4,0xa4f184f0c4f4b4,0x3ac4f9c4f4147b4f,0x4f01a4f284f317c4,0x243592404010e48b,0x3bc4f54040484f31,0xdc4f20e38935cc4f,0x7c4ec4f64d531531,0x351d4f0d4f3fc4f8,0x1313d4f340e12d4f,0x43138932c4f64d53,0x15d4f354314d4f35,0xa4f314346d4f3843,0xc4fbc4f54d7d4f12,0xf0d4f0274f8904df,0x74f6c4f315c4f6d4,0x898d4f141d4f0893,0x4d4fcc4f089474f1,0xfdc4f4b4f717d0d3,0x464d03a4f784f3d4,0x4f317c439d4f9c4f,0x8c3f4ec4f04a4f88,0x4e0d14cd4f8a150e,0x4f41431348948480,0xd4f38938941c0ded,0xf5d0d31e4f0e4f1f,0xf5428450e8f0d2e4,0x4f4340502f0d44e4,0x146e4f303892405e,0x388e4f340341460e,0xe4f4ae4f0429e4f4,0x1d60f8970e14303b,0x4be4f89489de4f43,0x434ee4f31703f342,0x1f4f0f4ffe4f4043,0x9489e60f42431891,0x4f4f3180e342f4f8,0x348904803f345f4f,0x9406436f4f489434,0x4f8f4f42407f4f48,0x3190e9c3f341029f,0x3a0e189214bf4f31,0xe0ed0ec0e414b0e1,0x34371ed340431f0e,0x1314205f13189314,0x2188a310fa34134,0x1305f40241201412,0x4240505f434001e4,0x5811e502705f605f,0xf4fa05f489905f43,0x605fc05f4321e418,0x89d05f41bc3f821f,0x24143f05f43e05f4,0x21f4134389f0d414,0x5f9f4f4e4fcc3f9,0x3f1450431389357,0x3189015f50efc3fa,0x414315f215f115f1,0x389354015f8415f1,0x935f0d4515f53131,0x893615f141543138,0x4815f32715f37943,0x14915f3131893893,0x3131313413a15f14,0x3d15f438c15fb15f,0x3f3025f4f15fe15f,0xe1325f225f125fb0,0x9425f431270f8970,0xc03f3434125f8948,0xf525f43434ee4f31,0x70f4318911f4f625,0x25f3893180e34893,0x25f189524d03f347,0xf3a25f434925f348,0x25f3434b25f31e03,0xf4893135d25f894c,0x5f899989470f3e25,0x35f035ff25f53422,0xd3f3434543235f1,0x4335f31115f3190e,0x71d3f34f0ee0e341,0x25f141438435f543,0x4143189f25fa25f3,0x5f431635f34535f1,0xf514215f2d3f3173,0xf891a35f3935f835,0x811e51035f541b35,0x5fd35f489c35f435,0x35fe35f4321e4113,0x9d05f413d3ff21f8,0x4143045f43f35f48,0x31f4134389f0d41,0x935f235f515f4d3f,0x4024314543138935,0x3841431434034898,0x8431314389343489,0x902026089022f4f0,520]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_5 : List (List Nat) := aB s10_W 250 [0x910d7261403910d7,0x21403b39621403b3,0x920e77be21340397,0x18343910d7213403,0xc7234aa03910d72,0x3910d623403910d,0x621403910d497264,0x3910d72403910d49,0x403910dc971b2340,0x23403910daa1f723,0xd6234039ba1f10d7,0x3910d72403b3910,0x3910d20e77be234,0x10d53a34010d5234,0x28343910d6340e0d,0x3b623403910da97,75842199022281012,0x621934010d621834,0x264010d52634010d,0x3b10d6234010d496,0xd62403b10d52340,0x3a1340e0d6283401,0x39a973a21834397,0x73a261403973a134,0x3403973a21403949,0x3a134039c971b3a1,0x4aa03973a1834396,0x73a1340390c73a13,0x403963a1340396be,0x973a140394963a61,0x3920e708d3a13403,0x63a21834073a1340,0x1321d4063a1340dc,0xd4063a134011d63a,0x4063a18340621331,0x3a1f1d34063a1913,0xa6134063a1340ca6,0xa13404963a614053,0x331d4063a1404953,0x340521348d4063a1,0x52da1f34052ca1f,0x2ebe13403973a134,0xe0d72134039c80f7,0x39e0da972183439,0x972614039e0d7134,0x39e0d7214039e0d4,0x4039e0dc971b1340,0x134039620fe0d713,0xd7ebe134039e0d7,0x9e0d6134039c80fe,0x34aa039e0d718343,0xd6134039e0d0c71,0x39e0d496614039e,0xe0d618340e0d614,0x9661340e0d619134,0x21340ba61340e0d4,0x4391a72191834397,0xc799218343972183,0x847c03972183439d,0x3972184039ca721,0x2184039497218ab4,0x3403972184039f97,0x72134039d972142d,0x840ba6213403901d,0x85d03972140ba521,0x72184039e4d72184,0x18403972184aa039,0x4a721840390c727b,0xd218403972184039,0x3972184039a9740,0x28b14039621842d4,0x39d962184039d97,0x97218403901d7214,0x84039c971b218403,0x34ba6213439ba621,0x85d3972134ba5218,0x721834aa39721834,0x342c39721834390c,0x3972183439a97218,0x83439d9721842d34,0x1d721828d3439721,0xda83439721834390,0x9c971b2183439721,0x18343960d7218343,0x64d6219134064d72,0x219134391a721340,0x4039799219134397,0x9726194039626191,0x9140397219140394,0x721914039fa728b1,0x3934d706d2134039,0x2155d3401a721340,0x40391a72155d3406,0x72100d403962100d,0x34039721403b391a,0x2134039fbd7ebd21,0x391a626140391a7,0xe62140391a497264,0x9261403972134016,0x9c97992140394979,0x2126e34069913403,0x8d397288d1340397,0x2614039dc7213409,0xdcc97214039dc497,0x1341d40397134039,0x4039721341d43962,0xd721c34039621c13,0x3930d6213403930,0x972cd21340397234,0x340ea1f626147c03,0xcd721bad34039721,0x403940e721340399,0x3972134fa1f06213,0x21349b39621349b0,0x40397247d1340397,0xd2134039721357d,0x40396c0d1340396c,0x213aa039ca71302d,0x39ca7213039caa97,0x6a214039ca726140,0x4d40621394d40397,0x962133c403972139,0x15cd403962133c43,0x4039721403995d62,0x7b13aa0397fdd213,0x397213aa03952d72,0x4aa0394972614aa0,0xa972134039a6d721,0x7b14039727b13039,0x40396267b4039626,0x2134039a1d712d13,0x8be397134039a1d6,0x21340cd039721340,0x4a0c7f3e21340397,0xd2130390c7213039,0x90c726140390c740,0x2134c5e062140394,0xe4039621342b0397,0x9721433d03962161,0xc0394a730e213403,0xa626140394a72132,0x2132ad4062640394,0x3922d62178d40396,0x7259d13403972140,0x2c0397213403969d,0x72142c0394972614,0x39c976a1342c039,0x21340391ed71342c,0x4039740d26140397,0x134039fad72167d3,0x39721340abe3972,0x7d1340397213449d,0xa9721c4d34039720,0x403949a972614039,0xa976a134039a9721,0x4039a9713403911d,0x7134039c9a971da3,0x4e0397204e134039,0x261403952d721341,0x343962151d340397,0x972140394962151d,0xab403970ed213403,609]
theorem s10_l_6_5 : ae true s10_T 6 s10_d_6_5 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1957 [0xf021c0d32016c023,0xc0d3032731203fa4,0x4f02717323032d0d,0x27c023143592021b,0x2245f18954d145f,0x6c202410231345f2,0xd021012101012131,0x202444d73031244,0x24310545f3445f2,0x2028931345f245f2,0xd0d3fa4f20202089,0x1b4f732303632731,0x31545f3645f20202,0xf154d3820802027c,0x31c9320289102745,0x2a27aa32a039a702,0x5f1031e01d109a10,0x13031e82501010d4,0x22a02012a301013,0x170301341e10201,0xf45f702141e302a1,0x131e027055f32a03,0x505210155f10f45f,0x274d50255f530303,0x4f5242a994d84d36,0x55f74dbc4f655f98,0x84f2cc4f0774f107,0x4fc84f084d120e0b,0x27b4f0d84f94d36b,0xa55f3955f855f01,0x84f328b4f0e84f31,0x4dfc4f9b4fb55f1f,0xf2ab4f874f0c55f7,0x974f10e55f31d55,0x4f0a74f755f2bb4f,0xe10294fc74f162d,0x303131384d1040e3,0x4feb4f30394f3717,0x464d0494f94d70fb,0xf31a55f3f55f855f,0x51e131f22c4f0594,0x51e503130505051,0x5105165f01201052,0x265f1231f3105010,0x5f105365f131051e,0x8265f331f0810546,0x303101313565f010,0x101030360301665f,0xf61e01a4d010765f,0xa4da65f01565f631,0xf703031c65f3b65f,0xd07d65f3a4d03365,0x801050105731fa4,0x59255f2424620808,0x4de65f6040231043,0x84d204d4f6201627,0x43f65f24246294d0,0x4f62621024620312,0x75f242462255f5d,0xf174d24623124103,0xf3c4f62275f10175,0x84d2462014231375,0x394d173231312101,0x2824212161397270,0x75f412671e121431,0x240120123762315,0xf5d3ff03f1831f31,0xf975f875f775f675,0x5d75fc75fb75fa75,0x31e675f7a4fe75f1,0x4f50e775f313265f,0xf31539015f875f99,0x5f31a75f0951e975,0x75f185f519085ff7,0x9a72edc75f8abcdb,0xe75f1393365fd75f,0x4f01e0d023ed215f,0xfa94f13401d732cd,0x931f465fd45f48a4,0x415f0b94f1303917,0xf485f385f285f139,0x85f785f685f15585,0x8b85f15a85f985f8,0xf85fe85fd85fc85f,0x95f295f195f095f5,0x95fc85f385f285f3,0x5fd85f695f595f14,0x1995fe85f895f579,0xb95f095ff85fa95f,0x17c95f17485f195f,0xf995f695f717585f,0xf295f685fe95fd95,0x1d95f1a5f0a5ff95,0x94f3e95f395f2a5f,0x45f7d4f4c4f5a4f6,0x65fb55f655f745f1,0x4a5f133a5f1175fe,0x8a5f7a5f6a5f5a5f,0x5fba5faa5f9a5f13,0xffa5fea5fda5f3ca,0x5f1b5f13131310b5,0x5f3a5f4b5f3b5f2b,0x6b5fea5f5b5f13da,0xa5f4a5f0b5f3fa5f,0x5f1b5f7a5f6a5f75,0x5f9b5f1318b5f37b,0x4b5f3b5f13ab5f2b,0x5fcb5fbb5fa31f80,0x28081e1cb5f020db,0x1c5f0c5ffb5f1820,0x204011d20402b4d5,0x11d1d9dfb5f0591e,0x5f00c5fbb5f13c4d,0x391e11de9df8d156,0xff9d01c5f31a1e01,0x7c4d241f7c5fcb5,0x402341fdb5f1a1e,0x402131023598c5f2,0x8bc5f01ac5fb1e20,0x5f1cc5f3b1e03020,0x1e5028fc5fec5fdc,81398859877823707,0xd1210120e4fed4f1,0x121e4f021ac5f3b4,0xd5f13592022e4f02,0x1d07dc5f2f0d0230,0x17311dec5f1bc5f1,0x4206250fc5f1010,0x3d5f512d5f1d5f8,0x14d5f2d5f91e1d5f,0xa930253d5f4e4f02,0x5f5824016d5f5d5f,0x8d5f35920404027d,0xd5f9d5f312040241,0x5f8d5f6d5fad5f05,0x904027d5f1049d,0x3031359360615f49,0xbd5f359359130349,0xf51321d132020402,0x6379303793493dd5,0x93593f75f5936303,0xe5ffd5fed5f321d5,0xc1e2035e4f023100,0xc1e30303e5f32e5f,0x85f5932303032349,0xd5f02606815f0230,0x2403013c1e21d1b,0xe5f26e4f0160e021,0x202120402340314,0x929302403212a15f,0x9311c3665f2b15f1,0x5f1cc15f8e4f3232,0x2024027e5f6e5f5e,0x9e4f018e5f021320,0x2932020e15f62312,0x32f15fae4f30323,0x59e5f185f213f323,0x3025f432ae5f5632,0x93ce5f53be5f5352,0xe4fde5fbe5f5e5f6,0x56e5f2021ee5f20b,0xf9e5f31d1e60225f,0x7e5f00f5f5930ce5,0x4d5914dd1e2325f5,0xf31275fc55f245f0,0xe5f5914d24959c70,0x3804d032f5f1f5fd,0xf59dc2070e490202,0x5fe74f593124d495,0x5f5c4f06924d493f,0x5f59dc375fd55f34,0xf16f5f5f5f4f5fee,72350021063145461,0x34931af5f303131,0x59202de4f0259303,0xbf5f4f5f20241f5f,0x42f5fdf5f20cf5f,0xf5f0318f5f05f5f2,0x2ee4f0212979f5fe,0x4006f02ff5f795f3,0x6f206f305e1e202,0xfccd30406f303d93,0x6f21de1e506fff5,0x3fe4f430325706f6,0x6f5cf5f350806f50,0x232602402025320,0x30f4f43032329303,0x20306f895f413f30,0x2491e55f26c4f59,0xf404040215921f4f,0xf5f4204906f02bf5,0x13f329102032620d,0x6f906f320238305,0x1b06f313280e029a,0x3030303293101012,0x5f4f0231613fc06f,0x6f006f0a06f3202,0x6f30ef5ff1e3204d,0xd30016f3d9f06fb0,0x316f216ff1e02edc,0x5d06f592526b5f5,0xf516f416f5052403,0x25825f410716f616,0x353916f5303816f1,0x2a16f53595925f4,0x10431b16f5920404,90476344107876387,0xf1ed16f1c16fb16f,0x2616f0516f3e16f0,0x6ff16f243a9a25f0,0x5f02129a16f04071,0x4f01026f023032b2,0x40240315126f26f,0x1755f28d4f592032,0x3b95f592d25f0249,0x6f023226f2020402,0x426f31527f4f0132,0x2302e1e0426f226f,0x6f02d1e526ff25f0,0x26f0202035f02362,0x6f02826f3998f4f7,0x24029f4f02a26f92,0x2303120402432020,0x378d3f3290eb26f0,0x717303030c26f30,0x2040202bf4f02703,861937]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_6 : List (List Nat) := aB s10_W 250 [0x35b039621340aad6,0x394972130396b621,0x9726403949626140,0x4039f9726121d403,0x92a70b1340396261,0x61340392a6213403,0x140aad6214039aad,0xb039721403979626,0xb72615b039626145,0x610396b626140396,0x40397261da403972,0x72614039c971b261,0x140397261403960d,0x2a760b140396260b,0x6140392a62614039,0x4693962134690397,0x9774d21340397213,0x40394972140394c4,0x21403911d4976a21,0x903949721403b496,0x9621469394962146,0x450d394962146903,0x9774d21403949721,0x394972cad140394,0x1b21403949721da4,0xd49721403949c97,0x1340b1f062140396,0x43961cd213403972,0xbd13403972162d3,0x9c9721340391bd72,0x340f20f61321d403,0xad72139d34039721,0x34cc039721340399,0x403972134cc39621,0x177d340397258d13,0x9f971da34039f972,0x21344ce06134039c,0x5d0396213b5d0396,0x729ed13403972136,0xd13406213aed4039,0x3962ac13439623a,0x21303923d6244d13,0x3961d62bc140396,0x3972134039c97214,0x40399be71b1da340,0x97213403909d7213,0x3fc03961b213fc03,0xd61b213039a2d721,0x34039c97213039a2,0xd62134018d3971b1,0x34a4d03972134018,0x9621d2d4039c9721,0xd4039c9721d2d403,0x9721d3d4039621d3,0x3960dc971b213403,0x9c062183cb061340,0x40724b1834072183,0x4d2183407218c5d3,0x847c057218429561,0xb405721840ca5721,0xf97218405497218a,0x2142d34057218405,0x40501d7213405d97,0xd57218485d057213,0x2184aa05721840e4,0x84050c727b184057,0x84057218404a5721,0x57218405a9740d21,0x28b1405621842d40,0x1405d96218405d97,0x8405721840501d72,0x6d7218405c971b21,0x218340fa72183409,0x834297218340b4d7,0x97218341a2972191,0x834dc29799218342,0xd972142d34029721,0x3402901d72134029,0x2972183485d29721,0x1834290c721834aa,0x29a97218342c2972,0x21842d3429721834,0xd342972183429d97,0x218342901d721828,0x83429721da834297,0xd72183429c971b21,0x8387d06218342960,0x1b1f62183046d621,0x72183401a721340,0x1834c2d7cee21834,0xa721340c2dd97219,0x2191834721918341,0xa40721918345c799,0x6219180a40721830,0x1918407a72180a40,0x42d3407218407a62,0x9721942d34062198,0x19340d962198340d,0xd340721851d34072,0x62151d3406219151,0x19da8340728b1340,0x3407219834060d72,0x21834034d706d218,0x8383d062183e1d06,0x3407212b1f340621,0x6b0d218340721918,0x2d183406b0d18340,0x34b97218341ab977,0x21800d401a799218,0x403b1a721800d406,0x3b62183403b7218,0xa728b13401a72184,0x1834690721346901,0x2183407213469062,0x1a7218340fbd7ebd,0x3401ad972842d340,0xad96213401ad9728,0x72da83401a723401,0x37cd06283401a60d,0x30f6218304cd6218,0x208e183407213400,0x15da9721834018e7,0x6218331d40718340,0x184073d621831d40,0x40d979928b134072,0x991828d340799213,0xd3407991834001d7,0x7991da8340721862,0x8e834079918340c9,0xd06218340b3e7212,0x62183f4d06218356,0xd18340721130f340,0x3407291d83406291,0x72f0d8340621f0d8,0x342c05c799218340,0x95c718340a95c718,0x7218c8d40621340d,0x840b2d6218340b2d,0x4cc0621834cc0721,0x8d7288d183407213,0x340dc01d72183409,0xcc971340dc01d618,0x218340dee718340d,0xc18340721340dee6,0x4030d721c8340621,0x4072834030d62183,0x1837c04a72cd2183,0x7c0740d21837c072,0x21347c0d9728b134,0x83405d62183401e6,0x40721f1d340d9721,0x183409cd721bad83,0x4c6d621834040e72,0x4072183476e62183,44294531]
theorem s10_l_6_6 : ae true s10_T 6 s10_d_6_6 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1731 [0xe1012131012101,0x1a0e41c9d5912e13,0x1591f26f59161016,0x1b0e413126cd322e,0x2e0313121765f012,0x52e42e322e12e013,0x1436f01a4d01312a,0x416125304021262e,0x42e151261e521c0e,0x14062e2024021025,0x1c94f262e101071e,0x52e0f5f101d0e410,88036761173757459,0x1012e016f406f101,0x21d1636f0c4d7a13,0x10101d4d02e506f3,0xd02ea36f936f836f,0x1b36fd4d30322ed4,0xf131a65f0121d4d3,0xf36f0e36fd36fc36,0xf20246f146f046f1,0x646f0546f446f346,0x6fb65f846f12e4d1,0xe4d42e216f606f94,0x1e4d0101e4dc36f0,0x6fb36f316f706f10,0xa4fd94fa46f52ed3,0x3575fc65f41ee0e9,0xf0e4b46f31379d3f,0x40402c46f32e373,0xf204020402d26f34,0xaa30e46f3d46fc46,0x6f173aa02372a037,0x32e37ad3f3d65ff4,0x56f256f7156f056f,0x5fa1ebd3f813f733,0x56f056f0717371ad,0x56f546f0556f3034,0xf20856f37756f036,0x13810210246f3956,0x5323202205f02320,0x56f5436f325435f4,0x104135920202402a,0x6f24021043204023,0xfa913121401201a5,0x2305f0101e021526,0xf12040234031b56f,0xf339635f0e94fc56,0xfe56f30d56f31cd3,0x6f02132020402f56,0x56f02312505f0106,0x6f021605f166f02e,81469821629657077,0x2d46f1626f505241,0x2165f521a35f4163,0x21b35f4159253131,0x2040402e46f12505,0x7b5f531204040231,0x36f726f505025250,0x54166f53050656fe,0x5a9505250366f508,0xff36f525050511e4,0x32303905f4351756,0x5203046f53525056,0x525a05f45695592,0x2856f146f8b5f525,0xf5125010121e4101,0x325315303131826,0x2310450523c05f43,0x466f204366f02040,0x5f9c4f623590566f,0x2d05f02359666f85,0x2e320204766ff95f,0xa66f59966f49e3d7,0xfe05f4ac4f06934d,0x6f2f65f0955f2445,0xde3dab5f0a5f59b6,0x2e466f956f346f34,0xf323032020459207,0x30323f05f4329c66,0x402104446f31a5f2,0x5f46a4f894f72e20,0x302010131a55f54,0x4d5fed3f941f2484,0x402d66f266f926f4,0x1010103031a41f20,0x1a301013a26ff16f,0x31e66ffd3f303030,0x4566f3592020402,0x12f66f1210910402,0x105176f10119076f,0xf0b0d101a0d4276f,0x5d1f4d0a10505376,0x535d1925d15d3090,0x4d276f01a0d02373,0x4176ff66f70b0d7f,0x390076f13917376f,0x82e976f120a005d,0xe76f155d92e045d5,0x1714177a1017f4d0,0x5d0b2ea2e92e82e7,0x386f1a2e75d65d0,0x10357cb8ac99ab2e,0x1013138183101313,0xad17313f4d1313,0x310486f10a05d131,0x3185d3105d04f4d0,74608707388212977,0x986f119102886f1,0x10240120102a86f1,0x86f4020ba2c9109a,0xa86f886fc90c86f9,0xf39c2e20404014ba,0x46f33e3f04d2ee86,0xfe20f4096f4e3f1a,0x15e3f913f1e3fc41,0x15f356f296f196f3,0xe3f41016e3f8a411,0x78e3f10101021417,0x94ba74ed1ad24141,0x210318a390d414e,0x1212101010131303,0x396f2c2e5ed10424,0x496f09196ed10210,0x1091040141202401,79112215277951343,0xada1024013101024,0x4012101020240408,0x9240391210391040,0xa2039596f04c86f3,0x182101796f031d19,0xaa5a0102f2ee2e10,0xc96f173b26f1b96f,0xde3fe41ff45fd96f,0x95a12003e5a20203,0x3ba0aa31d40ba20c,0x437371b3b37019a,0x91912024071aa02,0x2ca100a6f10f96f2,0xee2e41710ba1013e,0xff2e1796fe942103,0x3f051f13ef96fb96,0x93910203a6f217ee,0x1392401191024010,0x404a6f3910240120,0x3204a6f094041040,0x6f535551f351c56f,0xf188a6f7a6f23e5a,0x202123e2e2d09a6,0x6f7a6f4751f20202,0x901851f13eaa6f9a,0x12ad05330d1951f3,0x1ca6f010ba6f5c2e,0x9390aa6f28a6f3ad,0x9101202da6f10190,0x6f119102ea6f1010,0x10102fa6f10119e8,0x4042024010b6fa92,0xb6fd2e1024012101,0xd2e3b6f1033e101,0x6b6f15b6f4b6f21,0x910204b5027b6f1,0xf0b6f0943e4b6fa9,0xea6f433e2009d5b6,0x1821261f3b6ffa6f,0x361f391513151214,0x53939b6f3943fe3f,0x919010212035b0,0xf010120404101024,0x912131409b6f4561,0x9191319292024011,0xb6f390404053e192,0x915d3f75f19580fb,0x24015d49cb6f53e1,0x1fb6feb6fdb6f20,0x3c6f2c6f41d063e1,0x9680f5c6f41d4c6f,0x25d491925d3085f1,0x53e296c6f1020202,0x207c6f41d41cb6f,0x121e92c6f402463e,0xf12048c6f0101210,0x202104218c6f09c6,0xbc6f13ac6f13010,2]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_7 : List (List Nat) := aB s10_W 250 [0x18340721838e3407,0x721340a3dd9711e2,0x34a6e0621834a6e0,0xd407247d18340721,0xc0d2183407218357,0x302d406c0d183406,0xaa972183aa0ca718,0x28b1340ca721830c,0x18340721340cad97,0x218340330f72260f,0x85d063b1f2183407,0x18385d04a72148e3,0xd0740d218385d072,0x485d0d9728b13485,0xd72148e340d97213,0xe834072148e34001,0x6e729ce83406219c,0x2834086e62183408,0x40ace714b1f83406,0x40718340ace62183,0xb1f8340725b1f183,0xe6430f2183407216,0xeeed972130e4dee,0x727b1f1834072134,0x1834072183530f40,0x2183aa0e4d78b1f2,0xe4d721830e4da97,0x1340e4dd9728b134,0x1d7add21340e4d72,0x833c40721340e4d0,0x340621834095d721,0x62183408dd72136e,0xd2183407213408dd,0x52d727b183aa07fd,0x42d34aa072183aa0,0xd9728b134aa0728,0x2134aa0d972834aa,0x340a6d7234aa0d96,0x40727b1830a97218,0x27b83404c7267b83,0x1f3407218358e407,0xd712d1834062189b,0x8340a1d6218340a1,0xee407218340cd071,0x218ab1f34072183f,0x4a0c7f3e2183407,0x740d218300c72183,0xd90c72842d3400c,0xb072340d90c62834,0xe6218342b6218342,0x183433d072183457,0x4cdd0721b6e34062,0x4072134cdd062183,0x1832c04a730e2183,0x4a4c72683404a72,0x9728b13404a72834,0x8390d407213404ad,0x473e6218390d4621,0x621834022d72183,0x183408bd7216ae34,0x183407213408bd62,0x721834069d7259d,0x42c001d76a18342c,0xed718342c0c97183,0x1830fe4072183401,0xd9740d28b134072,0x8bb1f340740d2134,0xfad72167d8340721,0x2183449d07218340,0x1f3407218368e407,0x7207d183407218cb,0x8340a9721c4d8340,0x971834011da976a1,0x340d9a9728b1340a,0xa971828d340a9721,0xa8340a971834001d,0xfe0718340c9a971d,0x218342fe07218341,0x8340721834db1f07,0x72183414e07204e1,0x8340497218ab4049,0x3d7213ab40f3d721,0x21340f3d6218340f,0x403fe70ed2183407,0x4072618ab4072183,0x13ab40d9728b13ab,0x1834796218346c62,0x18306b621835b062,0x2d3406261840f972,0xd340626340d96264,0x2a70b18340621d6,0x407183402a621834,0x138d3404972183ab,0xd340621838d34072,0xd774d21834072138,0x8404c4972183404b,0x9f976a2184049721,0x621834d8d6218404,0x21ea3406218343bd,0x4cd971cd2183407,0xf9723404cd962134,0x21834019d7218340,0xd1834072134019d6,0xc972183401bd720b,0x1834d4d618321d40,0x340d972183454d62,0xd72139d834076a21,0xe340f972183409a,0x40621890e3407219,0x258d1834072190e3,0x340f972177d83407,0x9721340d9f9728b1,0x340c9f971da8340f,0x43ed62183466d618,0xd062183b5d062183,0x721d1d3406218365,0x3aed40729ed18340,0x97134011d01d6218,0x8340d972142d340d,0x18340721340d9621,0x218340fb1f7eb1f2,0xd340628b142d3407,0x1b2842d340728b42,0xd34072842d340c97,0xd062134049621842,0x621830a8d62183ea,0x134001d728b340d9,0xa5d7d0e18340628b,0x618340a5d6218340,0x28b1347962134079,0xead0628b134ead07,0x28b1340a8d728b13,0x3407a628b130a8d6,0x1340628b1407a621,0x58b1340a5d68bd0e,0x1f21834071340a5d,0xd972183401c1f70c,0x4078ed962134078e,0x1d7add21340d9723,0x28340d9721340d90,0xd9728340d9c971b,0x32c1f40d97213469,0x9721343c1f0d9721,0xb2340d9621ea340d,0x1834072340d9c961,0x62134d8d06a30f2,0x72100d4052100d34,0xf18340721834001d,0x62183405c1f724c1,0x340c97add128d340,0x216c1f834071828d,0x54d62183407c1f7,0x4072134073d62134,0x30f834072080f183,0x71340d80f01d621b,127376031773]
theorem s10_l_6_7 : ae true s10_T 6 s10_d_6_7 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1447 [0x6f1210520cc6f120,0x4909591013bc6fac,0x949120240101093,0xc6f273e104040149,0x3185fa13f091020e,0x6f83e235d290935d,0x353539b13f09200d,0x490405391d6f0939,0x2394902d6f211d6f,0x473e020483e3d6f0,0x12d6f0d6fec6f402,0x1fb6f4d6f3904040,0x11910605d6f60910,0x21217d6f0106d6f,0x95d6f40090090609,0x69d6f48d6fa90f0e,0xd6f10412039ad6f0,0x1028d6f101090108,0x6f12109121414214,0x2021014239509ad,0xd6f1010901012101,0x106bd6f014120429,0x6f21bd6f216d6f09,0x21910424212d2fac,0x1dd6f216020cd6f,0x219fd6f2190ed6f2,0x19016dd6fcd6f419,0x495f19ed6f390192,0x6f031910e6f20169,0x214101191493491e,0x96919976f486f201,0x95f19980f2024011,0x192486f976f5b5f5,0x6f2043e6f202e6f2,0xe6fe9201405e6f4e,0x82edd6fe9102e926,0x6fe94e98e6f47e6f,0x6f182e695fc80f1e,0x939e6f142d6fe92e,0xd939020ae6f795f0,0x13f0921929301920,0x5394e6f09393535c,0xf092026021039040,0xd290945d3895fd13,0xf219be6f11904045,0x23e6f40404049ce6,0xe214145e6f20de6f,0xfe941e9ce6f42492,0x40d09492e995fe80,0xd0920309ee6f155d,0x6f3090f6f3fe6f40,0x1f6fde6f7d6f096c,0x2103f6f2f6f55d29,74608540766081793,0x3f09309e76f31024,0x202401e76fa95ff1,0x209205f6f4f6f09,0xf6f6fae6f1f6f202,0x91924f6f2f6f07f6,0xe6f25f6f03f6f19d,0x519ece926e6f0207,0x19ec039315143e39,0xe393393535396f6f,0x9f6f394398f6f543,0x191509534101af6f,0x1969395339121401,0xf19519090f202405,0x19cf6fbf6f397f6,0x8f6f040410090404,0x19f6f52bf6fdf6f,0xef6f140cf6faf6f4,0x4604060202920093,0xf6007f100920ff6f,0x7f1b95f19401ff6,0x4009493020092191,0x1039201207f09020,0x507f0920293e307f,0x3e420209607f2020,0x4202e92020202109,0x2ed6f0210261707f,0x7f0907f0920807f,0x9707f20b07f2009a,0x4120240095315150,0x731db017a0ddb140,0xf2024071db0203c9,0xba3e137370f3f481,0x7fa3ed07f40202d,90424940327072270,0x2017f410119147a1,0x90117f4024010910,0xe910414310101013,0x210101217f4017f1,73187961669419921,0xd1217f4101210141,0x11f3f581f31370b0,0x2020240101202030,0x40e07f317f190910,0x1012101417f39020,0xf202404210101210,0x12617f1f07f20517,72726180139626985,0x39132f3f681f2024,0x410140400919717f,0x7fdf6f140717f40,0x817f101202010105,0x1202535013101202,0x7f5240417f117f10,0xe1039a17f1404091,0xb3e02d17fc17f0b3,0x7f15e17f420c17f4,0x391214121e17f091,0x910240109141607f,0x4120240101214011,0x203c917010161040,0x41e9ba47ea6b4010,72355664533651970,0x14227f0127f027f1,0x103702313c914024,0x109106327f410119,0x7f1e9104427f1242,0x39427f02527f432,0x1040213924212161,0x27f410fd6f101410,0x47a1024010121015,0x6e9d3e124c3e101,0xe6046327f412d3e1,0x2410d3e1827f21d3,0x14120241021927f4,0x41212161614c3e10,0x927f827f10101240,0x40401881f0527f4,0x27fe2ef17f219091,0xb27ff2e1e9127f1a,0xc27f4239019a6f2,0xa2ee27f10d27f39,0xa4703e40d27f4b2e,0xf24104e9424e940b,0xf4a2ed95f3f3f981,0x913e41037f4e9f27,0xee95f4f3fa81f41e,0xf0e17f707faa6fb2,72621785255783207,0x4041014242091912,0x42012137f139161,0x2101010101402141,0x39139a17f1404010,0x10137f1237fc27f0,22230536286736]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_8 : List (List Nat) := aB s10_W 250 [0xc1f0618340c901d7,0x721839c1f0621838,0xee8340624ee18340,0x406218e80f340724,0x2ac18340728e80f3,0x1834e2d62ac18346,0x3023d6244d183062,0x61d72bc18406218,0x62184061d621834,0x18340f5d7226d134,0x340c9721340f5d62,0x9d71b1da83407218,0xb2183fc072183400,0x830a2d72183fc061,0x40721830a2d61b21,0x8ac1f340721834fe,0x4d071b18340c9721,0x2183d3d40721834a,0xbd340721bc1f3406,0x40721cbd3406218c,0x834060dc971b2183,0x7e4072183492e071,0x218cc1f34072183b,0x13cb407213cb9c06,0x5714d213cb40724b,0x3cbaa057213cb7c0,0x5a97213cb050c721,0x2134ad4057213cb0,0x5d40562134055ad7,0x3d6213405e3d7137,0x7261cb405713405e,0xb13cb0621cb40549,0x295614d213cb0624,0x213cb4ad057213cb,0x5d056213cb055ad7,0x213cb05e3d713cb7,0xbcb05713cb05e3d6,0x5497261cb056213a,0x721cb05496213cb0,0x13cb057213cb05f9,0x296213cb05c971b2,0x621913cb06213cb0,0x2613cb0699213cb0,0x213cb06213cb0496,0x49c07213cb0f966a,0x721349c295724b13,0x40bbd5726ad13405,0xa571de2134057213,0x7b139c0572139c0c,0x9c0572139c04a572,0x726149c05740d213,0xb139c062149c0549,0x9c0572139c295624,0x139c0bbd5726ad13,0xc0571de2139c0572,0x972619c056213ab9,0x19c054962139c054,0x9c0572139c05f972,0x62139c05c971b213,0x19139c062139c029,0x39c049626139c062,0x40724b1c5d340721,0xb134295714d24b13,0xb4056264b1405724,0x5724b1405497264,0xf213405728b4b14,0x297213405040f7f3,0x4b13401a724b1340,0x47c079924b134072,0x24b1f1d340724b13,0x40ca724b1340a3d7,0x724b134aa0724b13,0x4dc1f0724b13404a,0x4b1340ec1f724b13,0xa9740d24b134072,0x24b13ab40724b134,0xb13404c7264b3406,0x407a724b3404c624,0x76a24b1340724b13,0xbda340624b1340f9,0x340524b34060d624,0x721347c053d7b4e1,0xa053d721340ca53d,0x213404a53d72134a,0xda9740d2134053d7,0x3ab4053d72134053,0x9572134053df9721,0xdc5d405721c5d342,0x4972100d40562100,0x1c5d405721c5d405,0x3405726c5d405626,0x134050d1f7fc1f21,0x340621c5d3402972,0x14d2134295726c5d,0x40549714d2614057,0x14d13405c9714d21,80327352259969687,0x521d1f340514d134,0xed34295722d1f340,0x4972615ed4057215,0xf134057215ed405,0x97213405540f7244,0x4096d5715ed3405c,0xb4d7213405fa7213,0x2191342957213405,0x34295721341a2957,0x572134dc29579921,0x4029ca572147c029,0x549721ab40295721,0x2140295f97214029,0x29a0e572140ba296,0x721402924d572140,0xb1405621402996d5,0x5fa62140295fa72b,0x62140295b4d72140,0x921429562141a295,0x2957214aa029579,0x721402950c727b14,0x14029572140294a5,0x572140295a9740d2,0x40295c971b214029,0x4ba2962134ba5621,0x3d562147c2956213,0x2134aa295721429a,0x2c295721342950c7,0x562134295a972134,0x214294c5621ab429,0x4295f966a2142956,0x295721da34295721,0x2134295c971b2134,0xd3407213429560d7,0x2191341a57219155,0x9140579921913457,0x549726194056261,0x572130a405721914,0x91405fa728b19140,0x34d706d213405721,0x134064d1a7213405,0x1a572100d401a572,0x6213403b5721403b,0xbd213405721403b5,0x1a57213405fbd7e,0x549726401a562614,0x799261405721401a,0x3405c97992140549,0x5721340b2d57991,0x134098d57288d134,0xdc549726140dc572,0x571340dc5c972140,0x341d40572134a6e0,0x3405621c13405721,0xd562134030d5721c,0x2cd2134057234030,0x37c0572137c04a57,265505]
theorem s10_l_6_8 : ae true s10_T 6 s10_d_6_8 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1739 [0x92421091d27f0121,0x1424201214011913,0x240410392421216,0x81f5013941012101,0xa9151909a96f3fb,0x53535637f537f202,0x20337f39a9339040,0x502401807f392101,0x9620405737f09353,0x5d8b5f519837f093,0x437f39040585d698,90230868641120544,0x81f5313535310121,81104513690760189,0xf539339139410121,0x5390203937f39686,0xb5f8f3fe81f50240,0xa6f3a6f396f686f9,0x37f040410a07f39b,0xc37f10919b37f02a,0x24009f27ff95f012,0xf0a5f19e37fe3e20,0x1995d6995d65dab5,0xfe27f40227f65d49,0x19e3ea37f202037,0xd31a5f09f37f2024,0x47f32024075d2975,0x7faf3f0240e3e100,0x11a247f040310114,0x386f204012121010,0x386f2a5fbf3f091f,0x1b07f402ca6f4ca,0x40b37f2024009194,0x7f2121385015191f,0x9010249447f24934,0x5da5d502906547f2,0x4494847f249249b,0x9205054925947f4,0xc47fb47fa47f3090,0x2f47fe47f102c5d1,0x92014921057f0149,0xf491847f01490259,0x7f24547f21021157,0xf535242095652525,0x62457f357f529f47,0x9952920205202021,0x99947f009990992,0x57f057f29c47f399,0xfd9757f2a5d657f5,0x7f157fb5d557f357,0xf857f8657f457f25,0x7f2492c5da57f957,0xff3e512121c57fb5,0xf067f2492f57fe57,0x2f3e267f52121167,0x1313857f13367f15,0xfe47f12957f02c5d,0xf547f2492567f467,0x56295767f667fa57,0x7f5295352b57f509,0x4921967f867f2946,0x7f2995299f57f201,0x7f209990299935a6,0x7f29c47f399299c5,0x3d67f0c67fb67f66,0x67f1067f212a5d17,0x7f17b67f867f1d9e,0x2b5d717077f130f6,0x67f767f567f7167f,0xf3e1030177fc67f9,0x77f1377f229277f2,0x3131231312267f04,0x312577f8283577f1,0x2125313125202131,0x77f3677f21212120,0x77f3212123702317,0x902977f421201218,0x7f0a3a77f2902902,0xc77fb77f50404034,0x7f29129977f02129,0x1921916060447fd7,0xf5f77f029025e77f,0x87f1287f20d5d087,0x587fa5d6012487f3,0x487ff77fd77fb77f,0x290787f687f8b5d,0x887f150510101d5d,0x47fa87f1987f0a13,0xf5b87f01290687f3,0x87f0787f20d5dc87,0x60447fd87f387f12,0xa5d17987fe87f260,0xd87fb87ff87f1010,0x717197f172097f17,0x1a87f2297f70b5d,0x97f1497f0397f496,0x10504e1016916025,0x4e797f10869169,0x4e897f1061010201,0xe5d51d0107020100,0xfc97f205050b97f1,0x97f51d0e5d131857,0x7f1d9b97fe5d171d,0x20f3e7d97f51d0e9,0x40e57f1a12402949,0x4f97f51d9a1f1401,0xa7f405050aa1f8,0x4082a7f1402014e4,0x5a7f24e403a7f42,0x7f40427a7f46a7f2,0xa7f62409a7f4068a,0xba7f48414121410a,0xf401214da7f1ca7f,0xf34e40fa7f402ea7,0x7f41aa7f585021b7,0xb7f08450411b7f2b,0xe2025b7f61d42023,0x206a7f2027a7f444,0xf2ca7f0202026060,0x51d02138b7f207b7,0x251d1012179b7f1,0x7fe5d02702177a12,0x2171d910e5d179b,0x31021a1412949202,0x67f3ab7f1210101,0x7f1167fbb7fb97f0,0xf080865010212026,0xf70db7f120131cb7,0x949242462fb7feb7,0xf24021a1041eb7f2,0x6f702b26f0621fb7,0x3c56f1a3d04e3a4,0x775f131577f675f3,0x5f13975f13875f13,0xc7f1c7f0af5d13a7,0xd4c7f06d569b75f2,0xd716d7ed37c75fec,0x75f36d8ed1d75f26,0x7f9c7f8c7f19ed3e,0x123fcc7f15bc7fac,0xfc7fec7fdc7f704f,0xa1d7f0d7ff5d8c7f,0x3d7f06d9c7f2d7f0,0x16d7ac7f4d7ffcd5,0xd7f904f323f1804f,0x78d7f7d7f6d7f7a5,0xa04fbc7f26d9d7f1,0x3d7171d356f7ad7f,0x36ded7f46d9bb3d2,0xd7fdc7f8c04fcc7f,0xa9b5d7f9b7a8c1f,0x6d7fec7f56d1e7f5,0x5f56d54e50a5146d,0x7d7fd85f0a64e1c8,0x7e7f6e7f5e7f50dd,0x7f74e1f85f0ae85f,0x2dd095f1dd8d7f9e,0x295f99195f0aae7f,0x1de7fce7fbe7faed,0x54ebed395f56d84e,0x7f887fa77f1367f3,0x7fcb7fab7f8b7fc9,0x1313131f7f0f7ffe,0x30a2f7ffe7f31313,0xa30a5f7f4f7f3f7f,0xa6f7fda5f131310,0x4e3131fa5fea5f31,0x30f7fa4e0a0b5f19,0xe13af7f19f7f987f,0xe94e131bf7f30a00,0x7fdf7f31cf7f0aa4,0xeb4ea87f31f7f1ef,0x208f31108f1b5fc4,0x131308f2b5fb4e31,0xf04f4b5f3c4e3b5f,0x28cc5f508f408f0,0xdd4e8029b81d66d8,0x4e81dceddc5f0546,0xdd10ec5f408f171e,0x76d1d9d4e81dded3,0x8a0797f3eedfc5f7,0x4e414f0508f73fed,0x4fcc5f176d096f7e,0x202949666f029b51,0x1ec08f1202b08f10,0x2c08fd08ffd7f108,0x66d170281e18c710,0x72aa71379a02c99b,0x6d717372027f97f0,0xf129491e7f202026,0xfb5f56d02e08fd66,0xc5fd08f18c81d7,0x71c5f9b17d9181d,0x6df08fd4eaad5d5f,0xd7d5f021bad6d5f4,0x4040231396254eca,0x1040241018f29490,0x18f01d5f218f118f,0x5f1218f018f2d5f3,0x9312f7f49093023d,0xe0404021f5d49200,0x3718f505e91d1f4,0x6401915d4979a47f,0x1c7f15d3494a0f20,0x8fd991d818ff4e49,0xa7f0214e1a18f91,0x5e3f7f291b18f61d,0x2b47f0361dd18f01,0x8fe18f2021925d49,0x3495a0f028f15ef1,0x202024f7f2c7f25d,0x31228f09128f5f7f,8903255433038]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_9 : List (List Nat) := aB s10_W 250 [0x7c0549726147c057,0x5497213405d56214,0xf1d405f9721f1d40,0x9cd721bad3405721,0x21340540e7213405,0xe1340572134c6d56,0x572138e340572a3,0x40a3d549711e2134,0xb05721340dee5721,0x7247d13405721349,0x213405721357d405,0x4056c0d134056c0d,0x7213aa0ca571302d,0x140ca572130ca5a9,0xca572140ca549726,0x2140ca5f976a2140,0x76d40621376d4057,0x40562133c4057213,0x62134095d57215cd,0xd2134057214095d5,0x2d5727b13aa057fd,0x2614aa057213aa05,0xf34057214aa05497,0x721340a6d5721940,0x7b3405727b1305a9,0xb4056267b1405726,0xc5727b1405497267,0x1358e405727b3404,0x5a1d712d1340562,0xf5713405a1d62134,0x340cd057213403d1,0x4057213fee405721,0x21304a50c7f3e213,0x50c740d213050c7,0x5721405490c72614,0x1340b6d621340b6d,0x342b5621342b0572,0x3d0572161e405621,0x5721433d05621343,0x32c04a5730e21340,0x4a57263404a5721,0x549726404a562614,0x23404a4c5721404a,0x390d456213b9d406,0x22d572178d405621,0x57214022d5621340,0x34069d57259d1340,0x549726142c05721,0x76a1342c0572142c,0x1f340571342c05c9,0x57213401ed57214d,0x2140549740d26140,0x572130fe405740d,0x13405fad72167d34,0xd057213405d1f572,0x21368e4057213449,0xd34057207d134057,0xa97261405a9721c4,0xa13405a972140549,0x5a97134011d5a976,0x13405c9a971da340,0x13405721342fe057,0x57213414e057204e,0x52d54972614052d,0x4072138d34057214,0x51d340572138d3ab,0x405721ab40549721,0x2134053fe70ed213,0x1347956261ab4057,0x1306b562135b0562,0x4054962614054972,0x5f9726121d405726,0x2a70b13405626140,0x6134052a6213405,0x626146c5626100d4,0x5261479562140795,0x626145b057214795,0x261406b572615b05,0x61da405726106b56,0x405c971b26140572,0x5726140560d7261,0xa760b14056260b14,0x7614052a62614052,0xf3d5721340f3d49,0x572134690572134,0x134054bd774d2134,0x549721404c54972,0x6a214054972121d4,0x1d54972140549f97,0x2140f3d549721401,0xf3d562140f3d496,0x562146905497214,0x72140549fa721469,0x405497214054931e,0x2140549edd7218ed,0x988e721441e05497,0x4d21405497214054,0x549721405494bd77,0x1da4054972cad140,0x49c971b214054972,0x2140560d49721405,0x21340572134d8d56,0xd5720bd1340571cd,0x21d405c97213401b,0x34057213454d5613,0x72134059ad72139d,0x19d572134019df9,0x572134cc0572134,0x177d34057258d134,0xc9f971da3405f972,0x56213466d5613405,0x21365d056213b5d0,0xed405729ed134057,0x456262e13406213a,0xd6244d130562ac13,0x72bc140562130523,0x40561d621340561d,0x40571b1da3405721,0x134009d57216d1f3,0xfc0561b213fc0572,0x561b2130a2d57213,0x134fe40572130a2d,0xffd571b13405c972,0x5721340ffd621340,0x2d405c972134a4d0,0x5c9721d2d405621d,0x13d3d405721d3d40,0x60dc9721d3d40562,0x7213b7e405713405,0x1d429621341d4029,0x62d5d13402972134,0x42e02972d5d34029,0x9723442e02962134,0xf0a0e67d1f213402,0xbb1340a0e7213f80,0x1f72138d1f402972,0x29ad1f721340299d,0x621349b029721340,0xf134029721349b29,0x213cd1f402972bd1,0x402965bd21340297,0x61335e402965bd13,0x24d72130090f24d,0xd2134024d72bb134,0x97213aa02924d737,0x34029721302924da,0x62151d342962151d,0x2134029721403b29,0x62bb134096d7dd1f,0x34096d62bb34096d,0xb4d72bb340fa626,0x21333e02962bb134,0x340296213029b0e6,0x21340297ad745e1]
theorem s10_l_6_9 : ae true s10_T 6 s10_d_6_9 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1735 [0x5e32915e91d328f2,0x528f428f1291290,0x628f02528f0428f7,99644410152775937,0x28f027102022a7f1,0x1192936062171317,0x40402106d291923,0x13a7f0124e0225e1,0xf293202062928f49,0x4e5a7f20935d0e77,0xc7f35d3923f29204,0x956529b28fa28f4,0x28f529c28f535040,0x1c28ff28f19e28fd,0x28fd9035e5021902,0x6238f49138fd28fa,0x5e28fb28f928f25e,0x49149c5d564f035e,0xd26f7f564f597a0f,0x438f338ff28f49c5,0xe149590259202401,0x197149538f101064,0xe47f49319638f302,0x498a0f7164e738f0,0x838f02338f492062,0x38fa38f438f2938f,0x12029d38fc38fd9b,0x8f5e7f291023e38f,0x2545e062048f02f3,0xfd9248f049d93020,0x8ff77fd93448f348,0x548ff38f4ddd90e3,0x8f91d45e748f648f,0x2b48fa48f0948f84,0x5254930903d9020,0x529938f535040095,0x2606202a48f348f,0x400945d0087f2932,0xf6e7f45d3b23f290,0x25914920b48f448,0x4023190217e7f49,0x2d48fc48f838f024,0x29e48f2d926a38f0,0xd5d291f48f291d5d,0x28fc23f292024010,0x58f158f058fc48f1,0x9e7f55d50d290232,0xd287f293358f74e1,0xf458f350d2900955,0x58fd48f29228f558,0x58f958f858f758f6,0x93009710121b58fa,0x909e58f3d58f55e4,0x2974ef58f30387f2,0x62028f7155ee23f,0xf02068f058f29201,0xe268f168f048f658,0x355e758f02158f65,0x8fd38f1858f049d9,0x487fd93f48fd946,0xdd568f958f358fd9,0xf65e75e768f668f5,0x7a58fc38fa68f968,0x8fb58fd94902258f,94690991810958293,0x68fc68fb68f52504,0x68f49543950e68fd,0x178f078ff68f5351,0x239378f14010278f,0x53540539585e3530,0x268f4985e95e578f,0x878f4904502778f5,0x8f978f14024595e1,0xb78f1f68f0b68fa7,0xf65ec78fa78f878f,0x78f07c68f95ed78,0xe94e178f562d68f7,0x278f02e68fe78f85,0xf29102310629778f,0x8f088fd9f78f0ae7,0xf01288f023090218,0x240088f388f158a7,0x625999492188f040,0x402291902291490,96984631433793282,0x8f788f15688f9a7f,0xe988f0888f488f88,0x5e99a4e062290245,0x9902022999020623,0x902a88f29990aa7f,0x92062300902b88f9,0x9d88f0c88f102402,0x79f7fe87fd67f30d,0x202716d0fd302313,0x301a247faf7f2020,0xf141f88fe88f0402,0x8fa5ee88f138f328,0x241398f49298f19,0x41598f29b5e14912,0x3e798fc5e1291202,0xed5ec5eb5ea5e70a,0x17f1017d91a98fe5,0x298f040f5e198f21,0x21ba7f416125798f,0xf5e20621045d5e15,0x4101677f2f5e104,0x10210120e5e238f1,0xc95f17668f548f7a,0x4f033f1c1f4b0f17,0xf318ff08f8ce4e71,0xfd98fc98f768f648,0x8f0a8fa5ef98fe98,0x8f4a8f3a8f2a8f1a,0x7f587fe67f757f5a,0x7fbb7f9b7fd97ff8,0x8f8a8f7a8f6a8fdb,0xca8fba8faa8f8c9a,0x468fe48f248fb38f,0xd88f988ff78fb78f,0xb8ffa8fea8fda8f,0x5e748fd991dc98f0,0xb8fd98f1010186d7,0x98fd90b5e86d75e2,0xd91021013b8f86de,0xf4b8fc5ef98f186d,0xa8f17b8f06b8f5b8,0x8f2ab8f9b8f8b8fd,0xf0db8fcb8fbb8fea,0xa8f01eb8f0b8ffa8,0xa8f1210c8f0196d0,0x96dd5e968f848f1,0x196d96d4b8f2a8f,0xfa68f948f3a8f101,0xa98f37e5e5b8f3b8,0xf777f317097ff67f,0xf1a20202126d7897,0x24f88f024929047,0x22c8f06e417f1a7,0xf74c8f0216e57202,0x97f077f316c8f5c8,0x4f2c1f0a3ea98f71,0x3171d71e97fdb781,0x46f7176d71d70aa7,0xe7c8f914f1771d1f,0x25e9c8f8c8f7d905,0x6ecc8fd9bc8fac8f,0x6efc8fec8fdc8f00,0x8f2d8f1d8f70d8f1,0x5d8f74d8f03d8fdb,0xb8f8d8f7d8f26d8f,0xbf7f2062101210a,0x4024106e29490404,0x1917f022c8f1a10,0x7f2ea7f019d8f021,0x77f31040272071cf,0x877f3df7f1297f1,0x2116e040402136d,0xd8fef7ffa7f0134e,0xf1b4e1b7f023951a,0x54c8f141c4e02717,0x5c8f129515241612,0x1026c8f152414925,0x8f57120104027120,0xf6b8f20502525010,0x50525045050513d8,0x534d8f7b8f504039,0x8b8f535652904009,0x395492520295d8f,0x26d8f9b8f208f524,0x250521012b7f4101,0x3390339171a88f51,0x252405257153539,0x94906cd8fbd8f204,0xfbe7f2949028c5f2,0x59e3d26e29202dd8,0x1965d0e8f49fd8f,0x65de3d491e8f2024,0x7d8fbb8f308fce7f,0x8f249202026ebd8f,0x202400975d32902e,0x8fde7f75d3293e8f,0x20213317f08d8fcb,0x101a1497f377f26e,0xd5fb14f4c1f41020,0x8f1a084e1c14f020,0xfe78f5e8f101014e,0xf3d07f0201017b88,0x7e8f6e8f597f477,0x184e8e8fd14f5c1f,0x10133902020cd8f7,0x691303031f5d3693,0xfa9130404f5d3693,0xf3693406431939e8,0xbe8fae8f693690d7,0x8f319303ce8f0310,0x101d7f36932030ce,0x8f43e2f01de8f313,0xee8f1312063032ce,0xb310121202101013,0xabfe8f32313106da,0x303101446e36e06d,0x32022f8f30931020,0x243a93093d7f233f,0x8f33f8fa935333f3,0x35b0ffe8f13131de,0x904f8f269342f8f0,0x8f59d36e015f8f6a,0xa979d46e06f8f13f,0x116d1fd313125f8f,0xe56e9a3016d30103,0x56e602fd31320266,0xf8f166e313029f8f,85915808280752394,0x16910a9302cf8f1,0x213691df8f691064,0xa91a924212613124,4161]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_10 : List (List Nat) := aB s10_W 250 [0xbb34061340297ad6,0x1a62bb13401a7219,0x992bb134072bb340,0x340ca72bb1347c07,0x62bb134aa072bb1,0xbb13404a727bbb34,0x433e072bb3404a62,0x72bb1333e062bb13,0x30b0e62bb1340b0e,0x740d2bb134072bb1,0x13ab4072bb1340a9,0x4962bb3ab4062bb,0x62bb1340f972bb34,0x3407ad6bb45e1340,0x9029713407ad5bb1,0x9621346929621346,0xf21340297210a402,0xa6213471e0fa7ed1,0x21340fa723471e0f,0xfa62134690fa737d,0x7210a40fa6213469,0x1afa721340c2dfa,0xc79921340fa72134,0x34aa0fa721340fa5,0xfa621340faa9721,0xa6213404cfa72634,0xa21340fa723404cf,0xe06fd1f213402976,0x3471e04962193471,0x42962162d3402972,0x2140b2d2962162d3,0x29720e1f1340297,0x1340f7e621341e1f,0x7134029f7ec9737d,0x29a9737d1342c029,0xe1f34029737d1340,0x621340293e1f7212,0x321d40637d1340dc,0x962134cc029737d1,0x131d402962134cc2,0x29724e1f13402972,0xfe0b4d6215e1f340,0x1da34029b4d71345,0xb4d6134029c9b4d7,0x36e1f0296134011d,0x2972130297e1f621,0x299e1f728e1f1340,0x345fe029a9721340,0x946d621387d02961,0xcee2134029721302,0x8d07219134c2d297,0x91341a297219134d,0x5c79921913429721,0x10a4029721913429,0xa6219140297a7219,0x9da3402972140297,0x972193402960d721,0x2934d706d213402,0x96213e1d02962134,0x2134029721383d02,0x296b0d1340296b0d,0x341a29b9772d1340,0x1a799213429b9721,0xd401a2972134079,0x2972100d40296210,0x2134029721403b1a,0x972134029fbd7ebd,0xa2960d72da3401a2,0x62137cd029623401,0x13402972130294cd,0x72134018e297208e,0x973d6134015d29a9,0x991da34029721402,0x4029799134029c97,0x134029b3e72128e3,0xd029621356d02962,0x291d1340297213f4,0x340297291d340296,0x72f0d34029621f0d,0x9a95c71342c0295c,0x721c8d4029613402,0x98d297288d134029,0x1340dc29c9721340,0x3402972134296fe6,0xd721c34029621c1,0x402930d621340293,0x2972cd2134029723,0x40299cd721bad340,0x96213402940e7213,0xd1340297213424e2,0x9721357d40297247,0x1340296c0d213402,0xca71302d40296c0d,0x29caa97213aa029,0x2e6213ae1f406213,0x2133c4029721340e,0x42947e62133c4296,0x97fdd21340297213,0x2952d727b13aa02,0x21340a6d297213aa,0x4029627b13029a97,0x2134029a1d712d13,0xcd0297134029a1d6,0xf3e2134029721340,0x290c72130294a0c7,0x1340be1f640d2130,0x2b0297213400dd62,0x730e213402972134,0xe1f4062132c0294a,0x297213407de6213c,0xd134029721390d40,0x97213402969d7259,0xc029c976a1342c02,0x7213401ed2971342,0x29fad72167d34029,0x213449d029721340,0x40297207d1340297,0xa134029a9721c4d3,0xa9713402911da976,0x29c9a971da34029,0x9721341fe0297134,0x14e0297204e13402,0x9721342979d62134,0xab402970ed213402,0x96b62135b0296261,0x62614029f9721302,0x340292a70b134029,0xd2961340292a621,0x74d2134029721345,0x294972140294c497,0xcd213402976a2140,0x40297213429d3e61,0x1340291bd720bd13,0x2971321d4029c972,0x40299ad72139d340,0x297213489d296213,0x7d340297258d1340,0x971da34029f97217,0xb5d0296134029c9f,0x29721365d0296213,0xaed4029729ed1340,0x6d62250f13406213,0x2ac1340297213403,0x429e2d62ac134296,0x3d6244d130296213,0x2bc1402962130292,0x34029721402961d6,0x2134009d2971b1da,0xc02961b213fc0297,0x1b213029a2d7213f,0x29c97213029a2d6,0x621340350f61b134,0x4a4d029721340f4e,0x713402960dc97213,0xd13405213492e029,0xcd621d6d387d06b0,0x91387d0621387d08,0xd0496261387d0621,0x21d6d3046d621387,0x46d621308cd46d6,0x962613046d621913,0x6d3401a6213046d4,0x4062191d6d34072d,0xd6d340497219d6d3,33]
theorem s10_l_6_10 : ae true s10_T 6 s10_d_6_10 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1563 [0x1341404f8f101410,0xd7fef8f56e1b9404,0xf66eff8f13402045,0xcf8f2046d7f12009,0x203210109f402021,0x34209f0131fe8f0,0xf7d7f433f3020302,0x20409f4043434309,0x7f533f609f3509f0,0x9f809f0430709f8d,0x410676e709f43490,0x3104641276e709f,0x176e31b09f2176e3,0xf406020c09f42410,0x2e09f30204210d09,0x101313f09f131310,0x6809f41410236104,0xf412404141212161,0x4c09fb09f1010909,0x3fd317013019c1f0,0x8a26d3430c93126d,0x39f8f10314fd3430,0xd3186e213af8f131,0x71d3430c93771dc3,0xeef8f37d3d34086e,0x46d20209b36a1796,0x7a1d4b6e419fa6e3,0x181313204024409f,0xf1313f09f13e09f4,0x2310819f10104719,0x2355fd310121bf8f,0x42393c6ea9151514,0x43d6ea96fd31351,0x2b19f13130401369,0x5f8f0323d6ec6e01,72393776680801298,0x1210d19f13101a91,0x36d30303136d7fd3,0xe5cf8f3035f6ee6e,0xb19f131303414307,0x107ef6e21e6e5013,0xa924310310d19f10,0x2412301024016931,0x29f1023131326030,0x21810296e1016931,0x4012229f129f150,0xa927e429f20417e1,0x5f11d1f4137e629f,0xc95f117e2d1f437c,0x29f17e3d1f9b0f14,0x102fad27e1ead024,0x1024310213101369,0x1020216910240169,0xa924012010240120,0xb1d141a91229fa91,81091416201675040,0x1ff8f0b1d31026a1,0x131013691e7f1028,0x2431515102156d3,0xf140401024016931,0x150215a6e13200b6,0x53107e54e021527e,0xf1023131012693a9,0x102b6e1016913629,72624946871010312,0x2013137e8a1d1031,0x29f37e8102a1d101,0x29f339b29f1a29f9,0x19920a29f4a6f359,87416681641088018,0x30204031d6e02404,0x320643193c29fa91,0xd29f693691c7f369,0x3f7f0109f310e29f,0x7f3693203193f29f,0x13125f7f604f7f2c,0x313126101013ee8f,0x931020303101031,0xc7f633f3202209f3,0x35733f3043a93094,0x39f36e023039fa9,0x9120a946e02139f1,0x2431931024016916,0xfc6912064e369320,0x24d016f8f691324d,0xf239f139f69fc059,0x639f539f1439f339,0x9f239f2069102010,0x2339f939f0839f73,0x4a39f5e7f31309f0,0xf3a9043093a92020,0x60210a9839f35833,0xe7f933f304309302,0x40302137e7f69026,0x243231939f3739f,0x74e2c32023430931,0x319e7f3509f20309,0x1204a39f31020201,0xa932431930240169,0x7ea9369369353693,0x404313569203394,0x47e6494e53041369,0xf303120ae7f31260,0x1369202023131c39,0x9d09f03120302043,0x526f3a4e626f2036,0xf3e39fd39f202020,0x1531020049f20f39,0xaf7f103031431025,0x8f6910240169149f,0xa9031024013691df,0x1021a91a92401201,0x313131401201210,0x102d46f012e149f1,0x101369103143bf7f,0xcf7f02131c6e0213,0x101231310131c19f,0xb4e1e6e20ef7f303,0x1310243c4e1f6e20,0x1021404010240169,0x93101d39fa921010,0x8fd320243393101a,0x93924f1e1f533935,0x9fa9391040502056,0x2401201515349f24,0x3503043093e39fa9,0x985d549f69449f35,81222598259785811,0x31f39fa910121402,0xa24f320243393130,0x369102749f649f02,0x95d57e3202be7f31,0x9f202405934d6919,0x8fce7f95d34d6994,0x49f320257e649f30,0xe02de7f32024309a,0x1049f41041210157,0xe1f0484e9fd34ca3,74397492879946036,0x131310129f802121,0x31b49f3021012012,0x6f02101021023702,0x120296ec49f10898,0x1096ed49f1021010,0xe49f040121010702,0x9f01f49f01e0d401,270597]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_11 : List (List Nat) := aB s10_W 250 [0x401a621913408cd7,0x40621de1f3406263,0x72f0d3405213ee1f,0x4043d6219134043d,0x7219340c2d497213,0x4043d62130a40c2d,0xc2d7234043d52193,0x40c2dfa721930a40,0xd521913443d62193,0x9130a4c2d7213443,0xf6219134c2d7a721,0x4b8d049721340190,0xc2d72134b8d06213,0x1913e1d062134690,0xa34072191383d062,0x2191381d4072191e,0xd13406b0d1913406,0x97219341ab961972,0x404ab9721934aa0b,0x72193ab40b972193,0x9ea34062130a40b9,0x34b961972d340521,0x219347c0b9799219,0xd0b97219340cab97,0x3402bdb9721934b7,0x740d219340b97219,0xa40b97219340b9a9,0x219340b9f9721930,0xd406219100d3407,0x621913403b721910,0x193401a72191403b,0xa7a72130a401a726,0x72619341a6213401,0x41a7a7219130a41a,0x6219137cd0621913,0xa7d34072191304cd,0x7219134051e72191,0x1934072130a4015d,0xa7992130a4079926,0x134011d799213407,0x72191331d4079919,0xda3406219134073d,0xe621928e34069919,0x6cd13407219340b3,0x46219ac134079919,0x219130a479926193,0x1d6992191347a799,0x919da34599191341,0x134699196cd13469,0x62191356d06219ac,0xd1d340721913f4d0,0x62191348d4072191,0xf0d340621991d340,0x3452130a405c7219,0x72619345c6219f0d,0x47a5c7219130a45c,0x2191c8d340721913,0xd34062191340b2d7,0x621934098d621988,0x30a40dc72134a4d0,0xdc721340dc7a721,0x340dc34d66a19134,0x34062191341d4071,0x621934030d621c19,0x1340cfd7263d1340,0x7c0721340cfd6219,0x37c02bd72191f1d3,0xa72619347c072191,0x134005d721347c07,0x62191d5e3407219,0x213404be621d5e34,0x4c6d6219134c6d07,0x621913476e621913,0x90f34072fe1f1340,0x721290f340621912,0x49b07219130caa3d,0xe62191349b621913,0x947d340621913424,0x3406219357d40621,0x219135be4072e5e1,0x19134062135be406,0xca7191302d406c0d,0x9340ca721913b7d0,0x40721340ca7a7261,0x134095d721915cd3,0xe6219134027e7219,0x61934aa072134027,0xa07a72130a4aa072,0x627b13407a72134a,0x340a1d612d191340,0xc72130a400c7191,0x9161e3407213407a,0xe0721913433d0721,0x1347fe062191347f,0x4a7a726193404a72,0x191850f340721340,0xd062191340950f72,0x934b7d072e7e13b7,0x72130a4b7d07261,0xb7d0fa728b134b7d,0x72134b7d07a72134,0x50f4072e7e13407a,0x913400f1f721913a,0xf6b50f191340621,0x1f1f3407191340c5,0x219132f1f4072191,0x93e721302bd93e6,0x13407a93e72130a4,0xf0721913f1f34072,0x3402bd7219134d50,0x728b13402bd72619,0x90d407213402bd7a,0x62191390d4621913,0x78d340721913473e,0x6219134022d72191,0x3404f1f627ee1340,0x7a72130a42c0721,0xd2619340721342c,0x340640d213407a74,0x219340fad621967d,0x4d340621907d3406,0x972619340a97219c,0x3407aa972130a40a,0xd7a719da340a9621,0x2193404c62134052,0x90f62191340390f7,0x26193ab407213403,0x1346c6213ab407a7,0x7962191340797219,0x6219135b06219134,0x619404c62191306b,0x10a40626130a4072,0x913406261407a626,0x46c61913402a60b1,0x726193479626193,0x61935b062619345b,0x306b626193406b72,0x6261930a4072619,0x626190a4062630a4,0xa26194062619407a,0x40f962619340f976,0x40560b1934062619,0x76193402a60b193,0x1913469621913469,0x9340621913450d62,0x962193404c497261,0x13407a497210a404,0x8ad40721407a4962,0xc72138ad40621913,0x8ad404c72130a404,0x6238ad404c62193,0x30a404c721938ad4,0xcfa7230a404c6219,0x95930a4072193404,0x7a72130a407a721,0x28b130a407219134,0xa30a40728b10a406,0x21930a4060d7219d,0xa40726cd130a407,0x130a4034d706d213,2]
theorem s10_l_6_11 : ae true s10_T 6 s10_d_6_11 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1616 [0x2102a10413214304,0x1308040212082121,0x80229fc86f80283,0x59f7a6d67e0159f1,0xe49f30e0dc49f31,0x9f1459f202082108,0x9f1659f020850255,0xf059f20210850275,0x9fa6d859f459ff49,0x9f0a59f4959f0855,0x9fe59fd59fc59fb5,0x9101012014a59f95,0x9f40101067e7023c,0x1431282a6dd49fb4,0x9fc1d414f59f1082,0xf108130401404116,0x14369f1428014269,0x59f3eb6242c1d424,0x369f269f169f310f,0x985eb669f77ec1d1,0x414769fb9246216b,0xf46869f1412b977e,0x6c6d5b6d2a69f969,0x769f3669f1eb0262,0x1204b4d0b901d69f,0x7eb4d021486ae69f,0x2848406ab1e12018,0x97e179f5a3d6d66d,0x70281e5a30d6d66d,0xd11d0267ed6d1070,0x3e69f18281a7e881,0x17e179f108a7e080,0x4140404302404010,0x4479f10402143128,0x3140140401579f41,0xbd1579f310479f31,0x5679f14d4e91e00,0x29f6e1f501250508,0x307e1f402779f184,0x5323e679f0879f2,0xd05a6e10979f2102,0x9f5102827ec2e51b,0x1c79f5105b79f0a7,72691051252425808,0xd79f40404b940104,0x40c7ef79f4040b7e,0x4d79f289f189f010,0x489f24389f0f79f,0x40c7e4b7e0402045,0xf82131310629f802,0xf020b6e589f10e86,0x314219e1f2421689,0xd2e802014d7e1081,0x1989f889f012037e,0x689f302589f30a1d,0xf4a89f010989fd7e,0x404c89f14080b89,0x9f041b89f40a89f4,0x89fb9e89f43041d8,0x148424099f12462f,0x99f413024199f024,0x99f204199f099f32,0xf20120499f210213,0x41c0f04009020f89,0xb940599f4307940,0xc0e7e41d30699f21,0x69f0106414204040,0x69f3c0f899f02129,0x401b99fa99f999f9,0x599f13d6f632999f,0x99f1b33f21210e7e,0x213c24303213032b,0x99f0100d0121000d,0x30304303010801c,0xd2d99f3c99fa99f,0x99f60d219240b6d6,0xd230a9ff99fd99fe,0x2424e33f253128b6,0x231a9f0101024231,0x43f2124140244c,0xf83e32a9fc6d0201,0xf43242646c6d23a9,0xf0210a9f2f99f4a9,0xf3a9f17c6f2342a9,0x9f1360e15a9f04a9,0x47a9f324e430186a,0x9f8a9f2023130202,0x8925a9f360e2898a,0xf40207a9f102124e,0x430420402aa9f9a9,0xaa9f430404029a9f,0x3132ba9f81024202,0x212ca9f314e43014,0x2f7e302031302020,0xf0f7eca9f102114e,0x324216a9f2421ea9,0x61b9f0b9f202fa9f,0x38902ea9f3026892,0x202022b9f02e920,0xf4b9f43b9f0fa9f1,90356783804708281,0x24b9f43242646243,81915514446692416,0x9f030b9f24123043,0x132ba9f03f2f343b,0x27b9f6b9f3040140,0x6b9f102010202b9f,0x2052520204027b9f,0xb9408b9f40402420,0x14ab9f19b9f41084,0xcb9f3420bb9f4304,0x30241430404020b9,0x49b9f3db9f040241,0x9f18b9f021eb9f20,0x31020102606263cb,0x9f402023021fb9f6,0x9f93e1020102400c,0x2026890202c9f21c,0x1c9f0c9f20260890,0x6208e09902020206,0xb1506c9f5c9f4c9f,0x42317c9f0210102e,0x2bd4012014808140,0xc9f18e1e4ec4dafd,90437363400624633,0x9f10405bdc3e4141,0x21431042dfd014bc,0x9f43bc9f10402141,0xfaf1fdc9fcc9f1e0,0xc9f14318ea7e4f24,0x62f7e4c3e101414e,0xbf1f414cc9f1421,0x414141414dc9f104,0x6d790d9ffc9f4141,0x1e6d2d9f4101689e,0x12e6d33d9fa0e404,0xfb0e41414121e6d2,0x1316d9f315d9f4d9,0x7e234fef1ff09f13,0x9f414147d9f1434a,0xb9041404010417b,0x4043bd0241b93032,0xd9f162fc9f1410b9,0xf21c0e4144d9f123,0x6216b921334f6002,0x101b94b9146d9f24,0xbfd4bdd0e40413a4,0xe86e040a6d76da1e,0x40c94a6d76d97e28,0x124101348084338e,0x338e7c9f1b948404,0xf07f037cfd34086e,0x4f202f0728ead9f4,76195141840421219,0x2f1021eb0104314,0x83131401210734f3,0x431414138e5d9f31,0x9fdd9fcd9f13bd9f,0xf1418e834f402fed,0xd79f1e9f0e9f4fd9,0x204e9f3e9f202e9f,0x46e9f3b7e5e9fd7e,0x9f48e9f37e9f2010,0x5e9f40d7e40209e]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_12 : List (List Nat) := aB s10_W 250 [0xa4072130a4098e7,0x219130a4072151d3,0xf1f7920f2130a407,0x2130a4072130a405,0x4072130a4011d76a,0xb2130a40721da30a,0x60d72130a40c971,0x21913ead062130a4,0x913406219130a8d6,0xa7191340a5d6d0e1,0x1407afa6213407af,0x60d7219da3407a72,0xd13407a72193407a,0xd706d213407a726c,0x7a98e7213407a34,0x2136f1f407a72134,0x7a721347f1f07a7,0x1f3407a78f1f2134,0x721321d407a7219f,0xa3407a7213407af9,0xc971b213407a721d,0x3407a60d7213407a,0x346219162d340721,0x19134d3e6219162d,0x1bd620bd1934062,0x62490f1340621934,0x321d40721340af1f,0x1321d4034d66a191,0xd3406219134054d7,0x72193409ad621939,0xd134062198fd1340,0xcc07213407ae628f,0x21958d3406219134,0xe1340621977d3406,0x62199ae1340728a,0x34011df9729ae134,0xf9719da340f96191,0x3466d07196cd1340,0xd621913466d62191,0x913b5d062191343e,0x34062191365d0621,0x62138de4062590f1,0xd191306219134e2d,0x40721913023d6244,0x2bc1914062bc1913,0x61d6219134061d7,0x621340c7d621914,0x1934e2d51b19da34,0xc194052bc1934062,0x3406219340c7d62b,0x21913fc0606d19da,0xf13406219130a2d6,0x52199ee34062bf1,0x34060d34d6291d34,0xde62f50f19130619,0xde1913407219130a,0x4062191340dbe729,0x91337e0606d6cd13,0x407219130060f621,0x340690f72191323e,0xf621323e4062191,0x4098e34d62134069,0xf40621cf1f340613,0x91df1f3407213640,0x621913160f40721,0x3e1d407213e1d83d,0x7b0d13e1d40621ea,0xd0b97213e1d7c0b9,0x21ea3e1d0621347e,0xe1d0621381de1d06,0xb0d13e1d05b0d213,0xe1db9672d13e1d05,0x3e1d7ed0b9799213,0x6213e1d0b9f9721,0x613e1d0699213e1d,0xe1d06213e1d04962,0x7213e1d0f966a213,0x483d0721ea3483d0,0x134053eb9721381d,0xd0621383d0cab972,0x381d83d0621ea383,0x3d05b0d1383d0521,0x83d053eb9772d138,0x496261383d06213,0xd21ea340721383d,0xa3407b0d1ea3406b,0x72d1ea3406272d1e,0x34b9721ea341ab97,0x21ea3401a79921ea,0x1ea34072ea3401a6,0xc0721ea340dc7992,0x1ea340ca721ea347,0x1f721ea34ef1f072,0xa34aa0721ea340ff,0xc727b1ea340721e,0x1ea3404a721ea340,0xa340721ea342c072,0x21ea340a9740d21e,0xab40721ea34052d7,0x497261ea40621ea3,0x21ea4049621ea340,0x40f9721ea321d407,0x1ea002f340721ea3,0x40721ea340102f72,0xb21ea340721daea3,0x60d721ea340c971,0xd21381d40721ea34,0x407b0d1381d406b0,0x381d406272d1381d,0x21381d41ab9772d1,0x1a79921381d4b97,0x21381d40721381d4,0xa0721381d40dc799,0x81d400c721381d4a,0x9721381d42c07213,0x181d40621381d40a,0xd4072181d4049626,0x21381d40721da381,0xd721381d40c971b,0x2d1340621381d406,0xb0d1340cab97b0d7,0x21d406b0d1340dc6,0xb0d134011d6b0d13,0x890f6213790f406,0x6b0d1f1d34062134,0xd613406b0d1340ca,0xf406b0d1340496b0,0x340890f6b0d13790,0x621202f3406b0d1,0x2d134b96213302f4,0x9721340b9e0e7997,0xb9e0e772d1340b9f,0x72d3401a572d1340,0x1340496672d13406,0xb972100d40b9672d,0x21403bb96213403b,0x3d1a623401a49b97,0x200d401ab9623404,0x1ab9623403b1ab97,0x6213443db962403b,0xb2db979913411db9,0x2134dfd0b9721340,0x1d40b972134dfd06,0xb9621c340b962134,0x1402f3406234030d,0xcdb962bad340b962,0x621340502f623409,0xdddb972134c6db9,0xb9721340ddd62134,0x21349bb9621349b0,0xd40b96c0d1340b96,0x721347fe0b971302,0x95db972133c40b9,0x6234aa049b972134,0xb9a1d612d1340b9,0x972134027eb97134,0x433d0b9721342b0b,0x406263404ab97213,0x1390d4b96213602f,0xb962134022db972,0x234069db96259d34,0x40b972138ad40b97,0x6213479b962151d3,557166777]
theorem s10_l_6_12 : ae true s10_T 6 s10_d_6_12 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1693 [0xe13a34f4099fae9f,0x34023335f4148a90,0xfb7e1719fbe9f341,0x9f20401ede9f3ce9,0x204042024fe9f3ee,0x4bd9f10405bd4020,0x24621431242dfd01,0x1040602f414dd9f1,0xf0f9f4cd9f14ed9f,0x4c34f702f728e0e9,0xfc7e2020f79f1201,0xae9f3f9f12f9f1f9,0x9f2014025f9f4f9f,0x9f127f9f6f9f019e,0x4e14d17f102e7e8f,0xaf9f9f9f1c7e2043,0x4df9fcf9f20bf9f,0xef9f525624020204,0x84b94242ff9f3242,0x12b9421324624312,0x1024241402623024,75136273839945252,0x2902f010ef9f6204,0x14010210b9012010,0xf0b02f10401a02f0,0x313010af41301499,0x3920af040106bd4,0x40102403104d02f,0x4041427bd30af03,0xf100af0124f02f01,0x108bd402020af40a,0x1021620460af48e0,0x1246212828212462,0x6214be9f10402143,0x32779f462143121,0xe9f1420840af2484,0x29f9f4304024014c,0x40af9f4de9f04040,0x102401e1014ee9f1,0x30104170af410120,0xaf430bf9f4334e4,0x4204024130404028,0x210828490af2020,0x1b9141e9f08eb924,0xc9fb92101189f010,0x9f148e012143e9f4,0xf34f0212f21b922e,0x10240289fa79fb91,0xeb941a0af5c9fb92,0xf0044f312f841448,0x9f6c9f424389fb79,0xaf020412f60af4e,0x409bdd0af4c0afb,0x290afcf9f4fe9f04,0x205df9f43040420,0x80e0af201204313,0x245e9f0512f4d0af,0x404021f9f4324024,0x9f489f2f9f46e9f0,0xf9f340404104017e,0x9bd01aff0af4623,0xaf4f9f48e9f0404,0x305f9f430404206b,0x43210f0afc0af412,0x401010496f312103,0x2101011af2001af,0x304b08f3ca103041,0x811afb941030410,0xaf2102121af23101,0x141af02108210131,0xaf310124201f6d02,0xaf104241af31af21,0x1024042f6d71af61,0x81af840402540243,0x1af0284040420421,0xaf21af3f6d101246,0x191af024281af71,0x1050312528596f02,0xfb1af42412a1af12,0xaf01210370231c1a,0x10203e1af12021d1,0xaf03121210312102,0xf20207d4012603e1,0x7d1012af140102a,0x4022af1210102404,0x2af3207d16808402,90089769249417969,0x142af40640432af1,0x4210102040470240,0x20262af58e104040,0x4072af1421058e10,0x61afc1d92af17d12,8181065237194622,0x2afb2afc1dba1c1d,0x2af102177e912f5c,0x68ee2af5b7f1012d,0x3af213af03af3b7f,0xf143af33af0168e2,0x204e92073e1053a,0x83af142173af63af,0x1a3af78e2063e10,0x260d3afc3afb3af1,0x8e41401202021606,0xe3af41ca7f481417,92244559413633327,0xf14af04aff3af121,0xaf34af02b3e1024a,0x201204104102444,0x8e14024012101402,81355674567581736,0xe474af64af140124,0x1502181831310188,0x3121020313101310,0x4838410120202160,0x4af3184af010efd3,0x4120a4af3102319,0xaf404b4af1208012,0xaf12501d4af202c4,0x4af01210521284e4,0x101050214105305f,0x15af020105af2020,0xaf40425af1010202,81896029547348021,0x10555af014105047,0xb988e58e40201010,0x4af362af62101215,0x17d10b902117d02b,0xafb964af72af6210,0x24242612128282b4,0x476242175af65af4,0x301d120102010212,0xaf71724203a2af70,0x721795af20702385,0xf1080712159f1ba0,0x1021c5afb5af0a5a,0xafb5af10121a5af2,0xfc5af07127b2afc2,0x2af4020270127d5a,0x3105012482074af9,0x9ff6d6e4af3d2af6,0x6d869f1d0f046086,0x9010e5af21202f,0x43e2af407940416,0x8e302f5af042d0f6,0x20101006af2061d6,0x2301212120120121,0x69f07d2101010103,0xaf201007d20c4afa,0x1921a69f243f2016,0x2af20b6d70d205af,0x2170dd4af2b6d30,0x6d020c6d44e03af3,0x4313af4226af462c,0xaf0373e160212025,0x6af2e9136af20353,0x25256af4363af404,0x6024024373af4020,0x383af0363e12021,0x46af60378e08a9f2,0xa3af040203130250,0x2040366af4025024,0xd3af0545204c3af0,0x14160212eb025424,282987198083088]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_13 : List (List Nat) := aB s10_W 183 [0x1340b9621306bb96,0x90b971340b92a60b,0x6213469b9621346,0x62d34b9621702f34,0xeb972802f1340621,0x2134000e62134000,0x902f62134cc0b97,0x96213466db962134,0x365d0b96213b5d0b,0xb9629ed340b9621,0x62ac134b9623aed4,0x23db96244d130b9,0xdb972bc140b96213,0x14061db962134061,0xa2db96213fc0b962,0x62100d3403b72130,0xd401a62100d403b,0x728b100d401a7260,0x90f062100d40791a,0xd30a90f62100d39,0x962100d340497210,0xb100d4062100d404,0xf052100d4079628,0xd0a90f52100d99,0xb1a6263403b1a721,0x2146903b1a726403,0x903b721403b1afa7,0xb62613403b721346,0xb5261403b6263403,0xb623403b4c626403,0x21403bfa62146903,0x90f40521b90f3406,0xe40521360e40621b,0x9726134b8d072160,0x4b8d01a7263401a4,0xd06234b8d01a6263,0x62635b01a62634b8,0xb3401a626301a6b,0x401a2a60b3401a56,0xa621340190f49763,0x62bc401a52bc3401,0x37cd049626137cd0,0xcd496261304cd621,0x6991a7d340621304,0x1a7d4061a7d340a9,0x49621a7d34049726,0xa02f1340621a7d40,0xf621a7d340c90f72,0x2f1340621340c90,0x51e621340c02f62b,0x6214051e49626140,0xd02f34062608e340,0x18e621340e02f621,0x599134063e626340,0x34015d497134063e,0x2a621340f02f6991,0x134360f06134015d,0x3406213469015d72,0x799f0d3405991d1d,0x2f3406992134005d,0x69921349b072101,0x40ca73d7213112f4,0x6b79921340797213,0x9921306b69926130,0x31d4079926340497,0x3d626131d4062613,0x9960b13407261407,0xe1340626bde13407,0x90721340212f62bd,0xad13404979921346,0x49721340312f699c,0xf134062d90f1340,0x699134011d4972d9,0x73d4972131d4049,0x6214073d4962134,0x3412f4066a1331d4,0x71331d4011d6991,0xe134062bae1331d4,0xc961da331d4062ba,0x9213f0e061331d40,0x3d6213f0e4073d79,0x12f073d6213f0e07,0x295e134073d72135,0x134e2d5295e13406,0xc140599bc1340699,0x406991d2d340699b,0x1340712f62612f13,0x6d0621d1d356d062,0x91d356d0521348d5,0x56d062f0d356d052,0x621356d04962613,0x8df4d0621d1d3f4d,0x5291d3f4d052134,0x613f4d062f0d3f4d,0xd3406213f4d04962,0xf0dd1d3406291dd1,0x40ca71d1d340dc62,0x1d340460f721d1d3,0xa961d1d342c0621d,0xd1d3404971d1d340,0xcae72e90f1340621,0x1340cae621d1d340,0xd406291d348d4062,0x812f134062f0d348,0x1d340621340dae62,0x406291d340496269,0x1d340ca6291df1d3,0xe62e90f91d340629,0xed13406291d340da,0x4097d626ed140526,0xd3406214097d5213,0xd52f0d34049626f0,0xd340dc52f0d34e2,0x340a95f0d342c05f,3853]
theorem s10_l_6_13 : ae true s10_T 6 s10_d_6_13 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1289 [0x621225af4186af21,0xa6af41296af4b91,0xfef8f10101b1af01,0xf75af45af42afc1a,0x3b6af4047444f422,0x2041010250795af4,0x210101012124534,0x2120117dd69f91af,0x1d69f0522f217d0,0x412504162039d1af,72641386112967186,81549961694679570,0x52084aff3af40202,0x20252024304af40,0x940252094af14af4,0xaf403b3e1201201b,0x204023c6af420324,0x4af34af4d6af0405,0x4af420404e6af20a,0x6a31d12042020434,81083149272416784,0xa02f6af102a1012a,0xd87e6a0796f231d5,0x2120210208c12b1,0x1201702106a31d12,0xf2ee2e1212101010,0xa1026a1012101012,0xaf2020107af087e7,0x7afd6d0121212017,0x5a97e31d02070212,0x39b6aff8fb1db96f,0x23027d379a341e1,0x1d6d02310213121,0x127d302320b1d5a7,0xf601ffd0abd26023,0xaf067af57af2147a,0x730122a1bf8f3177,0x4f922f3055f27d73,0x3e5a62095af97e84,0x732066e56eaa3200,0xca102010201944f3,0x87af302e08f0a6f3,0x142310201040e08f,0x6af10167e02027af,0x2a27af31070210f,0xf101a7af01097af1,0x401206297af1047a,0x7af124121257af12,0x4202162b92026126,81249163630063376,0x1020102b90202121,0x31c7afb7af424126,0xaf40240412023702,0x7af16104702401d7,0x612626996262505e,0x2e7af06242124212,0x24203c9120424261,0x9404241261212476,0x124246124176230c,0x201242126162102,0x1021404370231c93,0xf7af150250505052,0xf18af12108008af5,0x1042618afe7af28a,0x23c90210b7af2042,0xc7af419f1228af76,0x52060801017d7af,0x2020202025192052,0x38aff08f10412050,0xaf158af0248af140,0x3030130103120268,0x23e0679f1f22f051,0x178af03148af38af,0x78af12040101010,0x5050505158af0405,0x2032f52404025250,0x303098af88af2020,0xf302505050205035,0x102030370303088a,0xa8af701a6e98af0,0x6050d19f131132f,0xf050303031050501,0x240324024104432,0xaf1b8af01061e505,0x7e8a6f6532f0c8,0xf010501050312525,0x5a8af1e8af521d8a,0x32f0101d8af01020,0x189f010840106418,0x79fa32f61e010101,90626898128964090,0x1339102101c8af01,0x2012080801010502,0x37023109af302101,0xf101608080101010,0x6e29af106101019a,72340172938805515,0xf139039af1390139,0xaf054d0f059af49a,0x9af39af0995d0f69,0x63c9102412101024,72340174701604672,0x3036c9302412101,0x4b940479af101017,0x1047242f040189af,0x202b920199af2020,0xf40b9404a9af1010,73307138256017562,0x889f02021b9af012,0x231c930b9af2601,0xd9af3c9af031b6f7,0xaf01201010c9af27,0x210a1d98e1021c9,0x2820208b9af21207,0x2929f4b6f50f9af,9186004572281090]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_14 : List (List Nat) := aB s10_W 214 [0xd40526edf0d3406,0x2f0d34097d626edf,0xc495c72f0d4097d5,0x621912f34061340d,0x49b05c721340560f,0x5c6130caa95c6213,0x3449d05c61390d40,0x6b5c62650f134061,0x621340a5e4972130,0x346905c721340a5e,0x40497261c8d40621,0x21c8d4049621c8d3,0xf90f72a12f13406,0x1340f90f621c8d34,0xb2d72134cc0b2d72,0xcde134062cde1340,0xb2d621340b12f62,0x6261340b2d76a134,0x40b2d49626140b2d,0x4961340b2dc9621,0x21c12f3406288d34,0x98d49621340740f6,0x9721340d12f62340,0xa6140dc621340dc7,0xe12f61340dc2a66,0xc62134690dc72134,0x340dc49774d1340d,0xf066a140dc4966a1,0x2d340dc66a134f12,0x4a621f1d341d061d,0xd21341d0621341d0,0xe7263d1341d40740,0x4085e621341d4085,0x497261341d407213,0x22f1340621341d40,0x4a5213406fe49720,0x496261c340621c30,0x6134017d521c340,0xc3405ae6263d1c34,0xd340540d21c30521,0xd061c34017d51c9b,0x62634030d62134da,0xad030d6234030d49,0x6234066e30d6234d,0xc005d623433d030d,0x2b06213017e52137,0x62161e37c062137c,0x347c06c72637c04a,0x6b721347c079721,0x21347c690726137c,0x1340621347c050d7,0x2134001e4972122f,0x134062134001ef97,0x134005d4be72222f,0x972134005d322f72,0x5df972134005d4,0xcd626bad34062134,0x1f1d3402a6263409,0x4cc0721f1d346907,0x6210ce340621f1d3,0xc6d0ca621340422f,0x4062522f13406213,0x21622f340626a3e3,0x2130ca62638e3406,0x3d72139b0a3d611e,0xe1349b072134690a,0xd621349b0e7d72e5,0xf21349b0721340e7,0x621349b0860f7722,0x139b0a96213aa9b0,0x9b0497261349b072,0x976a21349b072134,0x22f1340621349b0f,0xf972134024e49728,0x7d3404962134024e,0x496213922f40624,0x6c0d6134062357d4,0x2daa05c0d134049,0x4049661302d40613,0xa62133c0ca61302d,0x130caa96215cd30c,0x9ca7213406cca76a,0x26135b0ca7213407,0xca2a661340ca2a7,0xca72134690ca7134,0x40d4dca72134050d,0xa72134054dca7213,0x4089dca72134cc0c,0x52d627b133c06213,0x133c70e4072133c0,0x33c40721370e4062,0x2133c40c0e72136e,0xc40e2e721340c0e6,0x49726133c4072133,0x1a22f34062133c40,0x7e497213b22f4062,0x21340840f6213404,0x95d7215cd340497,0x21349dd0621349dd,0x5d721340c22f95d7,0x52130f2e52613409,0x203e130512d13aa0,0xaa07972134aa06c7,0xe62613403de72134,0x634aa0497213403d,0x50d72134aa69072,0x13c3d404972134aa,0x2f3406213c3d4062,0x621340e22f621d2,0x1340bce621f22f34,0xbd130526340a6d62,0x406c7267b30a962a,0x627b134079727b13,0x1340a1d6612d1340,0x40797267b3406c76,0x6267b35b06267b3,0x60b7b340626358e4,0x134690767b3402a6,0x9627b134050d727b,0x4049a1d612d13404,0x2f0621a60f340613,0x21340630f6213403,0x2f340621340132f6,0xf621340332f62123,0x532f340621340432,0x6c0c72132b00c621,0x721340790c721340,0x50d0c721346900c,0x621342bf9d072134,0x6e342b072134f9d0,0xe621342b080e721b,0x342b00dd72134080,0x42b072132c2b0621,42005501978131]
theorem s10_l_6_14 : ae true s10_T 6 s10_d_6_14 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1768 [0xf02021a8e0120101,0xd98e10a8e2601889,0xb29f6b6f70210a1,0x22aaf1aaf7a8e012,0x1218af03aaf20a8e,0xf1924aaf02020210,0x4aaf205aaf20299a,0xf25025aaf02039af,0x50543e05f9af059a,81100115751399520,0xf20210102101c89f,72375385562683050,0xaf07a42f0104c921,0x9af29af09af4013a,0x24212612b42f98e8,0x261247624247aaf1,0x1316242101204241,0xb8e28aaf42339339,0x6210404232041246,0xb8e2136312120624,0x2426aaaf42462121,0xaf62303743baaf24,0x6f68aaf202171eca,0x6242424daafd6e9b,0x40420121018f8d5f,0xaaf4118f3021ca30,0x101218f9d5f0240e,0x1260214212462042,0x12140140318faaaf,0x206210102b8e120,0xeaafdaafbaaf7aaf,0x204321024302ad5f,0x12020b00f0107020,0xbaf10faaf10171e4,0xaf3baf2baf01baf0,0x26035baf0203014b,0xd0090640090c0160,0x40c2d421202404c2,0xaf17baf6bafbd5f0,0x9062124120905b,0x1421087308baf092,0xe3abaf070219baf4,0x491d21d0790f4e53,0x6420790d8e4c8e0,0x3030379ebafdbaf3,0xb6fdd5fcd0f0405e,0x404dd0fc29f718fb,0x6fbaf599f430479,0xd0f6043e2af40794,0xf60818fcb6f304e,0x9f918fdb6fed5f0e,0x6ffd5f1e0ffbafd2,0xfb6f02e29fa18feb,0x6af031306afb18f,0x5ec1e0230caf0caf,0x22caf61d41d1caf1,0xe0304caf3caf3030,0xf3c6f020cafe8ee8,0x8ee8e2e7e41d3e18,0x4c6f02061d68e30e,0x7caf6caf303f18f,0x9101baf6912028f3,0xf8caf316921faaf6,0x302acaf301baf9ca,0xbaf60231202a99f1,0xcaf228f6c6f3baf2,0x21ccafabaf0201b,0x20625bafdcafccaf,0x1cafc8e16baf303,0xfd8e328f17baf202,0xaf022909302402ca,0xfebaf021093cafdb,0xcaf13041431284ca,0x10102fcaf106702e,0x2120213c20424120,0x61428f3010daf013,0x31201528f2011daf,0xaf02010121242312,0xdaffcaf3010dafec,0x1ee8f4e5f026161,0x3160102101013132,0xc99f18caf32daf1,0x3202103010143108,0x1633daf101012131,0xf28caf4daf2daf10,0x2302031d99f313da,0x9f25daf19219044c,0x401046daf2433de9,0x2192020242433d20,0xdaf8daf7daf20219,0xaf20adaf36e5e5f9,0xe6e5f2119219216d,0xbdaf7daf205aaf46,0x4010ddafcdaf0a9f,0xf193edaf21979010,0xaf7e5f2702192fda,0x1bdaf60601eaf0e,0xf414012803192519,0xeaf02103970312ea,0x31302425e36dd233,0x928f30279034eaf0,0xaf2a9fa28f9e5f02,0x30326eaf44e83e5e,0x8f3028eaf7eaf302,0xf1d6fbe5f9eaf2b2,0xd28fce5f6039fc28,0xf8e42679aeaf4524,0xf3624625ceaf3242,0xeaf9daf8daf24e28,0x1139fee5f9eaf20d,0x1e602bdaf0212010,0xdaf52020eeaf35ed,0xf1ddaf013025eafc,0x40138f20aeaf6ea,0x8e20203a04064024,0xf0f5f0201edaf20f,0xaf3eaf4901902238,0x501902ceaf7eaf4e,0x500eaf1261028eaf,0x9011eaf612eeaf02,0x121963390493921a,0x202239f4f5f0250,0x9f5f5f02020feaf2,0x70e1302439f5933,0x8320e6f315930faf,0x96f5f1931faf2023,0x1e6f2310faf2016,0x2faf1539f4930259,0xf639f12024101210,0xaf37f5f6912193fa,0x15faf4faf8f5f02f,0xf0231d8d011faf20,0x49d8faf327faf6fa,0x1191813faf39f5f0,0xaf11cd4024310240,0x102401691017029f,0x96e0f3493130538f,0xaf6a9f738f3af5f1,0x19202401738f1936,0x6fbf5f0202034903,0x5ffeaf739f838f3e,0x5f839f938f4e6fcf,0xd2939fa38f5e6fdf,0x31014faf89021d8,0xf30203b38f15faf2,0x2790c38f30231afa,0x1cd8faf9faf6faf,0x417faf02149de92,0x5fbfaf8faf102479,0x7920246af0d38fef,0x1210210101010790,0xf03039e6f0360303,0x9dfaf0cfaf302cfa,0x6f0679f38fff5f07,0xafa39f048fae6f00,0xe2ffaf02ffaf02ef,0x2030246020645ee1,0x248f02032000bf50,0x8f206f0220bf10bf,0x4207910bf450434,0x8f306f02030bf404,0x42020bf400bf0444,0x8e40bf548f023030,0xd8e648f203250bfc,0x48f506f070bf60bf,0x6404040440bf047,0x6f620620380bf03,0x262660bf462848f6,0xf04948f706f03a46,0xbf0202404040450b,0xfb0bf50202a0bf90,0x4a48f3024025390b,0x48f302b0bfa0bf30,0x1080bf109030090b,0xe6f5927923215903,0x912121212492123b,0x202119231921236,0x1892020d48fde6f2,0x202402020e48f202,0xd280e021fe6f3290,0x31030d0bf3c0bf43,0x230323830ee6f43d,0xbf13458f09e0bf3,0xf10f6f290232903c,0x12024101201bff0b,0x58f3509f200911bf,0x31bf21bf2f0bf2c5,0xfaf41bf0658f1f6f,0x858f261bf51bf02e,0xd10e0bf181bf71bf,0x80d7902079bfaf7c,0x758f358f2f6fb06f,0xd790a1bf91bf958f,0xfb1bf01bf3d0bf80,0x1bfd1bf79ccafc1b,0xf1bfe1bf06]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_15 : List (List Nat) := aB s10_W 217 [0x2b04c621342b0497,0x2f621632f3406234,0x34057e4972134073,0x3d0721340750f621,0x13e9d406213e9d43,0x7213433d0760f72,0x63433d062613433d,0xd04a623433d04c62,0x621304a22d621390,0x13c3d4072632c04a,0x94a7213406c4a726,0x7263c3d406213407,0x63404a7263406c4a,0xa7263404a53d728b,0x635b04a626340794,0x4a2a660b3404a62,0x4a721346904a7634,0x1365e4062134050d,0xf6216ae390d4072,0x90d407de721340b6,0x627ee1390d407213,0x390d40721340680f,0x621390d40497261,0x90d40c966a1390d4,0xf40621832f340613,0x2a32f13406213932,0x910f62134073e497,0x9726178d40621340,0x8d404962178d3404,0x6e72b32f13406217,0x34046e62178d3404,0x62134c9d022d721,0xc32f22d72134c9d,0x256e134022d72134,0x40a40f6256e13406,0x2d76a134022d6213,0x2614022d62613402,0x22dc96214022d496,0xf062659d34061340,0x1e32f34062134d32,0x69d62134b40f062,0xe621342c07972634,0x1342c6907213401c,0xc0d4d62132ce4062,0x61342c0a8e61342,0xf32f34061d2d342c,0x340621340042f621,0x21340730f621142f,0x4079740d213406c7,0xd2134690740d213,0x49640d2134050d74,0x340fad496267d340,0x42f0621242f34062,0x623ce1340621343,0x340c40f62442f134,0x42f621340830f621,0x6a13449d06213405,0x742f621642f3406,0x621340842f62134,0x1368e40621c60f34,0x134062607d34066a,0xf62942f13406252e,0x6c4d340621340d40,0x79a97213406ca972,0x72634049a9721340,0x50da972134690a9,0x961340d4da962134,0x40e2da9613403eda,0x40a96134e2da9513,0xea96bc140a95bc13,0x1d2d340a961340a8,0xb42f62134a42f06,0xf621c42f34062134,0x340e42f621340d42,0xf406213f42f40621,0x21152f3406213052,0x7952d721340e40f6,0x213469052d721340,0x4972151d34079d7,0x51d3404c62151d34,0xfa72651d3ab4072,0x6151d34072151d34,0x79d4972651d34062,0x6214079d49621340,0x3ab469072614079d,0x406213ab4050d721,0x9623404c496263ab,0xab469049726ab404,0x9721ab4050d49721,0x4050d49721346904,0x52f0626340496213,0xc7213d3d40621342,0x3ab40797213ab406,0x71d626134071d721,0xb6263ab5b0621340,0x3ab4071d7263ab06,0x71d623ab4071d626,0x406234071d526340,0x763ab402a660b3ab,0xab40797261ab406c,0x71d52614071d6261,0xf62613f60f062140,0x8b1346c626130352,0xb06c621345b06c72,0xb6213406c6b72135,0x61406cf9721306c6,0x406c6213406c4972,0xa6213406c2a70b13,0x13406cf9713406c2,0x6cc971b213406c72,0x628b1345b0721340,0xb13406b728b135b0,0xead0628b1306b628,0x40626130a8d62613,0x68b13402a68b0b13,0x1340a5d6d0e61340,0x52f062613070f066,0x6b4e61340626134,0x347953d6552f6134,0x3d621345b053d721,0x3406b53d72135b05,0x53d621306b53d621,0x134053d2a60b1340,0x5b079621345b0797,0x6b621340796b7213,0x2614079f97213079,0x3407972134079497,0x2a70b134079620b1,0x1340792a62134079,0x904d6213407904d7,0x2134079b3d721307,0x79fa7213079b3d6,0x2134079f40f72134,0x407972134079a1e7,0x2134079f9721321d]
theorem s10_l_6_15 : ae true s10_T 6 s10_d_6_15 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1863 [0x9cdafaf312bf02bf,79924644176623904,0x302b58f3f6f0279,0x1024301024010912,0x123170222bf1337d,0x2bf293ba9f102430,0xc06f3b43f096caf3,0x202401f58f09f58f,0xaf32900942bf32bf,0x55e7dd332bf0207c,0x372bf62bf0352bf2,0xf2d58f3042bf3079,0xfefaf82bf31bf21b,0x292bf0230168f6f6,0x268f351bf203a2bf,0x24ffaf61bf2b2bf0,0xb2bf3065ef1e92bf,0x71bf17cd02320404,0xf32081bfbfaf1302,0x1bfc2bfd43f79468,0x2bfd2bf568ff06fc,0xbf03409edcaf09ee,0xfb1bf23bf13bf203,0x9e668f030d2bf91b,0xf7e229e53bf43bf1,0xf678e0283bf073bf,0xbfc1bfa3bf39ee2b,0xfc3bf49e768f32a1,0xed3bf09e52bf0d1b,0x9e39e29e19e75e02,0x3bf62bf2e1bf0624,0xbf968f216f613bf0,0xf1bf20262c3bf73,0xf316f03a23bf72bf,0x3a03aa3bf43bfa68,0x37dafaf22bf02bf0,0x235050212bf19cd2,0x50523e3bf4353593,0x16951904bf53f3bf,0xbf15241492103935,0x4035693569203914,0x504313020524202,0xf3bf2092bf14f68f,0x34bf02024bf45041,0x3078f60544bf3025,0x178f8f6f20d014bf,0xd5052e8d05320d05,0x278faf6f0254bf89,0x240119147e04bf02,0x4143108202431810,0x169170274bf164bf,0x240104012010240,92407290858176807,0xbf131378f816f024,0x53519be0f3533994,0x9a2bf19202405193,0x2350253a4bf94bf3,0x4578f916f0202303,0xbf3040320b4bf410,0xbf0495e3024031c4,0x3232085e3032394,0xbf05040204010203,0x4bf02037435024b2,0x247ea4bfe4bff8ed,0xfb16f02778fa16f0,0x3040240420504878,0x3f4bf1020124041,0xc16f0240430978f3,0x2024bf10205a78f,0x6f620224bf4b78f5,0x74bf34bf20c78fd1,0x4bf1020605bf44bf,0x8d5040d78fe16f44,0xbf089d40df6f520e,0x8ff16f054bf25415,0x1612f8e4e4bf05e7,0xf636036310161616,0xf606260130263ef6,0x235bf25bf6062f78,0x88f302325bf606,0x188f303035bf301,0x2163236161093609,0x2131302c39f126f0,0x145bf30210120201,0xbf2321590388f302,0x212323107f592355,0x2020232990202121,0x9231921212012121,0x26365bf0265bf11,0x75bf402488f226f,0x2688f207f0240202,0x3020212131385bf0,0xf02788f3023195bf,0xbf93e85bf888f426,0x2020b5bf23202a5,0x20a5bf75bf210289,0x2020202020988f20,0x507f992029909906,0x62990629962eeaf0,0xbf9920202699607f,0xe0e39f807f9902c5,0xe5bfd5bf99020208,0x7f826f02020208e0,0x994c9ff39fa88f90,0xff5bf5c9f0202020,0x9299226bf16bf06b,0x26f0202020236bf9,0x2505202099b88fa,0x91031010101021,0x3020141302021203,0x2012c88f302146bf,0xbf59e0202020d88f,0x103017301a0d3166,0x73d44f159e76bf0,0xbfe0d14296bf86bf,0xd12013e44f0102a6,0xb1303702b6bf13b0,0x1021010271c6bf7d,0x210b0db6bf59e120,0x13013166bf01a0d0,0x410210d6bf13d6bf,0x37021db3c6bfc940,0x3024121703c9731,0xe0d021a3ca102313,0xa6bf120186bf301,0x2304204e88f96bf1,0xf02310a6bfe6bf10,0xf149ff88fe07fd26,0xf1041010301017c9,0x42007bf131216f6b,0x42103176bf02102,0xbf207bf12f6bf101,0x7bf37bf127bf0117,0xf0d92f2602130204,0xf121261023601f44,0x227bf104101017b,0x24167bf412057bf1,0xf0242067bf457bf0,0x2a7bf97bf87bf77b,0x7bf21212127b1210,0xc7bf10610100b10b,0xc8e1d7bf89020204,0xe4107bd2d19e40bf,0x4f7bfe7bf12021a0,0x218bf12019e08bf1,0x28bf12120b153d30,0xf1412021b0e438bf,0x130548bf4040248b,0xe4161217370258bf,0x20402402541521c0,0xe4101b7bf214040,0x243bf50bf14101d,0xbf20140230268bf1,0xbf4040240488bf78,0x9e4102e921029e98,0x6017f41b8bfa8bf2,0xfd8bf1021c8bf604,0x410201f8bf424e8b,0x109bf42424102106,0x4141212161073bf4,0xf121010129bf19bf,0x4241261217f409b,0x202104f8bf101204,0x641020139bf4241,0x12610240449bf101,0xc8bf414c7bf10424,0xe8bf59bf139e4202,0x298bf139e416404,0x249bf4b8bf69bf12,0x29bfba7f41612141,0x410139bf2119bf45,0x79bf020201a3bf41,81351348560107761,0x8f99bf89bf102401,0x9bf01249ea9bf4d9,72375553032724507,0x1024012d9bf1c9bf,0x9e0169e42014f98f,0x8f402020a5e32017,0x12121669e10abf0a,0xfc9f41a8f1012412,0x69ec3bf60bf1abf1,90356392145323024,0x43a8f140101dbd21,0x3f2abfae2f179bf2,0xf2189e6a8f089e20,0x6abf5abf99bf14ab,0xf1068abf10107abf,0xf0f1b9bf09c9f7a8,0xa8f289eaabf9abff,0xfd9bf1babf0189e8,0x31212eabfdabfcab,0xe0ac9f9a8ffabf12,0xaa8f6a38abf18e79,0xa8f126aaaf10abf0,0xa8f1fabf038af14b,0x10198f10bbf2020c,45694695095282]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_16 : List (List Nat) := aB s10_W 229 [0x34079721da340797,0xd72134079c971b21,0x13fb407213407960,0x6b728fe135b0626,0x72135b06b626135b,0x3fb5b0726345b049,0x35b062613fb06261,0x496261306b6261c,0x62135b04962635b,0x60b135b0560b135b,0x135b02a56135b02a,0x626135b06213fb05,0xf6134068fe13402a,0x40661340752f6652,0x52f613406170f613,0xd0721306b0a0f68,0x613406b2a7261347,0x70d06b713406b2a6,0x496261370d062613,0x76a26106b626306b,0x106bf96261306bf9,0x306b621306b49626,0x6b60b1306b560b1,0x661306b2a6c3e213,0x1306b2a521306b2a,0xa21306b621370d05,0x34690721306bf966,0x49626404c496261,0x971340492a60b134,0x2634690626346904,0x4049f966a2640496,0x492a660b34049626,0x407261403bd66340,0x321d402a626162d3,0x409ad62639d34061,0x140626140d4d6263,0xc0726bc14066a60b,0x60b1340f9726134c,0xb140f962614089d6,0x65d062613b5d0660,0x406269ed34062613,0x621d2d3406263aed,0xac13407134011d2a,0x34e2d626ac134626,0x23d62644d1306261,0x626134061d726130,0x13405ce62614061d,0x130a2d62613fc062,0x1340726ce1340626,0x6c3e0b1340622ed6,0x60b134070b13402a,0x2a66bc0b14062ed,0x1340613402a56134,0x2f62613952f0660b,0x1340b52f626130a5,0x5e0613401a0f2a62,0x6134b5e02a62134b,0x3402a61340c52f2a,0x62613370f061d2d,0x570f04962613d52f,0x96213670f0496213,0xf13404962ee13404,0xd62134690dbd7770,0x469050d7213469db,0x7213469031e7213,0x690edd72138ed469,0x7213441e69072134,0x346907213469088e,0x21346904bd774d21,0x3b4972cad1346907,0x346904c497214690,0x4972146904c4972,0x469049f976a21469,0x72134690a70f721,0xc70f7213b70f469,0x34690d70f7213469,0x907213469096d721,0x469e70f0728b1346,0x7f70f21346907213,0x280f72134690180f,0x1346904c72134690,0xd469072346904c62,0x76a2134690721321,0x69011d72134690f9,0x721da3469072134,0x34690c971b213469,0xfa7213469060d721,0x3450dfa62134050d,0xd72134050d31e721,0xdedd72138ed4050,0x3441e050d7213405,0xd774d2134050d721,0x50d4972134050d4b,0x133ee04962133ee0,0x96213050d9fd4972,0x50d4c49721309fd4,0x6a214050d4972140,0xdf97214050d49f97,0x2134050d72134050,0x4972134050dc971b,0xe52f49721340ae0,0x72138ed031e62134,0xfd49721340870f49,0x34380f049721340a,0x9621340f52f49721,0xe1340496c6e13404,0x49721341e0edd64d,0x62f4972134480f0,0x620bd34049621340,0xa10f674d134088e,0x774d1321d4062134,0x62f4972134a2e049,0x213d6e0496213401,0x340496213e6e0496,0x6cad13404bd6258d,0xe13404972134a2e0,0x62134049970f725d,0x4932e626de13049,0xf96214061d496213,0x4071d497cad14049,0x972134d8d0497213,0x1d4c497213403bd4,0x6234071d49623407,0x71d496234071d4c,0x49721403bd496214,0x40d3e4972162d340,0x49723401bd496213,0x4054d49721340d4d,0x4972140d4d496213,0x34089d4972134cc0,0xd496277d34049621,0x13466d0497214089,0x496213403ed4972,0x21365d0496213b5d,0x1344962ac1340497,0xd62134049e2d72ac,0x4d130496213449e2,0x49721304923d624,0x62bc1404962bc134,0x30a2d496213fc049,0x62f06262f1340521,0x162d340b4d721343,0xd34076a162d34062,0x340462f62490f162,24383402579489]
theorem s10_l_6_16 : ae true s10_T 6 s10_d_6_16 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 1902 [0xbbfda8f022bbf120,0x6bbf15bbf4bbf413,0x8bbf7bbfea8f2020,0xb8f2012fa8f02041,0x179bfd7bf636f040,0x129bbf10d3bf70bf,0x62abbf1010602124,0xf1201bbbf2023240,0x902e6d86dd4d09bb,0xe7bf836f63790307,0x9bbfd3bfcbbf89bf,0x60421d2d041001f,0xbf099bff7bf936f1,0xb9a2ffbbfebbf1db,84652623199783927,0xbf014cbf613cbf01,0x42b8fa36fcbbf65c,0x404079a9bf408bf0,0xe1d1d42424102106,0x18cbf99e40310409,0x104b5e22e03cbf40,0xcbf6099e46462610,0xd1016499e3d9f614,0x26f1015cbf0104d1,0x19cbf6065bddf8ff,0xcbfccbfbcbf6acbf,0x16063cbf16ecbf0d,0x610d1d2160641020,0xbf10131201202412,0xf2024120102404fc,0x18bf212fcbf01abb,0xbbf790104010b9bf,73082356069298715,0xb8fb36f02010dbf2,0x9bf28bfbbbf79213,0xdbf2053d421be2fc,0xbf2dbfd9bf38bf11,0x5dbf0b454f4dbf3d,0xdbf27dbf6dbf1210,0x131212adbf9dbf18,0x203602414140214,0x2448bf0426dbf021,0x5e37dbf231bdbf34,0xdbf2d1d42416210c,0x12d1d41614d9f218,0xbf0210402404103a,0x420204b8fc36f29d,0xbf1dbf2410104020,0xfd36f120121dbdad,0x68af2dfd124045b8,0xedbf2ddbf1cdbf21,0xdbf11ebf0ebffdbf,0xf301212122ebf127,0x798f32ebf0213eb,0x101079e58bf432e2,0xbf4ebf1bdbf8cbf0,0x42144ebf1210145e,0x5ebf4124d5e42e62,0x304e5e52e0ebd101,0x2a9e12a27d3131c9,0x140343a9e0213401,0x10103a14199e4612,0xf54436f212010120,0x47ebf201010260bb,0x10f5e62e217ebf62,0x4101040310101420,0x1204010101010101,0x1bbf68bf02142012,0x4260393ebf021212,0x4504020101010210,0xebf424126142069e,90655150359781400,0xbf01210402012142,0x5047b8ff36f0218e,0xf1519ebf2023bbf4,0xebfaebf4202022bb,0x20102cebf454040b,0x50248b8f046f0241,0xf20202040404bbf4,0x5bbf45049b8f146,0x4024010230102404,0xbf41024206bbf450,0x2ab8f246f020202b,0xf04bb8f346fdebf0,0x40eebf407bbf478b,0x4cb8f446f020240,0x20240408bbf488bf,0xfebf104db8f546f0,0xabf54646f2020204,0x2610fbf501010260,0xe4d021210401fbf4,0x6f204210fbf2496d,0xf78af1261abf5494,0xd1012042610150fb,0x424261018b0104d1,0x2404102064102010,0xfbf01fbf10101210,0x1040412046b2f022,0xfbf01041b8e7b2f0,0x6104fbf101201013,0x2412012fbf42412,0x6fbf43702315fbf3,0x30317fbf43702031,0xf23762318fbf4370,0xbfe0e6fbf5fbf9fb,0xfbf37854f38fbf7f,0xcfbf373f0e4bfbfa,0x3dbafefbf737dfbf,0xcf020200cfffbf0,0x30230cf20cf3eaf1,0x202450cf40cf3020,0xf280cf70cf60cf50,0xcf020a0cf90cf056,0x7327d73b9ec0cfb0,0xf001cf1f0cf3e0cf,0x1cfb9e0221cf111c,0xcf00cf041cf2a9e3,0x1f301f51cf20241,0xf3081cf71cf61cf4,0x91cf0a1cf6d2f91c,0xcf015a79e0aa159e,0x1cfd1cf28ec1cfb1,0x2cf2f1cf04f1cf2e,0x2cf22cf12cf98af0,0x2cf90cf42cf098e3,0x2cf72cf7aaf62cf5,0xcf92cf42cf2eaaf8,0x313138e01de6bfa2,0xcfc2cf50cfb2cfca,0xf503901202e2cfd2,0xf03cfa9e2f2cf80c,0x6f33cf23cf01013c,0xfebf2453cf43cfc4,0x83cf73cf63cf033e,0x4a3cf93cf2024b9e,0xfbf0401020404040,0xcf37954f37b3cf39,0xcf47d3cf31bfbfc3,0x3cf5020202ebaf10,0x3020202f3cfefbfe,0x4cf04cf40cf40202,0x13cfbf703cfbf021,0x2d3cf1dfbf237023,0x2010b3cfdfbf107,0x2024027424cf0107,0x2062302103903757,0xc940240444cf34cf,0xf70312c973054cf1,0x74cf279064cf354c,0xf0103702ffbf1301,0x3079274cfe3cf00c,0x37984cf21c98c8f,0x3cf20cf370310c97,0x62530cf4ac8f302f,0xf384cf24bc8f3624,0x394cf5c93036264c,0x24250cf370310c97,0x4cf4394cf2406e36,0x4cf62bb2f031302a,0x763c4cf01c93240b,0x4cf60cf376312c9,0x14cf70cf4ec8f302,0x380cf4fc8f303603,0xcf46c4cf016e3030,0x2d4cf03cb2f062a4,0xd8f030590cf02120,0xa0cf247030103020,0x361d8f3235b0cf37,0x8f556f405c0cf402,0x240237035b9e302d,0x13e6bf192cf43016,0x4302a2cf101d3432,0x2031e0cf30401720,0xcf40210101a54f34,0x11cf02474024cff0,0xcf5ca30207101cf7,0xf4370310e4cf73b4,0xcf1322c8f3030c2c,0xe2cf2131702302d2,0x707071721cf21321,0xf2072390f4cf3920,0x23f2cf13702105c,0x3cf07071715cf04,0x130103024c8f0301,0x123cf372470213cf,0x40133cf45c8f3623,0x43cf416c8fe46f02,0xd8f756f0253febf5,0x2535cf4025cf3024,0x333e155cf45cf040,0xf104702153cf4270,0xcf4104204702465c,0xf402305d8f303563,0x106d8f856f40573c,0x207040240183cf40,0x204034cf93cf4024,0xf3047d8f956f75cf,0x808d8f3044cfa3c,0x1eb2f21313901012,0x9f504262101ff9f2,0x56f62125040102ef,622905066]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_17 : List (List Nat) := aB s10_W 110 [0x662f062562f13406,0xd56a134068d62134,0xd2d321d406134068,0x34066a213762f061,0x4054d962f72862f1,0xae72a62f13406213,0x134cc062134054d7,0x89d727ce134066a,0x4cc011df972134cc,0xf7213b62f4cc0713,0x34cc072134cc0c62,0x2134cc01be728ae1,0xcc011d6213401be6,0xc961da34cc06134,0x35ee089df97134cc,0x34062135ee0f9621,0x62ece134062d62f1,0x1340f96134068df9,0x340f96bc140f95bc,0x213e62f66d061d2d,0x6d0721366d0f62f6,0x40072f62590f1346,0x340526ee13406213,0x2f52340172f526ee,0x6213372f05213027,0xdac130621472f340,0x4062ac1303cd624e,0x26dac1340721321e,0x7dd62ac134036d72,0xd524edac13521340,0xac1321e462ac133c,0x436d6226dac13462,0x62ac1347dd62ac13,0x13ede4062177e340,0xe2d5213572fe2d52,0x77e34e2d6213672f,0xce5213ede4e2d621,0xde62130de052130f,0xbc140d60f621340f,0xe60f6226dbc14062,0x2bc140fde62bc140,0xdd062134bdd061d7,0x3402a0f61d72134b,0xd6214061d772f621,0x61d36d6214bdd061,0x21402a0f61d62140,0x134013e51da3fc05,0x972f621872f3406,0xf621a72f34062134,0x21392d0621340d30,0x392d0513fc0c951b,0x2f34062133dd0521,0x972134c72f0621b7,0x9fec97213405fdc,0x2134a4d05fd72134,0x4d09fe7213405fd6,0x97213409fe62134a,0x3a0fc972167e340c,0xf62167e340621340,0xd72fc97213403a0,0x621340f6ec972134,0xd3e72f0621340f6e,0x21d2d30470f621d2,0xfc9721f8d340c97,0x8d3d3d407213404a,0xa0f721f8d340621f,0x40f72f6213d3d404,0x40621340082f6213,0x1340282f621182f3,0xf340621340382f62,138000]
theorem s10_l_6_17 : ae true s10_T 6 s10_d_6_17 := au (nl := 3162) (nx := s10_x_5) (aC s10_P_6 849 [81086865164468520,0xf602095cf85cf102,0x54f0fb2f2b5cfa5c,0x102613103000af1b,0x2101a90143108012,0x6f02010101010241,0xc5cf013131c19fb5,0x39040203902d5cf,0x242120240439e5cf,0x1c2f061010400c2f,73062594884068719,0x6ef56f2c2f01f5cf,0x12021c5cfc5cf02f,0x8fa17f0201421080,0x3031d5cf021313ad,0x8efbd06f5cf01610,0x6161216216161014,0x3142812041621621,0x1406cf2462168614,0x14304021616282b9,0xcf562249f537f540,0x349f637f52625316,0x23505036cf26cf50,0x2f39ebf505238303,0x6cf16cfa95c54f6c,0x5d54f7c2f3902352,0x1524101210536cf3,0x6256cf46cf5225cf,0x52076cf66cf50202,0x50511e45a950502,0xf586cf45cfaebf25,0x586cf202066cf46c,0xcf39c9ea94040c9e,0x39c9e04050260a6,0xb6cfc9e76cf56cf5,0xcfbebf5040395052,0xbf39210181b6cf55,0x86024318102401c5,0x401d5bf392101082,0x2401e5bfa9210102,0x7f50449f737f5020,0x2401012012549f83,0x25010121e4101210,0xbf39210171f5bf51,0xf410121012141006,0x116bf512501012b7,0x6bfa910121402017,0x54f8c2f353931312,0x392405390203535e,0xc05f430325353903,0x3535353153250523,0x35024020f54f9c2f,0x39064f3535024339,0x6cf0524052571535,0x49fbd8fa37f466fc,0xfb37f566f0290af6,82773512062368984,0x2023c37f62323621,0x2ed6cfd6cf202020,0x7fb66f57e26ee3e7,0x6af9bd949f1e8fe3,0xf07cff6cfe6cf20e,0x47cf37cf27cf17c,0xf2075cfdebf257cf,0xff37fc66fd6cfc6c,0x101023620a49f3e8,0x1204042041421212,0xf323032383101404,0x241021434147f164,0x1010410404104120,0x310240436bf15bf2,0x4120402404031024,0x4010121014e8f020,73190233921351938,0x40404014fbf41212,0x4fbc2f1a31340240,0xf202048e8fe66f36,0xa020248e8f50187a,72341338103034284,0x3903cc2f01010101,1]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6 : List (List Nat) := (((((((((((((((((s10_d_6_0 ++ s10_d_6_1) ++ s10_d_6_2) ++ s10_d_6_3) ++ s10_d_6_4) ++ s10_d_6_5) ++ s10_d_6_6) ++ s10_d_6_7) ++ s10_d_6_8) ++ s10_d_6_9) ++ s10_d_6_10) ++ s10_d_6_11) ++ s10_d_6_12) ++ s10_d_6_13) ++ s10_d_6_14) ++ s10_d_6_15) ++ s10_d_6_16) ++ s10_d_6_17)
theorem s10_l_6 : ae true s10_T 6 s10_d_6 := (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac s10_l_6_0 s10_l_6_1) s10_l_6_2) s10_l_6_3) s10_l_6_4) s10_l_6_5) s10_l_6_6) s10_l_6_7) s10_l_6_8) s10_l_6_9) s10_l_6_10) s10_l_6_11) s10_l_6_12) s10_l_6_13) s10_l_6_14) s10_l_6_15) s10_l_6_16) s10_l_6_17)
def s10_x_6 := af s10_d_6
theorem s10_n_6 : 4015 = s10_d_6.length := by decide +kernel
set_option maxRecDepth 16384 in
def s10_P_7 : List (List Nat) := [[0,1,2,3,5,4,6,7,8,9,11,14,12,13,15,18],[20,17,19,16,21,34,35,48,1052,1790,987,1500,10,911,913,914],[915,1008,1717,1737,1752,2591,2781,977,979,1431,1449,1455,1456,1457,1519,2375],[2380,2617,3625,3751,28,29,30,31,32,245,298,373,411,468,492,506],[518,901,902,910,912,916,917,985,986,988,989,990,991,992,993,994],[1051,1084,1085,1086,1112,1113,1141,1151,1154,22,1337,1408,1424,1481,1499,1508],[1522,1556,1564,1733,1748,1776,1782,1798,1804,1824,1825,1826,1834,1835,1858,1873],[2575,2594,2681,2816,2922,3623,3624,3630,3632,3776,3795,74,75,76,77,78],[79,80,81,82,88,89,90,91,117,162,181,189,193,199,263,476],[477,511,629,630,659,670,673,682,690,767,866,867,903,904,905,906],[907,908,909,980,981,982,983,984,1026,1046,1092,1223,1343,1344,1371,1416],[1432,1433,1434,1435,1436,1442,1443,1444,1445,1446,1447,1453,1454,1458,1459,1460],[1461,1466,1467,1468,1469,1474,1475,1476,1477,1485,1497,1498,1520,1521,1544,1563],[1716,1867,1983,2052,2198,2205,2206,2212,2292,2418,2419,2436,2569,2618,2619,2620],[2624,2625,2626,2629,2630,2632,2637,2640,2658,2665,2670,2791,3145,3194,3330,3439],[3589,3756,3757,3767,3892,64,123,285,289,317,319,366,420,452,483,495],[639,653,696,779,803,918,996,997,1088,1089,1122,1199,1230,1238,1503,1524],[1540,1579,1602,1644,1677,1693,1705,1722,1724,1742,1768,1780,1781,1789,1793,1799],[1805,1827,1878,1941,1973,1974,1975,1976,1977,1978,1979,1980,2005,2006,2007,2023],[2060,2068,2200,2233,2333,2334,2371,2372,2373,2374,2376,2377,2378,2379,2381,2382],[2383,2408,2427,2441,2831,2832,2842,2940,3022,3115,3116,3611,3628,3629,3710,3711],[3716,3724,3791,3794,3796,3813,3945]]
def s10_d_7_0 : List (List Nat) := aB s10_W 65 [0x21bfd34062130095,0x3e13406213408ee6,0x134062134072e628,0x6d72137016d6a7e2,0x34016d2972183401,0x6d7219134016d721,0x34016d4972613401,0x1370952137009621,0x8374072137403972,0x7402972137405721,0xb97219137407213,0xc799213740721374,0x621377c062137405,0x2137aa0621370a3d,0x21372c06213700c6,0x213e940621370a96,0x3a0d4062134003d6,0x9a4052134080d621,0x3408952134089613,0x3740497261374071,0x40f976a213740721,0x3706213703962137,0x3702962137056218,0x1370621370c2d621,0x701a621370b96219,0x37062137015d6213,0xdc6213705c69921,0x3d62137e9062137,0xd62137a0d0621370,0x521379a062137080,0x95213708961379a0,0x706213ab70613708,0x4c6213704962613,0x70621321d7062137,434707]
theorem s10_l_7_0 : ae true s10_T 7 s10_d_7_0 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 1759 [0xbeb606dbcbbb4098,0x9242424120f0960f,0x2009606420fd921c,0x720f620f2606520f,0x94d9c924606820f,0x9606a20f3920f20,0x9606c20f2424b20f,0xe20f4d20f6063200,0xf130f01e9040f20f,0xf230f14e9a20f620,0x40530f430f40330,0x30f830f4730f630f,0xa30f846060606069,0xf41d20fb20f120f4,0x101b30f208401730,0xfe20fc30f2bb492,0xd30f249229830f43,0xf30f201e30f20249,0x2cb89201cad20289,0x3279930f530ff20f,0x401c20f420fdb042,0xcad140f204d30f0,0xf2630f130f02eb02,0x8202020240f20620,0x3440f340f062020,0x1020cad540f2a20f,0x3ab30f03520ffb0,0x840f740f640f0902,0xd33d23d41940f091,0xd83d073d63d53d43,0xf350f8101a3d493,0x80650f6550f8045,0x80910c3db3d6750f,0x41410e3dd3d1809,0x1e50fd50fc50f309,0x3423d99413f50f03,0x37260f160f34060f,0x60f7560f460f360f,0x92960f860f760f36,0x60f34344943d33d3,0xd60f39c60f2b60fa,0x60fe60f390923909,0x70f270f170f070ff,0x23909f3d39470f23,0x70f29770f670f390,0xdad14a70f970f398,0x594090459410c70f,0x4101e70f4394d70f,0x80f4f70f3453d69,0xf597280f180f592,0x80f580f592480f38,0x980f880f59780f76,0x13093393b80fa80f,0xf309313130309313,0x8973d63d32101c80,0xff80fe80fd80f343,0xf390f290f190f090,0x90f79690f590f490,0xd83d14990f890f37,0xf141d80f060f093,0x90f109c90fb90fa9,0xa0ff90fe90f109d,0x3a0f1010904d1a0f,0x6a0fdad35a0f4a0f,0x437a0f4009041414,0x80f4a3d048a0f141,0xf12aa0f129a0f1e,0x70fa60f010ca0fba,0x109010901010101f,0x901019ea0fda0f,0x609014fa0f03101,0xf04011b0f030b0f,0x3b0f2b0f120104b6,0x9414d09019124b0f,0xfa90f1080fc60f30,0xf6b0f098093109a0,0x819b0f098b0f17b0,0xcb0f3bb0f080ab0f,0xf098093424d09601,0x90f201fb0f091eb0,0xd1013200c0f8101b,0x80fe60f160f09434,0xf3c0f2c0f1f80f1,0x9109109145c0f4c,0xf280ff60f260f01,0xf709444d6c0f109,0xf8c0f2b0f1190f07,0x10914bc0fac0f9c0,0xf170f360f0109109,0xcc0f3b0f1290f380,0xf43350f8dc0f119,0x270f3034480f09ec,0x90f1390f480f370f,0xf84b0fda0faa0fe,0xf1cc0f4c0f0c0f0c,0x32d0f1d0f0d0ffc0,0xd0f5d0f4d0f13d0f,0xf38d0f7d0f10306,0x20924213ad0f19d,0xf2bd0f31ab0f842,0xf2450f8102031cd,0x2ea0f1f90f490f47,0xd0f3dd0f21ab0f81,0xf460f0400901321e,0x80a0f590f580f670,0x141e0f0e0ffd0f10,0xf550fcd0f3d0f180,0xf690f680f770f560,0xf19650f82e0f1a0,0xf1790f780f870f66,0x195c0f819ba0f3a0,74416067433455857,0xf880f970f760f01,72350892808012169,0xf750f81010ac0f81,0x990f980fa70f860,0xc0f8bb0fca0f4a0f,0xdb3d126e0f5e0f06,0x15a0fa80f960f0d3,0xa91cb0f27e0fdad4,0xf10921098e0fa91,0x91a91dd0f28d0f7d,0xf1cd0f2ae0f9e0fa,0xfbe0f13135e0f3e0,0x9310934de0f3ce0,0xb30f1ee0f313d0f3,0xf31b80f30e3dc3d,0xf2e0f1e0f1ed0f9d,0xf04102036e0f4e0,0x90dc0fbc0f1202fe,0x101912ad0f109010,0x9041f0f01010f0f0,0x30102f0f31009010,0x4f0f3f0f41019130,0x48f0f17f0f6f0f0c,0x3d4bf0f1af0f9f0f,0xfef0f3df0fcf0f2,0x201f101f3001f7ff,0xf73232401f3301f2,0x443dbb33d601f501,0x1f54d0c54d2cf0f,0x1fb01fa01f901f8,0x11ff01fe01fd01fc,0xf3909214d111f390,0xf511f411f311f211,0x11f2811f4711f611,0xd21c11fb11fa11f9,0x2021f1f11fe11fea,0x421f1321f221ffad,0x21f4721f621f521f,0x21f41b21f1c921f8,0x1fe21fd21f53d41c,0x1f7131f031f592f2,0x531f431f331f5923,0xf27831f731f631f2,0x54d2b31fa31f7931,0x13424d213120931c,0x1f213120bd3c31f2,0x73dcb63d121bd3e3,0x1f041fd21f454d24,0x1f441f341f241f14,0xf841f741f641f354,0xfc41fb41fa41f941,0x1fe41f2323232d41,0x251f14151f051ff4,0xdb83d140451f351f,0x41f801fdf0f493d,0x4651f551f141141f,0x51f951f851f1751f,0xd90f34dc51fb51fa,0xff51fe51fd51f109,0xf361f261f161f061,0xbd661fead561f461,0x61f961f861f761f0,0xdd61fc61fb61f14a,0xf171f4071ff61f2b,0x71f2c471f371f271,0x1fa3d4871f1771f6,0x1f12a71f971f4124,0x71f21d71f2c71fb7,0x181f081ff71f2c1e,0x41341f901f40281f,0xf581f481f14381f1,0xb01fa01f40146681,0x651f551f441fe21f,0x81f781f14141971f,0x90144d7a81f981f8,0x7d81f0c81fb81f10,0x71bdfad0f81fe81f,0xbd0291f1191f091f,0x591f491f4391f012,0x991f891f791f691f,0x1fc01f403c4a91f1,0x91fd91f12c91f175,0xf0a1f3c101f91f2e,0x141541fd01f461a1,0x21f14d3a1f432a1f,0x1fe01f3350f8093f,0xf851f1641ff21ff0,0x13bd8c91f781fa71,0x8a1f7a1f6a1f5a1f,0x1fba1faa1f19a1f3,0x3bd81ea1f3da1fca,0xb1f31b1f0b1ffa1f,0x135b1f14b1f3b1f2,0x313bd8420924d242,0x28b1f317b1f26b1f,0xf011f2450f819b1f,0xd812881f1951f741,0x321bb1f3ab1f213b,0xf211fef0f01434d1,0xcb1fa51f1841f031,0xfb1feb1ffa1fdb1f,0x50f7b1f9a1f10914,0x41f131f311fff0f5,0x44d1c1f0c1fb51f9,0x81f1a41f411f7614,0x4bd3c1f2c1fd91f9,0xd91f7c1f6c1f5c1f,0x31f511f001f650f8,0xbdb71fd51f1b41f2,0xeb1f89c1f8c1f184,0x1f10914bc1fac1f1,0xf611f101f09b1fea,0xe91fa81f1c41f331,0xfdc1fcc1f4bd0b1f,0x1fc1f84bdec1fe91,0x11f201f750f80d1f,0x1fe51f1d41f431f7,0x1d1f10c1f1b1f8c7,0x11f3143d1f102d1f,0xbb3d5d1f4c1531f8,0x51f631f301f2d3de,0xead242381f1061ff,0xf2b1f1b81f6d1f24,0x1fa91a91ab1f23b1,0xf2ad1f9d1f8d1f7d,0x1fac1f18bd1f17b1,0xd1f274d64d5d1f1d,0x4d4c64d0e1ffd1fe,0x1f5bd22e1f1e1f17,0x317e1f6e1f5e1f4e,0xe1f0bd39e1f8e1f4,0x4d1be1f319a1f34a,0xd3ee1fde1f5c74d6,0x401f3e3dfbc3d16b,0x61f1831f731f911f,0x1f3f91fc81fd71f1,0xf1c1ffb1f1bb1f4b,0xf1f74d64d2d1fbc1,0xf13f1f32f1f1f1f0,0x5c16f1f45f1f4f1,0x7f1f160f1f261f12,0x3a11f79f1f148f1f,0xf01961f20bf1f6c1,0x24fad0422a1f1d81,0xc1f5c1f15b1fcf1f,0x219b1f0ef1fdf1fc,0xf1f12f1f1f1fed1f,0x2f015bd0184d0b,544108]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1 : List (List Nat) := aB s10_W 65 [0x137011d621370f96,0xb21370621da37062,0x37060d621370c961,0x1c7e340621370521,0xe13406213d7e4062,0x3406213b2e4062e3,0x721300984d6aee21,0x2984d721834084d,0x7219134084d72134,0x4084d7992134084d,0x72134084d4972613,0x84df976a2134084d,0x62132d340621340,0x62d0d1340621348a,0x13d2134062134ec0,0x3400972134039097,0x9097213400957218,0x2191340097213402,0xd300962134009b97,0x96213009ca621f1,0x62130094a627b130,0x952d640d213009,0x9497261340097213,0x2132d30096213400,0xd1300962138a0096,0x96213ec00962d0,0x213bee009613d213,0x1830096213039096,0x3029096213009562,0x962130c2d09621,0x96213009b9621913,0x13015d09621301a0,0x95c69921300962,0x962130dc096213,0x49626130096213ab,0x62130094c6213009,0x213009621321d009,2280638092906]
theorem s10_l_7_1 : ae true s10_T 7 s10_d_7_1 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 1540 [0x2f1bd0202f102f40,90123883975226416,0xf37c84d016bd502f,0xe71fa61f1931fb11,0xfd1fdc1f6c1f1310,0xf184d013f1f30e1f,0x4a02f902f802f702,0xe81f1267cb02f181,0xf1e41f421f70702f,0x61fe02f14d02fc02,0xf012ff02f18191fb,0x802f312f212f112,0xf41fa31f521f501f,0xd5bd18412f142bd1,0x712f612f14512f6b,0x51fb31f621f601f0,0x14812f902f291f10,0x1f721f70a12f912f,0x2c0c1c409c61f115,0x86c7c4c5c18143c1,0xd920c9242424b12f,0x1321812d12f1c12f,0x21f12f3e12f2132,0xd924c924022f8103,0x812222f1122f2424,0x3021422f3322f21,0x622f4522f1321321,0xf822f16e9141722f,0x22f404e90422fe12,0xc22fb22f040a22f9,0x1f22fe22f401d22f,0x4a30f09410101010,0x1606522f022fb12f,0xc392101032f20409,0x2f922f622ff30f21,0x239132f239229e2,0xf0c3c30f201232f2,0x23279f22fa22f722,0x12f2c1332f432013,0x21332f40416122fc,0x22fd12f3c1412323,0x7070714132f0462,0x2f2d22f822f125c1,0x9212021432f21e1,0x632f3532f1212121,0xc301323732f4422f,0x1027c1033a032f14,0xf302120832f20119,0x6c30120a32f40932,0x2fb32f2640f09101,0x6d32f28242124c3,0x32f20e32fe32f096,0x42f2606142f042ff,0x2f43606442f342f2,0x740f09134642f854,0x42f642f842f742f3,0x2f0960b42fa42f69,0xf42f3e42fd42f0c4,0x9252f6152f052f06,0x3452f352fc42f091,0xf606752f652f552f,0xfa52f952f852f840,0x2f0090401c52fb52,0x52f019f42f242fd5,0x2f062ff52f01408e,0x62f009362f262f16,0xf940f0662f1562f4,0x6a62f962f862f762,0xf49960609b62f60,0x52f852f9932323d7,0xf4894048147762ff,0x3d3464046d62fc62,0xf99f62f299e62f42,0x372f7272f172f072,0xf49b32f24939472f,0x9894d4912842f742,0x229862f062f952f4,0xe62f439243d3933d,0x872f772fa4d89a4d,0x72f498249972f249,0xd72fc72fb72f498a,0x410082f7bd14e72f,0xf449404814c50f69,0x642f269259101182,0x47962f162fa52f69,0x2f382f282f453d59,0xf682f69582f26948,0xa82f982f7882f782,0xc32f289313898289,0x62fb52f89942f389,0x828949a4d79a62f2,0x8bdc82f1489b82f,0xfa4d43273d363d21,0x89e82f289382f282,0x292f192f092ff82f,0x2fc52fa42fd32f01,0x493d83d08b4d0136,0xf492f04482f772f0,0xf08792f08692f592,0x92f8bd7bd992f892,0x2fb92f404804104a,0x3d040b42f20460c9,0x910d92f20872f4a,0x92f2c4d84208c42f,0xa2f8601f92f26014,0x2f804d4d80986060,0xa2f6813a2f08062a,0xfb62f091e32f0914,0x1e82f582f972ff62,0x2f5a2f10d92f592f,0x82fb72f072f0106a,0xa2f087a2f08f82f6,0x2fba2f04e4d9a2f8,0xc72f172f352f01ca,0x2f61da2f092f782f,0x2f882fd72f272f45,0x7010606060606019,0xf32f2010292fe72f,0x62fd52f652f552f0,0xdfa2fea2f0242f26,0xf982f372f02d3db3,0xa2f200b2f7bd4892,0xb2f082da2f7a2f05,0x2f3b2f0f4df4d681,0x8bd5b2f4f42f034b,0x1f4d07b2f86b2f0,0x3d0752f3142f042f,0xa82f472f032fe3dc,0x40f09f4d6a2ff92f,0xab2f9b2f29bd9bd6,0x606bb2fc4d242824,0x606eb2fdb2fcb2f2,0x6061c2f0c2ffb2f2,0x2c2f9bd9bd740f09,0xd4d5c2f44c2f3c2f,0xc2f4c2f87c2f6c2f,0xc2fac2f6c2f9c2f8,0xec2f60dc2fcc2f6b,0xd2f01d2f0d2ffc2f,0x2f5d2f4d2f63d2f2,0x609d2f8d2f7d2f6d,0xcd2fbd2fad2f840f,0xfd2f0408ed2fdd2f,0x1e2f0e2f1d2ffb2f,0xf2e2f04e4d2c2f01,0xf6e2f5e2f4e2f3e2,0xf940f9e2f8e2f7e2,0xfce2fbe2fae2f3c2,0xe2f7606160606de2,0xf0f2f406060fe2fe,0xf994c2f29923d921,0xfcb47ae2f2e2fad2,0x2f043f2f02f2f1f2,0xf2f6f2f45f2f644f,0x27af2f9f2f8f2f27,0x33ddf2fcf2f7bf2f,0x8c2f9b2f2491c43d,0x4def2f4982499c2f,0xe2fbe2f3e2fbd2fd,0xf05dcb05d26f2f4e,0xf303f203f103f003,0x3f2603f4503f403,0xd20a03f903f803f7,0x2e03f6d03fc03fab,0xf113f013f62f03f0,0x4f0f413f4313f213,0x953d464040513fbb,0x4e2fcd2f696c2f26,0x3f713f613f47ce2f,0xfb13fa13f2913f81,0x3fe13f7d13f27c13,0x3d8b82f0c4d289f1,0xc2fab2f2890c73d6,0xf5e2fdd2f89bc2fa,0x3f4bb05d2fe2fde2,0x6bbd223f123f2002,0x5d2462523f02423f,0x3f623f713f613f40,0xf2a23f923f823f72,0xfe23fd23fc23fb23,0x271f0133f033ff23,0x3d040333f233f401,0x2fcc2fbb2f2c93d8,0x433f08692f6e2fed,0x813f103f003f4e4d,0x33f533f60640623f,0x33f933f833f733f6,0xfbbdc33fabdb33fa,0xff33f6460e33fd33,0x3f251f143f460043,0xf64443f0db343f24,0xf40dc2f20a3d4543,99209226003440131,0x3f943f843f743fdb,0x3f640723f303f4a4,0x43fc43f461591fb4,0x823f403f43c0646d,0x53ff43fe43f06040,0xf0253f153f4481f0,0x616040404453f353,0xf503f4653f553f60,0x853f01753f646923,0x3f7f2fa53f04953f,0xb53ffba23f913f60,0xd2fcb2f25cd3db3d,0x3f9e2ffd2f07d2f6,0x3fd53f0fb2f209c5,0xf8f2f2063ff53fe5,0xb43f0633f533fa13,0x3f60163f24abd242,0xdfb15d6025d15db5,0xf663f0563f463f25,0xa63f963f863f6763,0x63fc63f4b63f1d2f,0x15d6f63fbbde63fd,0xf4ce3dc3d60eb25d,0xf9d2f8d2feb2fdb2,0xfb13f703faf2f9f2,0x643f733fb23fc13,0x73f60073f25d15d6,0x73f833f6201eb041,0x3f803f764273f610,0x3f027c0373f606c2,0x3f06373f473f0475,0xf903fbf2f6c06457,7095237999891]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_2 : List (List Nat) := aB s10_W 68 [0xa3009621300911d6,0x9c961b213009621d,0x621300960d621300,0x9721340562134395,0x13db0396213db403,0x4039b1d7213db052,0x1d5213039b1d6213,0x621340392972130b,0x2134029621403929,0x34039721340482f6,0x4062593403962591,0xdbd6259340525913,0x213403910d721340,0x4010d623403910d6,0x40397234010d5213,0x63a13403963a213,0x2f63a134053a2134,0x34039e0d72134058,0xe0d5134039e0d621,0x3962183403971340,0x3972183439621840,0x1340391a72191340,0x39dc799213403972,0x721347c039721340,0x39a3d721f1d34039,0x72134039ca721340,0x13403972134aa039,0x4a721340390c727b,0x1342c03972134039,0x9a9740d213403972,0x13403952d7213403,0x40397213ab403972,0x9497261403962613,0x7214039496213403,0x1d4039721340394c,0x976a213403972132,0x403911d72134039f,0x39721da340397213,0x134039c971b21340,0x4057213403960d72,8579]
theorem s10_l_7_2 : ae true s10_T 7 s10_d_7_2 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 2275 [0x1604873f609773f6,0x73f01673fe43f626,0x3f0e23f013f70099,0xf33fc73f04b73fa7,0x83ff73fe73fd73f6,0xfcf2f183f6090100,0xf6060f23fe13f113,0xf01483f383f04283,0x6033ff13f213fdf2,0x313f701060606060,0x9c8c484043f0133f,0x65d255d3745d35d3,0x495d85d7323275d3,0x14040acc94090481,0x59695969592699c4,0x76a5abc24a769597,0xf30cbd34dccc77a2,0x93f993f31893f793,0x3f37c93fb93f341a,0xa3f37f93fe93fd9,0xf2a3f409cbd41a3f,0xa3f45a3f14a3f3a3,0x39a3f48a3f17a3f6,0xf2ca3f37ba3faa3f,0xa3f73232ea3f3da3,0xa3f1b3f40980b3ff,0x3f18143b3f12b3f2,0x137b3f6b3f5b3f4b,0xd343993739939934,0x30369b3f8b3f34cb,0x3f39937399399346,0x73993993484cbdab,0xb3fcb3fbb3f47993,0x3f64fb3f04eb3f0d,0x3f32c3f231c3f40c,0x5c3f4c3f732323c,0x3fbb3f6c3f409809,0x2609c3f8c3f6067c,0xa3f39c232323238c,0xc3fbc3fac3fbb3f2,0xf79fc3fec3fdc3fc,0x9232323234ea20d3,0x2fa32d3f23ea484d,0x5d37b5d3a5d42323,0x203c9ec2e5dd5d7c,0x21a3fc203402131,0xcb890c3212030213,0x20d10d00d9c4ec24,0x2389389389389379,0x80440d30d7932323,0x193e3f60d50d0090,0xf8b3f3a3f793f404,0xdbdebddbdac3fcb3,0x48e3f57e3f6e3f40,0x399be3f3ae3f9e3f,0xe3f3de3fce3f2399,0xf38ace3f232fe3fe,0xf3f3f2f3f72fa1f3,0x4a3f893f45f3f4f3,0xdebdbc3fdb3f9b3f,0x3f8f3f7f3f6f3f60,0x7cf3fbf3f3af3f9f,0x2ef3f3de3f2df3f3,0x50f4004fff3f7323,0x4f1f2fc62f6f0fd,0x4f304f4f5d5ac3f1,0x504f40304f4e9540,0x4f804f704f604f5,0x4fc04fb04fa04f9,0x150014ff04fe04fd,0x314f214f51114f05,0xf714f06d514f414f,0xf970da14f914f814,0xe14fd14f50814f1a,0x4f124f024ff14f54,0xfe50f4150505122,0x3f324f2f2fd62f7f,0x24f424f404ff5dbc,0x24f824f724f624f5,0x24fc24fb24fa24f9,0x34f034ff24fe24fd,0x914f334f06d234f1,0x734f634f534f434f,0xb34fa34f934f834f,0xa0d90d80d4090481,0x35fbd341914f34f0,0xd4dbd5323250cd35,0xf8a2244f39939990,0x644f544f716d3344,0xebddbdcc3f40414,0x944f3844f744f414,0x4fb44f3a44f244f2,0xebd4e44fd44f72c4,0x44f2054f3f44fa0d,0x4354f254f7154f3a,0xdc3f4eb3f045a3f1,0x654f4554f14454f0,0x914e90232754f373,0xc3fa54f40c0db0df,0xd54fc54f04b54f0c,0x4fc54f04b54fe54f,0x8f0f1064ff54fd5,0x160dc3f164f43f2f,0xf406a3f993f41010,0xcd7406f3f6e3fec3,0x9937464f3364f711,0xf732732664f564f3,0x4644f4f3f864f764,0x3f4fb3f07a3fa93f,0x4454f07f3f7e3ffc,0xfa64f3964f4191cd,0xf3d64f2c64f37b64,0x74ff64f73232e64,0x40ec3f174f49f0f0,0x74f374f0104274f0,0x4af0ff50f01d0d4,0x74ffc3f674f44f2f,0x974f874f274f0407,0xd74fc74fb74fa74f,0xd0090804474fe74f,0x704f0d184f084fe0,0x84f384f732399370,0x4148f3f547946414,0xf684f37584f41cd7,0x4f984f732884f784,0x2b84f37f0d41cda8,0x8a3f14d84fc84f73,0xf8e3f0d3f40c3f64,0x4f3e84f4554f19f3,0x294f3194f2094ff8,0xf45f2f6bf0f14192,0xf1616494f0d3f394,0x921b3f392694f594,0x4f104f794f26c3f4,0x4f174f164fa54f32,0xf4cf0f32394f2967,0x4f894fea26f2fe62,0x4fc94fb94fa94f99,0x7f94fe94f23299d9,0xf272a4f1a4f0a4f2,0x4fea5a4f4a4f43a4,0xf9a4f8a4f7a4f26a,0xda4fca4f7ba4faa4,0x1b4f0b4f2cd2ea4f,0x34b4f3b4f72b4f27,0xb4f2ecea1c3f9a3f,0xf3f9e3f7b4f6b4f5,0x64f364f654f744fa,0x328b4f3e84f584f9,0xcb4fbb4fab4f9b4f,0xb4fdb4f232323234,0xc4f1c4f0c4ffb4fe,0x42b3f144c4f3c4f2,0xf04f5d500d47c3f0,0x74f06c4f5c4f4b54,0xdf0f060f4494f147,0x998c4f26d26d894f,0xc4fac4f9c4f23993,0xadc4f32cdcc4f23b,0xf40d4ffc4f3cd72f,0x2d4f39939926d1d4,0x4f716d34d4f3d4f2,0x4f10d404144cd5d,0xd994f414041404f3,0x79d4f8d4f7d4f226,0xf504f20d4043b3f1,0x4fad4f7197070424,0x4fbd4f39938c4fa9,0xcd3cddd4f73232cd,0xfd4f7323993ed4f4,0x524f547946410e4f,0xe4fb94f71274f714,0x36933e4f722e4f1,0xf604f30383991383,0xe4f4e4f363036624,0x6e4f3c94f9934325,0xae4f9e4f8e4f7e4f,0x93123be4f9939937,0x21724f704fce4f20,0xe4f32323212874f0,0x30f4ffe4f27ee4fd,0x4f2038232323232,0x31323262026824f8,0x42f4f1f4f3431309,0xf4f5f4f4f4f3f4f3,0xf3093135937f4f76,0x13974f031924f904,0xf4f8f4fd94ff62f3,0x996935dbf4faf4f9,0x3f994992df4fcf4f,0xfae3f189a5d991b9,0x4f844ffbdb04fa04,0xf99ef4f21f84f0a6,0xa4f160f994992ff4,0x5f2a5d35d9b4f8,0x9799205f7105f399,0x5f405f305f8f4f9,0x4f530313593605f5,0x13036313130303c0,0xf705f329a4f072f3,0x9a05f905f805f305,0xd05fc05f3b05f739,0x99f05f4991e05f99,0x45d799015f732992,0xf089b5d991c93f69,0x64f1944fd04f5be3,0xa4f99260f1094f0b,0xf115fb5d45dab4fa,0x5f303415f315f215,0x715f323615f43051,0x35937915f399815f,0x3031f04fe04f3031,0x5f115fba4f172f31,0x15f707c15fb15fa1,0x24f578979917994d,0xf299bb4f7170717e,0x5f025f7f15f37e15,0x25f225f7a15f9912,0x313593525f425f3,0x4313031f24f214f3,0x2ca4f272f3630303,0xf725f37215f625f3,0x991a25f99925f825,0x25f99323799b25f4,0x1d93f6955d3d25fc,0x314fdf3f189c5d99,0x464f754f0cd034f,0xfda4f99360f1684f,0x4f9901dc5d55dcb4,0xff25fe25f7805f9f,0x1335f235f135f035,0x535f435f37431303,0x170713134f530317,0x314a3635f7405f37,0xf414f303470d3030,0x35f7f2f313031514,0x11de94f3432835f7,0x3f12b35f37a35f32,0xf0206d528c3f024b,0xf12a74f0c35f2c54,0x3af4fbe4f65d2594,0x35fe35f23d35f299,0x3245f145f46d36db,0xd545f445f2345f72,0xab3fda3f1a3fbc65,0x4f2de3fce3f02c3f,0x645f2d54f0a44f24,0x74f0d64f564f745f,0x960f2194f784f02b,0x9c4f8f2f372f301f,0xf2cd8d4f7d4fac4f,0xf505f1e4fbd4f845,0xfb15f315fa05f905,0xfb45fa45f945fc15,0xfe25f725f225fc45,0xd45f46d11d36d635,0x155f055ff45fe45f,0xd343455f355f255f,0x34655f555f341ab0,0x3f5b3f5a37755f32,0xf03e54f13714f59c,0x4f9f2f3694f13c74,0x5f46d36d75d33af9,0x16d56da55f955f85,0xfd55fc55f30fac0d,0xd36d3f55f3afae55,0x5d3a165f065f8a46,0xe3f03c3fea3f36a7,0x30c44fb44f3fe3fe,0xf03d74f0e64f664f,0x2f401f33a294f884,0x9d4fbc4f3aaf2f47,0x15f3605f2e4fcd4f,0x65f265ff25f325f4,0x93665f2565f465f3,0x202127765f238a29,0x23212021914f814f,0x30d0d3136317855f,0x71374f713434f531,0x2a65f965f374865f,0x6b3f12b65f73145f,0x12020534fd14f202,0xf425fbf4fc65f219,0x5f27955f23299035,0x3430319303e65fd6,0x5f175f34075ff65f,0xe14f307b3f7a3227,0xbf2f31913030634f,0x75f375f7245f0a4f,0x75f992675f3575f4,0x526217975f875f27,0x5f721474f712734f,0x77970717a55f213,0x17f14f57074a75f7,0x374b75f1c4f71707,0x235fd75f799c75f7,0xd45ff75f73e75f72,0xd185f21d375f265f,0xd04c3f1fa3f0cc85,0x4f024f52f3f30dd5,0xf121984f0764f1d4,0xf501f1285f0204f3,0x5d85d2c4f3b4fcf2,0xf485f99385f3cd2d,0xf785f685f3993585,0xd7185f232365fe45,0xf985f54066d21d66,0xcdb85f45644f0a85,0xd85f2c85f3993994,0x31d66d7f85f3e85f,0x5c3f10b3f0dc95d,0xf124f53f3f40de5d,0x1f1a84f0864f1e44,0x5d3c4f4b4fdf2f60,0x525f3e4fdd4fe5d9,0xb65f465ff45f335f,0x7071195f66d7475f,0x7131d73239937471,0x170717224f577970,0x95f565f055f4c4f7,0x95f492295f398c21,0x29695f595f495f23,0x926986d76d9c0b24,0x95fb6d27a6d296d5,0xf95f27e95fd]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_3 : List (List Nat) := aB s10_W 78 [0x2183402972184056,0x8340c2d721834296,0x40b9721918340721,0x5d72183401a72183,0x9921834072183401,0x8340dc72183405c7,0x83407218347c0721,0x7218340a3d721f1d,0x83485d07218340ca,0xeee72148e8340721,0x218340e4d7218340,0xb18340721834aa07,0x404a72183400c727,0x407218342c072183,0x218340a9740d2183,0x3ab40721834052d7,0x4049726183407218,0x4072183404c72183,0x6a2183407218321d,0x34011d7218340f97,0x40621842d3407218,0x628b1834072142d3,0x218340d9728b1340,0x834078e721340d96,0xd34072134078e621,0x6add218340721828,0x834001d7add21340,0xd80f72134001d621,0x721da83407218340,0x18340c971b218340,0x4039621834060d72,0xb056213cb4057213,0x9c057213cb05213c,0x9c052139c0562134,0x682f62183406213,0x40624b1340572134,0x572134053d624b13,0x1c5d340621c5d340,0x1340614d21340572,0x5721340782f614d2,0x13402957215ed340,0x1342956214029562,0x401a572191340572,0xdc57992134057213,136000]
theorem s10_l_7_3 : ae true s10_T 7 s10_d_7_3 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 2577 [0x1a5f20a5f0b48c94,0x7d7f6de6dd6dc6d,0x5faa5f1b28a5f17d,0x937d27d7ca5f27ba,0x4b2293b22b423924,0xd0bea05da4d254d3,0x4328977d67d57d47,0x8b5f2797b5f26b5f,0x323238c9d928cea3,0x97d87d329b5f3232,0x323230b9c2b7da7d,0xf0c5ffb5feb5f232,0x9f7de7dd7dc7d1c5,0xc5f27c5f4926c5f3,0xbc5f229ac5f41d8,0xd30f201cc5f20212,0x103f772f003f801f,0x5f47d00d47d894f4,0xfec5f08d41d08dbc,0x4394939491010fc5,0xf3b2d5f1d5f0d5f2,0x6d5f05d5f4d5f3d5,0x28d18d08d5f7d5f5,0x210121a3b2a5251d,0xe5f5cd29ed5fdd5f,0x22e5f4921e5f3920,0x96e5f5e5f61d3e5f,0x5f203f872f27e5f2,0xd2015021209e5f8e,0xe5f2b49394961d08,0x5fde5fce5fbe5f2a,0x38d0202a25b2b0ee,0x6cd3f5f29271d48d,0x57d994f4303f901f,74562215177867533,0x5f6f5f5b15f5f241,0xaf5f9f5f108f5f7f,0xf2cf5f492bf5f392,0x29229ff5fef5fdf5,0xf701502006f29120,0xf132fb01fa60fa01,0x67d20d67da94f403,0x102922929e5fec5f,0x106f243949394910,0xcd1306f74b2206f7,0x706f019606f506f7,0x906f294b021958d7,0x6f6cd5cdb06fa06f,0xe06f492d06f392c0,0x16f116f016ff06f2,0xc01fb60f81d316f2,0x16f516f12029fc5f,0x981d2901716f2026,0x916f29816f229493,0x6f91d68d2902a16f,0xf4503fd01fe16fd1,0x9229277d7977db94,0xf16f290502410102,0xf49f3d2126f026f,0xf4939276d3c94fc6,0xf526f426f326f226,0x23929826f726f626,0x69a26f926f498249,0x6f210c26f8cd176d,0x2390920239e26fd2,0x6f201f26f2023909,0x36f236f229136f03,0x28249120249436f3,0x9229736f636f536f,0x201836f202824923,0x6f936f394923994d,0x6fd36fc36fb36fa3,0x4f972f39f36f29e3,0x390923923986d3d9,0xcd186d59146f046f,0x60f49f3d210346f9,0xb5f0a5f8b4f6a4fd,0xf493924929b5f899,0x39229646f546f446,0x9946f846f49746f2,0x60b46fa46f60a5f6,0xf239746f239e26f2,0xd46f21c46f210470,0x156f056ff46fe46f,0xf456f356f2256f29,0x556f21b32f249336,0x6f249229756f656f,0x3994d206956f2085,0xb56fa56f39492392,0x7a4fa72f3929c56f,0x56f856f23921a5f3,0x6f11a5f59e56f39d,0xf2266f166f066ff5,0xb4f8a4fe60f49366,0xf24987d8987dc6d9,0x666f49566f249466,0x4929866f4939766f,0xf966f491d56f046f,0xacd1b66fc6d69a66,0x3910f66fe66fd66f,0xf392d6d39a4fb72f,0xd6d59176f966f076,0x2392476f376f276f,0x949106239576f050,0x76f776f39676f293,0xa76f249249976f28,0xf49391b76f491249,0xfaa4f49f60f29c76,0x4997d8997de6dab4,0x76fe6d69e76fd76f,0x39101186f086f50f,0x239486f2386f286f,0x86f39686f239586f,0x929986f3949886f7,0x26ff6d3ba4fc72f3,0x6fd76f390846f399,0x1c86fb86ff6d59a8,0x29f86f210e86fbcd,0x7070f196f492096f,0x6f29a7d89a7dbb4f,0x396f229296f24951,0x6f696f596f496f29,0x9896f729a86f4979,0x6f2910996f290502,0x7d3ca4fd72f39a9,0x946fa26fb96f392,0xf07d593929e76f39,0xe96fccd12392c96,0xf390a6f6239f96f6,0xa6f24922a6f491a6,0x6f4914a6f4912493,0x4f49170f396a6f5a,0x7d89b7d17dcb4fda,0xf146f49616f006fb,0x7d692949176f1e56,0xa6fdcd18a6f7a6f1,0xda6f29ca6f0ba6fa,0xb6f2392fa6fea6f,0xb6f2901b6f390239,0x93737e72f393b6f2,0x11f10150729a66f3,0x3e94f2b18d2603f8,0xd10103949394996d,0x8b6f7b6f6b6f9a78,0x296d4aecd9b6f292,0xdb6ffcd178dbb6f,0x76f120fb6feb6f21,0xf2390c6f249b86f2,0x6f02c6fbb6fbc1c6,0x242aa1d24c6f523c,0x7c6f26c6f299a201,0xd4939493b48d8c6f,0xcc6fbc6fac6faa78,0x3f911f0dddc6f292,0x5a1010a6d3f94f70,0xd6ffc6f278d6aa6d,0xf2d6f2101501d6f0,0x1d202a20249393d6,0x76f1202295d6faab,0x6d6f20fc6f2c86f3,0xd803fa11f2017d6f,0x3949392937372958,0xad6f9d6fba291010,0x91502927cd6fbd6f,0x20fd6fed6f2dd6f2,0xf2392497a6f896f1,0x21910e6f202290d6,0xf21e6f1202021920,0x4939494b68dba2e6,0xcd5e6f4e6f3e6f29,0x11f27e6f0dd6e6fe,75273874475385851,0x291d6f2c6fb6d7a1,0x6f2909e6f1dd1292,0x9de6fce6f2be6fae,0x212fe6f492ee6f3,0x292f6f1f6fc1d229,0x2502928a6f291202,0xa03fc11f23f6f021,0xeb5f8a5fdb4fea4f,0xd5feb5f6b5f2b18d,73065380542019061,0x5f9a2aaf76fb66f1,0x9d1d3dd2dd8a5fd9,0x6f9f6f28f6f7f6f2,0xcf6fbf6f1012ddaf,0x6b5fd95f4dd1a4f0,0x6f0aa1d6d5f0451d,0x9f56fa46ffb6f23c,0xf1b007f239ff6f24,0x25dd5af6f9f6f4d5,0x307f293dd207f250,0xdeaddad507f407f2,0x1d25b51b2cdabd7b,0xd9cd28cd57cd6dde,0x9907f0807fbcd5ac,0x58b07f1a07f02120,0x7ddf1d2fcddcdccd,0xe07f5ddd1d51dd25,0x2017f0f07f502191,0x29a4939493b48d21,0x117f29204dd2ddaa,0xb4fc03fe11f217f,0x7b5ffb5faa5feb4f,0xb46f6f5f7d5ffb5f,0xd66f066f956fc46f,0xba5faa5fe95f086f,0x17f317f25dd52dd2,0x7f717f617f517f54,0xc5f1a571d917f481,0xb17f151a17f050c,0xdb6f4b1dc17f0a5,0x30f15050512a5dd5,0x82f232ff11fc70fe,0x3dd1b4f2a4fd03f0,0xcc5f7b5fba5fe95f,0x6f8f5f7f5f8d5f5,0x36ff26fc26f716f5,0x86ff66fe66f346f8,0xb6faa6fe96fe86f1,0xe6f7d6f6d6f4c6fd,0x6f2e17fd17f9e6f0,0x4dd2abe5f249392d,0x17f202120229f17f,0x2d12d02d101417f3,0xb4f7e03f021f0202,0xc5f792958d20c5ff,0x61639493929606f0,0xdd2927ba2ba6f291,0x2151527f427f2908,0xfd6f2727f627f29,0x306f239249166f2,0xf1202627f29517f2,0x2fad08dd927f2827,0x9494b68d242d32d0,0xc27f8f6f292ba493,0x3f221f2d27f217f,0xc5fca5f0c4f2b4ff,0x16f706f1c5f8b5f1,0x6f996f266fd46f0f,0x207f02ca5ff95fca,0xfe27f2920229617f,0xc1d0191d0037ff27,0x95f8dd3a4f321f01,0x6f23f6f026f8b5ff,0x2237f492137f39ce,0x7f437f337f20816f,0x2512126229637f53,89863222282103073,0x7f2c7d79c7d1c4f7,0xf937f292837f2973,0x91010906f9f5fdd5,0x37f2949a37f29392,0xfc37f292297da6fb,0x7f292ae6fe37fd37,0xf29050147f047ff3,0x21f347f52d290f27,0x27d2c4f3b4f113f5,0x47f5cd2d7d30dd7d,0x9647f547f4910104,0xdcc847f747f39493,0x50bf6f0dd2947f27,0x2a47f101d17f717f,0x88d29347f12217f0,0x496cdc47f288d52d,0xf6f0d47f2ecd4939,0xff47f5020e47f258,0xf621f62d88d29057,0x7d37d3c4f4b4f213,83028551099302110,0x37ddcea6fa96f101,0x17f5cf6fbe6fdd6f,0x9037f0727f1e17f8,0x9292357f257f88d2,0x290229457f229493,0x3f721f62d290557f,0xff7d79f7d4c4f731,0x915071010af5fed5,0xdd940904814257f2,0x14f0d0460d0a0d90,0x993739939938c419,0x31d7323211d38a23,0x57f43949dd69421d,0x9957f23414857f17,0xc57f597b57fa57f5,0x7f7e57fd57f59269,0x267f167f067f59f5,0xf295f4099dd4367f,0xf667f41567f41467,0xf7867f767f592957,0x67fb67fa67f59967,0x27f67fe67fd67f2c,0x98277f177f7077f,0x7f1477f377f295f4,0x7f777f677f181457,0x49dd594594977f87,0x9b77f4606a77f449,0x7fd77fc77f695926,0x87f69f77f2697e7,0x87f387f7287f187f,0x587f395f489dd44,0xf77f269687f46404,0xf7987f887f787f69,0xd87fc87fb87f2a87,0x97ff87f7e87f27,0x7f197f395f409809,0x497f397f60960629,0xc28c4bb491c39260,0x2981d41d61decd9e,0x9493902124939249,0xaa43949392939493,0xd2a204ddba2299a2,0xd298dd02290d1d3d,0x4a1d109080452d62,0x7fa77f467f757f40,0x7f40addadd495f58,0x59695969797f4569,0xf4aa97f997f897f2,0x7f76aa97f5a1bb97,0xfb21fe70f4d97fc9,0x5e97f495f513f182,0xf40f97f4e95f97f4,0x3a7f2a7f1a7f50a7,0x7a7f6a7f5a7f4a7f,0xf9a7f518a7f05150,0xfda7fca7fba7faa7,0xa7f0a2a50ba7fea7,0x7f541b7f0b7ff1df,0x81415050513b7f2b,0x44b7f0acb1d40904,0xd5dddcdd2bdd4191,0xed2521ed0edfdded,0xacadd595f4041452,0x695969db7f410add,0x7f5a98deb7f24a59,0xc7f2c7f1c7f6a0c,0x595f4014c7f3c7f7,0x2d12d0404e905c7f,0x567f857f46c7f0a2,0xf71740697f695f40,0x9c7f8c7f769597c7,0x7fc97fac7f77a272,0xbc7f695f4c21f04c,0x42d01cc7f0104040,0x7fdc7fc1d0090804,0x15107294641404ec,0x7a2769597fc7f474,0xd7f2d7f71d7f0d7f,0x2377f3794f24d7f3,0xf5c7fe97f2197f89,0xd3ed259269279bc7,0x82f4d21f35ed274e,0x9d7f8d7f0b2613f2,0xdd7fcd7fbd7fad7f,0xf40e7f27fd7fed7f,0x7f22e7f0b5a4f1e7,0xed6e7f5e7f4e7f3e,0x713f382f48e7f276,0xce7fbe7fae7f9e7f,0xf7ffe7f7ee7fde7f,0x7f3f7f22f7f1f7f0,0xfb77f667f37b4f4f,0xdb7f797fec0b2687,0x23232343fc7f7c7f,0xf7f7f6f7f5f7f323,0x2bf7faf7f9f7f8f7,0xf7f3df7f23cf7f23,0x8f108f008fff7f2e,0xd4297f04477f1420,0x101d4f308f404561,0xa8d8d7f813f482f4,0x259695969508fa8d,0x908f808f708f608f,0x6edb08f4ed1ba08f,0xc4fe08f4d08f7ed7,0xd101f97f41d40416,0xf08f3ed6959694a8,0x218f118f018f98d2,0xe7f9d7f48ed318f7,0x18f618f518f2a8d9,0xa7f81d404577f177,0x1ff70fed4f707400,0x59508fae7fad7fe2,0xed272918f818f769,0xad4f8ed7eda18f75,0x9597474050294641,0xd18fc18f7b18f276,0x8f72f18fe18fbd7f,2]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_4 : List (List Nat) := aB s10_W 77 [0x1d3405721347c057,0xa5721340a3d5721f,0x72134aa05721340c,0x134050c727b13405,0x42c057213404a572,0xa9740d2134057213,0x2134052d57213405,0x6134057213ab4057,0x1340549726140562,0x3404c57214054962,0x405721321d405721,0x57213405f976a213,0x1da340572134011d,0x405c971b21340572,0xe721340560d7213,0x80f402972134029a,0x7213402924d7213f,0x996d721340090f29,0x72134096d6213402,0xbb134062bb134029,0x40fa62134029fa72,0x6213471e0297213,0x34029f7e7213471e,0x40637d2134029721,0x134029b4d737d213,0xfe029721340b4d62,0x21340c2d29721345,0x29b972191340297,0x97213401a2972134,0x13402972134015d2,0x29721340295c7992,0x1347c029721340dc,0xa3d721f1d3402972,0x134029ca72134029,0x402972134aa02972,0x721340290c727b13,0x42c029721340294a,0x9740d21340297213,0x402952d72134029a,0x297213ab40297213,0x2134029497261340,0xd4029721340294c7,0x76a2134029721321,0x2911d72134029f9,0x9721da3402972134,0x34029c971b213402,0xb96213402960d721,34819117]
theorem s10_l_7_4 : ae true s10_T 7 s10_d_7_4 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 2601 [0x8957fa36f69128f3,0xbdd1a7f14976d69,0x76d3080f69228f21,0x28f695925f7fcd7f,0x28f628f528f428f3,0xf928f828f6925977,0x902090212b28fa28,0xf2421012a7f20925,0x28fd28f259259c28,88086756540229886,0x13a7f26982021282,0xf338f2694238f210,0x2596f7f27538f438,0x93326f59738f638f,0xa7f13986d09f77f5,0x69259838f210cdd4,0x8fb38fa38f938f59,0x6d3582f59d38f7c3,0x8f59e38f259dd7f8,0x8f248f148f048ff3,0x48f448f699935d34,0x6d691a57f6946925,0x8f210ddd5a7f149c,0x7fc6d35d180f6964,0x48f69748f27f7fbe,0x9769a48f759948f8,0x48fc48fb48fe38f6,0xd6d0087f593e48fd,0x106f48f590205039,0x92ce7fd6d3682f59,0x58f158fb48f058f5,0x58f558f458f358f2,0x9858f759692758f6,0x1b58f69a58f958f5,0x58f269269c58f469,0x9945d769e58f759d,94656847965959551,0xe7fe6d45d69280f1,0x68f068ff58f8f7fd,0x2468f368f59268f1,0xf6d0187f59359459,0x8f5910edd6a7f139,0x59768f2594668f56,0x9a68f769968f868f,0xee7ff6d3782f5975,0x8fb68ff58f59828f,0x8ff68fe68fd68fc6,0x6917694178f70707,0x4278f70717050297,0x78f7378f2699f7f7,0xf69778f678f578f4,0xa78f978f878f7b68,0x907d0287f593b78f,0xf596210fdd9a7f13,0x7f07d3882f596c78,0x68f928fd78f592fe,0x88ff78fe78f5970,0x88f69288f59188f2,0xf269769488f46913,0xd59788f688f69588,0x4917d691c57f9955,0x1d0101d0edaa7f0,0x7f17d55d69380f10,0xff38f6901daf7f0f,0xa88f988f888f7158,0x7071d88fc88fb88f,0x5971503970717170,0xf3098ff88f7e88f2,0x3298f198f759c48,0x8f398f6a87f1c67f,0xdba7faa96dcc6f49,0x98f2913f531f101e,0xbf7fed7f96d33ed5,0x26a5ab8d59695969,0xb8d998f29ed798f7,0xa7f52397f02677f1,0x2d242a2026c7f02c,0x28fa98f2465d2101,0x269c68f258f048fa,0xd998fc98f259b98f,0x75a0a8ff98fd8dc8,0x65d3a8f2a8f21a8f,0x7f387fd67f267f8a,0x1c7f2997f897f0b8,0xe8d98d1b20202c7f,0xf20d7f0208c7f22d,0xfa13f982f631fa80,0xf618f518f708f608,0xa8f7a8f6a8f1b5a8,0x58fd48fe18f818f8,0x68fd68f168f458f3,0xa8fba8faa8f9a8fe,0x98f888fe78f878fc,0xa8fda8fd8d6ac8d1,0xb8f1b8f0b8ffa8fe,0xb8f5b8f4b8f3b8f2,0x59694ed7b8f8b6f6,0xaed8b8f724ab8d69,0xc87f777f1e67f03,0x31f10159aa6d497f,0x7fa6d75d33ab13f7,0x8f638fd28fb28ffd,0xab8fd8dc8d2b8d14,0xeb8fdb8fcb8fbb8f,0x8f3a1c8f0c8ffb8f,0xc8f6ed4c8f3c8f2c,0xc8d8c8f7c8f6c8f5,0xc8fac8f9c8fbcd8d,0xf367f11d75dcc8fb,0xa97f0d87f487ff67,0x3a09c7f3a00c7f3a,0xf831fb80f3a1d7f0,0xf718f808fc13fa82,0xf558fe48ff18f918,0xff78f978ff68f268,0xfec8fdc8f298f988,0x2024f1d200d8ffc8,0x2101ea7fda7f2021,0xf4abc26959241d8f,0x78f658fcf7f272d8,0x295e6f76717ab8f0,0xd8f7a76959737150,0xf72bb8ff98f4d8f3,0xb7f202877f125d8,0x1920202121912021,0xf248f6d8f24df7f2,0xb8f259269a88fa78,0xd8f7a8d8f7d8f27c,0x5edbd8fad6fad8f9,0xedcd8f9ed7695969,0x77f1077f032dd8fa,0xd1b7fbab6d0e87f9,0x6d3d13f931f1012e,0x48fe28fef7f0e7fb,0xed8f727db8f0a8f3,0x621212042d21fd8f,0x240e8f21cc7f7152,0x8f22e8f6921e8f59,0x8f2b88f7274e8f3e,0x5e8f7072970717eb,0x71707172b7f57074,0xe8f759746e8fff7f,0x8f72c88f8e8f7697,0x8fda8fbe8fae8f9e,0xd85dce8fdced8fdc,0x27d0f87f1177f031,0x20c97f12101562d,0x85de13fa31f1de8f,0xf7ed2008f1f7f27d,0x9590f8ffe8f69ee8,0xfea8f2f8f1f8f596,0x7ce8faed23f8fec8,0xf5f8f540f8ddcf8d,0xed7f8f454c7f06f8,0xf28f8f9ed6959698,0x7cf8fbf8faf8f9f8,0x277f021d95dccf8d,0x7f1552d37d0097f1,0xf13fb31f14d7f0ac,0x8f108f2f7f37d95d,0x8fd88fb78f028fa1,0xd7fd8f5d8ffc8ffa,0x5974717071df8ff8,0x97071cc7ef8f2769,0x8f208f7173b7f572,0xf8f313df8f0d8f0b,0x9f109f942f009ff,0x379509f409f309f2,0x606709f30609f349,0xf32893892e7f3893,0x9f32321323021609,0xf30a09f379909f80,0xfd09f390fc09fb09,0x19f79019ff09fe09,0x1319f219f3133931,0xf3e7fb82f313419f,0x2219f3021619f519,0xa323232323232063,0xf32919f819f719f1,0xc19fb19f2b379a19,0x51d14e7f023f3101,0xed03ed2b30c0db0d,0x9f2d3f319f709f2b,0x9f2502ced5c19fb1,0x129f23029f2893f1,0x29f329f2229f7923,0x23fc82fc31fc80f4,0x9f529f55e7f2d3f1,0xe1d242a202729f62,0x9fa29f2929f5829f,0xfe29fd29fc29f5b2,0x9f021209039f0f29,0x39f339f58239f113,0xd2739f639f539f4,0xd1a5839f25024f98,0xa39f502191939fce,0x9fc39f30312b39f0,0xb379f39f32e39fd3,0x149f049f3ced5fa3,0xed6e7f223f35249f,0xd3031313071deedd,0x3051fcced570dfe,0xabbd8bd0bd3cad15,0xd6b50fd6ed4ed3bf,0x4fd35353fd32fd1f,0xc2537fd6fd5fd7b5,77861935770509583,0xd0379059f2328932,0x50df9159f0201402,0xf459f359f303259f,0x32932759f659f559,0x37423f3859f79215,0xf20419f202959f79,0x9f21202859f79249,0xfc59f23289b59fa5,0x1e59f02e31f03d59,0x31301e0df59f32d0,0x369f269f169f069f,0x2030f19f4b32469f,0xf8e7f523f3569f79,0xbdd0d91d0769f669,0x216028fd05ed4b31,0x69f32569f7921251,0x69fb69f2a69f8929,0x2103e5f2d69f79c,0xf892e69f32010fd2,0xf4279079f10d2f69,0x520401061d47d179,0x2a5203159f02529f,0x1f10102d09d21a53,0x3f332f141fd80f04,0x9d179f8d7f47d462,0x9579f479f19d10d1,0x2e39f679f3238938,0x9f979f879f779f23,0x8c5f2c79f9fd79a7,0xd2e79f892d79f3,0x2189f79089ff79f,0xf241fe80f2015021,0xe1d29d203389f289,0x40141d57d021a6b3,0xd1016b729f629f20,0x2589f38938900d19,0x792919f3789f689f,0x4723f341fafd889f,0x9f19d9e7f9d7f57d,0xf06fb89fa89f228,0x892c89f327915021,0x279f89fe89f2d89f,0x401081d67d099f79,0x791912021fd829f1,0x823f441f19720302,0x479fae7fad7f67d4,0x238938979279389f,0x9f199f7232269f73,0xafd9fd499f399f29,0x92699f3df5f2599f,0x9f999f899f2799f8,0xfd2021020db99fa9,0xfc99f79579f42012,0x77d790332d792d99,0xe59f792150401029,0x79e99f279389320d,0xf0a9ff99f79559f3,0x9bd7f77d4923f541,0x34931a9f7927927,0x1929f30383891383,0xa9f32009fff8f310,0x3a9f5f7fcd7f3892,0x7a9f6a9f5a9f4a9f,0xf313090289389379,0xa9f8a9f3201320f4,0x2323ce4faa9f2799,0xf201323830232323,0x9f30313093136f7,0xfca9f3ba9f2c09fb,0xb9f79fa9fea9fda9,0x1a29f3093133930,0x9f1b9fdd7fe82f31,0x3b9f892894987d2b,0xa5d01519f4b9f893,0xb9f2103fdb29f199,0xf7b9f8926b9f895,0x7f7fbe7f87da5df8,0x1b9f89798b9f8932,0x29f53393ab9f9b9f,0x2f3106313130303c,0x9b9fbb9f32ce7ff8,0x9f3db9f79389cb9f,0xf213891289fb9feb,0x1c9f8932892890c9,0x5099b5d014997d79,0xf97db5d89090f101,0x33c9f2c9f8f7fde7,0x6c9f5c9f304c9f30,0x3393797c9f38932,0xf3101e29fd29f313,0xd8c9f2c9fee7f092,0x8939c9f8928929a7,0xf790a59f1507ac9f,0x7fa7d7190f892bc9,0x9f793289c99f799f,0x9f798c9f89dc9fcc,0x9f31303393fc9fec,0x2f36303036310133,0x3c9f0d9f32fe7f19,0x912892d9f1d9f379,0x932892893d9f2138,0x949b7d35d9f4d9f8,0x39f199c5d01619f8,0xf1d69f0b59f4fd4,0x7f0f7fb7dc5d8929,0x9f2b9fd99f099faf,0x8d9f7d9f6d9f79cb,0x2ad9f30379029d9f,0x5339389cd9fbd9f3,0x79ab9f37292f3101,0x539f301a80d30aa3,0x719fa23f3101639f,0x7fed7fdd9f32819f,0x2fd9f379ed9f32bf,0x5f27b52bed08a210,0xf230e9f289320166,0xf79232e9ffd9f1e9,0xd1a35e9f4e9f23e9,0xf2d39fc39f303450,0xd9a3797e9f3236e9,0x310259f12739f511,0x9e9f8e9ffd7fb23f,0x9ae9f232893c35f2,0x2016fd5fd2021027,0x3132938e9f23cf7f,0xf59f792153130e0d,0xf32459f359fc23f3,0x792de9fce9f37be9,0x1917fd202102ee9f,0xfec9fdf7f575f202,0xf2799e9f232896d9,0x1303193030f9ffe9,0xf31f9f2169f069f3,0x1839fba323f9f2f9,0xf0e7fd23f3191202,0xf9f4f9f792e9fef7,0x9f8926f9f3c65f25,0x210239f9f8f9f27f,0x7d9f7928fd021250,0x9279701029c7d792,0x9050bf9f793af9f7,0xde23fe41f70669f7,0xf9f79cf9f2ff7fc7,0xa89f979fef9f792d,0xf7989ff9f793299f,0x9310af7928d9f00a,0x30af40d4f9f20af7,0x531dd5d01062dd7d,0xff41f12030213101,0x8f1f7fd7dd5df23,0xf50af8940af9fd20,0x280af70af389360a,0x9d40d39d7930af23,0xf35020a0af250303,0x89389afdc0af2b0a,0x2de7d30d39d79323,0x959f1521de5d0105,0xd033f051f79769f0,0x99f108f2f7fe7de5,0xe9f9d9ffc9f1a9f3,0x7902d0af39d5f9fe,0x389389279e0af203,0x701029f7d30d7932,0xf7d133f151f70150,0xaf79b89fa79f208f,17073360]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_5 : List (List Nat) := aB s10_W 71 [0x87d0c2d621340b96,0xd46d621387d05213,0xd7213046d52130c2,0x6d340621d6d340c2,0x621340c2d8cd721d,0x40c2d1a6213408cd,0x213406213401a623,0x2d721340882f6cee,0x9340c2d62191340c,0xc2d7219134c2d621,0x1340c2d497261340,0x40b962191340b972,0xa621913401a72193,0x9134015d72191341,0x1346992191340721,0x621913405c799219,0x91340dc72191345c,0x34072191347c0721,0x91340a3d72191f1d,0xaa072191340ca721,0x27b1913407219134,0x3404a721913400c7,0x7219134b7d072191,0x4093e72e7e191340,0x21913402bd721913,0x9134072191342c07,0x72191340a9740d21,0x3ab407219134052d,0x4062619134072191,0x7219134049726193,0x93404c621913404c,0xa406219130a40721,0xa728b19134072130,0x913407a72191340f,0x21d407213407a621,0x76a2191340721913,0x34011d72191340f9,0x62191da34072191,0xb21913407219da34,0x60d72191340c971,0x21934060d6219134,0x134072196cd13407,0x706d21340606d219,0x4034d6219134034d,531]
theorem s10_l_7_5 : ae true s10_T 7 s10_d_7_5 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 1719 [0xe980db1d40904814,0x15126014191472d0,0x411af01af1090410,0x1afe69f6c5f40980,0x1041af31af186012,0x104061af51af4048,0x71aff69f7c5f4098,0xf021091af81af101,0xa1af150d251af01a,0x2424233f0351f102,0xc1afb1afd924c924,0xaf210101260a1af1,75102897534206417,0x61af11af020a1d21,0x920104d9c9240212,0x33f0451f16010a3f,0x3203601e1af24243,0x9041a1af40408101,0x401c0db0d22d12de,0xc5f40ca14010d41d,0x4101010101079fa,0x82d12af02af10908,0x1af71af21af14104,0xf4042af32afe1afb,0x2af52af20179fbc5,0xaf72afc1af400fd6,0xaf1010120414b982,0xb2af10101a2af292,0x540e2af5d2afc2af,0x2ca020281af31af0,0xf01202102021f2af,0xfd23af213af03a,0xd1af91af41af0502,0xaf1502052af3a013,0x3af53af543af0533,0x49d8b0483af73af6,0xd3af2569d15059d5,0xafb948e9e3af4525,0xf99d289d79d8b4f3,0xafb9da9d44af534a,0xaf94af05c9d25274,0x26d014c4afb4afa4,0xd9d8b0419da8d08d,0xe904f4af6b5be4af,0xb025af515afe9d08,0xaf55af45af35af18,0x75af214041041465,0x8c4f651f0551f625,0x9d04479f508fec5f,0x7cd95af85af06047,0xfc5afb5afa5af1fd,0x6aff5afe5af04d5a,72514565699627760,0xaf056af546af36af,0xad86af76af79d66,0x6afb6afa6af04019,0x401f6af1add6afc,0x40579ffc5f4751f,0xf0117af02fd07af2,0x104047af537af27a,0x87af77af67af57af,0xaf1514156192d510,0xf51b9c7afb7af5a7,0x89da90f0e7af4d7a,0x18af508aff7af01,0x58af48af38af28af,0xd078af8cd368af08,0xf1288af14492f189,0xaf98af123232048a,0xfc8af0121b8af5a8,0xf8af5010e8af4d8a,0xf02b90f19af09af0,0xaf39af102323229a,0xaf69af10159af449,0xa9af99af189af579,0xf99d592fc9afb9af,0xd3e9af109d9af29a,90157315595546524,0xf2aaf1aaf0aaf49d,0xacd5aaf4aaf013aa,73466385567249405,73466101366075473,72340175416429231,0xaf5aaaf051050101,0xdaafcaaf14b4d0ba,0xaf0159d0faafeaaf,0x4d59d01bafbcd30b,0xf2baf34af0c90f10,0xf04baf5d9af013ba,0xf8baf7baf6baf5ba,0x5105692f134af9ba,0xbafabaf531514baf,0xfdbaf161a0fcbafb,0xc52f0caffbaf0eba,0xaf01caf505d90f01,0xcaf10b4d13caf52c,0xf44af792f165caf4,0xaf316caf1caf558a,0xf9caf44af18caf7c,0xcaf0150bcaf14aca,0xfcaf50ecaf5dcafc,0x9501daf50daf0510,0x2daf0160a9d6101b,0xafa9d6063dafccd3,0xf1010101605daf4d,0xb9d610107daf6da,0x4fddcd9daf8daf01,0x1010bdafb9d1adaf,0x510501010101010,0x69d0428d01cdaf53,0xeaffdafedafda05,0xf51f69d01eaffcd3,0x9d52608f9c4f533f,0xf3eaf2eaf540e9dd,0x501500baf4aaf4ea,0x520eaf6eaf515eaf,0xeaf529eaf8eaf2ad,0xbeaf1a542a90d50a,0x92f061f5a0f2ceaf,0xd9d708fac4f633f8,0xeaf242deaf4e9dca,0xaf527af36af85afe,0xf5a955bafe9af268,0xaf50faffeafa96ca,0xaf8daf2daf2faf1f,0xfaf27b5faf4faf3f,0x8faf7faf252adda6,0x54a0d06df5d59faf,0xfaf5bfafb9afaf7b,0xfaf4efafdfaf5b9c,0xac1a2a54a2d5010f,0x808fbc4f733f161f,0xbf5310bf515052af,0x409d040bf30bf20,0xd0202060bf50bf15,0x405fd270bf10bf2a,0xbf80bfa2d2ad2042,0x61f10b90b9a0bf90,0x1010126012833f02,0x6fdd0bf2c0bfb0bf,0x8d4933f361f10101,0xaf92af679f1d5f02,0xafe4af15af74afd2,0xbaf10137af46af15,0xf5d5e0bf052caf36,0xf1dcfdbfdda1b0bf,0xbfb0bf5faf3faf50,0xafbfdfed5321bf11,0xbf41bf31bf74afd3,0xf81bf71bf61bf51,0x4a33f992f461f314,0x5f303908f51d91bf,0xafe39f908f2d5f0d,0x5afe4afd3afdfd62,0x130a7af07af95af7,0xdafaaaf5aaf31303,0xfa14f01afed9daf0,0xf70bf43a0d90d234,0x1bf030b1bf130c0b,0xf9eaf4faf8eaf31c,0xfd1bfc0bf70bf20b,0xf12bf02bff1bfe1b,0xfcc4fb33f561f22b,0xf4eaf3eaf5b52a08,0xf5132bf507caf7ba,0xd5221bf511bf242b,0xf52bf1a8d5fcfd7d,0xfd501efafdfaf62b,0xfc33f661f2a529fd,0xbaf6ba2afb08fdc4,0x72bffed53d0bf538,0x250104009d482bf,0x70ddfdbfd1425da,0x79f3d5fd33f761f1,0xaff4af25afe2af27,0xaf9baf47af56af25,0x26faf58caf3cafab,0x282bf72bf7dd5bfd,0xc2bfb2bfa2bf92bf,0x42002d24e2bfd2bf,0xd2003bf121f2bf02,0xeaf42acfa7f02a7d,0x123bf02013bf1201,0x33fa92f861f6a0f2,0xf4afcfd879f4d5fe,0xf9af78afb7afa5af,0x1bafbaaf7aaf6aaf,0xcdafadaf3daf1daf,0x40bf30bfaeaf1eaf,0x63bf53bf43bf33bf,0xbf93bf6183bf73bf,0xc3bf1015b3bf14a3,0x1f3bf51e3bf5d3bf,0xbf51b904bf33bf53,0xf04c7af020961f14,0xfd2d1bf7faf0224b,0x4bf34bf021004bf7,0xf74bf0564bf54bf4,0x5a4bf94bf010484b,0x61fd4bfc4bf0b4bf,0x1dd39faf8fafc9da,0xf4bfc9de4bf043bf,0x25bf15bf101905bf,0x1055bf45bf135bf4,0x5bf5165bf51b91b9,0xbf266afb5af15617,0xadf9d01e4bf525e1,0xbf95bf10585bf040,0xbfd5bfc5bfb5bfa5,0xf5053bf5f1bf05e5,0xb61f160b906bff5b,0xb9979fdd5f7f33f0,0xafe5afb9116bfb94,0xdafb9150b9101076,0xbf531bf36bf26bfb,0x56bf46bff4bfb992,0x576bf66bf101501,0x6bf510163bf502bf,0x9505050510101b90,0x2bf051050186bf5b,0x101010105073bf51,0x522bf05050101010,0x6bfb94b901b983bf,0x3f0c61f10b2d1ad9,99108303070951172,0xfb9a2bf541bf1501,0x6af00adf9d561b6b,0x15d6bfc6bf186af1,0x2bf551bff6bfe6bf,0xbf50b9541b905bfb,0x17bf06050d61f107,0xfc2bf561bf0527bf,0xf06af56bf47bf37b,0xd5cd3cd2bd01007b,0x57bf08009069fd7e,0xb91ad50506567bf,0xf571bf050505f61f,0x77bf50b6bf50d2b,0xb2d97bf87bf0692d,0xd08f0e5ffc4f071f,22814189930399]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_6 : List (List Nat) := aB s10_W 70 [0xc2d6219134098e7,0x6213e1d40b972134,0x13e1d05213e1d0b9,0xb96213483d0b972,0x9721383d0521383d,0x21ea340621ea340b,0x1d40621381d40b97,0xb97219134062138,0xd1340b96b0d2134,0xd13405b0d213406b,0xb9721340982f6b0,0x2d1340b96272d134,0x401ab9772d134057,0xab9623401ab96213,0x69921340b9721341,0x134b95c6992134b9,0xc0b9721340dcb972,0x21f1d340b9721347,0xcab9721340a3db97,0x72134aa0b9721340,0x400cb9727b1340b9,0xb97213404ab97213,0xd21340b9721342c0,0xdb9721340b9a9740,0x13ab40b972134052,0x49b97261340b972,0x97213404cb972134,0x1340b9721321d40b,0xb9721340b9f976a2,0xda340b972134011d,0x9c971b21340b9721,0x134060db9721340b,0x1a62100d3401a72,0x52100d34062100d4,0x13403b1a72100d40,0x3403b621403b1a62,0xd21340621403b521,0x401a721340fbd6eb,0xa497263401a62613,0x623401a4c6213401,0x401a60d62da3401a,0x37cd05213405c623,33]
theorem s10_l_7_6 : ae true s10_T 7 s10_d_7_6 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 1538 [0x1077afb7bfa7bf10,0xb9e2bf581bf15156,0xa1d109080477bf51,0x3d7bf4efd040450d,0x12f7bf14e7bf1414,0x8bf409efd41208bf,0x8bf38bf33af28bf1,0x8bf68bf41458bf14,0xf4098188bf215127,0x98bf133afd79f1e5,0xc8bfb8bfa8bf1814,0xbfe8bf4efd04d8bf,0x9bf2009bf20460f8,0x39bf29bf48efd401,0x459bf6449bf043af,0x8096065069bf2606,0x643afe79f2e5f409,0x46089bf79bf60960,0x29bfe8bf18bfd7bf,0x99bfe3af53af80d2,0xd9bfc9bfb9bfa9bf,0xa0f201505120e9bf,0x424243fb92f371f7,0x3af53afd920c9242,0xabf1abf0abff9bfe,0x1205abf4abf3abf2,0xf8abf7abf16abf02,0xfcabfbabfaabf9ab,0xbbf2fabf4eabfdab,0xbbf3bbf2bbf1bbf0,0xd1dc17f2a20fabf4,0xbbf126bbf025bbf1,0xf32abbf9bbf8bbf7,0x4b1d39bff8bf228b,0xbfcbbfbbbf63af42,0x200cbffbbfebbfdb,0x92f471f325015021,0x424d924c920343fc,0xcbf2cbf1cbf63af2,0xbf4cbf3130212033,0xfc20347cbf6cbf5c,0xf2312030213021a3,0xcbf232329cbf38cb,0xc10dcbfccbfbcbfa,0x6014000d61d4db02,0xfdda0a2d51010101,0xf1dcfd1a2a570dd,0x38bf0560b90b9045,0x54ffd14bbbf99bf5,0xfe7bf45050505070,0xbbfa9bf449bf048b,0x5040419ffd73afc,0x671f0505050fcbf2,0xdbf040f79f5e5f4,0x3dbf2dbf1dbf0604,0x3f04771f8a0f4dbf,0x73af089f6e5f444,0xbf6dbf5dbf0dbf04,0x4adbf9dbf8dbf7d,0xb2dcdbfbdbf00908,0xdbbfb9bf5610472d,0xddbf7404ffd540b9,0x146fdbf21edbf214,0xfc9bf459bf6458bf,0x2dffdf3af83afebb,0xebf215126ddbf417,0xe5f4543f6871f160,0xbf1f3af83af189f7,0x3ebf2ebf1616191e,0xbff9bf4042af1419,0x5ebf14ebf205101c,0xb0289f8e5f406ebf,0x82af8ebf407ebf28,0xbf208b41ebf10abf,81135981296533406,0xfd9bf50c2afcebf1,0xbf498bf04108bfbb,0x71f04619702cbf1a,0x7479d0389f9e5f49,0xbfe9bf568bf07070,0xbf0619ddbf079d0c,0xabf56104040194de,0xebf21010dbf3cbf2,0x20fbffebf624141e,0xdd3abf308f7bf040,0x9a0f021fbf6089db,0x1023fbf2fbf0189d,0xf1214fbf21420902,0xfbf5fbf1212025db,0x2602082047fbf206,0x9fbf120202048fbf,0xf30919bf1412afbf,0xbffcbf199dcdd4ab,0xbf1014cfbfbfbf6d,0xf1299dd92fefbfdf,0xd7abffbd0faafffb,0x1200cf149d4cbfdd,0x20cf1010cf249d0,73466072815676405,72410327635919109,0x20101605cbf9abf5,0x303aaf150cf50501,0x60cf1059deddaabf,0xcf159d0170cf202,0xbfbabf501490cf58,0xcf20174a0cf7106c,0xbf301d0cfc0cf0b0,0x9d616060a9dfddca,0x120101401606160a,0xd7cbf0eddabf0cd0,0xf50101010b9d61b9,0x170210701053eab,0x1edfabf360bfe0cf,0x569d02f0cf01069d,0x279bf02a8bf12020,0x2a24a2d58cbf0bbf,0x42022ebf7dbffc54,0x11cf2080cf501cf2,0x1cf31cf50521cf21,0x8bf1501a54d1d544,0x2bbf1bbf589bf05b,0xcf3ebf8dbf59cbf3,0xfd71f5010461cf51,0x5220cf7ebf53a643,0x12021da0201fdaf2,0xbbf51471cf561202,0x17481cf711dbf533,0x190202c8bf026210,0xf010202091cf2042,0x1020c1cf4b1cfa1c,0xed4bbf3d8bf88bf0,0xe71f19fdbf0c9d2,0x52614d1cf2102c9d,0xf1cf14e1cf212dbf,0x222cf12cf1202cf,0xbf7bbf50121debf7,0x432cf710b986bfac,0x2cf1252cf42cf107,0xbbf501082cf72cf6,0xcf101501010bcbf8,0xf5bf51015a2cf92,0xcbf9bbf501520205,0xbf5010105105010c,0x2107010b9dcbfab,0xd00e10e00e94af17,0xff08fae5f2d4f0b0,0xf02102029d5b4589,0xd10ea4afca12d2c,0xcff08fe2cf2d4f0c,0x71f10d2cf19ebff2,0xdbe5f3d4f2743f0f,0xfe1d242a24689f98,0x903cf010160194a,0x3cfe8d20813cf101,0xa23cff9210133cf2,0x4f843f6081f16010,0x4af53cf98d43cf3d,0xcf10163cf604ebfa,0x2d00e1033cfe8d73,0xb38d410e00eb4af1,0xe5f4d4f0ca83cf16,0x3cfaebf789f018fc,0xfc4af22d10e93cf8,0xf018fb3cfa3cf4d4,0xdc3cf43bebf0193c,0x3cf0104118f1a371,0xdf54f10a3f9e3cfd,0xd3943f0181f16060,0x8f118fee5fde5f16,0x5ebfb4af1919f21,0xf3cfe3cfd3cf1016,0xd6014cf156d304cf,0x61218f34cf24cf16,0x64f56d04cff3cf,0xfc4afa43f6281f16,0x8f3f5f5d4f0106eb,0x1018009101889f31,0xcf54cf44cf92d82d,0x8ed6cd4cd074cf64,0xcfd3cf1e8d205afd,0xf7d4f013af84cff3,0x9d5b402e9dd9d518,0xe9dd9d03ad3ad102,0x2cf2bed0a90a9a2d,0x4cfe3cf93cf83cfd,0xf10c4cfb4cfa4cf0,0x18f8d4f2b43f0381,0x12d4cf0126024246,0xf005cff4cf10e4cf,0x38d4f2af25cf115c,0xcf23cf05ca3ad06b,0x718f9d4f0156d333,0xdaca1460d3ad7ebf,0xf7082d1b902014cf,0xf35cf1040a89f9f5,0xaf5f701b9101045c,0xdc1d0090806b89f,0xf4098040482db2de,0x1819135afc89fbf5,109082269135]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_7 : List (List Nat) := aB s10_W 65 [0x1a7d340621304cd5,0xe134062134051e62,0x15d62134018e6208,0x134015da96991340,0x15d49726134015d7,0x79913405c621340,0x1340ca79921f1d34,0x497992613407992,0x66a9913406992134,0x331d40799134011d,0x3d721331d4069921,0x134073d699213407,0x340c96991da34062,0xb3e62128e3406991,0x521356d05c621340,0x13f4d05c621356d0,0xd3405c7213f4d052,0x5c721d1d340621d1,0x1348d40621348d40,0x13406291d3405c62,0x5c6291d3405291d,0x521f0d34062f0d34,0x6992134062f0d340,0x1d3405c71340dc5c,0x5c621340ca5c721f,0x71340a95c61342c0,0x340495c72613405c,0xb2d621c8d340621,0x8d6288d134062134,0x7261340dc7213409,0x1340dc621340dc49,0x1d4061340dcc966a,0x406213406fe62134,0x30d621c340521c13,0x406234030d521340,0x21f1d37c062cd213,0x2137c062137c04a6,41864250029069]
theorem s10_l_7_7 : ae true s10_T 7 s10_d_7_7 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 1425 [0xafd89fcf5f409810,0x21985cf75cf10145,0x242424c43f6581f1,0x5cf19155afd920c9,0x21a5cf1916161269,0x2119d5cfc5cfb5cf,0x419106cff5cfe5cf,0xf316cf26164d9c92,0x43f6681f1219126c,0xf21319165af2424d,0x5f46119146cf336c,0x6cf10e9141e89fef,0x6cf14e926cfe5cf5,0xf89fff5f4076cf6,0xcf4095cf486cf104,0xcf20606126a6cf96,0xa5cf1810610707b6,0x1216099f006f01d6,0x6cfb5cf275cf55cf,0x1e5cf286cf56cf13,0xd6cf5152162c6cf5,0x5f6cf426cfe6cf51,0x5cf85cf65cf10512,0xcf3a6146cf3d5cfc,0x817cf007cf4021b6,0x101027cf14010404,0xcf10137cf0120320,0x57cf010119101447,0xcf03100901010101,0xaf818fbd4fb81f67,0x277cf7cd436af85,0xcf24ad97cf87cf01,0x4add7cf02c7cf0b7,0x208cff7cf019e7cf,0xad01fd28cf418cf0,0x8cf48cf031938cf4,0x18fcd4fc81f68cf5,0x378cf4ad06b6cf9,0xd81fa8cf98cf88cf,0xd019b8cf0401902,0xc8cf19701019419f,0xb5af2e43f0e81f10,0x20606126debf66af,0x7078fd0d8cf778cf,0x30707042d7197070,0x4719743f43f0f81f,0x269f3206f106f713,0xf0313013070c5af7,85648447881674380,0xcf31d8cf7f0de74f,0x8cf03088cfc7cfb7,0x719cf009cfd8cf7b,0x70d0d7019729cf0,0x39cf042121924207,0x959cf0128149cf,0x12018cf279cf69cf,0x53f0091ffa0f2170,0x70d5af199f306f20,0x98cfd7cf2067cf20,0x6f7191f0707a8cf,0xe5af89cf040299f9,0xcfa9cf99cf0676af,0xf291f72db9cf0409,0x6399fa18fa06fdd4,0x499fb06f70119cf0,0x908f5af040190190,0xcf0604d9cfc9cf00,0x6f7391f72d18cf48,0x90406af0599fc0,0x1acf0acff9cfe9cf,0x699fd06f40980404,0xacf2acf18101a6af,0xf5acf4acf0804103,0x980904047acf6ac,0x606b6af799fe06f4,0xf02609acf8acf609,0xaacf0e0d24acfe9c,0xb0f020207cfbacf,0x242424153f02691f,0x7cf020c6afd921c9,0x120dacf20cacf290,0x20bcffacf01eacf0,0xcf2bcf2020291bcf,0xf0202902904bcf3b,0xcf020c1d25acff9c,0x791f302026bcf5b,0x2424d924c924253f,0x313012079020d6af,0x201308bcf37bcf20,0xf0acf04020303201,0x482d5bcfaacf6ac,0x899f016f4891f04,0xbcf9bcf01e9041ad,0x91f1b0f8bcf2bcfa,0x999f116f4353f049,0xbcfbbcf0b90401ad,0x40b90b9ebcfdbcfc,0xbcfbacf7acf1acf0,0xf401040417cfb2d6,0xf01904e90a99f216,0xcffbcf10417aff6a,0xcf3ccf2ccf1ccf0c,0x6f4453f0a91f104c,0xcf17aff6afb99f31,0x1016ccf617cf015c,0xaccf9ccf8ccf7ccf,0x1d43c060cccfbccf,0xd0d01906019020d8,0x1cacf4a6cf19442d,0xcf21204190106ccf,0xf1eccf21020901dc,0xf101910121020bbc,0xf03dacf009010fcc,0x1191020dcf101cbc,0xffacf08011dcf010,0x516f72b0f2dcf7cc,0xccf0bcf06080c99f,0x616f01d3b0f3dcf8,0xf2acf021dcf0d99f,0x23ccf9bcf02028ac,0x7af0204dcf202bcf,0x19020205dcf2022,0xcf08bcf57dcf6dcf,0xabcf031bcf9acf3a,0xf0202fd8dcf24ccf,0x1f1202dccf03af91,0xe99f816f2553f60a,0x19157af32d242024,0xdcf9dcf216161216,0xdcfcdcf2119bdcfa,0x1dfdcf43191edcfd,0xf0ecf6164b18f039,0x63ecf1912ecf31ec,0xf916f3653f61a1f1,0x67af1559fb18fa16,0xcf4ecf131319eebf,0xcf3ecf1916ecf35e,0xc18fd16ffd4f617e,0x8109141077aff99f,0x1192ecfcdcf8ecf1,0x4f0aecf9ecf1492d,0xaf0a9fd18fe16f0e,0xecf19dcf21becf87,0xcecf51cdcf55ecf4,0xcf5415e18f1e4f61,0xf51eecf5205162de,0xf512ecf0fcf51fec,0xdcf1012fcf5141fc,0xf8ecf16ecf3bdcfa,0xdccff18f2e4f6bec,0xf190104fcf3fcf15,0x3f02a1f105fcf3ec,0x120240420c7af275,94521990176493344,0x67ecf106fcf14101,0x1a9f028f126f3e4f,0xf3d5e4f4e4f14d09,0x7af6009fff8f228f,0xf09814d09601fbfe,0x8ec0f9fcf8fcf7fc,0xfcf6394228fc9f3d,0xf60cfcfbfcf18afa,0x940981460efcfdfc,0xa9f404606ffcf48c,0xf60700df2009602,0x9f328f426f6e4f6b,0x418af2fbff7af3a,0xf930df5ad00910df,0xf7b0f0940df01901,0x64a9f428f526f7e4,0x10df096060df50df,0xdf606a95ad070df,0x18f904a0df90df8,0x5a9f528f626f8e4f,0xc0dfb0df3fbf08af,0xf0dfb0dfe0dfd0df,0x8f726f9e4f8b0f09,0xf601096016a9f62,0x9f728f826fae4f9b,0x7fcf09606060607a,0x9310148af201df82,0x86013200911df80,0x6f38fcf31df21df6,0x1df10df010828f92,0x60928fa26f39fcf4,0xb0f02dfcf670df01,0x1df68afa28fbe4fc,0x5ad0161dfbdd8cd5,0x71df41df0201b0df,6488840]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_8 : List (List Nat) := aB s10_W 64 [0x4001e621347c0497,0x34072134005d6213,0x1f1d340497261f1d,0xf976a21f1d34072,0x21bad340621f1d34,0x34040e6213409cd6,0x76e62134c6d0621,0x4062a3e134062134,0x611e2134062138e3,0x340a3d72130caa3d,0x621340a3d497261,0x62134024e621349b,0x1357d406247d1340,0xd13405c0d2134062,0xaa0ca61302d405c0,0xca72130caa96213,0x721340ca49726134,0x40caf976a21340ca,0x47e62133c406213,0x5d6215cd34062134,0x6fdd213406213409,0x3aa052d627b13aa0,0xa049726134aa0721,0x621340a82f62134a,0x7b130a9621340a6d,0x7b3406267b134072,0x4c627b134049726,0xf621358e40627b34,0x12d1340521340b82,0x340a1d521340a1d6,0xc82f621340cd061,0x621d82f34062134,0xf3e213406213fee4,0x21300c621304a0c6,0x90c72613400c740d,0xe621342b06213404,0x2161e34062134057]
theorem s10_l_7_8 : ae true s10_T 7 s10_d_7_8 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 1262 [0x83183091df81df3,0x28f30300dfefcf03,0x480303c0df30df0b,0x41a1dfd94094090,0x1b1df218d26f4814,0xd92809c4d81c1df2,0xe1dfd1df21420209,0xc4d81f1df021b8af,0xcf188afc28fe26f2,0x102df2101df81227,0x210921202112df2,0x16109232df22df12,0x3252df342df1212,0xfb1dfd28f3f92f12,0x912101090102102d,0x63262df01009201,85001173738255105,0x9ff28f036fde4f01,0x10915fbf0472df8a,0x100ab8af1422df0a,0x38f136fee4f0a2f,0x101032df6fbf9a9f,0x38f236ffe4f01610,0x224d0910101aa9f1,0xd8afc8af238f336f,0x2098124d36068fbf,0xf2f8af30d9282124,0x632092df0960682d,0xa2dfd94840981460,0x9e8af436f404606,0xf536f3eb0f606320,0x1b2df04f8af0338,0xdf0438f636f3010a,0xb0fd2df0a08104c2,0x2df606538f736f3f,0xf0911df80936060e,0x2df8e2df0910192d,0x6013210129af280f,0x8201d2dfb2df0202,0xf310620208202020,0x38f303030303203d,0x4d2f4f1f4fd4d806,0xaf1c09fb09f838f9,0xcfcfbfbfbf49af39,0x542f09d4d80dcf47,0x3df1494838fc994d,0x3df33df23df89af1,0x63dff2df8153df04,0x3df93df83df173df,0x409c9409048b3dfa,0xfba9f4814041c3df,0xe3df21d3df21859a,0x38fb36f3f4f2a2f1,0x81489af69afca9f9,0x404df016f9f3df1,0xda9fa38fc36f4f4f,0x4f014df109f979af,0x1ea9fb38fd36f5f,0x6f4f3a2f81010101,0x9af1fa9fc38fe36f,0x4df24df1810dfbfb,0x6f7f4f194a2f8103,0xfc9af10b9fd38ff3,0x4df11944df819efb,0xf44df1063df64df5,0xfe38f046f8f4f74d,0x3df10910984df1b9,0x38f146f9f4f19107,0xdf94df1dcf12b9ff,0x24df16a91a910283,0x48faf4f5a2f54df,0xdfcdd9cda4dfe9af,0x313109c4dfa912b4,0xdf30093e4dfd4df1,0x93df13093105dff4,0xdf14dff3df13d3df,0x1148f36a2f64df34,0x4f01619102a3df13,0x25df015df1248fbf,0x910101090194df01,0x1090145df35df060,79113039352422192,0xef4f34d0910348f3,0x5b9f648f366fff4f,0xd16000cf04d16b9f,0x5df55df74df09834,0x66f95df85df75df6,0xb9fc5dfb5dfa5df5,0xf101400cfe904d04,0xf40981460e5dfd5d,0xf404601e906dff5d,78495372214802361,0x748f005f22c0f096,0xaaf26df24566f24,0xf2084df84df09601,0x10a36dff9210136d,0xb9f356df46df4310,0x3f976df009466df4,0x105f33c0f096010a,0xaaf1948f848f466f,0x1376df0096010cf1,0xfa48f866f205f610,0xf55df101091608b9,0x9b9fb48f966f305,0xa6df1096df186df,0xc48fa66f405f65df,0xf505f012d5dfab9f,0xddacdb6df4aafd48,0xdf0a9076df2c6dfd,0x6ad6ad101e6dfd6,0xdf17df3fd07dffbd,0xdfe5df6ad137df27,0xf20cfe48f605f016,0xdf009086ad10336d,0xdf0090104857df47,0x76f705f0877df67,0xdf0187dfbb9f058f,0x9f158f176f805f97,79112174423794123,0xb7df0105358f905f,0x5010310a90c7df5,0x2fa90e7dfd7df101,0xf258f276fa05f37a,0xdf5f7df87dfa9458,0xdfa7df18dfa96008,0x8df5a9095ad60128,0x50168df58df48df3,0x3010558f301010a9,0x301a988df78df030,0x8df08101658f376f,0x9010758f476f3049,0x80104a8df28df00,0xf676fb05f8a2f802,0x30cf8aaf0db9f858,0xdfd7df01996df819,0x5f6101010101978,76202724302485244,0x5f9a2f810101016,0xaf0fb9fa58f876fd,0x88dfe7df0840cf9a,0xfc58f976ff05f091,0x14c8dfb8df1810c9,0x404e8dfd8df10918,0xf10910f8df142091,0x1d58fa76f31409d,0x9fe58fc76f015f01,0x10186df60606061c,0xf58fd76f115f19df,0x6f215fa6df102c9f,0x1010163c9f068fe7,0x68f315f01010a910,0x51039df529df051,0xf510101010101015,0x415f0150159df49d,0x615fe4d80505268f,0x668f568f386f286f,0xd86060cfb4d16c9f,0x89df79df69df09e4,0xb9dfa9df99df686f,0x1460cfe9b4d05c9f,0x1c9df19df821df60,0xadff9dfe9dfd9df,0x2adf1adf40904860,0x8601486f48601e9,0x5f2ba2f86013adf2,0xdf24686f24768f71,0xdf831df601caaf4a,74942240372498481,1]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_9 : List (List Nat) := aB s10_W 61 [0xe213406213433d06,0x404a72132c04a630,0xa497263404a62613,0x623404a4c6213404,0x134073e621390d40,0x4022d62178d34062,0x69d6259d13406213,0x97261342c0721340,0xa1342c0621342c04,0xe82f61342c0c966,0x407213401ed62134,0xd2134049740d2613,0xf82f62130fe40640,0xd62167d340621340,0x213449d0621340fa,0x2f340621340092f6,0x40621368e4062119,0x721c4d3406207d13,0x34049a97261340a9,0x1da966a1340a9621,0x961da340a9613401,0x21341fe061340c9a,0x2f340621340292f6,0x40621342fe062139,0x7213414e06204e13,0x52d49726134052d,0x62151d3ab4072134,0xab4079d72151d340,0x4972134079d6213,0x621ab40496213ab4,0x23ab404c62134049,0xed213406213404c6,0x3ab407213403fe60,0xab406263ab406261,0x6c62613406c7261,8500]
theorem s10_l_7_9 : ae true s10_T 7 s10_d_7_9 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 1180 [0xf37adf6adf5adf43,0x86f815f3ca2f85c9,0xcfdaaf1968f868f5,0xf99adf8adf086070,0xf0860109f0df00a3,0x610aadf139adf8ad,0x7c9fa68f986f915f,0xdfc9df1010816010,0x8fa86fa15fbadf97,0x1dadfcadf08c9fb6,0xeadf18adf202d9df,0xbafd68fb15f037df,0xfeddbcdfadf80cf0,0xdfa90130310a90bd,0xf3da2f1bdf9adfe9,0xfe68fc68fb86fc15,0x15bdf4bdf3bdf2bd,0xa9096bdfa941df60,0x8bdf07bdf101dadf,0x10abdf9bdfe6df31,86604131228231939,0xdf1a9009030f68f3,0x78fc86f30aadf0a,0x96ff86f744d0910,0xacaf9cafbc9f278f,0x44d092dcf191a0cf,0xdfbbdf719badf098,0x9febdfdbdf396fcb,0xcdf7ecaffbdf0ac,0x2cdf1cdf12dcf191,0x4098144cdf3cdf19,0x41917cdf6cdf5cdf,0xf20096bcaf196f40,0xe15f28c0f09198cd,0x9cdf24396f24378f,0xfacdf2009601ccaf,0xfdcdf2019ccdfbcd,0xddf43191fcdfecd,0x942ddfac9f31ddf,0x915ddf34ddf3ddf0,0xf15f39c0f096ddf1,0xcaf1578f478f296f,0x319cadf0960b0cfd,0xf1919ddf8ddf7ddf,0x96f025f01addf6dd,0xcafc0cfcc9f678f6,0xdfdcdfbddf00904e,0xfdddf14cddf0195d,0x778f796f125f0edd,0x1cdffddfd0cfdc9f,0xf5705878f225f012,0xdf7ddf0acdf200ed,0xdcdf5fddfbddf8d,94665592660946421,0x5ddf3edf5072edf5,0x5f68cdf2cdf10501,0x3ccdfbcdf0978f32,0xc0f3cdf010509ddf,0xc9fa78f896f425fb,0xf5edf016ddf4edfe,0x96f525f014cdf6ed,0x968addffc9fb78fa,0x9606488edf7edf60,0x625f68aedf9edf60,0x61680d9fd78fb96f,0xbedf2dafe78f725f,0xa9160cedffddccd,0xdedf360601360631,0x78f301606310eedf,0xfdffedf63631606f,0x8fc96f3641fdf680,0x68606842fdf60608,0x8f0a6f825f016862,0x4daf043fdf1d9f18,0x6fedf5fdf4fdf08,0xf1a6f925f0160606,0x10fdf5daf2d9f288,0x9f488f2a6fb25f09,0xfdf6fdf183dcf13d,0x918148fdf109187,0x2091404afdf9fdf1,0x910109109bfdf14,0x588f3a6f314cfdf1,0x6fc25f0dfdf18101,0x16daf4d9f688f5a,0xa6fd25f01801efdf,0xf04ffdf5d9f788f6,0xf10ef00ef00917da,0xefefdf12010120e,0xaf888fe25f610102,0x40ef0eddcd30ef8d,0x7ad107ad10a7df10,0xf0cd101010101010,0x7ad1070ef4fd60e,0x7ad10988ff25f61,0xdc0f08dfdf8fdf06,0x6d9fa88f7a6f035f,0xef1610194df80ef,0x8f8a6f135f610189,0x6f235f01017d9fb8,0xefa0ef8d9fc88fda,0xefc0ef081bdafb0,0x5f0f0efe0ef1018d,0x819d9fd88fea6f33,0xef0090ad9ffa6f70,0xf21ef0090811ef01,0x141ef0420804831e,0x8f0b6f3080451ef0,0xf2b6f435f61010e8,0x1ef101810bd9ff88,0x98f3b6f535f0146,72763409400057247,0x8f635f0101010101,0x510a991ef570519,0x5017a1ef3101015,0x130298f301030301,0xf0420ec1ef0320e0,0x1f10e1ef4aaa3d1e,0xf735f953f853f63d,0x9f719f598f18d835,0x1010160f0cf28d81,0xefc918d70d91bf10,0xef02ef14598f1af1,0x928d10d1efc1ef12,0x51d20e01014f0cfe,0x22ef0320e014aaa3,0xc9409048140232ef,0xf4a53f04601e980d,0x2ef42ef212601dd9,0x2ef52ef310132ef2,0xd322efc1ef0c2d16,0xef39b03d2d0b8d78,0xef09b1800ab2efa2,0x40e1a371d30e4332,0x4c1601f9e2d50104,0x1506a5a9a11d3fb0,0x1810d2d1e2d50360,0x2dd2d02d1ef0c2d,0x35f0d2dda120f914,0x101ed9f798f9b6fa,0xd30f2d14f2ef1010,0x35f0202ef019edec,0xeaffd9f998fbb6fb,0x3ef1edfcd13ef020,0x9b0343ef33ef0512,0x1efb53f05d1f1013,0xa9102bed3212efe,0xb363ef1253ef03a9,0x93ef83ef73efe2d9,0xc3ef0b3ef101a3ef,0xe3ef5d3ef42ef01,0xef1209b04eff3ef1,0x6d5208a224ef0214,0x5a8f210e1d2ca020,0xf7df2434ef2deaf5,0x64ef54ef44ef2bdf,0x94ef84efd3ef74ef,0x14c4efb4ef2a4ef7,0xd90dd9a1d409048,0xf2eafeb6f414040a,0xb7dfb6dfa4df251d,0xefbedf7fadf29df,0xd4ef2794ef213ef3,65749798647]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_10 : List (List Nat) := aB s10_W 71 [0x34053d728b613407,0x796261340797261,0xb06261345b072134,0x34072135b0526135,0x613400a0f728fe61,0x1306b62613406b72,0x134049721306b526,0x3404c72634049626,0x1d407261404c6261,0x66a261340726132,0x6261340f976a2614,0x6134011d726140f9,0x613407261da34072,0x60d7261340c971b2,0x6260b13407261340,0x70b1340560b1340,0x3e213406c3e26134,0x3402a62613402a7c,0x3402a5213402a661,0xdbd72613401a0f71,0x1346904972134049,0x4049fa7213469062,0xd62134050d497213,0x3404931e72134050,0xdd72138ed4049721,0x441e04972134049e,0x13406213ab406213,0x497213404988e726,0x4d21340674d21340,0x4bd621340494bd77,0x2cad134049721340,0x4c496213404c497,0x49721404c496234,0xa2134049721321d4,0x49f976a21404966,0x497214049f962134,0xda3404972134011d,0x9c971b2134049721,0x134060d497213404,0x8d062134d8d04c72,0x213403bd4c72134d,8912911318]
theorem s10_l_7_10 : ae true s10_T 7 s10_d_7_10 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 1877 [0x5ef3bdf56dd34ef2,0xf2035ef25ef15ef0,0x5aeaf2555ef2145e,0xef75ef65ef544c6f,0xef02a5ef1295ef85,0xef2aca7f50bbf2b5,0xdf5e5ef242d5efc5,0xef16ef06eff5ef4b,0x246ef36ef525226,0x8ae8d2bd1f12c53f,0x7a8f201427b52ca0,0x8dfe5ef6dd2eeaf5,0x6ef66ef56ef5bdf0,0x6ef96efe3ef86ef7,0x6efd6efc6efb6efa,0x9007eff6ef2a6dde,0x9202827ef17ef120,0x45f2022d12d53cfd,0x11a37effc2029d48,0xe0f21257ef0247ef,0x45f163f0b2f6d1f7,0xa8fa98f6a8ffb6f8,0x29d01cf4eaf3eaf8,0xb4df61dfdecf77cf,0xbdf39dfc7dfc6df,0x91ef40efcedf0edf,0x77ef67efa6ef23ef,0xb7efa7ef97ef87ef,0xf945f028e0f0c7ef,0xf05ef44effeaf9a8,0xa95ad01256eff5e,0xf26bdf18df0c4df2,0xef08ef60e50e6d7e,0x53f0228ef18ef008,0xfaf5aa8fa45f2c,0x6ef15ef54ef2d4cf,0x8ef0c4df26066ef0,0x870e60e50e6bdf3,0x68ef50658ef553ef,0xef088ef678ef58ef,0x35fb8ef096a8ef98,0xaf60e9fb98f0c6fd,0xef80e6096011cf5e,0x270e1d7ef2126068,0x8efd8ef51032df50,0xb2df5180e02f8efe,0x9ef20219ef09ef01,0x1021239ef1065052,0x45f1b2f1216a91a9,0x5ef64ef1fafba8fb,0x91271df76ef16ef2,0x129ef560e50ea91a,0x69ef59ef49ef1313,0x171df212bd1f79ef,0x980e60e50e1a91a9,0x2faf5ca8fc45f210,0xef35ef74ef2e4cf1,0x563ef187cf86ef26,0xefa9ef99ef2189ef,0x1d9ef89efc9ef5b9,0xaef0aeff9ef5e9ef,0xfe35f3aef812aef1,0x6eaf11e9fc98f1c6,0xf70e5dcf97cf21cf,0x6aef55aef4aefc9e,0x8d36d15d64d56102,0xada6ef94ef3ad52c,0x3c9ef5168ef5036,0xf9aef8aef5ab029b,0xa93a9327bbaefaae,0xd3258f90a5c2d9b3,0xdd8d246d25df4d74,0xef3258ef08ef354a,0xd23abd2d27ad3589,0x2faefeaef59ad38a,0x1d2d2ab02102c2d1,0x1022ad018f90bef0,0xf145f521bef610ab,0x10501667ef571f98,0xaef2022bef515205,0xbef0202028ad0204,72499604425588467,0xefeecf027fafed1f,0xaad6bef8ad99ef5b,0xd1f0101028bef019,0xe9f0a8f2c6f245ff,0xf2ed1ddd4ef8faf2,0x9ad035aefa9ef77e,0x1abef0199bef0302,0xef584ef9faf0e1f0,0x19bbef9adb9ef096,0xbef10dbefcbef120,0x5216203d510fbefe,0xda8fd45f011cef51,0x704cef523cef2cef,0x16cef5cef6087ef5,97054955713244418,0xa8fe45f01019cef5,0x160297ef5e4ef05e,0x10151015bcefacef,0xf01ccef505020510,0xef5f4ef05fa8ff45,0x10102015015160a7,0xb8f055f010101010,94664701991284816,0xdcef151b8f155f61,0x5162e7cfb6ef5712,0xbef6bef5210aad12,0x1690eecef50bbef9,0x8f255f2463f61e1f,0xdeff4cf1afaf52b,0xf36ef65efa4ef212,0xf67bdf38df126c6e,0xefd9ef16188ef78e,0xdef21eaef5b3efe9,0xf8aef51bbef9bef1,0x1f1613da0e90eeae,0xf6c6f345f563f62e,0xfbfafbeaf3e9f1a8,0xb0e16161905cf31c,0xef0f9ef202198aef,0xef4bef51026def5d,0xf04025bda0e010ec,0x20513d01080097de,0x8f355f4e1f015150,0x50d6ef5b4ef053b,0x5090e5050501aef5,0xe90e502020508def,0x3f05e1fbe0f219b0,0xcfaf54b8f455f266,0xef75efc4ef215cf0,0x8df0d4df20e6ef46,0xef2a8ef98ef8bdf4,0xf0aef59ef49ef0d8,0xef50faef5c3ef2ae,0x3d049def0faef9a,0x8f7c6f445f6e1f01,0xeffecfd6cf4e9f2a,0xefbdefadef1cef2b,0x2f7e1fce0f2befcd,0x8f8c6f545f763f53,0xdf41cfceaf5e9f3a,0xf129aefa0ee4df42,0xe10ebef50edefdde,0xe1a8def5152162b0,0x59cbf0eeffdef340,0x3eef2eef1eef714f,0x533ab63f35344eef,0xeeedded4eef3eef,0x7eef6eef4c0e40ec,0x52efa2ef9eef8eef,0xaeefbaef6aefaaef,0xe1f3deefceefbeef,0xc8fd55fc55fc63f8,0xf9a56d3eeef01052,0xa2ef601506a5a2c8,0x1fef0feffeefaaef,0x540feed1aded2fef,0x5b2f732f9e1fde0f,0x655fe55f555fd63f,0xfc39f3c8f7b8f48d,0xfefafdfaf23afd39,0xcff6cf38d61cf51c,0xef3fef1fcf8dcf28,0xc3cf06fef5fef14f,0xfc948dc0db0d24cf,0x3af17fef43c8f7b8,0x8dd1d917f2a8fef2,0xefbfef0afef9fef3,0xf03df52df81df1cf,0xf49df58df07dff4d,0xf60efdedf2edf9bd,0xebaef6aef52efa1e,0xffffefefefdfef30,0xff30ff20ff10ff00,0x30e34360ff50ff40,0xfeedded739f520bf,0xe63f37b5380ff70f,0xe471dc0e30e54c8f,0xf90ff80ff70ff3c0,0xfb2efc0ffb0ffa0f,0xf03e0ffd0ff7262e,0x1ff011ff01ff1f0f,0x15036a5a3a9a03a2,0x55f33af63fae1f10,0xff31ff2b2ef533af,0xc94090481451ff41,0xf6e9f414040ac50d,0x17df05df291dfffa,0xedf7abdf59df68df,0xf2740e262ef70efe,0xff3181ff71ff761f,0x6eef30df51a1ff91,0xc8f3035b1ff090ff,0xb1ffa0ff7eef3055,0xfc1ff6b2f1a91301,0xff3031316c8f3d1f,0x2fff3df50f1ffe1,0xff31b0ff8eef12ff,0x57c8f37b2f1a9122,0x2ff301c0ff9eef31,0x30308c8f3030302,0xd0a04aaa30451d01,0x2d5bc8a2eb05c1c2,0x60e1d242a242ca0a,0x1010980e0a90a912,0xa501e2d5c2d0870e,0x3da0e0191b0ee2d0,0xff5042ff32ff3011,0x36162ff537aeef52,0xf50d0ffbeef59c8f,0x8f065f0de1f1062f,0x1f050305050505ac,0x9f8b8fdc6f755fee,0x82ff72ff042fcf7e,0xfa2ff92ff3101f2d,0xeefd2ff51c2ffb2f,0xf303e2ff503e0ffc,74599686178016200,0xdeef50aed0dd36bd,0x165f61e2ff510517,0x38cf13ff03ffcc8f,0xbad1301533ff23ff,0xf243ef63ff53ff13,0x3ff73ff0205fddfe,0xab8ffc6f855f0158,0xffab020210bf8e9f,0xf3a3efb3ffa3ff93,0x1061326fdefeffee,0xf00f1f10e2dab202,0xefc3ff1013602073,0xffab131ff0fef504,0x50f2d317ffef30d3,0xf3f3ffe3ff6182ff,0x13104ff52ff50bb8,0x1f1f10207fd00ff2,0xe9fcb8f0d6f955f0,0xd0224ff14ff3fcf9,0x41ff1fef501038a,0x4ff4fcf2f1f068ad,0xf054ff44ff311933,0x61ff10ff364ffd2f,0xdb8f1d6f30319030,0x74ff019bad039ad0,0x3ff9ad051ff2fef3,0x4ff51220ff53f1f5,0x10b4ffa4ff194ff8,0x31278cfeb8fa55f6,72564397233606645,0xd4ffc4ffdc8f265f,0xf05ff105f4ffe4ff,0xbad5335ff25ff15f,73472802741548289,0xff1015ec8f365f01,0x9cef5101555ff45,0x81ff50ff5050505,0x105fc8f465f01015,0x1050760ff5101015,0xd8f565f010101010,0xda02021204205050,0x173f05f1f4f1f102,81237424552990450,0x9d0d9f1d2a242016,0x173ff21260142e90,75416740036792848,0x90481402021da02,0xff0460d1e9d9b1d4,0xd6f46f1f14191465,0xf83ff0bef2126013,1056063]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_11 : List (List Nat) := aB s10_W 66 [0x40492f61cd213406,0xd3e62162d3406213,0x40621340f9621340,0x6213401bd620bd13,0x1d40c966a1321d40,0xd66a21340d4d7132,0x2134054d721340d4,0x40f962134054d66a,0xad62139d34066a13,0x2134cc0f97213409,0x4089df972134cc06,0x34062134089d6213,0x62177d3406258d1,0x134011df966a2134,0x40c9f961da340f96,0x3ed6213466d0613,0x5d05213b5d052134,0x40629ed134062136,0x452ac13406213aed,0xd521340e2d62ac13,0xd5244d13052134e2,0x52bc13406213023,0xd52134061d62bc14,0x621340c96214061,0x1340592f61b1da34,0x13fc062134009d62,0x30a2d6213fc051b2,0xe4062130a2d51b21,0x621340692f62134f,0x4a4d0c971b1340c9,0xec972134a4d06213,0x21340a8e621340a8,0xd340621d2d340c97,0x6213d3d40c9721d2,0x1b213406213d3d40,0x492e06134060dc96,0x40621340792f6213,2203363]
theorem s10_l_7_11 : ae true s10_T 7 s10_d_7_11 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 1359 [0x9f2d8f5d6f765f61,0x3d1475ff101010ae,0x8f1f7f1f17010200,0x59f58d865f7273f6,0xf7a3bf93bf1459f3,0xd7161616167181c,0xef147085ffc958dd,0x5ff195ff19e3ff1b,0x5ff191b5ff7e3bfa,0xffe0dc940904814c,0xbe9f49f1f14191d5,0xd019f3ff2126b3bf,0x1907aba36c010491,0xf3d8fbd6f965f610,0x10914e3bfc3bfce9,0x5ff11910f952ff18,0xd6fa65f0f2df914e,0x4ffd3bfde9f4d8fc,0x5ff19373f6bf1f10,0xf19030192004bf29,0xf1010132006fff5f,0xdd6fb65fc5ff616f,0x26ff0210ee9f5d8f,0x20202032d2190202,0xd941940904814020,0xd6f414f0d04036ff,0xef4edf015df2040e,0x734ff14ff5bef280,0x202420190202070,0x19d92046ff120202,0xbf66ff56ff204212,0xf1ffe0f212079074,0xf6d8ffd6f2473f0c,0x2025df207902024b,0x1976ff0207924ff,0xd65f010190284d08,0x86fffe9f7d8f1e6f,0xf0a119019134bf04,0x2f010a74bf0403be,0x9f8d8f2e6fe65f00,0xd0ed0e4bef44bf0f,0x303102f76ff02904,0x2f1f0fa6ff07aba,0x75ff65f573fa32f2,0x169f069fbd8f68d0,0xff029029c1cf84bf,0x8d19fdcf0c6ff1b6,0xfd6ff0294bd8fc96,0x29029f6ffe6ffb4b,0x4ff8bef35df62df0,0xff07ff2976ff0294,0xd0e91dd0e27ff017,0x7aba347ff37ff07,0x409048140203302f,0xf41404057ff419c9,0xbef2045df20401f9,0x2f070774ff54ffa,0xf9fcd8f6e6f175f5,0x9d2ff04b4bf94bf2,0x7e6f275f0113d01f,0xbf0467ff3f9fdd8f,0x7c64ff019019f9a4,0x90101932d0401902,0xffa6ff006ff77ff1,0x101019060628fd07,0x30e4bf2673f0702f,0x5f802f0117ff0320,0xbf4f9fed8fae6f37,0x7ff13d97ff87fff4,0xf475f902fa7ff012,0x2f165f9ffd8fbe6,0xf0e8fce6f2873f6a,0xf1671e1cf25bf15b,0x24209c7ff618b7f,0x265bfd7ff0d942d2,0x984ff2126191e7ff,0xffd9c1d409048141,0xf419418ff108fff7,0x90ef1912635bfde6,0x75f28ff81994ff21,0xbf16f9f1e8fee6f6,0xffcbef1819f1cf45,0x6f775f38ff0919a4,0xf55bf17f9f2e8ffe,0xb4ffdbef1096002c,0x3e8f1f6f875f6119,0xef1465bf12cf8f9f,0x75f0448ff00a10eb,0x2cf9f9f4e8f2f6f9,0x2f10fbef0a03d12,0xf7b73fa73f0d02fc,0xf6e8f837f737fb75,0xf70adf9d0df9fcf9,0x58ff10101019132c,0x4ff2cef10968ff08,0xfff37f88ff78ff7c,0x9f9d10a8ffbf9f98,0xb8ff1010101947e,0x8ffd4ff3cef1c8ff,0xd1009fff8ffe8ffd,0x409048141932cf0a,0x9482d1e929ff19ff,0x7f4c73f04e02f141,0x4116bf85bfef9f93,0xa0ef1912089cf19,0xff039ff1019e4ff2,0xf85bf69ff59ff449,0x1089cf195ccf116b,0x4ff4cef1b0ef1910,0xf7e8fa37fc75f19f,0x9ff842cf95bf0ff9,0x106105ff5cef0197,0xfb37fd75f89ff098,0x52cfa5bf100af8e8,0x2f101915ff6cef10,0xc37fe75f2d73f001,0x26bfb5bf10af9e8f,0xff24f37f24235cf0,0x1010101099cf1999,0xf25ffaad20c0ef19,0x2097ff87ff19135f,0x87ff190a25ff1f9,0xbfc5bfe73f6112f1,0xffa9ff45cf62cf36,0xa9cf19d9ffc9ffb9,0xffaad1d0ef191010,0xffe9ff4397ff1935,0xf01040affbf9f3f9,0x12f101910a3f97ce,0xfd37ff75f3f73f02,0x120afbe8fae8fe37,0xcef1016072cfd5bf,0x1aff191bad38cef7,0xf6104aff3aff2aff,0x3f6312f160bad8ce,0x492d1082cfe5bf08,0xdc52d21d0f2d03d1,0xf347f185f010140d,0x5aff106bf30afce8,0xf7aff1091816aff0,0x9aff1810910148af,0xe8f447f385f6aaff,0x47f485fbaff40afe,0xf10181050affe8f5,0x47f585fdaff09caf,0xcf66bf160af0f8f6,0x45ffacef1091092,0x85f0910caff5aff1,0x10170af1f8f747f6,0xf847f785feaff810,0xa2cf76bf180af2f8,0xaff61055ffbcef10,0xf1013f8f947f314f,0x66d01812610140bf,0x50caff139df8d88d,0xf51bff101b950504,0x283f0512f10102bf,0xc0af7f8fc47fb85f,0xf54bff3bff016015,0xb0af6bff5bffe47,0xb910151016014e95,0xf5015205092d5b90,0x4814010108bff7bf,0x41e9abff9bff4090,0xdf120404146472d0,0xd502051015e0ef5e,0xbbff8f8fc85f01f2,0x612f1010160cbff5,0x249f8fd85f2383f0,0x9cf015dbff24e47f,0x109ebff0126fcf6b,0xf0ef6edf08fbff10,0xaf951a7ff016ff15,0x5113dcdef016ff10,0xcff5015003d5050,0x1010af8fe85f1cff,0xcff43483f0712f10,0x5fb0af34cff3cff2,0x50cf8fbf8fd47ff8,0x1010af9503101601,0x30dcc62d31d61015,73939893545339152,0xafdf8f257f195f61,0xe0af357f7812f0d0,0x908046cff5cff0,0x12f04b2d8cff7cff,447224693589033]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_12 : List (List Nat) := aB s10_W 1 [8920753158]
theorem s10_l_7_12 : ae true s10_T 7 s10_d_7_12 := au (nl := 4015) (nx := s10_x_6) (aC s10_P_7 11 [0x457f304acffa12f0,1109903]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := ((((((((((((s10_d_7_0 ++ s10_d_7_1) ++ s10_d_7_2) ++ s10_d_7_3) ++ s10_d_7_4) ++ s10_d_7_5) ++ s10_d_7_6) ++ s10_d_7_7) ++ s10_d_7_8) ++ s10_d_7_9) ++ s10_d_7_10) ++ s10_d_7_11) ++ s10_d_7_12)
theorem s10_l_7 : ae true s10_T 7 s10_d_7 := (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac (ac s10_l_7_0 s10_l_7_1) s10_l_7_2) s10_l_7_3) s10_l_7_4) s10_l_7_5) s10_l_7_6) s10_l_7_7) s10_l_7_8) s10_l_7_9) s10_l_7_10) s10_l_7_11) s10_l_7_12)
def s10_x_7 := af s10_d_7
theorem s10_n_7 : 822 = s10_d_7.length := by decide +kernel
def s10_P_8 : List (List Nat) := [[0,11,1,8,9,6,5,40,41,163,171,172,225,226,227,228],[380,390,399,400,401,402,531,700,701,703,724,725,726,727,796,835]]
def s10_d_8 : List (List Nat) := aB s10_W 42 [0x21374062134016d6,0x62134084d6213705,0x9621300952134009,0x562183406213403,0xc2d6213402962134,0xb962191340621340,0x5d6213401a621340,0xc699213406213401,0x621340dc6213405,0x621f1d340621347c,0x21340ca621340a3d,0x27b134062134aa06,0x213404a6213400c6,0xd21340621342c06,0x34052d621340a964,0x613406213ab40621,0x13404c6213404962,0x21340621321d4062,0x4011d621340f966a,0x1340621da3406213,0x60d621340c961b2,8500]
theorem s10_l_8 : ae true s10_T 8 s10_d_8 := au (nl := 822) (nx := s10_x_7) (aC s10_P_8 1908 [0xfe10fd10fc10f43,0x220f41120f020ff1,0x505520f420f320f6,0x20f350720f620f54,0xc20fb20fa20f4872,0x30ff20fe20f2d20f,0xf330f230f3130f0,0xf730f630f530f43,0xf1b30fa30f930f83,0x30f2e30fd30f3c30,0xf7240f140f040ff,0xf540f440f340f8c1,0xf940f840f740f640,0xfd40fc40fb40fa40,0x150f050f3f40fe40,0x550f450f350f250f,0x950f850f750f650f,0xd50fc50fb50fa50f,0x160f060ff50fe50f,0xf460f360f34260f,0x31860f760f660f56,0x60fb60fa60f6960f,0xfe60f2326d60f2c,0x270f43170f070ff6,0x670f570f470f370f,0x870f770f960f8741,0x70fb70f5a70f970f,0xf70fe70fd70f450c,0x80f5280f180f080f,0xf4360f8750480f3,0xf880f780f680f58,0xfc80fb80fa80f98,0xf090ff80fe80fd8,0xf490f390f290f19,0xf890f790f690f59,0xfc90fb90fa90f99,0xf0a0ff90fe90fd9,0xf44a0f0962a0f1a,0xa0f367a0f36a0f5a,0xf2919aa0f49a0f8,0xf0b0ffa0fea0f6da,0xf4b0f3b0f2b0f1b0,0x8b0f17b0f6b0f5b0,0xb0f6bb0fab0f9b0f,0xf6fb0f1eb0fdb0fc,0xfb80f770f340fa20,0x919092c0f1c0f0c0,0xc0f5c0f4c0f3c0f2,0xc0f9c0f8c0f7c0f6,0xc0fdc0fcc0fbc0fa,0xd0f1d0f0d0ffc0fe,0xd0f5d0f4d0f3d0f2,0xd0f9d0f8d0f7d0f6,0xd0fdd0fcd0fbd0fa,0x20f320f0e0ffd0fe,0x80f870fa60f440fb,0x9392c0f1c0f0c0fc,0xe0f69da0f5969594,0xe0f8e0f7e0f6e0f5,0xe0fce0fbe0fae0f9,0xf0f0f0ffe0fee0fd,0x4f0f43f0f32f0f41,0xf0f7f0f6f0f5f0f3,0xf0fbf0faf0f9f0f8,0xf0fdf0f494a0f39c,0x1f101f001fff0fe,0x1f501f401f301f2,0x1f901f801f701f6,0x1f1d01fc01fb01fa,0x1f111f011ff01fe0,0x1f511f411f311f21,0x1f811f4711f09661,0x11fb11f36a11f391,0xf6e11f4939d11f4c,0xf221f121f021ff11,0x621f521f1421f321,0xfc20f61821f721f6,0x93909d80f970f540,0x21fb21fa21f921f4,0x31ff21fe21fd21fc,0x31f331f231f131f0,0x31f731f631f531f4,0x31fb31fa31f931f8,0x41ff31fe31fd31fc,0x41f341f241f141f0,0x41f741f641f541f4,0x41fe11f6959941f8,0x4d41fc41f3b41f4a,0xf41fe41f711f2919,0x351f251f151f051f,0x51f1651f551f451f,0x51fa51f951f851f7,0x60f640fd20f420fb,0x9592919e80fa70fb,0x51fb21fa21f921f6,0x61ff51fe51fd51fc,0x61f361f261f161f0,0x61f761f661f561f4,0x61fb61fa61f961f8,0x71ff61fe61fd61fc,0x71f371f271f171f0,0x71f771f671f571f4,0x796b71fa71f971f8,0xf71f3e71f04d71f,0xea0f0181f4081f03,0x481ff11f381f281f,0x881f01781f89581f,0xf80f0740f201981f,0x81fa81fc51f5e0f6,0xf2025089279c81fb,0x20f520f20e81fd81,0x90fb70fc60f840fe,0x51fc21f6e0f3c0f0,0x999c81fb81fa81fd,0x91fc9781fb9c9b9a,0x91f691f591f491f3,0x91fa91f991f891f7,0x91fe91fd91fc91fb,0xf32a1f41a1f0a1ff,0xa1f5a1f34a1f43a1,0xa1f9a1f8a1f7a1f6,0xa1fda1fca1fba1fa,0x1f1b1f0b1ffa1fe,0xb1f3b1f351f2b1f8,0xb1f7b1f6b1f5b1f4,0xb1f9b1fa9d71f998,0xb1fdb1fcb1fbb1fa,0x1f1c1f0c1f1fb1fe,0xc1f7964c1f3c1f2c,0x68c1f37c1f6c1f45,0xf6bc1f4ac1f9c1f3,0xf221fdc1fcc1f3b0,0x10d1fa999fc1fec1,0x4d1f3d1f2d1f1d1f,0x1f17d1f6d1f5d1f6,0xfc70f940ff20f68d,0x99979e51f7e0f190,0xd1fbd1fad1f9d1fa,0xe1ffd1fed1fdd1fc,0xe1f3e1f2e1f1e1f0,0xe1f7e1f6e1f5e1f4,0xe1fbe1fae1f9e1f8,0xf1ffe1fee1fde1fc,0xf1f3f1f2f1f1f1f0,0x9b97f1f6f1f5f1f4,0x1f0403030400d1fc,0x1faf1f9f1f8f1ff4,0x1fdf1fcf1fc01fbf,0x2f015c1f89ff1fef,0xf5a40f201102f00,0x1fd21f8e0f4c0f29,0xad1f9d1fc9b989f5,0x2f202f20250bd1f,0xf602f20502f402f3,0xf41902f3802f1702,0xd02fc02fb02f1a02,0x6390f5b40f26e02f,0x2f12391f061f9e0f,0x112f2012f12525f0,0xfc40f030f01212f,0x1fae0f5c0f490fd6,0x1f591f491f161fe2,0x1d90f02f1dd1fcd,0x3040304512f412f,0xf1812f01712f612f,0xf01f0b12fa12f912,0xe12fd12fc12fa51f,0x102f1c1f022ff12f,0x2f0401d9802f122f,0xf4422f030322f322,0x722f622fcb0f0522,0x981f922f822f721f,0x5d1fc22fb22fa22f,0x2fd9f22fe22fd22f,0x590f06d40f130f03,0x91f691f261fbe0f6,0x132f1d90160ed1f7,0x32f432f332f232f0,0x2f10101732f632f5,0x2f932f832f141303,0x90f5e40f25b32fa3,0x61ff21fce0f6c0f6,0x25132f1fd1f891f3,0xfe32f1d32fc32f25,0x230f142f042f4f32,0x461f031fde0f7c0f,0x2f434500e1f991f5,0x2f542f442f342f24,0x942f842f742f4164,0xd70f350b42fa42f5,0x561f131fee0f8c0f,0xe1fa91f2d42fc42f,0x24742f3232f412f1,0x152f052ff42fe42f,0x2452f31352f3252f,0xf752f43652f552f4,0xc0f330f41952f852,0x1f5661f231ffe0f9,0x2f5a52f4502e1fb9,0x52fd52f350c52fb5,0xf162f062ff52f34e,0xc0fe70f3362f1262,0x1f2761f331f0f0fa,0xf3332f512f3e1fc9,0x662f2562f462fa52,0x62f4962f862f762f,0xf0fbc0f430fb62fa,0x1fd91f2861f431f5,0xf43d62fc62f4204e,0x72ff62f462f41e62,0x70f350272f172f20,0x61f531f6f0fcc0ff,0xf3372f5e1fe91f09,0x572ff62f3502472,0x972f872f772f672f,0x1304202b72f3a72f,0x2f4e72fd72f3c72f,0x43282f182f082ff7,0xfdc0f530f41382f,0xff91f2a61f631f7f,0xf2582f482f4506e1,0x2f882f320782f682,0xc82f34b82fa82f98,0x1f8f0fec0f080f31,0x7e1f0a1f2b61f73,0xf2d82f482f3842f5,0x192f092ff82fe82,0xf630f392f292f42,0xf2c61f831f9f0ffc,0x92f4432f18e1f5a1,0xf43792f692f592f4,0x2f1992f892f21d82,0xf0d0f180f3b92fa9,0x6a1f2d61f931faf0,0xfd92f3c92f509e1f,0x2fe92f231582f942,0x2f01a2f30a2f50f9,0x5a2f4a2f43a2f32a,0x9a2f8a2f7a2f6a2f,0x1fbf0f1d0f730f43,0xfae1f7a1f2e61fa3,0x2f562f45532f0012,0xa2f0ba2faa2f2157,0xf3fa2fea2fda2f2c,0xf3b2f2b2f1b2f0b2,0xd0f280f345b2f4b2,0x1f2f61fb31fcf0f2,0xf21072f350be1f8a,0xf5750f2017b2f6b2,0xf9b2f8b2fea0f790,0xf3d0ff41fbb2fab2,0xf9a1f071fc31fdf0,0x2020304030420ce1,75487017700424169,0xc2f3c2f12c2f1c2f,0xf200a2f9e95c2f4,0xfe60f850ff30f62,0xf5d0f4d0f890f38,0x1f171fe31fd31fef,0x2fde1fba1faa1fd8,0x2f7c2f6c2f302f20,0x2f221f9c2f801f8c,0x2f612f112fbc2fac,0x2fe42fa42fc32f63,0x2f672f172f662fb5,0x2ff82fe82f682f77,0x3fc2fec2fdc2f4cc,0x2f2d2f31d2f40d2f,0x2faa2fe92f892f3d,0x1a5c2f4c2f3c2f6b,0x2f4a0c2f3a4a3a2a,0x2fbd2fad2f9d2f8d,0x2f2aeb2f1add2fcd,0x2f1e2f0e2ffd2fed,0xf5e2f4e2f13e2f2e,0xf9e2f8e2f7e2f6e2,0xf3b0fce2fbe2fae2,0xf351ffe2fee2fde2,0x3f2f42f2f1f2f0f2,0x2ff9e945f2f4f2f3,0xf18f2f7f2f2a1a6f,0xfcf2fbf2faf2f9f2,0xf950f040f720fdf2,0xf6d0f990f480ff60,0xf041ff31fff0f7d0,0xfee1fca1fe81f271,0xf732f712f212f402,0xfc52ff42fb42fd32,0xf782f872f272f762,0xfba2ff92f992f092,0xfef2f2a1af9e97b2,0xf203f103f003fff2,0xf603f503f403f303,0xa03f903f803f703,0xc01fc03fb03ff11f,0xa4030304e03fd03f,0x16f2f0a07f2f4a3,0x5a50f201013ff03f,0x141f001f8d0fa90f,0xfe1fea1fda1f371f,0x92f972f20250502f,0xfff2fef2f4a3a0a1,0x1b90f5b50f250003,0x101f9d0f213f113f,0xf1f5b1f2471f241f,0x313f125253242310,0x3f8d2f2513f413f,0xf140f0713f613f11,0xfad0fc90f070fc50,0xf6b1f571f341f201,0x3fe32f1812f011f1,0xf721ff01f0913f81,0xf862f052fb13fa13,0xf03040304ca2fa92,0x1303f203fad2f9d2,0xe2fd13f015a0613f,0xf5a313fe13f013f6,0xfa51f023ff13fcb0,90124976373625123,0x423fcf2f323f2c2f,0xfd50f240f523f5a,0x1f301fbd0fd90f17,85321531611619140,0x2fbd2f962f152f01,0xf15a01503f403fcd,0x23f1823f0723f623,0xc23f41b23f3a23f9,0xf25e23fd23f523f1,0x401fcd0fe90f5e50,0x3f1f8b1f771f541f,0xf2da2f12525912f1,0xf20623f1603fdd2,0xf311fdd0ff90f0f5,0x33ff23f1871f641,0xb1f9b1f2233f133f,0x20e12f1602f4f1fa,0x433f14333f13120,0x33f633f533fea2f1,0xf1703fed2f2833f7,0x60f20a33f933f723,0x1f411fed0f0a0f50,0x205f1fbb1f971f74,0x3f55d1f1c1f0b33f,0x30e33fd33f4202c3,0xd2f2043ff33f3040,0x6e2f0143f20803ff,0xa01a33f243f2cf2f,0x43f981f6a933f016,0x43f643f102f543f4,0x43f2c2f040303047,0x43fa43f013f943f8,0xf5160f2c43f6a01b,0xf841f511ffd0f1a0,0xf12f06f1fcb1fa71,0xfa2fb92f202f32f5,0x23f0713f903f0e2f,0xfe43f1d43f6a0128,0xf153f053f1413f43,0xf2a0f5260f20c43,0x1fb71f941f611f0e,0x50702f7f1feb1fdb,0xd43f1a03f1e2f202]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
def s10_x_8 := af s10_d_8
theorem s10_n_8 : 42 = s10_d_8.length := by decide +kernel
def s10_P_9 : List (List Nat) := [[28,29,30,31,32,33,34,35,36]]
def s10_d_9 : List (List Nat) := aB s10_W 1 [2176005]
theorem s10_l_9 : ae true s10_T 9 s10_d_9 := au (nl := 42) (nx := s10_x_8) (aC s10_P_9 42 [0x20f520f876543210,0x20f920f820f720f6,0x20fd20fc20fb20fa,0x30f130f030ff20fe,0x30f530f430f330f2,0x30f930f830f730f6,0x30fd30fc30fb30fa,0x40f140f040ff30fe,0x540f440f340f2]) s10_cfg s10_l_8 s10_n_8 rfl (by decide +kernel)
theorem s10_L : cE true s10_R s10_T 10 := aY s10_B s10_l_9 (by decide +kernel)
def stop_T : Nat := 1229764539193107194
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,8,24),(5,0,32)]
theorem stop_B : aH stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : ah true stop_R stop_T (1085102592571150095,10,[0,4,5,3,1],false) := aG (w := 0) stop_B s10_B s10_L (by decide +kernel)
def stop_Z : List bE := [(1085102592571150095,10,[0,4,5,3,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, ah true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def stop_t : bP := (stop_C.map (cu true stop_Z),[],[[]],[3,4,7,13,22,24,28,29,34,36,48,60],[0,2,12,15,16,18,44,50,61])
set_option maxRecDepth 100000 in
theorem stop_tp : bx true stop_R stop_T stop_t := bz (bg stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,128,8192,4194304,16777216,268435456,536870912,17179869184,68719476736,281474976710656,1152921504606846976]
def stop_QM : List Nat := [1,4,4096,32768,65536,262144,17592186044416,1125899906842624,2305843009213693952]
def stop_C16 := af stop_t.cuts
def stop_K16 := af (stop_t.kws.map aR)
theorem stop_cfg : bF true stop_R stop_T stop_E stop_t 1 1 511 12 9 512 (ofL [18049651735527937,550831656968]) (ofL [1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := bf stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]]
def stop_P_10 : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := aB stop_W 1 [88285446]
theorem stop_l_10 : ae true stop_T 10 stop_d_10 := au (nl := 0) (nx := []) (aC stop_P_10 1 [0]) stop_cfg (aQ true stop_T 9) rfl rfl (by decide +kernel)
theorem stop_L : cE true stop_R stop_T 11 := aY stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 17216979534516444421
def wit : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.or, [0,2]⟩, ⟨.or, [0,4]⟩, ⟨.not, [8]⟩, ⟨.or, [1,9]⟩, ⟨.and, [10,3]⟩, ⟨.and, [6,8]⟩, ⟨.and, [12,5]⟩, ⟨.or, [11,13]⟩, ⟨.or, [7,3]⟩, ⟨.or, [15,5]⟩, ⟨.not, [16]⟩, ⟨.or, [14,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 12) (p3 := 13) (by decide +kernel) (by decide +kernel) stop_B (by change cE true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127206__k13

theorem PEqualNP.Outside.V_meta_127206__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216979534516444421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216979534516444421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127206__k13.upper, PEqualNP.Outside.V_meta_127206__k13.lower⟩
