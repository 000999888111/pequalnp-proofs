import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129654__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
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
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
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
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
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
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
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
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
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
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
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
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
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
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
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
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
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
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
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
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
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
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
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
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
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
theorem tb_bit_add (v i : Nat) (b : Bool) :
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
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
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
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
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
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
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
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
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
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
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
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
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
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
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
      rw [bit_bin] at hp hn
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
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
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
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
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
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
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
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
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
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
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
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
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
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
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
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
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
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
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
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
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
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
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
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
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
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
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
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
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
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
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
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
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
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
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
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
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
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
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
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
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
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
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
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_direct {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_split_mono {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (h0 : T.testBit 0 = false)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] Tp V)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with hz | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hz g hg)
    obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => hno) (Or.inl h0) correct
    exact excludes hB hm k (by omega) (hTpEq ▸ run)
  · obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
    exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 17361641481138401520
def w1 : Nat := 18374966859414961920
def w2 : Nat := 18446744069414584320
def w3 : Nat := 12297829382473034410
def w4 : Nat := 18446462603027742720
def w5 : Nat := 14757395258967641292
def w6 : Nat := 14699973487531969536
def w7 : Nat := 18446744073692839680
def w8 : Nat := 6148914691230946560
def w9 : Nat := 6124988953138320640
def w10 : Nat := 18446744070840669440
def w11 : Nat := 14757395258954271744
def w12 : Nat := 12297829382461893120
def w13 : Nat := 4278255360
def w14 : Nat := 6124988955990490880
def w15 : Nat := 18422818335600213760
def w16 : Nat := 3674993371882992384
def w17 : Nat := 18422818335611355050
def w18 : Nat := 12297829379609722880
def w19 : Nat := 12321755117702348800
def w20 : Nat := 71776119077928960
def w21 : Nat := 17365863605790044400
def w22 : Nat := 2863311530
def w23 : Nat := 18226345803934399728
def w24 : Nat := 3526372316402430192
def w25 : Nat := 18374966855136706560
def w26 : Nat := 18446744072837188608
def w27 : Nat := 71777214277877760
def w28 : Nat := 12249977906276641280
def w29 : Nat := 18446742978492890880
def w30 : Nat := 4899991164792392704
def w31 : Nat := 17197820544983690922
def w32 : Nat := 47851476196393130
def w33 : Nat := 6148914690945729536
def w34 : Nat := 17197820544402115584
def w35 : Nat := 71777218556133120
def w36 : Nat := 18446727516610621680
def w37 : Nat := 1085086035472220160
def w38 : Nat := 3689348814738567936
def w39 : Nat := 57421771435671756
def w40 : Nat := 6148914689804861440
def w41 : Nat := 14738254668480171008
def w42 : Nat := 18446744072277895850
def w43 : Nat := 6172840429334713770
def w44 : Nat := 18446744073709551360
def w45 : Nat := 12297829381891459072
def w46 : Nat := 17361641481139384560
def w47 : Nat := 16711680
def w48 : Nat := 17294086455919964160
def w49 : Nat := 14738254668489084040
def w50 : Nat := 18446744073709486080
def w51 : Nat := 3435973836
def w52 : Nat := 9838263505978427528
def w53 : Nat := 2497847057451721386
def w54 : Nat := 71777214289019050
def w55 : Nat := 18374966856562791680
def w56 : Nat := 4294901760
def w57 : Nat := 12321567108377804800
def w58 : Nat := 13474975694622569216
def w59 : Nat := 18374966859426103210
def w60 : Nat := 18446556061516125440
def w61 : Nat := 12297829383899119530
def w62 : Nat := 4289396650
def w63 : Nat := 18374966857988876800
def w64 : Nat := 4919131752989213764
def w65 : Nat := 18398892597507587840
def w66 : Nat := 3530594441054073072
def w67 : Nat := 71777214294589440
def w68 : Nat := 71777149870080240
def w69 : Nat := 3684563667122271010
def w70 : Nat := 4899991164805762252
def w71 : Nat := 18446686903399861248
def w72 : Nat := 3746713415867891712
def w73 : Nat := 3746770586160870144
def w74 : Nat := 14771750701809847296
def w75 : Nat := 18446744073703980970
def w76 : Nat := 3722844848079385514
def w77 : Nat := 18422818334185269930
def w78 : Nat := 12321755120565660330
def w79 : Nat := 14719114078010526788
def w80 : Nat := 18446744069425725610
def w81 : Nat := 14699973487545339084
def w82 : Nat := 14757395255531667456
def w83 : Nat := 11574427654092267680
def w84 : Nat := 264913582878960
def w85 : Nat := 18086439546169323760
def w86 : Nat := 14719114078006070272
def w87 : Nat := 14757395258963184776
def w88 : Nat := 14757395258958728260
def w89 : Nat := 12321755120554519040
def w90 : Nat := 18446744072266754560
def w91 : Nat := 1426085120
def w92 : Nat := 67555025218437360
def w93 : Nat := 17363048856022937840
def w94 : Nat := 18446744069431296000
def w95 : Nat := 6148914691247658240
def w96 : Nat := 12297829382478604800
def w97 : Nat := 14747824963728362666
def w98 : Nat := 18446743708637331200
def w99 : Nat := 23925373037117440
def w100 : Nat := 12316969972951591662
def w101 : Nat := 18446556061516168960
def w102 : Nat := 12321567105525678080
def w103 : Nat := 3472328296240263408
def w104 : Nat := 8574984534393648896
def w105 : Nat := 18422818331321958400
def w106 : Nat := 11141290
def w107 : Nat := 723401728380766730
def w108 : Nat := 18446650250148948650
def w109 : Nat := 18446726485818470400
def w110 : Nat := 17361376567555522560
def w111 : Nat := 18446463633819894000
def w112 : Nat := 71776484150149120
def w113 : Nat := 18446744073709507840
def w114 : Nat := 2868838400
def w115 : Nat := 3684563667120042752
def w116 : Nat := 13522827170807821056
def w117 : Nat := 1224997791198098176
def w118 : Nat := 3746770585886794410
def w119 : Nat := 14699973488113544874
def w120 : Nat := 15948897015967042560
def w121 : Nat := 18229723555194535152
def w122 : Nat := 4919131755270949956
def w123 : Nat := 18413248040372076424
def w124 : Nat := 13474975696904305408
def w125 : Nat := 18446744070559908932
def w126 : Nat := 12297829383618359022
def w127 : Nat := 18432388630837264128
def w128 : Nat := 3674993375305596672
def w129 : Nat := 18422818331333099690
def w130 : Nat := 9857404096456984780
def w131 : Nat := 12297829379620864170
def w132 : Nat := 3746770585305219072
def w133 : Nat := 12249977907702726400
def w134 : Nat := 18446744069427953868
def w135 : Nat := 18374966859428331468
def w136 : Nat := 18374966855992357632
def w137 : Nat := 13369548
def w138 : Nat := 17216961135462248174
def w139 : Nat := 5787213827046133840
def w140 : Nat := 18446639212082995360
def w141 : Nat := 922126094231669964
def w142 : Nat := 12297652773417781770
def w143 : Nat := 6148820867675914240
def w144 : Nat := 12297917687000660730
def w145 : Nat := 18378908608601456640
def w146 : Nat := 23925716634501360
def w147 : Nat := 12321744058178273520
def w148 : Nat := 17649876255537954032
def w149 : Nat := 6075448604140567792
def w150 : Nat := 3746770586177581824
def w151 : Nat := 14699973487548681216
def w152 : Nat := 5764695488006779120
def w153 : Nat := 6148914694083116800
def w154 : Nat := 18446744069996159658
def w155 : Nat := 18446744073709538304
def w156 : Nat := 872349696
def w157 : Nat := 18446556426588345600
def w158 : Nat := 12297641735357399040
def w159 : Nat := 18446687779573189632
def w160 : Nat := 3689292520618917888
def w161 : Nat := 18446462603027808000
def w162 : Nat := 18446462598749552640
def w163 : Nat := 17216961134316923562
def w164 : Nat := 14699973487536426052
def w165 : Nat := 4004179626
def w166 : Nat := 2852170240
def w167 : Nat := 17506321826814554866
def w168 : Nat := 12731870419501494448
def w169 : Nat := 17072280789786094828
def w170 : Nat := 3038287259199220266
def w171 : Nat := 12153149036796881064
def w172 : Nat := 3617008641903833650
def w173 : Nat := 2459565876494606882
def w174 : Nat := 18085043209519168250
def w175 : Nat := 3472328296227680304
def w176 : Nat := 18229723555195321596
def w177 : Nat := 18062249259728240640
def w178 : Nat := 275608051448490
def w179 : Nat := 4919281870686178508
def w180 : Nat := 5787390436101386480
def w181 : Nat := 6125175870115086080
def w182 : Nat := 18062524867779689130
def w183 : Nat := 1152640029898506240
def w184 : Nat := 18084954904991541930
def w185 : Nat := 12297641735351828480
def w186 : Nat := 187647121205930
def w187 : Nat := 1030792151280
def w188 : Nat := 18442520853841248000
def w189 : Nat := 67818908009165040
def w190 : Nat := 17361640450346250240
def w191 : Nat := 17361377598347673840
def w192 : Nat := 18374686483949813760
def w193 : Nat := 280375465148160
def w194 : Nat := 17221746282494741504
def w195 : Nat := 5764695488007762160
def w196 : Nat := 17294086455936676080
def w197 : Nat := 6148914694099784960
def w198 : Nat := 12297829382478561280
def w199 : Nat := 18446744070857381120
def w200 : Nat := 17654093982143082736
def w201 : Nat := 3746770221105361664
def w202 : Nat := 14723898860569086976
def w203 : Nat := 13546751813700498176
def w204 : Nat := 4971767283870321664
def w205 : Nat := 12297829379626434560
def w206 : Nat := 12321754752646840320
def w207 : Nat := 17364456230906491120
def w208 : Nat := 6148914691818079232
def w209 : Nat := 12297829382763808768
def w210 : Nat := 71777218572844800
def w211 : Nat := 3472328296241246448
def w212 : Nat := 3746770586172011434
def w213 : Nat := 14771750701820988586
def w214 : Nat := 14771750701818760328
def w215 : Nat := 14771750701814303812
def w216 : Nat := 14766965554202463402
def w217 : Nat := 14747824963732819182
def w218 : Nat := 18446668211702149888
def w219 : Nat := 4971692517079580672
def w220 : Nat := 3722844848068244224
def w221 : Nat := 18228597638107823344
def w222 : Nat := 3490342969627652336
def w223 : Nat := 18446687487515413504
def w224 : Nat := 3708432819035242496
def w225 : Nat := 12749885090745561328
def w226 : Nat := 18446537369818483712
def w227 : Nat := 13546546205026091008
def w228 : Nat := 18373277983750290672
def w229 : Nat := 1175457439348175088
def w230 : Nat := 18446725016939645952
def w231 : Nat := 1248904472537530368
def w232 : Nat := 13473286818957897968
def w233 : Nat := 18446743343565111040
def w234 : Nat := 47850746057523200
def w235 : Nat := 18446556426588341248
def w236 : Nat := 12297641735642611712
def w237 : Nat := 18446463698244468480
def w238 : Nat := 18374686479688335360
def w239 : Nat := 6148914691242087850
def w240 : Nat := 18446650250148948480
def w241 : Nat := 6148820867687055360
def w242 : Nat := 3689348814749709226
def w243 : Nat := 14757395258965413034
def w244 : Nat := 12297829381046949290
def w245 : Nat := 18446744073701752712
def w246 : Nat := 4287168392
def w247 : Nat := 18446744071411103488
def w248 : Nat := 1996519168
def w249 : Nat := 18374966857418442752
def w250 : Nat := 71777214286790792
def w251 : Nat := 18413248038375557256
def w252 : Nat := 8608480567723325184
def w253 : Nat := 9838263507974946696
def w254 : Nat := 9871759539308103816
def w255 : Nat := 18446744073697296196
def w256 : Nat := 4282711876
def w257 : Nat := 18446744072551971584
def w258 : Nat := 3137387264
def w259 : Nat := 18374966856277574656
def w260 : Nat := 71777214282334276
def w261 : Nat := 18394107446756131908
def w262 : Nat := 13527612320708082432
def w263 : Nat := 4919131756126601028
def w264 : Nat := 4971768376792990788
def w265 : Nat := 17207390839068731904
def w266 : Nat := 12249977907430878924
def w267 : Nat := 6196766167416198400
def w268 : Nat := 3684563670553788330
def w269 : Nat := 18422818332179837730
def w270 : Nat := 47851480474648490
def w271 : Nat := 14766965550779859114
def w272 : Nat := 47851479623453934
def w273 : Nat := 14757395256672535552
def w274 : Nat := 2295105740
def w275 : Nat := 17221746282508111052
def w276 : Nat := 18086450605709127920
def w277 : Nat := 18422818332748043520
def w278 : Nat := 15982393047300199680
def w279 : Nat := 6124988955433426380
def w280 : Nat := 19140590487470284
def w281 : Nat := 9857404094175248588
def w282 : Nat := 12316969970097193164
def w283 : Nat := 18446744073418763946
def w284 : Nat := 18389322300846680610
def w285 : Nat := 14771750701825445102
def w286 : Nat := 14699973487540882568
def w287 : Nat := 3674993371885220642
def w288 : Nat := 57421774290070254
def w289 : Nat := 3679778519501517568
def w290 : Nat := 6187195870766432460
def w291 : Nat := 13546752910908107434
def w292 : Nat := 2867768046
def w293 : Nat := 17149969067646429696
def w294 : Nat := 66992066670493866
def w295 : Nat := 12249977907417509376
def w296 : Nat := 47851476200849646
def w297 : Nat := 9838263505982884044
def w298 : Nat := 12297829382477490926
def w299 : Nat := 12297829382464121378
def w300 : Nat := 18446744071705233544
def w301 : Nat := 18394107449893519172
def w302 : Nat := 4919131755279862988
def w303 : Nat := 14757395257822316680
def w304 : Nat := 3422604288
def w305 : Nat := 14757395255545037004

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w52,w138,w0],[w3,w5,w167],[w3,w168,w5],[w3,w169,w0],[w170,w5,w0],[w171,w5,w0],[w172,w3,w0],[w107,w139,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w52,w3,w5,w0],[w3,w5,w138,w0],[w173,w3,w5,w0],[w83,w3,w5,w0],[w3,w5,w0,w174],[w107,w3,w5,w0],[w175,w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 12606893622847385332
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (14757395258967641292,5,[2,3,0],true) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(14757395258967641292,5,[2,3,0],true)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,4,5,6,7,9,10,11,13,15],[0,1,3,8,12,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,16,32,64,128,512,1024,2048,8192,32768]
def s1_QM : List Nat := [1,2,8,256,4096,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [45024]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 777445748555516618
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,64,128,512,2048]
def s3_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 9262356915991249034
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,8,128,32768]
def s4_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 4095 4 12 4096 68736258049 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3092331279373970154
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s5_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1080317444951510782
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s6_QM : List Nat := [1,256,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 17220338886723170042
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s7_QM : List Nat := [1,4,256,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 12 4 16 18764998447377 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 787579002338282222
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s8_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 787842885129009902
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[3,4,2,0],true) := mkSlice (w := 2) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (281470681808895,4,[0,2,1,3],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(14757395258967641292,4,[3,4,2,0],true),(3689348814741910323,4,[0,2,3,4],false),(3674993371882992384,3,[0,2,4],false),(17361641481138401520,4,[0,1,3,4],false),(281470681808895,4,[0,2,1,3],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_6
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,11,13,14,21,22,25],[0,10,20,29,30])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,2048,8192,16384,2097152,4194304,33554432]
def s9_QM : List Nat := [1,1024,1048576,536870912,1073741824]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 7 7 31 8 5 32 35468117025 1099511627775 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[4,0,1,2,3,5,6]]
def s9_d_5 : List (List Nat) := [[w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 10 [433791971857]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 9852337469565601978
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,128,2048,32768]
def s10_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 264027556895392682
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,128,256,512]
def s11_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12172289627275438316
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 9851774511022115000
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,128,2048,32768]
def s13_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12153242787343039980
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18374966859414961920,4,[4,1,2,0],true) := mkSlice (w := 8) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (281470681808895,4,[1,2,3,0],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,4,[1,0,3,4],false),(18374966859414961920,4,[4,1,2,0],true),(71777214294589695,4,[0,1,2,4],false),(281470681808895,4,[1,2,3,0],false),(3689348814741910323,4,[2,0,3,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,6,8,11,12,13,19,21],[0,4,9,17,18,20,22,24,26])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,64,256,2048,4096,8192,524288,2097152]
def s14_QM : List Nat := [1,16,512,131072,262144,1048576,4194304,16777216,67108864]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 5 5 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[4,1,2,0,5,6,3]]
def s14_d_4 : List (List Nat) := [[w107,w3,w5,w1,w4],[w3,w5,w0,w1,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 2 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 2) (nx := s14_x_4) (decHints s14_P 10 [2275802423619]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 166072770328658510
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[0,2],[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,64,512]
def s15_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,1,3]]
def s15_d_3 : List (List Nat) := [[w39,w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 4 [12816]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 16920000482298030794
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18446462603027742720,5,[2,3,1,0],true) := mkSlice (w := 16) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(18446462603027742720,5,[2,3,1,0],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,7,11,13,14,16,18,22,25],[0,2,5,10,12,20,24,26])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,128,2048,8192,16384,65536,262144,4194304,33554432]
def s16_QM : List Nat := [1,4,32,1024,4096,1048576,16777216,67108864]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1504]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 12442509728149187756
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,128]
def s17_QM : List Nat := [1,2,16,64]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 15 4 4 16 4369 65535 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_2 : List (List Nat) := [[w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 3 := lowSearch s17_B s17_l_2 (by decide +kernel)

def s18_T : Nat := 12609145457021333244
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s18_QM : List Nat := [1,2,256,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,2,3,1]]
def s18_d_3 : List (List Nat) := [[w9,w5,w0,w1],[w3,w0,w176,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 4 [12816]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 16918593107414149834
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s19_QM : List Nat := [1,4,16,32,256,1024,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 252205427482166144
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [128,256,512]
def s20_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 8191 3 13 8192 67117057 549755813887 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [53216]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 12304021926451391168
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s21_B s17_B s17_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,128,512,2048,8192,32768]
def s21_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12605281532642260164
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14699973487531969536,5,[2,4,0],true) := mkSlice (w := 10) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (4222189076152335,3,[4,1,0],false) := mkSlice (w := 0) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (71777214294589695,4,[1,4,0,2],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (14757395258967641292,6,[3,2,4,0],true) := mkSlice (w := 2) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (281470681808895,4,[2,1,3,0],false) := mkSlice (w := 0) s22_B s12_B s12_L (by decide +kernel)
def s22_Z : List SliceD := [(14699973487531969536,5,[2,4,0],true),(4222189076152335,3,[4,1,0],false),(5787213827046133840,3,[1,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(3472328296227680304,3,[0,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(6148914691236517205,4,[1,2,3,4],false),(71777214294589695,4,[1,4,0,2],false),(6124988953138320640,3,[1,2,4],false),(14757395258967641292,6,[3,2,4,0],true),(3689348814741910323,4,[0,2,3,4],false),(281470681808895,4,[2,1,3,0],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2),(0,3,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(3,[(3,0,3)]),(0,[(1,0,2)]),(0,[]),(0,[(3,0,1)]),(8,[]),(9,[]),(10,[]),(11,[]),(9,[(0,2,3)]),(5,[(1,0,3)]),(9,[(2,2,3)]),(5,[(3,0,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,6,7,10,12,13,14,15,17,21,22,26,27,29,31],[1,3,4,5,8,9,11,16,20,28,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,64,128,1024,4096,8192,16384,32768,131072,2097152,4194304,67108864,134217728,536870912,2147483648]
def s22_QM : List Nat := [2,8,16,32,256,512,2048,65536,1048576,268435456,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 20 20 2047 15 11 2048 (ofL [36046397799139329,1126449931223104,17188261890]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[3,6,5,2,13,1,10,15,7,14,4,12,20,8,21,23],[24,22,25,17,26,18,27,28,31,0,9,11,16,19,29,30],[32,33,34,35]]
def s22_d_4 : List (List Nat) := [[w3,w5,w48,w4,w140],[w3,w5,w48,w0,w177],[w178,w3,w5,w48,w0],[w141,w3,w0,w4,w109],[w142,w5,w48,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 6 [1428043243]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 5 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w3,w5,w0,w1,w4,w140],[w83,w3,w5,w48,w4],[w179,w3,w0,w1,w4],[w180,w3,w5,w1,w4],[w181,w3,w5,w0,w4],[w3,w5,w48,w0,w4,w108],[w143,w3,w5,w48,w0,w4],[w3,w5,w48,w0,w182,w4],[w141,w3,w48,w0,w4],[w3,w5,w48,w0,w4,w109],[w183,w3,w5,w48,w0,w4],[w84,w3,w5,w48,w4],[w3,w5,w0,w184,w1,w4],[w3,w144,w5,w0,w1,w4],[w144,w5,w0,w1,w4],[w142,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 5) (nx := s22_x_4) (decHints s22_P 79 [3842506283087495195,18109736064615919923,9562947758758509314,3842503701264943962,216706264298859099,231285239766667955]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 16 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w83,w3,w5,w0,w1,w4],[w139,w3,w5,w0,w1,w4],[w185,w3,w5,w0,w1,w4],[w3,w5,w0,w1,w4,w108],[w186,w3,w5,w0,w1,w4],[w143,w3,w5,w0,w1,w4],[w3,w5,w48,w0,w4],[w3,w5,w110,w0,w1,w4],[w84,w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 16) (nx := s22_x_5) (decHints s22_P 237 [1274943247794585856,4940976810394451975,6043856347196456985,1152940658303189473,13939022931869897907,8145731289611702577,361848706699982705,2391413138422573096,795762981019890050,1739098643199465655,14535111691436997297,3593937409189355106,2461470956420969339,1567549202925126600,4469860565272269687,4942913163942973703,23420697319735417,7343541]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 9 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 9) (nx := s22_x_6) (decHints s22_P 24 [5434470513978225124,842703761345641307,1974475]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 12321566369643429716
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[2,4,8,11,13,18,19,20,21,25],[0,3,5,16,24,26])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,16,256,2048,8192,262144,524288,1048576,2097152,33554432]
def s23_QM : List Nat := [1,8,32,65536,16777216,67108864]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 : List (List Nat) := [[w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [147424]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 12317062400647823102
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,2,4,10,12,14,22,31],[0,20,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [2,4,16,1024,4096,16384,4194304,2147483648]
def s24_QM : List Nat := [1,1048576,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 7 8 3 8 2396745 16777215 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_4 : List (List Nat) := [[w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 550010496986777506
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,32,128,256,512,1024]
def s25_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [45024]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 8919307046072336
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,5,[4,1,0,3],true) := mkSlice (w := 4) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (281470681808895,4,[2,3,0,1],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (264913582878960,3,[1,0,3],true) := mkSlice (w := 4) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s26_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (3689348814741910323,6,[2,0,3,4],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (71777214294589695,4,[4,0,1,2],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (23925738098196565,3,[4,2,1],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (14355442858917939,3,[4,2,0],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (9838263505978427528,5,[2,3,4],false) := mkSlice (w := 3) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (6148914691236517205,5,[2,4,1,3],false) := mkSlice (w := 0) s26_B s15_B s15_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,5,[4,1,0,3],true),(281470681808895,4,[2,3,0,1],false),(264913582878960,3,[1,0,3],true),(14757395258967641292,6,[0,2,3,4],false),(3689348814741910323,6,[2,0,3,4],false),(71777214294589695,4,[4,0,1,2],false),(23925738098196565,3,[4,2,1],false),(14355442858917939,3,[4,2,0],false),(2459565876494606882,5,[2,3,4],false),(9838263505978427528,5,[2,3,4],false),(6148914691236517205,5,[2,4,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(2,1,2),(1,4,3)]),(4,[(2,0,2),(1,4,3)]),(0,[(3,0,3)]),(3,[(2,1,2),(3,4,3)]),(4,[(2,0,2),(3,4,3)]),(5,[]),(6,[]),(7,[]),(8,[(1,1,2),(0,3,0)]),(3,[(1,2,3),(0,4,1)]),(8,[]),(9,[]),(10,[]),(4,[]),(3,[]),(3,[(2,1,2)]),(4,[(2,0,2)]),(3,[(0,1,3)]),(4,[(0,0,3)]),(3,[(2,1,3)]),(4,[(2,0,3)]),(3,[(1,2,3)]),(4,[(1,2,3)]),(8,[(1,1,2)]),(8,[(2,1,2)]),(3,[(2,2,3)]),(3,[(3,2,3)]),(4,[(3,2,3)]),(8,[(3,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,12,13,15,16,17,18,20],[0,1,2,5,6,7,8,9,11,14,21,22,24,25,26,28,29,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,4096,8192,32768,65536,131072,262144,1048576]
def s26_QM : List Nat := [1,2,4,32,64,128,256,512,2048,16384,2097152,4194304,16777216,33554432,67108864,268435456,536870912,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 32 32 262143 8 18 262144 (ofL [18014467229220865,281476050456576,64]) (ofL [1152921504606846975,1152921504606846975,16777215]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,13,8,16,1,2,15,17,9,5,37,24,10,32,40,14],[33,34,35,36,38,39,42,43,25,31,3,4,6,7,11,12],[18,19,20,21,41,22,23,44,26,45,46,27,28,29,30]]
def s26_d_5 : List (List Nat) := [[w83,w5,w0,w1,w4,w29],[w3,w5,w0,w1,w4,w109],[w92,w3,w5,w0,w1,w111],[w3,w5,w0,w1,w4,w111],[w3,w5,w0,w1,w111],[w187,w3,w5,w0,w1,w4],[w92,w3,w5,w0,w1,w145],[w3,w5,w0,w1,w145],[w84,w92,w3,w5,w1,w4],[w3,w5,w0,w1,w188,w4],[w3,w5,w110,w0,w1,w29],[w84,w3,w5,w0,w1,w29],[w189,w3,w5,w1,w4],[w3,w5,w190,w0,w1,w4],[w3,w5,w191,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 39 [14526732134447252800,671632577547031233,10719625017346562904]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 15 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w83,w5,w0,w1,w4],[w3,w5,w48,w0,w1,w4],[w92,w3,w5,w0,w1,w4],[w3,w5,w110,w0,w1,w4],[w84,w3,w5,w0,w1,w4],[w3,w5,w0,w192,w1,w4],[w3,w5,w0,w1,w4,w29],[w193,w3,w5,w0,w1,w4],[w20,w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 15) (nx := s26_x_5) (decHints s26_P 259 [1491502222131940113,1591609430590742622,2716233533855331072,2555570761894993924,12342601362019401728,14218904024737934428,4613717022585481415,1606571489067572256,12393952706270032737,9825922002197864636,3826795340020979288,919385372963780391,15783746987022763346,8319005972279778347,2613253406339156923,2520890043744522594,2493055870754652338,12992889561169335874,2188396154953323040,4342356]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 9 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 9) (nx := s26_x_6) (decHints s26_P 27 [8278634343156627251,11568348522122425827,3910555]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 12307487106066610768
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (14757395258967641292,6,[0,2,4,3],false) := mkSlice (w := 2) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(14757395258967641292,6,[0,2,4,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[4,11,13,14,19,22,31],[0,3,5,10,17,20,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,2048,8192,16384,524288,4194304,2147483648]
def s27_QM : List Nat := [1,8,32,1024,131072,1048576,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 127 7 7 128 4432676798593 562949953421311 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := [[w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [126944]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 18350759639735301360
def s28_R : List Nat := [0,1,2,3,4,5]
def s28_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,2,10),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (225176545447116,6,[5,2,3,0],false) := mkSlice (w := 2) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (211930866303168,5,[0,3,5],true) := mkSlice (w := 6) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (868068828377776128,5,[0,3,5],true) := mkSlice (w := 18) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (13889101254044418048,5,[0,3,5],true) := mkSlice (w := 22) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (4294967295,6,[2,4,1,3,0],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (6148914691236517205,6,[3,2,1,4,5],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (3689348814741910323,6,[2,0,5,3,4],false) := mkSlice (w := 0) s28_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (281470681808895,8,[5,2,3,1,0],false) := mkSlice (w := 0) s28_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (14757395258967641292,7,[5,2,4,3,0],false) := mkSlice (w := 2) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (12297829382473034410,5,[5,2,4,1,3],false) := mkSlice (w := 1) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (18446462603027742720,8,[1,2,3,0,5],true) := mkSlice (w := 16) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (868082074056920076,6,[5,4,3,0],false) := mkSlice (w := 2) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (264913582878960,6,[1,0,3,5],true) := mkSlice (w := 4) s28_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (1085102592571150095,7,[5,1,4,0,3],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_14 : SliceProp true s28_R s28_T (17361376567555522560,6,[1,0,3,5],true) := mkSlice (w := 20) s28_B s20_B s20_L (by decide +kernel)
def s28_Z : List SliceD := [(225176545447116,6,[5,2,3,0],false),(211930866303168,5,[0,3,5],true),(868068828377776128,5,[0,3,5],true),(13889101254044418048,5,[0,3,5],true),(4294967295,6,[2,4,1,3,0],false),(6148914691236517205,6,[3,2,1,4,5],false),(3689348814741910323,6,[2,0,5,3,4],false),(281470681808895,8,[5,2,3,1,0],false),(14757395258967641292,7,[5,2,4,3,0],false),(12297829382473034410,5,[5,2,4,1,3],false),(18446462603027742720,8,[1,2,3,0,5],true),(868082074056920076,6,[5,4,3,0],false),(264913582878960,6,[1,0,3,5],true),(1085102592571150095,7,[5,1,4,0,3],false),(17361376567555522560,6,[1,0,3,5],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_14
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,3),(3,4,0)]),(1,[(3,0,1),(3,3,2)]),(2,[(3,0,1),(3,3,2)]),(2,[(1,1,2)]),(3,[(1,1,2),(0,3,0)]),(1,[(1,1,2),(0,3,0)]),(2,[(1,1,2),(0,3,0)]),(0,[(2,2,3),(1,4,0)]),(2,[(3,0,1),(1,3,2)]),(4,[(0,2,3),(2,1,3)]),(5,[(3,0,3)]),(5,[(1,0,3)]),(6,[(3,3,4)]),(6,[(1,3,4)]),(0,[(0,0,3),(1,4,2)]),(2,[(0,0,2),(1,3,1)]),(0,[]),(2,[]),(4,[(3,2,3)]),(4,[(0,2,3)]),(0,[(0,0,3),(3,4,2)]),(2,[(0,0,2),(3,3,1)]),(4,[(2,1,3)]),(4,[(1,1,3)]),(6,[(0,1,2)]),(5,[(0,0,2),(1,5,1)]),(6,[(3,1,2)]),(2,[(1,0,2),(0,3,1)]),(2,[(1,0,2),(2,3,1)]),(0,[(1,0,2),(0,4,3)]),(0,[(1,0,2),(2,4,3)]),(2,[(1,1,2),(2,3,0)]),(7,[(1,0,2),(2,5,4)]),(6,[]),(8,[]),(9,[]),(5,[(1,0,4)]),(10,[]),(7,[]),(5,[]),(5,[(0,0,2)]),(5,[(2,0,2)]),(5,[(3,0,4)]),(2,[(0,0,1),(1,0,1)]),(11,[]),(1,[]),(10,[(1,2,4),(2,5,3)]),(0,[(1,0,2)]),(4,[(0,3,4)]),(4,[]),(2,[(3,1,2)]),(0,[(2,0,2)]),(1,[(2,0,1)]),(1,[(1,0,1)]),(11,[(3,2,3)]),(2,[(2,0,1)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(11,[(1,2,3)]),(2,[(1,0,1)]),(8,[(1,0,3),(2,5,4)]),(4,[(2,3,4)]),(2,[(2,0,1),(1,3,2)]),(10,[(3,2,3),(1,5,4)]),(12,[(2,1,2),(1,4,3)]),(8,[(2,3,4),(1,5,0)]),(12,[(3,1,2),(1,4,3)]),(13,[(3,3,4),(1,5,0)]),(10,[(2,2,3),(1,5,4)]),(7,[(2,2,4),(1,5,0)]),(10,[(2,2,3),(3,5,4)]),(7,[(2,2,4),(3,5,0)]),(14,[(3,1,2),(3,4,3)]),(12,[(3,1,2),(3,4,3)]),(13,[(3,3,4),(3,5,0)]),(8,[(2,3,4),(3,5,0)]),(1,[(3,0,1)]),(0,[(2,2,3)]),(12,[(0,1,3),(1,4,2)]),(13,[(0,0,3),(1,5,4)]),(10,[(0,3,4),(1,5,2)]),(8,[(0,0,4),(1,5,3)]),(12,[(0,1,3),(3,4,2)]),(13,[(0,0,3),(3,5,4)]),(10,[(0,3,4),(3,5,2)]),(7,[(0,0,4),(3,5,2)]),(8,[(0,0,4),(3,5,3)]),(12,[]),(13,[]),(2,[(0,0,2)]),(0,[(0,0,3)]),(11,[(0,0,3)]),(4,[(2,2,4)]),(12,[(1,2,3),(0,4,1)]),(13,[(1,0,4),(0,5,3)]),(10,[(1,2,4),(0,5,3)]),(7,[(1,0,2),(0,5,4)]),(8,[(1,0,3),(0,5,4)]),(12,[(1,2,3),(2,4,1)]),(13,[(1,0,4),(2,5,3)]),(3,[(2,0,1)]),(1,[(1,1,2)]),(3,[(1,1,2)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(11,[(1,0,2)]),(2,[(2,1,2),(3,1,2)]),(8,[(1,3,4)]),(8,[(2,3,4)]),(2,[(3,0,1)]),(4,[(0,2,4)]),(8,[(1,0,4)]),(11,[(1,0,3)]),(2,[(1,0,2)]),(0,[(1,0,3)]),(8,[(2,0,4)]),(11,[(2,0,3)]),(2,[(3,0,2)]),(0,[(2,0,3)]),(8,[(3,3,4)]),(8,[(0,3,4)]),(2,[(0,0,1)]),(0,[(0,2,3)]),(11,[(0,2,3)]),(8,[(3,0,4)]),(11,[(3,0,3)]),(2,[(2,0,2)]),(0,[(3,0,3)]),(8,[(0,0,4)]),(10,[(0,2,3),(1,5,4)]),(7,[(0,2,4),(1,5,0)]),(7,[(1,0,4),(0,5,2)]),(12,[(0,1,2),(1,1,2)]),(10,[(0,2,3),(1,2,3)]),(7,[(0,2,4),(1,2,4)]),(10,[(3,3,4),(0,2,3)]),(7,[(2,0,4),(0,2,4)]),(12,[(0,1,2)]),(13,[(0,3,4)]),(10,[(0,2,3)]),(7,[(0,2,4)]),(7,[(0,2,3),(2,2,4)]),(10,[(0,2,3),(0,0,2)]),(7,[(0,2,4),(0,2,3)]),(10,[(0,2,4)]),(12,[(0,2,3)]),(7,[(1,0,2),(2,2,4)]),(10,[(1,2,4)]),(12,[(1,2,3)]),(7,[(3,0,2),(2,2,4)]),(10,[(2,2,4)]),(7,[(3,0,2)]),(10,[(3,2,4)]),(12,[(3,2,3)]),(10,[(2,2,3),(1,2,3)]),(7,[(2,2,4),(1,2,4)]),(12,[(1,1,2)]),(13,[(1,3,4)]),(10,[(1,2,3)]),(7,[(1,2,4)]),(10,[(1,2,3),(0,0,2)]),(7,[(1,2,4),(0,2,3)]),(10,[(1,2,3),(0,5,0)]),(7,[(1,2,4),(0,5,3)]),(8,[(0,0,3)]),(7,[(1,2,4),(3,0,2)]),(8,[(1,0,3)]),(10,[(1,2,3),(1,2,4)]),(7,[(1,2,4),(1,0,2)]),(8,[(3,0,3)]),(10,[(2,2,4),(1,2,3)]),(8,[(2,0,3)]),(7,[(1,2,4),(2,5,0)]),(10,[(1,2,4),(1,5,3)]),(7,[(1,2,4),(1,5,0)]),(7,[(1,0,4),(2,5,2)]),(10,[(1,2,3),(2,5,4)]),(10,[(3,2,3),(3,5,0)]),(7,[(3,2,4),(3,5,3)]),(7,[(3,2,4),(1,5,0)]),(10,[(3,2,3),(2,2,3)]),(7,[(3,2,4),(2,2,4)]),(12,[(2,1,2)]),(13,[(2,3,4)]),(10,[(3,2,3)]),(7,[(3,2,4)]),(10,[(3,2,3),(0,0,2)]),(7,[(3,2,4),(0,2,3)]),(10,[(2,2,3)]),(7,[(2,2,4)]),(10,[(2,2,3),(2,5,4)]),(7,[(2,2,4),(2,5,0)]),(12,[(3,1,2)]),(13,[(3,3,4)]),(10,[(0,3,4),(2,2,3)]),(7,[(0,0,4),(2,2,4)]),(10,[(2,2,3),(3,3,4)]),(7,[(2,2,4),(2,0,4)]),(10,[(0,0,2),(2,2,3)]),(10,[(2,2,3),(1,2,4)]),(10,[(2,2,4),(2,2,3)]),(1,[(0,0,2)]),(10,[(0,3,4),(3,5,0)]),(7,[(0,0,4),(3,5,3)]),(7,[(0,0,4),(1,5,2)]),(12,[(0,1,3)]),(13,[(0,0,3)]),(10,[(0,3,4)]),(7,[(0,0,4)]),(10,[(0,3,4),(0,0,2)]),(7,[(0,0,4),(0,2,3)]),(10,[(0,3,4),(1,2,4)]),(7,[(0,0,4),(1,0,2)]),(12,[(1,1,3)]),(13,[(1,0,3)]),(10,[(1,3,4)]),(7,[(1,0,4)]),(10,[(1,3,4),(0,0,2)]),(7,[(1,0,4),(0,2,3)]),(10,[(2,2,4),(1,3,4)]),(12,[(1,1,3),(0,4,2)]),(10,[(1,3,4),(0,5,2)]),(12,[(1,1,3),(2,4,2)]),(10,[(1,3,4),(2,5,2)]),(10,[(2,3,4),(1,5,2)]),(7,[(3,0,4),(1,5,2)]),(10,[(2,3,4),(3,5,2)]),(7,[(3,0,4),(3,5,2)]),(12,[(2,1,3)]),(13,[(3,0,3)]),(10,[(2,3,4)]),(7,[(3,0,4)]),(10,[(2,3,4),(0,0,2)]),(7,[(3,0,4),(0,2,3)]),(10,[(2,3,4),(1,2,4)]),(7,[(3,0,4),(1,0,2)]),(10,[(2,3,4),(3,2,4)]),(7,[(3,0,4),(2,0,2)]),(10,[(3,3,4),(1,5,2)]),(7,[(2,0,4),(1,5,2)]),(10,[(3,3,4),(3,5,2)]),(7,[(2,0,4),(3,5,2)]),(12,[(3,1,3)]),(13,[(2,0,3)]),(10,[(3,3,4)]),(7,[(2,0,4)]),(10,[(3,3,4),(0,0,2)]),(7,[(2,0,4),(0,2,3)]),(13,[(0,0,4)]),(0,[(0,0,2)]),(13,[(1,0,4)]),(12,[(2,2,3)]),(13,[(3,0,4)]),(13,[(2,0,4)]),(10,[(0,0,2),(1,5,3)]),(7,[(0,2,3),(1,5,4)]),(10,[(0,0,2),(3,5,3)]),(7,[(0,2,3),(3,5,4)]),(3,[]),(7,[(0,2,3),(3,5,1)]),(10,[(0,0,2),(1,5,4)]),(7,[(0,2,3),(1,5,0)]),(7,[(0,2,3),(1,0,2)]),(10,[(0,0,2),(3,5,4)]),(7,[(0,2,3),(3,5,0)]),(10,[(0,2,4),(0,0,2)]),(7,[(0,0,2),(0,2,3)]),(7,[(0,2,3),(3,0,2)]),(10,[(1,2,4),(0,0,2)]),(10,[(0,0,2),(2,2,4)]),(11,[(3,0,2)]),(10,[(3,2,4),(0,0,2)]),(7,[(2,0,2),(0,2,3)]),(2,[(2,1,2)]),(0,[(3,0,2)]),(2,[(0,1,2)]),(8,[(0,0,3),(1,5,4)]),(12,[(0,2,3),(1,4,1)]),(10,[(0,2,4),(1,5,3)]),(7,[(0,0,2),(1,5,4)]),(10,[(0,2,4),(1,2,4)]),(7,[(0,0,2),(1,0,2)]),(7,[(1,0,2),(3,0,2)]),(10,[(2,3,4),(2,5,2)]),(7,[(3,0,4),(2,5,2)]),(10,[(1,2,4),(0,5,0)]),(7,[(1,0,2),(0,5,3)]),(10,[(2,2,4),(1,2,4)]),(10,[(2,3,4),(0,5,2)]),(7,[(3,0,4),(0,5,2)]),(10,[(2,2,4),(1,5,3)]),(7,[(3,0,2),(1,5,4)]),(10,[(2,2,4),(3,5,3)]),(7,[(3,0,2),(3,5,4)]),(10,[(3,2,4),(2,2,4)]),(7,[(2,0,2),(3,0,2)]),(12,[(2,2,3),(3,2,3)]),(10,[(3,2,4),(1,5,3)]),(7,[(2,0,2),(1,5,4)]),(10,[(3,2,4),(3,5,0)]),(7,[(2,0,2),(3,5,3)]),(10,[(0,0,2)]),(7,[(0,2,3)]),(7,[(0,0,2)]),(7,[(1,0,2)]),(7,[(2,0,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,6,7,10,12,13,14,16,17,18,19,20,26,29,33,35,37,39,41,42,43,44,46,47,49,51,57,58,59,60],[0,1,2,3,8,9,11,15,24,25,27,31,34,36,38,40,50,52,56])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,64,128,1024,4096,8192,16384,65536,131072,262144,524288,1048576,67108864,536870912,8589934592,34359738368,137438953472,549755813888,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,140737488355328,562949953421312,2251799813685248,144115188075855872,288230376151711744,576460752303423488,1152921504606846976]
def s28_QM : List Nat := [1,2,4,8,256,512,2048,32768,16777216,33554432,134217728,2147483648,17179869184,68719476736,274877906944,1099511627776,1125899906842624,4503599627370496,72057594037927936]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 306 306 524287 31 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,35184439197824,4398054899728,288230925908574210,36028865738571776,4503608217321472,1073743872]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,562949953421311]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[33,39,49,34,35,44,16,17,38,40,37,45,19,88,87,41],[18,36,68,32,61,166,60,95,151,3,48,24,189,107,169,47],[57,0,58,148,164,26,59,65,108,120,159,70,84,105,171,69],[115,119,128,31,51,111,124,46,140,185,216,42,97,50,81,101],[6,55,86,30,54,56,78,145,153,231,25,77,109,322,52,66],[67,96,104,304,29,80,91,146,262,311,5,379,402,75,92,157],[160,165,188,250,285,308,319,15,21,360,53,89,116,138,147,150],[183,208,245,306,2,317,345,365,367,368,71,98,99,110,141,158],[192,193,249,251,252,309,310,313,316,321,325,9,346,366,401,420],[425,426,79,465,466,90,131,139,149,184,214,267,273,274,286,307],[1,312,315,320,323,328,333,335,357,359,363,375,382,407,408,416],[418,421,63,447,454,85,482,483,93,94,117,118,156,167,172,175],[217,229,248,253,270,314,4,8,324,331,336,337,340,341,14,348],[349,350,354,20,369,370,376,380,381,384,385,386,389,392,403,405],[419,424,429,431,464,467,82,83,663,112,137,182,206,215,243,282],[303,305,318,326,329,330,334,338,339,344,347,351,352,358,361,362],[364,374,383,387,388,390,391,393,396,398,399]]
def s28_d_3 : List (List Nat) := [[w66,w3,w19,w6],[w3,w19,w194,w21],[w30,w3,w19,w21],[w195,w3,w19,w6],[w9,w34,w21,w2],[w66,w9,w31,w2],[w3,w19,w11,w21],[w3,w19,w11,w46],[w30,w3,w19,w85],[w22,w3,w6,w196]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 10 = s28_d_3.length := rfl
def s28_d_4_0 : List (List Nat) := [[w43,w5,w21,w1,w2],[w9,w6,w21,w17,w2],[w66,w3,w6,w17,w2],[w76,w3,w21,w17,w2],[w3,w11,w21,w17,w2],[w3,w11,w46,w17,w2],[w9,w3,w6,w21,w10],[w34,w0,w1,w4,w10],[w18,w5,w21,w1,w10],[w197,w5,w0,w1,w10],[w198,w5,w0,w1,w10],[w67,w3,w6,w0,w10],[w8,w5,w21,w1,w10],[w8,w5,w0,w1,w199],[w24,w31,w1,w4,w10],[w53,w23,w1,w4,w10],[w68,w3,w6,w0,w10],[w3,w6,w21,w1,w10],[w9,w3,w19,w6,w21],[w20,w24,w3,w19,w6],[w68,w3,w19,w6,w0],[w3,w19,w6,w21,w1],[w3,w19,w6,w21],[w9,w5,w21,w15,w2],[w9,w5,w93,w15,w2],[w20,w9,w34,w0,w2],[w9,w18,w6,w21,w2],[w9,w40,w6,w21,w2],[w9,w40,w6,w0,w94],[w20,w24,w9,w31,w2],[w9,w6,w31,w21,w2],[w53,w9,w6,w21,w2],[w66,w9,w3,w6,w2],[w9,w3,w11,w21,w2],[w9,w12,w5,w46,w2],[w9,w3,w11,w46,w2],[w3,w58,w200,w1,w2],[w3,w58,w21,w1,w2],[w3,w6,w21,w15,w2],[w146,w3,w6,w0,w2],[w201,w3,w0,w15,w2],[w3,w202,w0,w15,w2],[w3,w6,w93,w15,w2],[w3,w41,w21,w15,w2],[w3,w41,w93,w1,w2],[w146,w3,w41,w0,w2],[w3,w41,w93,w15,w2],[w30,w3,w85,w1,w2],[w14,w3,w203,w0,w2],[w204,w14,w3,w0,w2],[w30,w14,w3,w21,w2],[w14,w3,w5,w21,w7],[w14,w3,w6,w21,w2],[w14,w3,w6,w85,w2],[w14,w3,w23,w4,w26],[w3,w147,w6,w0,w2],[w14,w3,w5,w85,w7],[w14,w8,w5,w0,w44],[w14,w3,w5,w46,w7],[w14,w3,w148,w4,w26],[w30,w14,w3,w85,w2],[w30,w3,w147,w0,w2],[w68,w3,w34,w0,w2],[w3,w34,w21,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_0 : LevelN true s28_T 4 s28_d_4_0 := levelStep_fast (nl := 10) (nx := s28_x_3) (decHints s28_P 22 [6267373813274001260,18108891604991605327,5721539787932704737,50940989714244348]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4_1 : List (List Nat) := [[w149,w3,w1,w4,w26],[w8,w205,w5,w0,w1],[w8,w18,w5,w46,w1],[w8,w206,w5,w0,w1],[w8,w18,w5,w21,w1],[w3,w6,w21,w63,w2],[w54,w3,w6,w21,w2],[w3,w6,w21,w59,w2],[w3,w6,w21,w55,w2],[w22,w27,w3,w6,w21],[w3,w86,w207,w1,w2],[w66,w3,w31,w1,w2],[w66,w3,w6,w25,w2],[w27,w66,w3,w6,w2],[w208,w6,w0,w1,w2],[w67,w45,w6,w0,w2],[w209,w6,w0,w1,w2],[w68,w45,w6,w0,w2],[w45,w6,w21,w1,w2],[w67,w33,w6,w0,w2],[w112,w33,w6,w0,w2],[w68,w33,w6,w0,w2],[w33,w6,w21,w1,w2],[w33,w6,w0,w1,w94],[w3,w6,w21,w25,w26],[w3,w6,w21,w77,w2],[w95,w6,w0,w1,w2],[w150,w12,w0,w1,w2],[w67,w12,w6,w0,w2],[w96,w6,w0,w1,w2],[w12,w151,w0,w1,w2],[w12,w6,w46,w1,w2],[w68,w12,w6,w0,w2],[w12,w6,w21,w1,w2],[w150,w8,w0,w1,w2],[w67,w8,w6,w0,w2],[w8,w151,w0,w1,w2],[w8,w6,w46,w1,w2],[w8,w6,w0,w1,w94],[w112,w8,w6,w0,w2],[w68,w8,w6,w0,w2],[w8,w6,w21,w1,w2],[w3,w78,w6,w21,w2],[w210,w8,w5,w0,w1],[w35,w3,w5,w46,w1],[w35,w3,w5,w21,w1],[w95,w5,w0,w15,w2],[w96,w5,w0,w15,w2],[w12,w5,w46,w15,w2],[w95,w11,w0,w1,w2],[w67,w12,w11,w0,w2],[w96,w11,w0,w1,w2],[w12,w11,w46,w1,w2],[w12,w11,w21,w1,w2],[w3,w87,w46,w1,w2],[w3,w88,w46,w1,w2],[w96,w5,w0,w1,w10],[w95,w5,w0,w1,w10],[w8,w5,w46,w1,w10],[w67,w8,w11,w0,w2],[w8,w11,w46,w1,w2],[w8,w11,w0,w1,w94],[w112,w8,w11,w0,w2],[w8,w11,w21,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_1 : LevelN true s28_T 4 s28_d_4_1 := levelStep_fast (nl := 10) (nx := s28_x_3) (decHints s28_P 7 [1148975975512536943,1733]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4_2 : List (List Nat) := [[w211,w3,w11,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_2 : LevelN true s28_T 4 s28_d_4_2 := levelStep_fast (nl := 10) (nx := s28_x_3) (decHints s28_P 0 []) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4 : List (List Nat) := (s28_d_4_0 ++ (s28_d_4_1 ++ s28_d_4_2))
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := (LevelN_append s28_l_4_0 (LevelN_append s28_l_4_1 s28_l_4_2))
def s28_x_4 := toC16 s28_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_4 : 129 = s28_d_4.length := by decide +kernel
def s28_d_5_0 : List (List Nat) := [[w43,w49,w0,w1,w4,w2],[w69,w43,w0,w1,w4,w2],[w43,w6,w0,w1,w4,w2],[w16,w43,w0,w1,w4,w2],[w43,w5,w0,w1,w36,w2],[w37,w43,w5,w0,w1,w2],[w43,w5,w0,w1,w29,w2],[w20,w43,w5,w0,w1,w2],[w43,w5,w0,w1,w2,w50],[w56,w43,w5,w0,w1,w2],[w24,w28,w31,w1,w4,w2],[w76,w9,w0,w1,w4,w2],[w20,w9,w6,w0,w17,w2],[w9,w97,w0,w1,w4,w2],[w20,w24,w3,w6,w17,w2],[w20,w76,w3,w0,w17,w2],[w8,w6,w0,w1,w4,w2],[w212,w3,w0,w1,w4,w2],[w3,w213,w0,w1,w4,w2],[w3,w214,w0,w1,w4,w2],[w20,w3,w11,w0,w17,w2],[w47,w3,w11,w0,w17,w2],[w8,w79,w0,w1,w4,w2],[w3,w215,w0,w1,w4,w2],[w3,w6,w0,w1,w80,w50],[w43,w5,w0,w1,w60,w2],[w43,w57,w5,w0,w1,w2],[w43,w5,w0,w1,w4,w10],[w43,w19,w5,w0,w1,w4],[w3,w216,w0,w1,w4,w2],[w3,w217,w0,w1,w4,w2],[w70,w3,w0,w1,w4,w10],[w18,w5,w0,w1,w60,w10],[w18,w57,w5,w0,w1,w10],[w9,w5,w0,w15,w4,w10],[w3,w89,w5,w0,w4,w10],[w3,w6,w0,w1,w60,w10],[w3,w57,w6,w0,w1,w10],[w20,w9,w3,w6,w0,w10],[w18,w6,w0,w1,w4,w10],[w16,w18,w0,w1,w4,w10],[w18,w5,w0,w1,w36,w10],[w37,w18,w5,w0,w1,w10],[w18,w5,w0,w1,w29,w10],[w20,w18,w5,w0,w1,w10],[w18,w5,w0,w1,w10,w113],[w114,w18,w5,w0,w1,w10],[w8,w5,w0,w1,w10,w50],[w56,w8,w5,w0,w1,w10],[w3,w6,w0,w1,w10,w50],[w56,w3,w6,w0,w1,w10],[w3,w11,w0,w1,w4,w10],[w3,w81,w0,w1,w4,w10],[w8,w6,w0,w1,w4,w10],[w16,w8,w0,w1,w4,w10],[w8,w5,w0,w1,w36,w10],[w37,w8,w5,w0,w1,w10],[w8,w5,w0,w1,w29,w10],[w20,w8,w5,w0,w1,w10],[w8,w5,w0,w1,w10,w113],[w114,w8,w5,w0,w1,w10],[w6,w31,w0,w1,w4,w10],[w53,w6,w0,w1,w4,w10],[w3,w6,w23,w1,w4,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 129) (nx := s28_x_4) (decHints s28_P 22 [18108874021122013247,8573322916769722337,17852167731048414543,5756999381307707314,14]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_1 : List (List Nat) := [[w24,w3,w6,w1,w4,w10],[w3,w6,w0,w1,w71,w10],[w72,w3,w6,w0,w1,w10],[w3,w6,w0,w1,w36,w10],[w37,w3,w6,w0,w1,w10],[w3,w6,w0,w1,w29,w10],[w20,w3,w6,w0,w1,w10],[w3,w6,w0,w1,w10,w113],[w114,w3,w6,w0,w1,w10],[w3,w6,w0,w1,w4,w10],[w70,w3,w0,w1,w60,w2],[w70,w3,w57,w0,w1,w2],[w3,w19,w5,w0,w60,w7],[w3,w57,w19,w5,w0,w7],[w70,w3,w19,w0,w1,w60],[w70,w3,w57,w19,w0,w1],[w152,w3,w57,w19,w5,w1],[w14,w3,w19,w5,w0,w60],[w14,w3,w57,w19,w5,w0],[w3,w19,w6,w0,w1,w60],[w3,w57,w19,w6,w0,w1],[w20,w9,w3,w19,w6,w0],[w3,w19,w6,w23,w1,w4],[w24,w3,w19,w6,w1,w4],[w3,w19,w6,w0,w1,w71],[w72,w3,w19,w6,w0,w1],[w3,w19,w6,w0,w1,w36],[w37,w3,w19,w6,w0,w1],[w3,w19,w6,w0,w1,w29],[w20,w3,w19,w6,w0,w1],[w20,w3,w19,w6,w0],[w9,w6,w0,w15,w4,w2],[w16,w9,w0,w15,w4,w2],[w9,w5,w0,w15,w29,w2],[w20,w9,w5,w0,w15,w2],[w9,w5,w0,w15,w60,w2],[w9,w57,w5,w0,w15,w2],[w9,w41,w0,w15,w4,w2],[w115,w9,w0,w15,w4,w2],[w9,w5,w0,w15,w36,w2],[w37,w9,w5,w0,w15,w2],[w9,w5,w0,w15,w98,w2],[w99,w9,w5,w0,w15,w2],[w9,w34,w0,w1,w4,w2],[w20,w9,w18,w6,w0,w2],[w9,w116,w0,w1,w4,w2],[w16,w9,w18,w0,w4,w7],[w20,w9,w40,w6,w0,w2],[w24,w9,w31,w1,w4,w2],[w20,w9,w6,w31,w0,w2],[w53,w9,w23,w1,w4,w2],[w20,w53,w9,w6,w0,w2],[w20,w24,w9,w3,w6,w2],[w20,w9,w3,w11,w0,w2],[w8,w89,w5,w0,w4,w2],[w9,w12,w11,w0,w4,w2],[w38,w9,w12,w0,w4,w2],[w9,w12,w5,w0,w2,w44],[w47,w9,w12,w5,w0,w2],[w47,w9,w3,w11,w0,w2],[w3,w58,w0,w1,w218,w2],[w219,w3,w58,w0,w1,w2],[w3,w58,w0,w1,w36,w2],[w37,w3,w58,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 129) (nx := s28_x_4) (decHints s28_P 59 [8054959516667738223,5717035569434633209,17358782537869477583,17960192611855753107,6875990195425995923,17651136385931740656,12392499760103029183,8063972492666534991,14339337823305317371,18190026786346761807,16070517610490388443,1617]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_2 : List (List Nat) := [[w3,w58,w0,w1,w29,w2],[w20,w3,w58,w0,w1,w2],[w3,w6,w0,w15,w29,w2],[w20,w3,w6,w0,w15,w2],[w3,w6,w23,w15,w4,w2],[w24,w3,w6,w15,w4,w2],[w220,w3,w6,w0,w4,w2],[w3,w6,w0,w15,w71,w2],[w72,w3,w6,w0,w15,w2],[w3,w6,w0,w15,w36,w2],[w37,w3,w6,w0,w15,w2],[w3,w6,w0,w15,w98,w2],[w99,w3,w6,w0,w15,w2],[w100,w5,w0,w15,w4,w2],[w3,w41,w0,w15,w29,w2],[w20,w3,w41,w0,w15,w2],[w3,w41,w0,w1,w98,w2],[w99,w3,w41,w0,w1,w2],[w3,w41,w221,w15,w4,w2],[w222,w3,w41,w15,w4,w2],[w3,w41,w0,w15,w223,w2],[w224,w3,w41,w0,w15,w2],[w3,w41,w0,w15,w36,w2],[w37,w3,w41,w0,w15,w2],[w3,w41,w0,w15,w98,w2],[w99,w3,w41,w0,w15,w2],[w30,w3,w0,w1,w101,w2],[w30,w3,w102,w0,w1,w2],[w30,w14,w3,w0,w29,w2],[w20,w30,w14,w3,w0,w2],[w30,w14,w3,w0,w4,w7],[w117,w14,w3,w0,w4,w7],[w14,w3,w6,w0,w4,w7],[w16,w14,w3,w0,w4,w7],[w14,w3,w5,w0,w29,w7],[w20,w14,w3,w5,w0,w7],[w14,w3,w5,w0,w4,w26],[w14,w3,w6,w0,w29,w2],[w20,w14,w3,w6,w0,w2],[w14,w3,w6,w0,w101,w2],[w14,w3,w102,w6,w0,w2],[w14,w3,w6,w23,w4,w2],[w24,w14,w3,w6,w4,w2],[w14,w3,w6,w0,w71,w2],[w72,w14,w3,w6,w0,w2],[w14,w3,w6,w0,w4,w26],[w14,w3,w6,w0,w36,w2],[w37,w14,w3,w6,w0,w2],[w14,w3,w5,w0,w101,w7],[w14,w3,w102,w5,w0,w7],[w14,w8,w5,w0,w4,w7],[w14,w3,w11,w0,w4,w7],[w38,w14,w3,w0,w4,w7],[w14,w3,w5,w0,w36,w7],[w37,w14,w3,w5,w0,w7],[w14,w3,w5,w0,w7,w44],[w47,w14,w3,w5,w0,w7],[w30,w14,w3,w148,w4,w2],[w30,w14,w3,w225,w4,w2],[w30,w14,w3,w0,w226,w2],[w30,w14,w3,w227,w0,w2],[w30,w14,w3,w0,w4,w26],[w30,w14,w3,w0,w101,w2],[w30,w14,w3,w102,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_2 : LevelN true s28_T 5 s28_d_5_2 := levelStep_fast (nl := 129) (nx := s28_x_4) (decHints s28_P 53 [17821271285162574047,13769187687715843897,17826830359675750911,8510954675589140329,2158176258892063199,17915274176326819654,18243919955307450322,8020053110632099814,14947744028955839999,431553408986498037,607]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_3 : List (List Nat) := [[w30,w14,w3,w0,w36,w2],[w37,w30,w14,w3,w0,w2],[w3,w34,w23,w1,w4,w2],[w24,w3,w34,w1,w4,w2],[w3,w34,w0,w1,w71,w2],[w72,w3,w34,w0,w1,w2],[w3,w34,w228,w1,w4,w2],[w229,w3,w34,w1,w4,w2],[w3,w34,w0,w1,w230,w2],[w231,w3,w34,w0,w1,w2],[w3,w34,w0,w1,w36,w2],[w37,w3,w34,w0,w1,w2],[w3,w34,w0,w1,w29,w2],[w20,w3,w34,w0,w1,w2],[w149,w3,w6,w1,w4,w2],[w18,w3,w23,w1,w4,w26],[w3,w232,w6,w1,w4,w2],[w33,w18,w6,w0,w1,w4],[w8,w18,w6,w0,w1,w4],[w30,w3,w116,w0,w4,w2],[w16,w8,w18,w0,w1,w4],[w153,w3,w5,w0,w1,w44],[w8,w18,w11,w0,w1,w4],[w38,w8,w18,w0,w1,w4],[w8,w18,w5,w0,w1,w44],[w47,w8,w18,w5,w0,w1],[w8,w18,w5,w0,w1,w36],[w37,w8,w18,w5,w0,w1],[w8,w18,w5,w0,w1,w29],[w20,w8,w18,w5,w0,w1],[w24,w31,w1,w4,w2,w42],[w53,w23,w1,w4,w2,w42],[w118,w3,w23,w1,w4,w2],[w20,w3,w6,w0,w63,w2],[w20,w54,w3,w6,w0,w2],[w20,w3,w6,w0,w59,w2],[w20,w3,w6,w0,w55,w2],[w24,w3,w119,w1,w4,w2],[w22,w24,w31,w1,w4,w2],[w22,w31,w0,w1,w4,w26],[w22,w3,w23,w1,w4,w26],[w22,w73,w3,w0,w1,w4],[w22,w3,w74,w0,w1,w4],[w22,w20,w27,w3,w6,w0],[w22,w8,w5,w0,w1,w50],[w22,w8,w5,w0,w1,w44],[w8,w86,w0,w1,w4,w2],[w3,w86,w0,w1,w233,w2],[w234,w3,w86,w0,w1,w2],[w3,w120,w23,w1,w4,w2],[w20,w24,w3,w31,w1,w2],[w56,w24,w3,w31,w1,w2],[w3,w23,w1,w4,w2,w154],[w45,w23,w1,w4,w2,w26],[w45,w23,w1,w4,w2],[w33,w23,w1,w4,w2,w26],[w3,w23,w25,w1,w4,w26],[w13,w3,w23,w1,w4,w26],[w12,w6,w23,w1,w4,w2],[w8,w6,w23,w1,w4,w2],[w20,w24,w3,w6,w25,w2],[w24,w12,w6,w1,w4,w2],[w24,w8,w6,w1,w4,w2],[w20,w27,w24,w3,w6,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_3 : LevelN true s28_T 5 s28_d_5_3 := levelStep_fast (nl := 129) (nx := s28_x_4) (decHints s28_P 46 [11094457427954814271,18406179768134925967,14940443224544589597,13911039255239326406,17350805719525227423,14338792478399133186,2301889092653284239,17352122768696523007,125630231]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_4 : List (List Nat) := [[w45,w6,w0,w1,w2,w155],[w156,w45,w6,w0,w1,w2],[w45,w6,w0,w1,w36,w2],[w37,w45,w6,w0,w1,w2],[w45,w6,w0,w1,w29,w2],[w20,w45,w6,w0,w1,w2],[w45,w6,w0,w1,w2,w50],[w56,w45,w6,w0,w1,w2],[w33,w6,w0,w1,w2,w155],[w156,w33,w6,w0,w1,w2],[w33,w6,w0,w1,w235,w2],[w33,w236,w6,w0,w1,w2],[w33,w6,w0,w1,w36,w2],[w37,w33,w6,w0,w1,w2],[w33,w6,w0,w1,w29,w2],[w20,w33,w6,w0,w1,w2],[w33,w6,w0,w1,w2,w50],[w56,w33,w6,w0,w1,w2],[w20,w3,w6,w0,w25,w26],[w20,w3,w6,w0,w77,w2],[w35,w3,w6,w0,w1,w4],[w73,w12,w0,w1,w4,w2],[w12,w6,w0,w1,w2,w44],[w47,w12,w6,w0,w1,w2],[w12,w6,w0,w1,w71,w2],[w72,w12,w6,w0,w1,w2],[w12,w6,w0,w1,w36,w2],[w37,w12,w6,w0,w1,w2],[w12,w6,w0,w1,w29,w2],[w20,w12,w6,w0,w1,w2],[w12,w6,w0,w1,w2,w50],[w56,w12,w6,w0,w1,w2],[w73,w8,w0,w1,w4,w2],[w8,w6,w0,w1,w2,w44],[w47,w8,w6,w0,w1,w2],[w8,w6,w0,w1,w157,w2],[w8,w158,w6,w0,w1,w2],[w8,w6,w0,w1,w71,w2],[w72,w8,w6,w0,w1,w2],[w8,w6,w0,w1,w36,w2],[w37,w8,w6,w0,w1,w2],[w8,w6,w0,w1,w29,w2],[w20,w8,w6,w0,w1,w2],[w8,w6,w0,w1,w2,w50],[w56,w8,w6,w0,w1,w2],[w13,w73,w3,w0,w1,w4],[w13,w3,w74,w0,w1,w4],[w20,w3,w78,w6,w0,w2],[w35,w16,w3,w0,w1,w4],[w12,w74,w0,w1,w4,w2],[w8,w74,w0,w1,w4,w2],[w35,w12,w5,w0,w1,w4],[w35,w8,w5,w0,w1,w4],[w8,w5,w0,w25,w1,w44],[w35,w3,w11,w0,w1,w4],[w35,w38,w3,w0,w1,w4],[w35,w3,w5,w0,w1,w44],[w47,w35,w3,w5,w0,w1],[w35,w3,w5,w0,w1,w237],[w35,w3,w5,w0,w238,w1],[w35,w3,w5,w0,w1,w36],[w35,w37,w3,w5,w0,w1],[w35,w3,w5,w0,w1,w29],[w20,w35,w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_4 : LevelN true s28_T 5 s28_d_5_4 := levelStep_fast (nl := 129) (nx := s28_x_4) (decHints s28_P 58 [18383424296962293407,1121954377850474481,17437831899104910581,18144911633290031279,2157698991266958720,18267127703796834216,1365539604786040812,18433212331213256991,17767228145044244765,18055458229830516519,17631372619802447232,16797860988122351901,1020383]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_5 : List (List Nat) := [[w239,w5,w0,w1,w4,w2],[w12,w87,w0,w1,w4,w2],[w12,w11,w0,w15,w4,w2],[w38,w12,w0,w15,w4,w2],[w12,w5,w0,w15,w2,w44],[w47,w12,w5,w0,w15,w2],[w8,w11,w0,w1,w4,w2],[w12,w11,w0,w1,w2,w44],[w47,w12,w11,w0,w1,w2],[w12,w11,w0,w1,w240,w2],[w241,w12,w11,w0,w1,w2],[w12,w11,w121,w1,w4,w2],[w103,w12,w11,w1,w4,w2],[w12,w11,w0,w1,w159,w2],[w160,w12,w11,w0,w1,w2],[w12,w11,w0,w1,w36,w2],[w37,w12,w11,w0,w1,w2],[w12,w11,w0,w1,w29,w2],[w20,w12,w11,w0,w1,w2],[w12,w11,w0,w1,w2,w50],[w56,w12,w11,w0,w1,w2],[w12,w11,w0,w1,w4,w2],[w242,w3,w0,w1,w4,w2],[w3,w243,w0,w1,w4,w2],[w3,w87,w0,w1,w2,w44],[w47,w3,w87,w0,w1,w2],[w8,w88,w0,w1,w4,w2],[w3,w88,w0,w1,w2,w44],[w47,w3,w88,w0,w1,w2],[w8,w11,w0,w1,w4,w10],[w38,w8,w0,w1,w4,w10],[w8,w5,w0,w1,w10,w44],[w47,w8,w5,w0,w1,w10],[w8,w11,w0,w1,w2,w44],[w47,w8,w11,w0,w1,w2],[w8,w11,w0,w1,w157,w2],[w8,w158,w11,w0,w1,w2],[w8,w11,w121,w1,w4,w2],[w103,w8,w11,w1,w4,w2],[w8,w11,w0,w1,w159,w2],[w160,w8,w11,w0,w1,w2],[w8,w11,w0,w1,w36,w2],[w37,w8,w11,w0,w1,w2],[w8,w11,w0,w1,w29,w2],[w20,w8,w11,w0,w1,w2],[w8,w11,w0,w1,w2,w50],[w56,w8,w11,w0,w1,w2],[w13,w8,w5,w0,w1,w44],[w13,w8,w5,w0,w1,w50],[w47,w103,w3,w11,w1,w2],[w244,w5,w0,w1,w4,w2],[w122,w3,w0,w1,w161,w2],[w122,w3,w0,w1,w162,w2],[w35,w3,w5,w0,w1,w161],[w35,w3,w5,w0,w1,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_5 : LevelN true s28_T 5 s28_d_5_5 := levelStep_fast (nl := 129) (nx := s28_x_4) (decHints s28_P 36 [2259388089327547519,17771731143406601721,7706889840431009681,14564073442642359647,15397660856831965999,1083993089253187064,10050618949388597464,1924259723]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5 : List (List Nat) := ((s28_d_5_0 ++ (s28_d_5_1 ++ s28_d_5_2)) ++ (s28_d_5_3 ++ (s28_d_5_4 ++ s28_d_5_5)))
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append (LevelN_append s28_l_5_0 (LevelN_append s28_l_5_1 s28_l_5_2)) (LevelN_append s28_l_5_3 (LevelN_append s28_l_5_4 s28_l_5_5)))
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 375 = s28_d_5.length := by decide +kernel
def s28_d_6_0 : List (List Nat) := [[w3,w5,w0,w123,w4,w2,w7],[w13,w3,w5,w0,w123,w4,w2],[w3,w5,w0,w1,w4,w2,w245],[w246,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w247],[w248,w3,w5,w0,w1,w4,w2],[w40,w104,w5,w0,w1,w4,w2],[w104,w3,w5,w0,w4,w2,w7],[w13,w104,w3,w5,w0,w4,w2],[w3,w5,w0,w249,w1,w4,w2],[w250,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w251,w4,w2],[w252,w3,w5,w0,w1,w4,w2],[w8,w52,w5,w0,w1,w4,w2],[w253,w3,w5,w0,w1,w4,w2],[w52,w61,w5,w0,w1,w4,w2],[w254,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w255],[w256,w3,w5,w0,w1,w4,w2],[w18,w124,w5,w0,w1,w4,w2],[w40,w124,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w257],[w258,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w125,w7],[w27,w3,w5,w0,w1,w4,w125],[w3,w5,w0,w259,w1,w4,w2],[w260,w3,w5,w0,w1,w4,w2],[w64,w18,w5,w0,w1,w4,w7],[w3,w5,w0,w1,w261,w4,w2],[w3,w262,w5,w0,w1,w4,w2],[w263,w3,w5,w0,w1,w4,w2],[w264,w3,w5,w0,w1,w4,w2],[w3,w6,w0,w1,w4,w2,w90],[w16,w3,w0,w1,w4,w2,w90],[w3,w5,w0,w25,w1,w4,w90],[w13,w3,w5,w0,w1,w4,w90],[w43,w5,w0,w1,w17,w4,w2],[w43,w5,w0,w1,w4,w2],[w28,w6,w0,w1,w17,w4,w2],[w16,w28,w0,w1,w17,w4,w2],[w28,w49,w0,w1,w17,w4,w2],[w69,w28,w0,w1,w17,w4,w2],[w28,w5,w0,w1,w65,w4,w2],[w40,w28,w6,w0,w1,w4,w2],[w16,w40,w28,w0,w1,w4,w2],[w28,w5,w31,w0,w1,w4,w2],[w28,w6,w31,w0,w1,w4,w2],[w28,w3,w6,w23,w1,w4,w2],[w24,w28,w3,w6,w1,w4,w2],[w3,w5,w265,w0,w1,w4,w2],[w266,w3,w5,w0,w1,w4,w2],[w28,w126,w5,w0,w1,w4,w2],[w28,w5,w0,w1,w77,w4,w2],[w267,w3,w5,w0,w1,w4,w2],[w8,w28,w5,w0,w1,w4,w2],[w28,w3,w11,w0,w1,w4,w2],[w28,w61,w5,w0,w1,w4,w2],[w3,w89,w5,w0,w1,w4,w2],[w28,w3,w81,w0,w1,w4,w2],[w9,w6,w0,w1,w17,w4,w2],[w16,w9,w0,w1,w17,w4,w2],[w9,w5,w0,w17,w4,w2,w7],[w13,w9,w5,w0,w17,w4,w2],[w3,w6,w23,w1,w17,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_0 : LevelN true s28_T 6 s28_d_6_0 := levelStep_fast (nl := 375) (nx := s28_x_5) (decHints s28_P 117 [12432811995226637360,3943080969986113899,622493119451770929,13148593957170776224,11742132741053937268,18180863462357662287,16115279469890465704,8434484832482097952,5236928852250267403,18092312895891616906,17852167714628498058,1043460985778]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_1 : List (List Nat) := [[w24,w3,w6,w1,w17,w4,w2],[w76,w3,w6,w0,w1,w4,w2],[w76,w3,w0,w1,w17,w4,w2],[w76,w3,w0,w1,w4,w2],[w3,w6,w0,w17,w4,w2,w7],[w13,w3,w6,w0,w17,w4,w2],[w3,w6,w0,w1,w4,w2,w75],[w62,w3,w6,w0,w1,w4,w2],[w3,w97,w0,w1,w17,w4,w2],[w3,w97,w0,w1,w4,w2],[w16,w3,w0,w17,w4,w2,w7],[w13,w16,w3,w0,w17,w4,w2],[w16,w3,w0,w1,w4,w2,w75],[w62,w16,w3,w0,w1,w4,w2],[w3,w49,w0,w17,w4,w2,w7],[w13,w3,w49,w0,w17,w4,w2],[w3,w49,w0,w1,w105,w4,w2],[w62,w3,w49,w0,w1,w4,w2],[w3,w49,w0,w25,w1,w4,w2],[w3,w49,w0,w1,w4,w2,w7],[w13,w3,w49,w0,w1,w4,w2],[w27,w3,w49,w0,w1,w4,w2],[w69,w3,w0,w17,w4,w2,w7],[w13,w69,w3,w0,w17,w4,w2],[w69,w3,w0,w1,w105,w4,w2],[w62,w69,w3,w0,w1,w4,w2],[w3,w5,w0,w17,w127,w4,w2],[w128,w3,w5,w0,w17,w4,w2],[w268,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w269,w4,w2],[w270,w3,w5,w0,w1,w4,w2],[w3,w11,w0,w1,w17,w4,w2],[w13,w3,w5,w0,w17,w4,w7],[w62,w3,w5,w0,w1,w4,w7],[w12,w5,w0,w17,w4,w2,w7],[w8,w5,w0,w17,w4,w2,w7],[w3,w11,w0,w17,w4,w2,w7],[w38,w3,w0,w17,w4,w2,w7],[w3,w5,w0,w105,w17,w4,w7],[w62,w3,w5,w0,w17,w4,w7],[w3,w5,w0,w1,w129,w4,w2],[w13,w3,w5,w0,w129,w4,w2],[w3,w5,w0,w129,w17,w4,w2],[w3,w81,w0,w1,w17,w4,w2],[w62,w27,w3,w5,w0,w1,w4],[w3,w79,w0,w25,w1,w4,w2],[w3,w79,w0,w1,w4,w2,w7],[w13,w3,w79,w0,w1,w4,w2],[w27,w3,w79,w0,w1,w4,w2],[w3,w6,w0,w1,w4,w2,w80],[w16,w3,w0,w1,w4,w2,w80],[w3,w5,w0,w1,w4,w80,w7],[w27,w3,w5,w0,w1,w4,w80],[w9,w43,w5,w0,w1,w4,w2],[w32,w9,w5,w0,w1,w4,w10],[w32,w9,w19,w5,w0,w1,w4],[w32,w9,w6,w0,w1,w4,w2],[w32,w16,w9,w0,w1,w4,w2],[w3,w6,w97,w0,w1,w4,w2],[w32,w3,w6,w23,w1,w4,w2],[w32,w24,w3,w6,w1,w4,w2],[w32,w100,w5,w0,w1,w4,w2],[w3,w5,w271,w0,w1,w4,w2],[w32,w5,w163,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_1 : LevelN true s28_T 6 s28_d_6_1 := levelStep_fast (nl := 375) (nx := s28_x_5) (decHints s28_P 122 [6987633004055558415,12915848346930838031,11598475005667550196,8007951842281584143,14395689392881775353,11077686253981517259,14683335989246319804,13581997692958395333,17631648617981496156,411870317424351371,17703833691911229259,17337726134451310432,16117250635433840433,17833977507460152880,13185343126694387688,18036815331873455039,3493934537979493618,0]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_2 : List (List Nat) := [[w272,w3,w5,w0,w1,w4,w2],[w32,w8,w5,w0,w1,w4,w2],[w32,w3,w11,w0,w1,w4,w2],[w32,w78,w5,w0,w1,w4,w2],[w32,w3,w81,w0,w1,w4,w2],[w130,w3,w5,w0,w1,w4,w10],[w130,w3,w19,w5,w0,w1,w4],[w3,w19,w5,w0,w1,w4,w10],[w9,w18,w5,w0,w1,w4,w10],[w9,w3,w5,w0,w4,w10,w7],[w13,w9,w3,w5,w0,w4,w10],[w9,w3,w6,w0,w1,w4,w10],[w16,w9,w3,w0,w1,w4,w10],[w18,w5,w0,w1,w4,w10],[w8,w5,w0,w1,w4,w2,w10],[w3,w6,w0,w1,w4,w2,w10],[w16,w3,w0,w1,w4,w2,w10],[w3,w82,w5,w0,w1,w4,w10],[w51,w3,w5,w0,w1,w4,w10],[w3,w5,w0,w25,w1,w4,w10],[w3,w5,w0,w1,w4,w10,w7],[w13,w3,w5,w0,w1,w4,w10],[w27,w3,w5,w0,w1,w4,w10],[w8,w5,w0,w1,w4,w10],[w3,w6,w5,w0,w1,w4,w10],[w3,w6,w0,w1,w4,w10],[w39,w3,w5,w0,w1,w4,w10],[w16,w3,w0,w1,w4,w10],[w3,w273,w5,w0,w1,w4,w10],[w274,w3,w5,w0,w1,w4,w10],[w3,w5,w0,w55,w1,w4,w10],[w91,w3,w6,w0,w1,w4,w2],[w91,w16,w3,w0,w1,w4,w2],[w70,w9,w3,w0,w1,w4,w2],[w9,w3,w19,w5,w0,w4,w7],[w13,w9,w3,w19,w5,w0,w4],[w9,w3,w19,w275,w0,w1,w4],[w70,w9,w3,w19,w0,w1,w4],[w9,w3,w19,w5,w276,w1,w4],[w152,w9,w3,w19,w5,w1,w4],[w9,w14,w3,w19,w5,w0,w4],[w9,w3,w19,w6,w0,w1,w4],[w16,w9,w3,w19,w0,w1,w4],[w3,w19,w6,w5,w0,w1,w4],[w3,w19,w6,w0,w1,w4],[w39,w3,w19,w5,w0,w1,w4],[w16,w3,w19,w0,w1,w4],[w9,w5,w0,w1,w277,w4,w2],[w9,w5,w0,w1,w15,w4,w2],[w9,w5,w0,w15,w4,w2],[w9,w18,w6,w0,w1,w4,w2],[w16,w9,w18,w0,w1,w4,w2],[w9,w18,w5,w0,w1,w4,w7],[w9,w5,w0,w1,w65,w4,w2],[w9,w40,w6,w0,w1,w4,w2],[w16,w9,w40,w0,w1,w4,w2],[w9,w6,w31,w0,w1,w4,w2],[w53,w9,w6,w0,w1,w4,w2],[w9,w3,w6,w23,w1,w4,w2],[w24,w9,w3,w6,w1,w4,w2],[w9,w3,w6,w0,w4,w2,w7],[w13,w9,w3,w6,w0,w4,w2],[w16,w9,w3,w0,w4,w2,w7],[w13,w16,w9,w3,w0,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_2 : LevelN true s28_T 6 s28_d_6_2 := levelStep_fast (nl := 375) (nx := s28_x_5) (decHints s28_P 284 [1121390863069936563,7733230449320576107,15851755842875575675,7286251036696584607,1007838660159558111,1583929256825281392,17352204392942141375,10073842019133778716,5052461958660487999,8575099744822583143,12928502848544522742,13031091637341041879,2252348262965368758,16356633403153766325,18176348873244341199,14184004697281967141,11096429350742905852,8205337648027191967,18131219381438848500,3444131089707144989,1065380790058929344,4753268892862185695,7443741459760002335,719907205327253551,10663611327119824882,16087420406233866092,12651725294190590016,17415141556017231536,4674574321091071916,7792070951581257209,17704265642438254107,17685449899922925597,14974447830784139228,2518127283010084342,12839519484128484187,6850427396610585573,12614944424232686323,9162566508187557364,13339093175769832947,10511317940450398687,6915591682010330621,2304514797900600049,17690090905104162290,824253836443926362,5819791961689356703,11664138303240270007,5185244195595456950,19275]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_3 : List (List Nat) := [[w3,w5,w278,w0,w1,w4,w2],[w9,w3,w5,w0,w127,w4,w2],[w128,w9,w3,w5,w0,w4,w2],[w279,w3,w5,w0,w1,w4,w2],[w9,w3,w11,w0,w1,w4,w2],[w13,w9,w3,w5,w0,w4,w7],[w9,w3,w89,w5,w0,w4,w2],[w3,w89,w5,w0,w4,w2,w7],[w9,w12,w5,w0,w4,w2,w7],[w9,w8,w5,w0,w4,w2,w7],[w9,w3,w11,w0,w4,w2,w7],[w38,w9,w3,w0,w4,w2,w7],[w13,w9,w61,w5,w0,w4,w2],[w13,w9,w131,w5,w0,w4,w2],[w9,w3,w81,w0,w1,w4,w2],[w3,w58,w0,w1,w4,w2],[w3,w6,w5,w0,w15,w4,w2],[w3,w6,w0,w1,w15,w4,w2],[w3,w6,w0,w15,w4,w2],[w39,w3,w5,w0,w15,w4,w2],[w16,w3,w0,w1,w15,w4,w2],[w16,w3,w0,w15,w4,w2],[w3,w41,w0,w1,w15,w4,w2],[w115,w3,w0,w1,w15,w4,w2],[w3,w41,w5,w0,w15,w4,w2],[w3,w41,w0,w15,w4,w2],[w280,w3,w5,w0,w15,w4,w2],[w115,w3,w0,w15,w4,w2],[w30,w14,w3,w0,w1,w4,w2],[w117,w14,w3,w0,w1,w4,w2],[w14,w3,w5,w0,w1,w4,w7],[w14,w3,w6,w5,w0,w4,w2],[w14,w3,w6,w0,w1,w4,w2],[w14,w3,w6,w0,w4,w2],[w39,w14,w3,w5,w0,w4,w2],[w16,w14,w3,w0,w1,w4,w2],[w16,w14,w3,w0,w4,w2],[w14,w3,w5,w0,w4,w7],[w30,w14,w3,w5,w0,w4,w2],[w30,w14,w3,w0,w4,w2],[w117,w14,w3,w0,w4,w2],[w14,w281,w3,w5,w0,w4,w2],[w3,w5,w34,w0,w1,w4,w2],[w18,w3,w5,w0,w1,w4,w26],[w3,w6,w34,w0,w1,w4,w2],[w3,w34,w0,w1,w4,w2],[w18,w3,w6,w23,w1,w4,w2],[w24,w18,w3,w6,w1,w4,w2],[w18,w3,w6,w0,w1,w4,w26],[w18,w3,w6,w0,w1,w4,w7],[w3,w282,w5,w0,w1,w4,w2],[w18,w100,w5,w0,w1,w4,w2],[w3,w116,w0,w1,w4,w2],[w16,w18,w3,w0,w1,w4,w7],[w153,w3,w5,w0,w1,w4,w7],[w8,w18,w5,w0,w1,w4,w7],[w8,w18,w5,w0,w1,w4],[w18,w3,w11,w0,w1,w4,w7],[w38,w18,w3,w0,w1,w4,w7],[w118,w3,w5,w0,w1,w4,w2],[w6,w31,w0,w1,w4,w2,w42],[w53,w6,w0,w1,w4,w2,w42],[w3,w6,w23,w1,w4,w2,w42],[w24,w3,w6,w1,w4,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_3 : LevelN true s28_T 6 s28_d_6_3 := levelStep_fast (nl := 375) (nx := s28_x_5) (decHints s28_P 410 [2006059852626928778,18097344647149363679,14564073442642359647,6591850793435312027,16068881745547687519,1953982460098969249,1106578442913231327,13345841012218492411,10841767250560414900,2159390119480390495,16117008649743715211,2161078970951269297,5447448001655806955,3528134488099172655,17018842359041831161,3799228836354931184,17492507739538112991,14048050495873563677,1126453372182229919,2158563285609820411,17852796241611788124,16117290124988877853,10596848461287635905,1063680190060753679,18213083882179638175,18166956580507737117,17915269795473328559,16090550006189519493,12101696321035122129,2158545518589301215,17531169290757201789,16076608199324572957,2161114155356912593,16072817044274405357,17705472041289888225,8140538126439849938,17915269795379875659,12635794141267057578,16098999535279244793,2159161420843709665,16275901429907054462,15122990730964876026,18150033488390590246,16135867491168538141,17433960888547786721,1963320891834047386,1040600581000335131,15201258837735452507,17510290074384055599,5103105080944180016,1107636971223584268,4130003107762347507,16109865776299690343,16083215820974323953,2160867864517409521,1953435367691640799,2157227378496303583,206897351343857515,2157328803781684721,2157237464988770171,17969098827768193021,17633983983297183789,283814934833330461,18041143009372928607,3311411998200848131,17645630487914787424,16113930014249943085,206987922684726018,15000923023108746740,17717688631709008607,17334405504123764781,1359824501667266861,1296846479105]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_4 : List (List Nat) := [[w3,w6,w0,w1,w4,w2,w283],[w118,w3,w6,w0,w1,w4,w2],[w3,w6,w0,w63,w1,w4,w2],[w54,w3,w6,w0,w1,w4,w2],[w3,w5,w0,w1,w284,w4,w2],[w16,w3,w0,w63,w1,w4,w2],[w54,w16,w3,w0,w1,w4,w2],[w3,w11,w0,w1,w4,w2,w42],[w3,w5,w0,w63,w4,w2,w7],[w54,w3,w5,w0,w4,w2,w7],[w13,w3,w5,w0,w63,w4,w2],[w13,w54,w3,w5,w0,w4,w2],[w3,w164,w0,w1,w4,w2,w42],[w54,w3,w285,w0,w1,w4,w2],[w54,w3,w164,w0,w1,w4,w2],[w3,w6,w0,w1,w59,w4,w2],[w16,w3,w0,w1,w59,w4,w2],[w3,w286,w0,w1,w59,w4,w2],[w287,w3,w0,w1,w59,w4,w2],[w3,w5,w0,w59,w4,w2,w7],[w13,w3,w5,w0,w59,w4,w2],[w3,w6,w0,w55,w1,w4,w2],[w16,w3,w0,w55,w1,w4,w2],[w27,w3,w5,w0,w55,w1,w4],[w3,w5,w0,w55,w1,w4,w7],[w3,w5,w0,w55,w4,w2,w7],[w13,w3,w5,w0,w55,w4,w2],[w3,w119,w5,w0,w1,w4,w2],[w22,w5,w31,w0,w1,w4,w2],[w22,w3,w5,w0,w1,w4,w26],[w3,w6,w119,w0,w1,w4,w2],[w22,w6,w31,w0,w1,w4,w2],[w22,w3,w6,w23,w1,w4,w2],[w22,w24,w3,w6,w1,w4,w2],[w22,w3,w6,w0,w1,w4,w26],[w22,w132,w3,w6,w0,w1,w4],[w22,w3,w6,w0,w1,w4,w7],[w22,w27,w3,w6,w0,w1,w4],[w288,w3,w5,w0,w1,w4,w2],[w22,w16,w3,w0,w1,w4,w7],[w22,w27,w16,w3,w0,w1,w4],[w22,w126,w5,w0,w1,w4,w2],[w22,w8,w5,w0,w1,w4,w2],[w22,w3,w11,w0,w1,w4,w2],[w22,w8,w5,w0,w1,w4,w7],[w22,w3,w11,w0,w1,w4,w7],[w22,w38,w3,w0,w1,w4,w7],[w22,w61,w5,w0,w1,w4,w2],[w8,w5,w0,w1,w65,w4,w2],[w3,w6,w0,w1,w65,w4,w2],[w16,w3,w0,w1,w65,w4,w2],[w3,w86,w0,w1,w65,w4,w2],[w289,w3,w0,w1,w65,w4,w2],[w133,w3,w6,w0,w1,w4,w2],[w16,w133,w3,w0,w1,w4,w2],[w3,w5,w120,w0,w1,w4,w2],[w3,w6,w120,w0,w1,w4,w2],[w40,w3,w6,w23,w1,w4,w2],[w24,w40,w3,w6,w1,w4,w2],[w290,w3,w5,w0,w1,w4,w2],[w165,w3,w5,w0,w1,w4,w2],[w45,w5,w0,w1,w4,w2,w26],[w33,w5,w0,w1,w4,w2,w26],[w33,w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_4 : LevelN true s28_T 6 s28_d_6_4 := levelStep_fast (nl := 375) (nx := s28_x_5) (decHints s28_P 122 [10318078757781561260,10879307876539641341,1359888284306378975,8508107849874277269,3310158954886024390,17334686984217496689,509715591200706544,11614212873504953055,3313544177797427247,3436578551332064465,14803315679874330099,2273136640017693116,157052573150770610,7474570355346124275,8296439395712788327,13886757141147168246,17931857698954873930,9291182061694084224,528269]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_5 : List (List Nat) := [[w3,w5,w0,w25,w1,w4,w26],[w13,w3,w5,w0,w1,w4,w26],[w12,w6,w5,w0,w1,w4,w2],[w8,w6,w5,w0,w1,w4,w2],[w24,w3,w31,w1,w4,w2],[w3,w31,w0,w1,w4,w2,w26],[w165,w3,w6,w0,w1,w4,w2],[w3,w6,w0,w1,w4,w2,w154],[w53,w3,w23,w1,w4,w2],[w3,w23,w1,w4,w2,w26],[w3,w6,w23,w25,w1,w4,w2],[w3,w6,w23,w1,w4,w2,w7],[w13,w3,w6,w23,w1,w4,w2],[w27,w3,w6,w23,w1,w4,w2],[w24,w3,w6,w25,w1,w4,w2],[w24,w3,w6,w1,w4,w2,w7],[w13,w24,w3,w6,w1,w4,w2],[w27,w24,w3,w6,w1,w4,w2],[w45,w6,w0,w1,w4,w2,w26],[w45,w6,w0,w1,w4,w2],[w33,w3,w6,w0,w1,w4,w2],[w33,w6,w0,w1,w4,w2,w26],[w33,w6,w0,w1,w4,w2],[w3,w6,w0,w25,w1,w4,w26],[w13,w3,w6,w0,w1,w4,w26],[w3,w291,w6,w0,w1,w4,w2],[w13,w132,w3,w6,w0,w1,w4],[w3,w6,w0,w1,w77,w4,w2],[w3,w6,w0,w25,w1,w4,w7],[w12,w6,w0,w1,w4,w2,w7],[w12,w6,w0,w1,w4,w2],[w8,w3,w6,w0,w1,w4,w2],[w8,w6,w0,w1,w4,w2,w7],[w8,w6,w0,w1,w4,w2],[w73,w3,w6,w0,w1,w4,w2],[w73,w3,w0,w1,w4,w2,w7],[w73,w3,w0,w1,w4,w2],[w13,w3,w6,w0,w1,w4,w7],[w3,w61,w6,w0,w1,w4,w2],[w13,w27,w3,w6,w0,w1,w4],[w3,w78,w6,w0,w1,w4,w2],[w3,w6,w74,w0,w1,w4,w2],[w3,w74,w0,w1,w4,w2],[w292,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w134,w7],[w27,w3,w5,w0,w1,w4,w134],[w39,w12,w5,w0,w1,w4,w2],[w39,w8,w5,w0,w1,w4,w2],[w16,w3,w0,w1,w77,w4,w2],[w16,w3,w0,w25,w1,w4,w7],[w3,w74,w0,w1,w4,w2,w7],[w16,w12,w0,w1,w4,w2,w7],[w16,w12,w0,w1,w4,w2],[w16,w8,w3,w0,w1,w4,w2],[w16,w8,w0,w1,w4,w2,w7],[w16,w8,w0,w1,w4,w2],[w13,w16,w3,w0,w1,w4,w7],[w16,w3,w61,w0,w1,w4,w2],[w13,w27,w16,w3,w0,w1,w4],[w16,w3,w78,w0,w1,w4,w2],[w3,w5,w293,w0,w1,w4,w2],[w294,w3,w5,w0,w1,w4,w2],[w295,w3,w5,w0,w1,w4,w2],[w296,w3,w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_5 : LevelN true s28_T 6 s28_d_6_5 := levelStep_fast (nl := 375) (nx := s28_x_5) (decHints s28_P 330 [17370210025946994680,13242777223608487684,17690091988722368688,3313458932925530413,17983205317942426690,1108498975238939181,3311377114499854847,5047958072660528913,1165855194203681567,3312154396170261215,5900858532273524610,16114492942938672629,1005445547805727522,13232189165325782886,15145038348624989680,12839182782815762207,17345457768522363919,1081758909324059181,17345382314426174322,2534953894433002285,17433649563256959711,17348082028595651295,16096760024296014637,466459971969480498,3665809347713368799,15217096011386400250,14612967938274287532,301177344073346554,17528818046161994463,802449099178615341,17446773630015193823,16831128251687466029,5409103677719981553,18177337010979226335,16137573934842237997,3310197845900783698,3311081269402401088,18333983856112361285,13475665075257688109,5971638063385993147,14208288732781817337,8211878398712959711,16101545092092850703,17527819395116626514,11345124994798296352,6583124858077041167,445282705265208819,5542573523360472859,18163825555477574923,16946250781251808576,576937598411283276,3904042958463902201,17321652638276936415,10452733741867152941,17358296961552281871,207108853084786577,18138264598762368502,16132729560880626465,4039602975711745538,18398012782834377439,218600746996442637]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_6 : List (List Nat) := [[w3,w5,w0,w135,w4,w2,w7],[w13,w3,w5,w0,w135,w4,w2],[w3,w5,w0,w136,w4,w2,w7],[w13,w3,w5,w0,w136,w4,w2],[w51,w12,w5,w0,w1,w4,w2],[w51,w8,w5,w0,w1,w4,w2],[w12,w5,w0,w25,w1,w4,w7],[w8,w5,w0,w25,w1,w4,w7],[w3,w11,w0,w25,w1,w4,w7],[w38,w3,w0,w25,w1,w4,w7],[w35,w3,w5,w0,w1,w4,w7],[w35,w3,w5,w0,w1,w4],[w12,w5,w0,w1,w4,w2,w75],[w8,w12,w5,w0,w1,w4,w2],[w12,w3,w11,w0,w1,w4,w2],[w38,w12,w3,w0,w1,w4,w2],[w12,w5,w0,w15,w4,w2,w7],[w12,w11,w5,w0,w1,w4,w2],[w12,w11,w0,w1,w4,w2,w7],[w12,w11,w0,w1,w4,w2],[w137,w12,w5,w0,w1,w4,w2],[w38,w12,w0,w1,w4,w2,w7],[w38,w12,w0,w1,w4,w2],[w13,w12,w5,w0,w1,w4,w7],[w13,w12,w5,w0,w1,w4,w2],[w3,w11,w0,w1,w4,w2,w75],[w38,w3,w0,w1,w4,w2,w75],[w3,w87,w0,w1,w4,w2,w7],[w3,w88,w0,w1,w4,w2,w7],[w106,w8,w5,w0,w1,w4,w2],[w106,w3,w11,w0,w1,w4,w2],[w106,w38,w3,w0,w1,w4,w2],[w8,w3,w11,w0,w1,w4,w2],[w38,w8,w3,w0,w1,w4,w2],[w8,w5,w0,w1,w4,w10,w7],[w8,w11,w5,w0,w1,w4,w2],[w8,w11,w0,w1,w4,w2,w7],[w8,w11,w0,w1,w4,w2],[w137,w8,w5,w0,w1,w4,w2],[w38,w8,w0,w1,w4,w2,w7],[w38,w8,w0,w1,w4,w2],[w13,w8,w5,w0,w1,w4,w7],[w13,w8,w5,w0,w1,w4,w2],[w8,w297,w5,w0,w1,w4,w2],[w3,w11,w121,w1,w4,w2,w7],[w103,w3,w11,w1,w4,w2,w7],[w13,w3,w11,w0,w1,w4,w7],[w13,w3,w11,w0,w1,w4,w2],[w298,w5,w0,w1,w4,w2,w7],[w299,w5,w0,w1,w4,w2,w7],[w13,w38,w3,w0,w1,w4,w7],[w166,w61,w5,w0,w1,w4,w2],[w91,w131,w5,w0,w1,w4,w2],[w13,w122,w3,w0,w1,w4,w2],[w13,w35,w3,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_6 : LevelN true s28_T 6 s28_d_6_6 := levelStep_fast (nl := 375) (nx := s28_x_5) (decHints s28_P 209 [3311943287340660744,7124578259708338038,10821578583179668981,18186344218823910111,16079590055280105005,3310272032350797410,1229261893776105239,1966028880606535627,11197627033941134571,17758501846201430751,17735118054859175725,8277500863703910189,16120403923084717562,5448918904878267506,17402717136337466079,16089160192677062701,17835063470340306306,17963612020414314541,5833955195342622480,2256577325092108575,9430404776209664793,3477749642510740984,14424450954885235423,8277589924354645808,3312259948602063794,8020043494561341336,13331463915972865533,1814370738513653238,17923430754343359199,5273138550865098797,18411523869479637727,12835128293651873837,13343596779692174843,18343970356105876191,8277353265841043757,13511072458903858680,10583319455670710815,17931098471554625008,11736252866974577792,7353798464055487986,16958465887217513487,15830224488823497439,10517329070218379512,3312033187601460723,11736233491780788058,8]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6 : List (List Nat) := ((s28_d_6_0 ++ (s28_d_6_1 ++ s28_d_6_2)) ++ ((s28_d_6_3 ++ s28_d_6_4) ++ (s28_d_6_5 ++ s28_d_6_6)))
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := (LevelN_append (LevelN_append s28_l_6_0 (LevelN_append s28_l_6_1 s28_l_6_2)) (LevelN_append (LevelN_append s28_l_6_3 s28_l_6_4) (LevelN_append s28_l_6_5 s28_l_6_6)))
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 439 = s28_d_6.length := by decide +kernel
def s28_d_7_0 : List (List Nat) := [[w3,w5,w0,w1,w123,w4,w2],[w104,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w300],[w40,w52,w5,w0,w1,w4,w2],[w52,w3,w5,w0,w25,w1,w4,w2],[w52,w3,w5,w0,w1,w4,w2,w7],[w13,w52,w3,w5,w0,w1,w4,w2],[w27,w52,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w301,w4,w2],[w3,w124,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w125],[w64,w18,w5,w0,w1,w4,w2],[w64,w40,w5,w0,w1,w4,w2],[w64,w3,w5,w0,w25,w1,w4,w2],[w64,w3,w5,w0,w1,w4,w2,w7],[w13,w64,w3,w5,w0,w1,w4,w2],[w27,w64,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w90],[w28,w5,w0,w1,w17,w4,w2],[w40,w28,w5,w0,w1,w4,w2],[w28,w3,w6,w5,w0,w1,w4,w2],[w28,w3,w6,w0,w1,w4,w2],[w39,w28,w3,w5,w0,w1,w4,w2],[w16,w28,w3,w0,w1,w4,w2],[w28,w3,w82,w5,w0,w1,w4,w2],[w51,w28,w3,w5,w0,w1,w4,w2],[w28,w3,w5,w0,w25,w1,w4,w2],[w28,w3,w5,w0,w1,w4,w2,w7],[w13,w28,w3,w5,w0,w1,w4,w2],[w27,w28,w3,w5,w0,w1,w4,w2],[w9,w5,w0,w1,w17,w4,w2],[w3,w6,w5,w0,w1,w17,w4,w2],[w3,w6,w0,w1,w17,w4,w2],[w39,w3,w5,w0,w1,w17,w4,w2],[w16,w3,w0,w1,w17,w4,w2],[w3,w49,w5,w0,w1,w17,w4,w2],[w3,w49,w0,w1,w17,w4,w2],[w3,w49,w0,w1,w4,w2],[w69,w3,w0,w1,w17,w4,w2],[w3,w82,w5,w0,w1,w17,w4,w2],[w51,w3,w5,w0,w1,w17,w4,w2],[w3,w5,w0,w25,w1,w17,w4,w2],[w3,w5,w0,w1,w17,w4,w2,w7],[w3,w5,w0,w17,w4,w2,w7],[w13,w3,w5,w0,w1,w17,w4,w2],[w13,w3,w5,w0,w17,w4,w2],[w27,w3,w5,w0,w1,w17,w4,w2],[w3,w5,w0,w1,w105,w17,w4,w2],[w3,w5,w0,w1,w4,w2,w75],[w62,w3,w5,w0,w1,w17,w4,w2],[w62,w3,w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_0 : LevelN true s28_T 7 s28_d_7_0 := levelStep_fast (nl := 439) (nx := s28_x_6) (decHints s28_P 1131 [216175805772010257,8970109614677504707,9991313805350321152,3536272095649440498,3115148623180841728,17476220530117965824,15881646191305170868,14190876571136279264,5697352665027181199,12466154142738493746,4263759851818070016,8009385792933673771,17397651466421773047,3680090709763303181,5721525638383596111,4545246768840793362,4540278394416265201,733818799940596234,8000208279942117311,10324210164826169848,5721630569249513226,3458884360639550530,10444888445669305648,2930306306213415183,1376429545180690799,14051384766058785795,17870330854801867582,17476402032493106957,17014052660760769565,1007523047798599916,8133385538346475415,3545229091114595066,8133272434783355837,16085498027222437373,10352642771320176240,8133435085089117950,1278178593632357886,3688785589856170177,17858972404154320353,8045100465726889778,13781317514339169019,17371584649654120264,17383802603676917011,17296355289993281299,10876239002143498427,10306051258761332464,2350604621522708223,1382370612186492976,990734742139829038,12876495980275299075,17474211848603808435,1733307799941848857,16107713465560498399,17749212883723125376,17392818192636802333,9286220181435113467,1005851787345268213,7497918888504195944,1927840871534424571,9286257460318810388,9803764096733548023,14944917393199135739,11443044529402261264,7156102207581991689,14923694136898451321,7052454470049593745,1008385065818552817,9286413695649374200,17874222325570211326,14487776552889514460,14174247545547833038,7669875869643497325,13492585864112108726,13190475345841221860,17974112021422633183,12639072211180758797,315778699517436927,17445642131525981937,17378531255532849421,17776424834085936581,14267055967189429222,18292600329450299869,12823703251148095445,15879450392197398223,2283341697285426685,16088025534195189790,18055176173340457616,1005600020319156493,17785892612739227561,17003723230150458436,12247996325560304633,16088861125229095980,3455089537390409073,10493632679091964767,1005922988472858057,11464871033039146778,1877426202358521339,17493602745293549332,3182922311319628882,5935704889475415883,14683061723020178699,1726486656223005173,17594442473328195535,8949826928373785621,10637747691565559620,11523008993868516852,17621727769886737871,10699459815658170893,330052209050162324,14929288032975586094,14394244241829982967,17507689879280684539,1005934128570285148,6682491714528726842,13563168576963141564,2184174627017010988,14682981066559148213,12114109565483559669,1797294467778616820,14917062717215667247,3529960366442038526,4967630777613928911,1944604429418053628,17915564684644409259,18429942579353809426,1482211041029734337,9180902243542103215,2157848712454285554,9947873848480371353,16074180704078787215,11459407327636290193,3414567036347264253,1007840806693630225,4599849290741198762,2751604874399447550,2157999678655434226,17376033668814966745,13732002083934043204,4032462307251391225,17920355239786247055,1005220822064922553,17560295477354749914,1005508875268381197,17598091016955551706,10511322494173913442,12948605611754656841,16077367616923050675,16084870711608146289,16134460072485515440,3731632]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_1 : List (List Nat) := [[w3,w79,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w80],[w32,w9,w5,w0,w1,w4,w2],[w32,w3,w6,w5,w0,w1,w4,w2],[w32,w3,w6,w0,w1,w4,w2],[w32,w39,w3,w5,w0,w1,w4,w2],[w32,w16,w3,w0,w1,w4,w2],[w32,w3,w82,w5,w0,w1,w4,w2],[w51,w32,w3,w5,w0,w1,w4,w2],[w32,w3,w5,w0,w25,w1,w4,w2],[w32,w3,w5,w0,w1,w4,w2,w7],[w13,w32,w3,w5,w0,w1,w4,w2],[w32,w27,w3,w5,w0,w1,w4,w2],[w9,w130,w3,w5,w0,w1,w4,w2],[w9,w3,w5,w0,w1,w4,w2,w10],[w9,w3,w5,w0,w1,w4,w10],[w3,w5,w0,w1,w4,w2,w10],[w3,w5,w0,w1,w4,w10],[w91,w3,w5,w0,w1,w4,w2],[w9,w3,w19,w5,w0,w1,w4,w2],[w9,w3,w19,w5,w0,w1,w4],[w3,w19,w5,w0,w1,w4],[w9,w18,w5,w0,w1,w4,w2],[w9,w40,w5,w0,w1,w4,w2],[w9,w3,w6,w5,w0,w1,w4,w2],[w9,w3,w6,w0,w1,w4,w2],[w39,w9,w3,w5,w0,w1,w4,w2],[w16,w9,w3,w0,w1,w4,w2],[w9,w3,w82,w5,w0,w1,w4,w2],[w51,w9,w3,w5,w0,w1,w4,w2],[w9,w3,w5,w0,w25,w1,w4,w2],[w9,w3,w5,w0,w1,w4,w2,w7],[w9,w3,w5,w0,w4,w2,w7],[w13,w9,w3,w5,w0,w1,w4,w2],[w13,w9,w3,w5,w0,w4,w2],[w27,w9,w3,w5,w0,w1,w4,w2],[w302,w3,w0,w1,w4,w2],[w3,w5,w0,w1,w15,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_1 : LevelN true s28_T 7 s28_d_7_1 := levelStep_fast (nl := 439) (nx := s28_x_6) (decHints s28_P 980 [16154412081898983904,10444726668216996085,16096138911495878159,17518880449375564464,11598474499212054432,2158490829343338719,1949484760706678554,12636561858850847247,4255329348576364021,3115130863670542559,2159052962984853307,1004557250774319722,11664060365603831611,17373111930582277623,17680968265546812173,12744987993910140773,5408248867551120885,4542988751013785823,14564071207355672053,8603334980343124015,12638782365273272214,18064183766471548407,16121494661463259917,1007311941633178288,15328309946681077947,5814347145416220150,13021137200097930315,11664057277034108629,6987914680988569851,2157277069772261903,17360784980070625563,18415746212453952285,10324496368451692829,17560061690833430514,656961351703153437,1598525108686610015,2783751613537457295,862071951853990367,2238838787493197119,4960636588670000624,17587870589901282804,15542417080092441373,12817047470359737076,8882342309702934343,4799462763002545275,15789044884410117956,2158587293130994143,5224064977936804795,873122272118420587,13969933076248256395,8876648519555742915,3117041931716468557,17708680733670452027,2387343337821691799,9978754646900813435,13000562490042787917,7730064183268764486,14204243402218489983,13555266164045398524,8925041533145702348,14770713849506160414,3349343268927304991,8881649454750703437,13970002869599817006,12696496480510404536,12296106123885523890,6883176554134456452,16937474908746354169,13812786257790480607,12976166979293671639,13976445719992589385,6709788202080432881,5168357619866222349,5278464266593059375,4670466185182724319,16093034807649628372,2159706779131180753,4543477943259750301,17577792139587034623,4615978576753147661,4615978577321476111,1004425734431653903,2157839484399529892,18433760091201200093,11821370544796852002,15654758200441913567,2161515813196264160,16081243698452545822,13382586599298954176,16087669067954990617,1005077732446303457,16275793608945229628,1273467873691625910,2181960893523932228,13898000826655432465,6633226935404858868,16097838897805926043,7274807724114574017,5979723683026028335,1006160138604970800,12816993190308968300,16106556452450868733,18077976588744506321,16275839701749448221,16005226697793084916,4674513172636359900,2248693422213041660,17532234018897792496,5722964619138428445,2160815086484389571,5696732487807410173,5814346320155889091,7350428157619924043,13969933076465311579,1017239282179347965,16275932216162410315,16069389795123404277,17294369160047751409,5702614718431375133,3408976376514962677,8286979581661872583,652442783089171958,3446926357137587215,18405975829876306375,16135867449108193235,17852515060746678513,18248335495240212417,13483199774316355368,17428806441726431711,1941578215906195129,16077284360553700849,13976852035832103135,9159755804859416799,15799737755536466196,16140371092360905183,9159755803954901489,18383129568779309330,2269565711284964849,3269485846087066620,17994609899140329951,18257465406096641037,5716457722176356838,1119441314458354166,207075464555798013,17996630066534112769,1004372750535548849,2174043309213425580,6846591564815530591,18122254105685265914,3310711835957912007,17654918890591018800,3310269068820537136,17825028534652907648,4263566531074940848,11671939428373101087,3224823284445011742,9857269054662899742,994]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_2 : List (List Nat) := [[w3,w5,w0,w15,w4,w2],[w14,w3,w5,w0,w1,w4,w2],[w14,w3,w5,w0,w4,w2],[w18,w3,w6,w5,w0,w1,w4,w2],[w18,w3,w6,w0,w1,w4,w2],[w39,w18,w3,w5,w0,w1,w4,w2],[w16,w18,w3,w0,w1,w4,w2],[w18,w3,w5,w0,w1,w4,w7],[w3,w6,w5,w0,w1,w4,w2,w42],[w3,w6,w0,w1,w4,w2,w42],[w39,w3,w5,w0,w1,w4,w2,w42],[w16,w3,w0,w1,w4,w2,w42],[w51,w3,w5,w0,w1,w4,w2,w42],[w3,w303,w5,w0,w1,w4,w2,w42],[w3,w5,w0,w1,w4,w2,w42,w7],[w13,w3,w5,w0,w1,w4,w2,w42],[w3,w5,w0,w63,w1,w4,w2,w42],[w3,w5,w0,w63,w1,w4,w2],[w54,w3,w5,w0,w1,w4,w2,w42],[w54,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w59,w4,w2],[w3,w5,w0,w55,w1,w4,w2],[w22,w3,w6,w5,w0,w1,w4,w2],[w22,w3,w6,w0,w1,w4,w2],[w22,w39,w3,w5,w0,w1,w4,w2],[w22,w16,w3,w0,w1,w4,w2],[w22,w51,w3,w5,w0,w1,w4,w2],[w22,w3,w5,w0,w1,w4,w2,w7],[w22,w3,w5,w0,w1,w4,w7],[w22,w13,w3,w5,w0,w1,w4,w2],[w22,w27,w3,w5,w0,w1,w4],[w3,w5,w0,w1,w65,w4,w2],[w133,w3,w5,w0,w1,w4,w2],[w40,w3,w6,w5,w0,w1,w4,w2],[w40,w3,w6,w0,w1,w4,w2],[w39,w40,w3,w5,w0,w1,w4,w2],[w16,w40,w3,w0,w1,w4,w2],[w3,w5,w31,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_2 : LevelN true s28_T 7 s28_d_7_2 := levelStep_fast (nl := 439) (nx := s28_x_6) (decHints s28_P 1082 [17514347174782565089,18087264932531998640,18231379643028660016,6853954232953016240,12751766083591975159,16342452519768029727,13898021523855225073,17510241839152725548,1347618293555654701,3310858931117104513,3310447950585586177,17587365171042639649,18207878668495282032,16274459969124609978,2311154932408756210,9308361954288931551,11614210659750318815,12662710034748871391,2815558056999576028,1133489903439307042,3062216974229692887,793530743441453182,871007903809547765,18428974986514456334,16109544630010437475,834573967123414546,206937081901308174,8746855650827303316,2159770742442846583,2512729513579886926,17496729868215769041,3246516785802584621,12908124866597736671,5921654085129273569,1359893770804069265,9022437245922915956,13095705885791086547,16090036925140885684,1359888399865869826,11959158194407812597,13021562246770019174,6846591972081448117,12872959264816246266,2481815378789879334,17358767900965613042,3312717343228653085,2512852658774269858,5552361994050481659,15050786194037395679,17723301565123333619,782820251473531583,1990347905288762115,15074356107511128505,3665660513919498970,6543975831699644162,3313190133572875531,6410085580238724931,4636730245048357087,4240936812188741104,13102577383418549165,1004501777341475573,17401754126361091863,8133244800820502421,217018601764775778,12507391116406105331,13822320982644896479,1459726119417943062,13533562978350936799,4760890040790100991,16087752815649210292,14775733901317027634,9532818439286870239,1236391340714873055,16114774449330130418,3313201680661478450,17298925406665793507,3098481139031208749,2383119608135236411,3311609034375696196,15051009124060946307,3665728885261027583,16233506129430392315,4818572612543458803,12948608984053646083,17370912486362837938,16092537885384707597,1004928288162481730,3472446072312356622,3115131413963686623,17875136625640529723,17476286583772163597,1005028591953214362,4818750643581804334,3318582566059257339,3674969468980945119,17766504876799700464,11228305299361197581,10739690177041719049,10842248164834099935,3310622815734855055,10236114449644838693,17677436975599706335,16108828284021607949,1006364161169291744,10383140058799595406,5814346668673063891,8540001322387300171,16479211831948036967,1008085998288893360,5971655655708221415,3473136715099999738,4818662682615164400,3313614543879083035,18149752436954414549,3310399379068644877,1039060031648328612,5971602879131344708,12541944844751547897,3161772877066002655,1409375861029604850,1598210806932319732,2450229493452639729,2788821398554870002,14847798780353654258,18293867762469953759,4703058835804210249,17537825550271406815,16082407416036083245,16203735041164654178,1008490615546973694,1007305406084031230,3464465627943635198,1006592085789977347,1306475033874049551,17356739020891283268,2237709507199176176,8084805933812613602,17563808808856896534,17318858130355867405,17416839277141796397,8582567189232170541,16094170492257591735,16120122432435230945,17356713594658872418,8002324726820048375,964578468580290783,12818884311678824770,13045533230369199569,9180696551843311093,7635805572999116671,1438254348528902623,40523534249226559,1027629148361719872,12694569839977759488,2930298617446249394,14252705106526350836,17594997576699655627,17326156187820240369,770116270730975021,12948608497325638400,8277377718464459698,14460700533099475507,2692]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_3 : List (List Nat) := [[w3,w6,w5,w0,w25,w1,w4,w2],[w3,w6,w5,w0,w1,w4,w2,w7],[w13,w3,w6,w5,w0,w1,w4,w2],[w27,w3,w6,w5,w0,w1,w4,w2],[w3,w6,w31,w0,w1,w4,w2],[w53,w3,w6,w0,w1,w4,w2],[w3,w6,w23,w1,w4,w2],[w24,w3,w6,w1,w4,w2],[w3,w6,w0,w1,w4,w2,w26],[w132,w3,w6,w0,w1,w4,w2],[w3,w6,w0,w25,w1,w4,w2],[w3,w6,w0,w1,w4,w2,w7],[w13,w3,w6,w0,w1,w4,w2],[w27,w3,w6,w0,w1,w4,w2],[w3,w100,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w134],[w39,w3,w5,w0,w25,w1,w4,w2],[w39,w3,w5,w0,w1,w4,w2,w7],[w13,w39,w3,w5,w0,w1,w4,w2],[w39,w27,w3,w5,w0,w1,w4,w2],[w16,w3,w0,w25,w1,w4,w2],[w16,w3,w0,w1,w4,w2,w7],[w13,w16,w3,w0,w1,w4,w2],[w27,w16,w3,w0,w1,w4,w2],[w3,w5,w163,w0,w1,w4,w2],[w3,w5,w0,w1,w127,w4,w2],[w128,w3,w5,w0,w1,w4,w2],[w3,w126,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w135,w4,w2],[w3,w5,w0,w136,w1,w4,w2],[w51,w3,w5,w0,w1,w4,w2,w7],[w51,w13,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w77,w4,w2],[w3,w5,w0,w25,w1,w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_3 : LevelN true s28_T 7 s28_d_7_3 := levelStep_fast (nl := 439) (nx := s28_x_6) (decHints s28_P 1111 [17334600363813698575,7465895265567956928,17925860195115595599,8287479506843942786,5729975587674534662,12338776055377249273,17910764000019940144,40543202197866765,16132507370749107440,464679435242111314,5814346162531926060,3665678752881922803,1008508207607786994,17356871924486037503,5814346169211358718,10893637296439513843,3313490301171597753,14988163375683275250,2157507753778475014,134826642441887488,16077299859264052737,850650329259831649,5971495126753795870,2157418508210023922,3222526848011040,12826779083615832843,3313931206259503328,2314270425455189991,16069052724282723851,11664228440902469234,2512739723024145918,14280337530717154801,8120799417955562837,16071145792003312503,8120978448042553730,17327368631018713271,17618890520365310509,17763005699314374701,3311288155253995565,17415449643603460279,17344781999618867229,16111678197239595037,17582579728313694850,2159040622763593757,13338457228978452048,7141532477087069441,3310620742549731099,16068873157335842901,2159196605786224385,16109852765288602496,589404696555003266,2159759556217679920,17344781985519951776,16109408815423649293,1979175587867113985,16109408815125568358,16730303076702157313,2512988929558261275,10583450525685329395,17479278403016833520,12328654546503940397,17623394384823312299,2158018990492834093,13843485489977171904,16266349963526405407,13843492877662952944,16113227486257291111,795817939294353554,8032025907434729909,16275736362082825824,17565096839033073151,9430441059997962269,17325295118677154044,10583418380926046237,10583336459251347897,14496519383802417594,15128071985778700725,16072814245493305782,15263687460525045586,2265856047106235891,2159986271490940407,1945869472775659504,17590498164036787995,4263504978089533322,16087573273401961275,17302563763815198098,3458830502034677521,4263566530672430896,17955287196158587247,47472681300210226,10583408509463247899,1886428401257951278,12899154236198905648,11342122904255540721,17632131034386545091,16072028435052702253,8607986633137256288,8427098978245109339,12380952496883081951,18203489418069860110,5446309863839698717,17632014110146536159,3285989424027892269,11736183726341666093,16959216285700191667,16085862039593645644,18132300563771832994,17770178631817317269,13448557067115132694,2161058348412629962,6568202568176602911,17397224809468437215,3311472367950977830,6174682160160267226,13143112810813371829,3311750823338564037,6583028045288251301,2158383110620488415,12875838408302273051,18027334170064368563,18352145336244939396,16131034195070752525,3458952530377315313,15191682452917824304,14603743685898055682,3459120833486796932,9224132571186606908,17519627633295008111,161036693265176605,135713757175806351,229882789972766494,16087054540540164907,17712678437948768690,10374024767801999123,3472275574695924752,11345116885167551293,12889068135022464768,11285212465872808579,4162173779319198736,4263566530723824096,3539257563029135583,1287786718395955882,16094508222334858483,5417252776863658769,3493436473542127664,6570175380977627239,5845096451909379843,11736336845794067151,2158265131307565826,2157577946277207905,1236425573691154273,17992689250163143138,16117026215908337709,13774560586930977714,16130537053713539620,17875313735566751761,37149]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_4 : List (List Nat) := [[w12,w3,w5,w0,w1,w4,w2,w7],[w12,w5,w0,w1,w4,w2,w7],[w12,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w7,w75],[w106,w3,w5,w0,w1,w4,w2,w7],[w8,w3,w5,w0,w1,w4,w2,w7],[w8,w3,w5,w0,w1,w4,w2],[w8,w5,w0,w1,w4,w2,w7],[w8,w5,w0,w1,w4,w2],[w3,w11,w5,w0,w1,w4,w2,w7],[w3,w11,w0,w1,w4,w2,w7],[w3,w11,w0,w1,w4,w2],[w137,w3,w5,w0,w1,w4,w2,w7],[w38,w3,w0,w1,w4,w2,w7],[w13,w3,w5,w0,w1,w4,w2,w7],[w13,w3,w5,w0,w1,w4,w7],[w166,w13,w3,w5,w0,w1,w4,w2],[w13,w3,w61,w5,w0,w1,w4,w2],[w3,w61,w5,w0,w1,w4,w2],[w91,w13,w3,w5,w0,w1,w4,w2],[w13,w131,w3,w5,w0,w1,w4,w2],[w304,w13,w3,w5,w0,w1,w4,w2],[w13,w3,w305,w5,w0,w1,w4,w2],[w13,w27,w3,w5,w0,w1,w4],[w3,w78,w5,w0,w1,w4,w2],[w3,w81,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_4 : LevelN true s28_T 7 s28_d_7_4 := levelStep_fast (nl := 439) (nx := s28_x_6) (decHints s28_P 717 [2158467944235909618,16946472237545938761,2030543726786063857,13470793341284523979,13312555696180126204,4336392096118746616,3310444089676448479,13313449172900319084,15564017927903470076,14042218738354626507,2246956885816176569,11253926758753985014,1141646081179807713,16073611583687175665,12820823049860346018,9216616322587103487,18114026274866325501,13123259292820438399,1066222795147312319,3312596448113047071,16117217781547720636,4251011981580827442,17672934093231930545,16072553221664478311,13978066995898085842,16089937779270366194,3314177495974935537,3310940535521146107,4263504978079632701,9820849163953318715,5455181797958318913,12817049029369086287,11686271160805526339,3310588688849887044,16108194492553350522,16090567590008175601,2967293587901774114,17785523469735731935,3313445166697381165,5698452918539313053,11181866939663193328,16770508814718001051,16126596357698673872,357153459918293970,13034248716380542196,16072254106328845528,13480674612314065345,12939650244915474511,16769613769291214331,17388287639655528881,10073861370697305860,10055301107268164366,13606183214934559693,3312882104489523641,14069107765911150396,7574479317039622968,18398013384130621919,16094789697579977773,3310940531511393218,15195124449458446189,12370041245377745407,1093601696194466547,16076631508675171060,13025377224182837474,12929613480179241726,3251036955413982718,16084029715366605839,5542782479923803313,16148735282298150683,3260873139209371700,8064589667098612751,3452937218916676019,3312730794840346297,3960011180010576670,17955638606418861851,17781019738657205037,15130604698092997933,16077272872211386027,17420731526256796383,16126314912151469101,3312910857153671634,5542536207674453421,4421213418497487583,8524302455705234267,3312612201900203836,2466879878756229036,7771880300429254130,17879937029502870123,15195035389018627858,16072834674629532411,17374312042686444770,16088194811184686271,6786346981909593154,3312029335011073521,16082950145081021534,5545308778936860401,12948605611756674884,4103932281047032499,2458397648567741937,17519529363072295391,18172832719659016733,17790026977355225923,7939267042696227597,16085849969494598111,9580281336432883682,3314003085020232015,17564093999452535863,15793546160728338198,2158950313602641935,17983681600439902834,16105468168987724333,2158950314946721313,3468935387722031730,1481474456361315075,12190665934379322024,18023933002374816479,17428963724229579293,16095005316465762080,18000890869197962641,14320168990805792,2243064327499538480,11345125059224271319,2157804338954379743,568229937003237298]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7 : List (List Nat) := ((s28_d_7_0 ++ s28_d_7_1) ++ (s28_d_7_2 ++ (s28_d_7_3 ++ s28_d_7_4)))
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := (LevelN_append (LevelN_append s28_l_7_0 s28_l_7_1) (LevelN_append s28_l_7_2 (LevelN_append s28_l_7_3 s28_l_7_4)))
def s28_x_7 := toC16 s28_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_7 : 188 = s28_d_7.length := by decide +kernel
def s28_d_8_0 : List (List Nat) := [[w52,w3,w5,w0,w1,w4,w2],[w64,w3,w5,w0,w1,w4,w2],[w28,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w17,w4,w2],[w32,w3,w5,w0,w1,w4,w2],[w9,w3,w5,w0,w1,w4,w2],[w18,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w42],[w22,w3,w5,w0,w1,w4,w2],[w40,w3,w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_0 : LevelN true s28_T 8 s28_d_8_0 := levelStep_fast (nl := 188) (nx := s28_x_7) (decHints s28_P 950 [759647297536483,7668056096119982143,5782113947342536712,16403502791481483550,7383207273066148689,8533282697728996598,3111515330709436006,11999409030350565376,225180895928157862,4544666666933310179,11398661462978150730,8048766403998377264,2168032929263903992,4256940871306646288,1880992919129756337,9084342199294957697,16135311144422088079,17038276244445330288,17068058599353141871,18082585740599806655,4595358074259829311,12620211708510461394,4746528877944102367,6907921250153117436,17371531739143400924,4753815234982187480,4825539673612960065,1869783016286187679,3779960406020129439,14970756551717104644,10323080208225973234,4878571862869623537,17604566832901099307,17595309706216012866,1079813876154962200,17352204392942141375,7052501432033410076,5052461958666253345,2166495047199816740,3106761368361185552,1738320267215311793,1301842447841106458,10445770853871153086,7875941237950444863,7880444884939628399,13786627588849327167,17144451708465533936,17144372504421987647,16428356447905963615,17586255167007676831,4659522762271161592,1348352254401662763,13964055676526035985,17614105045441333377,16121180770588907293,1446803484104927601,4702293409242497300,18286391065786450673,14397968529324235860,792017391799036413,2041527351693955036,17676458048195342108,1016813998542507876,18144911577732413647,2166479666370321450,3106585446500741392,1347333936673143569,17429414471796907806,1880992919326941148,17789680266644625537,2269000512942891266,10511258580866243579,9035337776990910416,16076722299647816162,13833947506647236032,7203014052748944369,2391167372359614687,4702111234474983790,18077272081016426817,18074231592498192362,16130451128044203338,302870919515188522,16138075117211481005,18299799567303308752,13789792670661341949,18247280629709552450,17983400119622615037,5517437004669954333,10511358777918179231,5259412578198617390,85903764932778058,17370712601322525361,11646732257343961373,15460611573252166017,9158665737023720955,13682204359987493845,17766461385076366863,17766504876878024205,16212412652073312224,16212412366867795442,7646533888062709983,16209112508524896735,18240192086537593055,12842896910313468418,2157824992713255715,16251277337400869562,17384248037258601713,2454815022710527220,16085715748533301777,17716775964840230049,17429596260504387466,17505737200161054523,8355232079960031035,17356718994662238015,33857369076]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_1 : List (List Nat) := [[w3,w6,w5,w0,w1,w4,w2],[w3,w6,w0,w1,w4,w2],[w39,w3,w5,w0,w1,w4,w2],[w16,w3,w0,w1,w4,w2],[w3,w82,w5,w0,w1,w4,w2],[w51,w3,w5,w0,w1,w4,w2],[w3,w5,w0,w25,w1,w4,w2],[w3,w5,w0,w1,w4,w2,w7],[w13,w3,w5,w0,w1,w4,w2],[w27,w3,w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_1 : LevelN true s28_T 8 s28_d_8_1 := levelStep_fast (nl := 188) (nx := s28_x_7) (decHints s28_P 869 [16357918340445761536,11521035364805502210,17411443078867132013,4274115244055579165,12283152588151632357,7632741009483430,7125543310318588704,16515547776129655603,12817010472207677035,7383200453750365683,815286901177179910,9168480840636560651,6337850966824875873,16091564542685566895,17761389749063596465,13483197477149532701,7336959662606733493,2159300877043507679,16126015868057380818,2159309444962188721,13969884602984953554,3124690958934933504,9702625542531101413,5900595121629294592,16608418699421576990,11664141566868004337,7383207273334582846,5484807935205580278,16104369131224416735,17410806147677306145,7574477738165051382,17755008786739426399,13970038629465186199,775145802084808297,18104378082472112129,13055990166990069596,12150833251945298,9713171412973002224,16358731396470450806,2172536529055200009,61957411512412006,759647297536784,7525446665882223071,18342913137830292074,17473722351131311893,16359012299385483879,6889085101651967570,17999140927643805224,1331090834480140210,18157460224256153074,17707973397994861151,3011799415522452160,12817010472152736544,13905285633214904780,2572165814451290012,1114918051158143531,17838486604705921276,12259505013808021440,17708084406038045346,12620704366253246733,3424700246622441002,11477981581687703752,17879163093172343797,2159917883582483585,16074703726364974954,8788723955375404497,12474401222672568799,14607477949394047455,18067792852407941816,18066409540691901469,15933157804151581569,16085379927233076720,9435918758262276321,17527882768896765836,3398018197866122370,4290852386411954872,9365455461458386828,2251285790790429426,9365389529072808952,12114551191670240250,16074721321241394047,574175827254441441,14068130201713828319,9579923106506596147,12835869806703431483,15842447131337022349,4352438905282985864,5729977646607912764,12465470143517932537,7708634099730987983,5412750368817583346,16085815660588741087,5703913639936637121,4601512808453997817,13669151613223234996,14410251216956900349,13669620979389570546,149220006317658669,12888772100784010018,3110617605026853410,9379356049899265826,10313792712914969128,2088666961344975096,17780048588507380127,1098184458553647824,2158306687941735389,13780400205941652828,17910764009047335894,9869797874340499408,17780159591186431247,3325556279073540365,1311498719]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8 : List (List Nat) := (s28_d_8_0 ++ s28_d_8_1)
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := (LevelN_append s28_l_8_0 s28_l_8_1)
def s28_x_8 := toC16 s28_d_8
theorem s28_n_8 : 20 = s28_d_8.length := rfl
def s28_d_9 : List (List Nat) := [[w3,w5,w0,w1,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9 : LevelN true s28_T 9 s28_d_9 := levelStep_fast (nl := 20) (nx := s28_x_8) (decHints s28_P 64 [3115148624316807231,17431430827226757679,3833327923050073958,16767732076347915599,12876832245292435185,9489844945004570755,5753622779672430760,143173775]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 10 := lowSearch s28_B s28_l_9 (by decide +kernel)

def T_raw : Nat := 18350759639735301360
def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s28_T) (V := 12) (p0 := 16) (p1 := 24) (p2 := 26) (p3 := 27) (by decide +kernel) (by decide +kernel) s28_B (by change LowN true s28_R s28_T 10; exact s28_L) h hlt

end PEqualNP.Outside.V_meta_129654__k12

theorem PEqualNP.Outside.V_meta_129654__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350759639735301360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350759639735301360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129654__k12.upper, PEqualNP.Outside.V_meta_129654__k12.lower⟩
