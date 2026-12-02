import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127400__k13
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
def w0 : Nat := 0x55005500
def w1 : Nat := 0xaaaaaaaa
def w2 : Nat := 0xcc00cc00
def w3 : Nat := 0xcccccccc
def w4 : Nat := 0xee00ee00
def w5 : Nat := 0xeeaaeeaa
def w6 : Nat := 0xeeeeeeee
def w7 : Nat := 0xff00ff00
def w8 : Nat := 0xffaaffaa
def w9 : Nat := 0xcccc0000cccc
def w10 : Nat := 0xf0f00000f0f0
def w11 : Nat := 0xaa00aa00aa00aa
def w12 : Nat := 0xcc00cc00cc00cc
def w13 : Nat := 0xcc00cccccccccc
def w14 : Nat := 0xee00ee00aa00aa
def w15 : Nat := 0xee00ee00ee00ee
def w16 : Nat := 0xf000f000f000f0
def w17 : Nat := 0xfa00fa00fa00fa
def w18 : Nat := 0xff00ff00000000
def w19 : Nat := 0xff00ff00aa00aa
def w20 : Nat := 0xff00ffff00ff00
def w21 : Nat := 0x500150005001500
def w22 : Nat := 0xa0a0a0a0a0a0a0a
def w23 : Nat := 0xa0a2aaa0a0a2aaa
def w24 : Nat := 0xf000f000f000f00
def w25 : Nat := 0xf003f000f003f00
def w26 : Nat := 0xf0f0a0a0f0f0a0a
def w27 : Nat := 0x1100110011001100
def w28 : Nat := 0x1100110055005500
def w29 : Nat := 0x11ff000011ff0000
def w30 : Nat := 0x11ff11ff00000000
def w31 : Nat := 0x11ff11ff00aa00aa
def w32 : Nat := 0x2200220022002200
def w33 : Nat := 0x22002200aa00aa00
def w34 : Nat := 0x2222222222222222
def w35 : Nat := 0x2222222222aa22aa
def w36 : Nat := 0x22222222aaaaaaaa
def w37 : Nat := 0x22222222eeeeeeee
def w38 : Nat := 0x22222222ff22ff22
def w39 : Nat := 0x22aa22aa22aa22aa
def w40 : Nat := 0x22aa22aaffaaffaa
def w41 : Nat := 0x22ee22ee22ee22ee
def w42 : Nat := 0x3030303030303030
def w43 : Nat := 0x3232323232323232
def w44 : Nat := 0x32fa22aa32fa22aa
def w45 : Nat := 0x3300330033003300
def w46 : Nat := 0x33003300ff00ff00
def w47 : Nat := 0x33003300ffccffcc
def w48 : Nat := 0x3322332233223322
def w49 : Nat := 0x33223322ffaaffaa
def w50 : Nat := 0x3333303033333030
def w51 : Nat := 0x3333333300000000
def w52 : Nat := 0x3333333322222222
def w53 : Nat := 0x3333333333003300
def w54 : Nat := 0x33333333ff00ff00
def w55 : Nat := 0x33aa33aa33aa33aa
def w56 : Nat := 0x33cc33cc33cc33cc
def w57 : Nat := 0x33ff000033ff0000
def w58 : Nat := 0x33ff33ff00000000
def w59 : Nat := 0x33ff33ff00aa00aa
def w60 : Nat := 0x33ff33ff22002200
def w61 : Nat := 0x33ff33ff22222222
def w62 : Nat := 0x33ff33ff22aa22aa
def w63 : Nat := 0x33ff33ff33003300
def w64 : Nat := 0x33ff33ffff00ff00
def w65 : Nat := 0x4400440044004400
def w66 : Nat := 0x4444444444444444
def w67 : Nat := 0x5050505050505050
def w68 : Nat := 0x5500550055005500
def w69 : Nat := 0x55005500ff00ff00
def w70 : Nat := 0x5544554455445544
def w71 : Nat := 0x5555555500000000
def w72 : Nat := 0x5555555511001100
def w73 : Nat := 0x5555555555005500
def w74 : Nat := 0x55aa55aa55aa55aa
def w75 : Nat := 0x7700770077007700
def w76 : Nat := 0x7755775533003300
def w77 : Nat := 0x8888888888888888
def w78 : Nat := 0x88aa88aa00aa00aa
def w79 : Nat := 0x88aa88aa88aa88aa
def w80 : Nat := 0x88cc88cc88cc88cc
def w81 : Nat := 0xaa00aa00aa00aa00
def w82 : Nat := 0xaa00aa00aaaaaaaa
def w83 : Nat := 0xaa00aa00ee00ee00
def w84 : Nat := 0xaa00aa00eecceecc
def w85 : Nat := 0xaa00aa00ff00ff00
def w86 : Nat := 0xaaaaaaaa00000000
def w87 : Nat := 0xaaaaaaaa00aa00aa
def w88 : Nat := 0xaaaaaaaaaa00aa00
def w89 : Nat := 0xaaaaaaaaaaaaaaaa
def w90 : Nat := 0xaaaaaaaaeeaaeeaa
def w91 : Nat := 0xaaaaaaaaeeeeeeee
def w92 : Nat := 0xaaaaaaaaffaaffaa
def w93 : Nat := 0xaaaafafaaaaafafa
def w94 : Nat := 0xaaeeaaeeaaeeaaee
def w95 : Nat := 0xaaffaaffaaaaaaaa
def w96 : Nat := 0xbb00bb00bb00bb00
def w97 : Nat := 0xbbaabbaabbaabbaa
def w98 : Nat := 0xbbaabbaaffaaffaa
def w99 : Nat := 0xbbffbbffaaaaaaaa
def w100 : Nat := 0xc0c0c0c0c0c0c0c0
def w101 : Nat := 0xcc00cc0000000000
def w102 : Nat := 0xcc00cc00cc00cc00
def w103 : Nat := 0xcc00cc00cc44cc44
def w104 : Nat := 0xcc00cc00cccccccc
def w105 : Nat := 0xcc00cc00dd00dd00
def w106 : Nat := 0xcc00cc00ee00ee00
def w107 : Nat := 0xcc00cc00eeaaeeaa
def w108 : Nat := 0xcc00cc00ff00ff00
def w109 : Nat := 0xcc44cc44cc44cc44
def w110 : Nat := 0xcc88cc88cc88cc88
def w111 : Nat := 0xccaaccaaccaaccaa
def w112 : Nat := 0xcccccccc00000000
def w113 : Nat := 0xcccccccc00880088
def w114 : Nat := 0xcccccccc00cc00cc
def w115 : Nat := 0xcccccccc88888888
def w116 : Nat := 0xcccccccccc00cc00
def w117 : Nat := 0xcccccccccccccccc
def w118 : Nat := 0xccccccccffccffcc
def w119 : Nat := 0xccddccdd00000000
def w120 : Nat := 0xcceeccee00aa00aa
def w121 : Nat := 0xcceecceecceeccee
def w122 : Nat := 0xccffccff00000000
def w123 : Nat := 0xccffccff00aa00aa
def w124 : Nat := 0xccffccff88aa88aa
def w125 : Nat := 0xccffccffcc00cc00
def w126 : Nat := 0xccffccffcccccccc
def w127 : Nat := 0xcd00dd00cd00dd00
def w128 : Nat := 0xdd00dd0000000000
def w129 : Nat := 0xdd00dd00dd00dd00
def w130 : Nat := 0xdd88dd88dd88dd88
def w131 : Nat := 0xddccddccddccddcc
def w132 : Nat := 0xdddddddd00000000
def w133 : Nat := 0xdddddddddd00dd00
def w134 : Nat := 0xe0e0e0e0e0e0e0e0
def w135 : Nat := 0xeaeaeaeaeaeaeaea
def w136 : Nat := 0xee00ee0000000000
def w137 : Nat := 0xee00ee00aa00aa00
def w138 : Nat := 0xee00ee00ee00ee00
def w139 : Nat := 0xeeaaeeaaaaaaaaaa
def w140 : Nat := 0xeeaaeeaaeeaaeeaa
def w141 : Nat := 0xeecceeccaa00aa00
def w142 : Nat := 0xeecceecceecceecc
def w143 : Nat := 0xeeeeeeee00000000
def w144 : Nat := 0xeeeeeeee00ee00ee
def w145 : Nat := 0xeeeeeeee22222222
def w146 : Nat := 0xeeeeeeeeaaaaaaaa
def w147 : Nat := 0xeeeeeeeeee00ee00
def w148 : Nat := 0xeeeeeeeeeeaaeeaa
def w149 : Nat := 0xeeeeeeeeeeeeeeee
def w150 : Nat := 0xeeffeeffaaaaaaaa
def w151 : Nat := 0xf0f00000f0f00000
def w152 : Nat := 0xf0f03030f0f03030
def w153 : Nat := 0xf0f0a0a0f0f0a0a0
def w154 : Nat := 0xf0f0c000f0f0c000
def w155 : Nat := 0xf0f0e000f0f0e000
def w156 : Nat := 0xf0f0f0f010f010f0
def w157 : Nat := 0xf0f0f0f030f030f0
def w158 : Nat := 0xf0f0f0f0f0f0f0f0
def w159 : Nat := 0xf3f0f3f0f3f0f3f0
def w160 : Nat := 0xf500d500f500d500
def w161 : Nat := 0xf500f500f500f500
def w162 : Nat := 0xfa00ea00fa00ea00
def w163 : Nat := 0xfafaeaaafafaeaaa
def w164 : Nat := 0xfafafafafafafafa
def w165 : Nat := 0xfcfcfcfcfcfcfcfc
def w166 : Nat := 0xfef0ee00fef0ee00
def w167 : Nat := 0xff00ff0000000000
def w168 : Nat := 0xff00ff0022002200
def w169 : Nat := 0xff00ff0033003300
def w170 : Nat := 0xff00ff0055005500
def w171 : Nat := 0xff00ff00aa00aa00
def w172 : Nat := 0xff00ff00cc00cc00
def w173 : Nat := 0xff00ff00ff00ff00
def w174 : Nat := 0xff00ff00ffaaffaa
def w175 : Nat := 0xff00ff00ffccffcc
def w176 : Nat := 0xff22ff22ff22ff22
def w177 : Nat := 0xff55ff5500000000
def w178 : Nat := 0xff55ff55ff00ff00
def w179 : Nat := 0xffaaffaa00000000
def w180 : Nat := 0xffaaffaaaaaaaaaa
def w181 : Nat := 0xffaaffaaffaaffaa
def w182 : Nat := 0xffc0ffc0ffc0ffc0
def w183 : Nat := 0xffccffccff00ff00
def w184 : Nat := 0xffccffccffccffcc
def w185 : Nat := 0xffe0ffe0ffe0ffe0
def w186 : Nat := 0xfff0ff00fff0ff00
def w187 : Nat := 0xfffaffaafffaffaa
def w188 : Nat := 0xffff0000ffff0000
def w189 : Nat := 0xffff0a0affff0a0a
def w190 : Nat := 0xffff0f00ffff0f00
def w191 : Nat := 0xffff3030ffff3030
def w192 : Nat := 0xffff3300ffff3300
def w193 : Nat := 0xffffaaaaffffaaaa
def w194 : Nat := 0xffffcc00ffffcc00
def w195 : Nat := 0xffffee00ffffee00
def w196 : Nat := 0xfffff0f0fffff0f0
def w197 : Nat := 0xffffffff00000000
def w198 : Nat := 0xffffffff00aa00aa
def w199 : Nat := 0xffffffff00cc00cc
def w200 : Nat := 0xffffffff05001500
def w201 : Nat := 0xffffffff0a0a2aaa
def w202 : Nat := 0xffffffff0f003f00
def w203 : Nat := 0xffffffff11001100
def w204 : Nat := 0xffffffff22222222
def w205 : Nat := 0xffffffff22aa22aa
def w206 : Nat := 0xffffffff32fa22aa
def w207 : Nat := 0xffffffff33003300
def w208 : Nat := 0xffffffff33223322
def w209 : Nat := 0xffffffff33aa33aa
def w210 : Nat := 0xffffffff55005500
def w211 : Nat := 0xffffffffaa00aa00
def w212 : Nat := 0xffffffffaaaaaaaa
def w213 : Nat := 0xffffffffcc00cc00
def w214 : Nat := 0xffffffffcccccccc
def w215 : Nat := 0xffffffffee00ee00
def w216 : Nat := 0xffffffffeeaaeeaa
def w217 : Nat := 0xffffffffff00ff00
def w218 : Nat := 0xffffffffffaaffaa

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w89,w117]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s1_s_0
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w89,w117,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0x1e0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 8970181431921507452
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w89,w117,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 6655295901103053916
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w89,w117,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 6326528111706658764
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s4_s_0
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,6,7,8,9,10,12,14],[0,1,4,5,11,13,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [0x5e0]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 1 = s4_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 16493559407081481444
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w89,w117,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 543817953008420748
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],true) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],true),(1085102592571150095,4,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s6_s_0
  · exact s6_s_1
  · exact s6_s_2
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(2,[(0,0,1)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,7,8,9,10],[0,1,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[4,0,2,5,1,3,6]]
def s6_d_3 : List (List Nat) := [[w12,w77,w158,w173],[w77,w117,0xf8f8f8f8f8f8f8f8,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w12,w89,w117,w158,w173],[w77,w117,w158,w173],[w89,w102,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 8 [0x20e53110]) s6_cfg (s6_l_3) s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 12 [0x1e420261e49e131]) s6_cfg (s6_l_4) s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 14429753386658220096
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[6,11,14,15],[0,1,2,3,4,5,7,8,9,10,12,13])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 9219009108142751728
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14],[0,1,2,3,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0xae0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 1 = s8_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 3710879163679224048
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,14,15),(1,12,14),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s9_s_0
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,6,7,12,13,15,16,17,18,19,20,21,22,24,25,28,29],[0,1,2,3,8,9,10,11,14,23,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 (Nat.pow 2 14 - 1) 18 14 (Nat.pow 2 14) (mkRep 14 18) (Nat.pow 2 252 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_6 : List (List Nat) := [[w89,w117,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x1cfe0]) s9_cfg (LevelN_nil true s9_T 5) rfl rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 1 = s9_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 12114867855839766560
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,11,13,15],[0,1,2,3,4,6,7,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 8391460049216894068
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w89,w117,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 18191442374238207092
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s12_s_0
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,4,5,6,10,11,12,13,14,15],[0,1,3,7,8,9])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0x0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 15878808677593701468
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,6,10,11,12,14,15],[0,1,5,7,8,9,13])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 6651918149842132048
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s14_B s11_B s11_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,6,10,11,12,14],[0,1,2,3,5,7,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0x0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 15911460273115946192
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,6,7,10,11,12,14,15],[0,1,2,3,5,8,9,13])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 15911318985871744080
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(281470681808895,4,[0,1,2,3],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s16_s_0
  · exact s16_s_1
  · exact s16_s_2
  · exact s16_s_3
  · exact s16_s_4
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,6,10,11,12,14,20,22,23,26,27,28,30,31],[0,1,2,3,5,7,8,9,13,15,16,17,18,19,21,24,25,29])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 5 5 (Nat.pow 2 18 - 1) 14 18 (Nat.pow 2 18) (mkRep 18 14) (Nat.pow 2 252 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[6,1,0,2,5,3,4]]
def s16_d_4 : List (List Nat) := [[w24,w89,w117,w158,w188],[0xa0a0a0a0a0a0a0a0,w117,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 2 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w89,w117,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 2) (nx := s16_x_4) (decHints s16_P 9 [0x65431e20e10]) s16_cfg (s16_l_4) s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 1 = s16_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 8536140394893047414
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s17_s_0
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w89,w117,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x1e0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 434041037028460038
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s18_s_0
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w89,w117,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x1e0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 1 = s18_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 1302123111085380114
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w89,w117,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x1e0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 1374181804651713298
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s20_s_0
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,4,8,9,12],[0,2,3,5,6,7,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x7e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 1322389618650911322
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s21_B s18_B s18_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,6,9,12],[0,2,5,7,8,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x2e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 1 = s21_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 15770157678700714714
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s22_s_0
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,6,7],[0,2,5])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w89,w117,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x1e0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 16130451146532380634
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s17_B s17_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,6,7,8,9,10,11,12,14,15],[0,2,5,13])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x5e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 1 = s23_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 16348879061405328098
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_2 : List (List Nat) := [[w89,w117,w158]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 1 = s24_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 3 := lowSearch s24_B s24_l_2 (by decide +kernel)

def s25_T : Nat := 18316982129435803186
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,4,5,9,10,11,12,13,14,15],[0,2,3,6,7,8])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0x0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 2295181981796409306
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,3,[0,1,3],true),(4919131752989213764,3,[2,3],false),(14355442858917939,3,[0,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s26_s_0
  · exact s26_s_1
  · exact s26_s_2
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,6,7,8,9,10,11,12],[0,2,5,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 3 3 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,3,5,4,8,7,6,9,10,12,11]]
def s26_d_4 : List (List Nat) := [[0x50005000500050,w89,w117,w158,w173],[w16,w42,w89,w158,w173],[w16,w89,w117,w158,w181],[w17,w89,w117,w158,w173],[w67,w89,w100,w158,w173],[w67,w117,w158,w173,w181],[0x5550555055505550,w89,w117,w158,w173],[w89,0xaafaaafaaafaaafa,w117,w158,w173],[w89,w117,0xf0a0f0a0f0a0f0a0,w158,w173],[w89,w117,w158,w173,0xff50ff50ff50ff50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 6 [0x11210]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 10 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w16,w89,w117,w158,w173],[w42,w89,w158,w173],[w67,w89,w117,w158,w173],[w89,w100,w158,w173],[w89,w117,w158,w164,w173],[w89,w117,w158,w173,w181],[w89,w117,w158,w173,0xfff0fff0fff0fff0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 10) (nx := s26_x_4) (decHints s26_P 103 [0x2215114223e103a0,0xe2521ae0113e01,0x107060020130b13e,0x2e05e103e172203e,0x28214e01210e202,0x2e11e01e10e060e,0x229220e02321b410,0x211e211025e1]) s26_cfg (s26_l_4) s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 7 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 7) (nx := s26_x_5) (decHints s26_P 20 [0x50108110604072e0,0x1392e1]) s26_cfg (s26_l_5) s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 1 = s26_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 13896631645976051930
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s27_B s22_B s22_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,3,[1,2,3],true),(3689348814741910323,4,[0,2,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s27_s_0
  · exact s27_s_1
  · exact s27_s_2
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(2,[(2,2,1)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4,6,7,14,15],[0,2,5,8,9,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 4 4 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,5,4,2,3,6]]
def s27_d_3 : List (List Nat) := [[w89,w117,w158,0xffa0ffa0ffa0ffa0],[w89,0xcececececececece,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 2 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w22,w89,w117,w158,w173],[w42,w89,w158,w173],[0xa0a0a0a0a0a0a0a0,w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 2) (nx := s27_x_3) (decHints s27_P 7 [0x13550e02]) s27_cfg (s27_l_3) s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 3 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 3) (nx := s27_x_4) (decHints s27_P 15 [0xe022e03e143461e0,0x1e11]) s27_cfg (s27_l_4) s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 1 = s27_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 8937766815514842
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (17361641481138401520,4,[0,1,3,4],true) := mkSlice (w := 4) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (9838263505978427528,3,[2,3,4],true) := mkSlice (w := 3) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (5787213827046133840,3,[1,3,4],true) := mkSlice (w := 4) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (187647121205930,3,[1,2,3],true) := mkSlice (w := 1) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(17361641481138401520,4,[0,1,3,4],true),(71777214294589695,7,[0,1,2,4],false),(281470681808895,6,[0,1,2,3],false),(4919131752989213764,4,[2,3,4],false),(9838263505978427528,3,[2,3,4],true),(5787213827046133840,3,[1,3,4],true),(23925738098196565,4,[1,2,4],false),(187647121205930,3,[1,2,3],true),(14355442858917939,4,[0,2,4],false),(56294136361779,4,[0,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
  · exact s28_s_2
  · exact s28_s_3
  · exact s28_s_4
  · exact s28_s_5
  · exact s28_s_6
  · exact s28_s_7
  · exact s28_s_8
  · exact s28_s_9
  · exact s28_s_10
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(4,[]),(9,[]),(8,[]),(6,[]),(1,[]),(5,[]),(3,[(2,2,1)]),(0,[(0,0,1)]),(3,[]),(2,[(2,2,1),(1,3,4)]),(0,[]),(2,[(2,2,1)]),(0,[(2,1,3)]),(2,[(2,2,3)]),(9,[(1,1,2)]),(2,[(2,2,0)]),(2,[(1,0,2)]),(2,[(1,2,3)]),(2,[(1,0,3)]),(2,[(1,1,2)]),(2,[(1,0,1)]),(2,[(0,1,2)]),(0,[(0,1,3)]),(2,[]),(2,[(1,0,2),(2,4,1)]),(2,[(1,2,3),(2,4,1)]),(4,[(1,0,1)]),(2,[(1,1,3)]),(0,[(0,0,1),(1,2,4)]),(2,[(2,2,1),(2,2,3)]),(2,[(0,1,2),(2,2,3)]),(2,[(0,1,2),(2,2,0)]),(2,[(1,0,1),(0,2,4)]),(2,[(1,2,3),(0,1,4)]),(2,[(0,1,2),(1,2,3)]),(2,[(2,2,1),(2,3,4)]),(2,[(1,1,2),(2,4,3)]),(2,[(0,1,2),(1,0,3)]),(2,[(1,0,2),(0,1,2)]),(0,[(0,0,1),(2,1,3)]),(2,[(1,0,1),(2,4,2)]),(2,[(2,2,3),(1,0,3)]),(2,[(2,2,1),(1,2,3)]),(2,[(1,0,2),(0,1,4)]),(2,[(1,0,3),(2,4,2)]),(2,[(1,0,3),(0,2,4)]),(2,[(2,2,3),(1,2,3)]),(2,[(1,0,2),(2,2,1)]),(3,[(2,0,2)]),(2,[(1,0,2),(2,4,3)]),(2,[(1,0,1),(2,4,3)]),(2,[(1,0,3),(2,2,4)]),(3,[(0,0,2)]),(2,[(1,0,3),(2,2,0)]),(2,[(1,0,2),(2,2,0)]),(2,[(1,0,2),(1,0,1)]),(2,[(1,0,2),(1,0,1),(0,2,5)]),(0,[(1,1,3)]),(2,[(2,2,3),(1,0,4)]),(2,[(1,0,3),(1,0,1)]),(2,[(2,1,3),(1,0,3),(1,0,1)]),(2,[(1,0,2),(1,3,4)]),(2,[(2,1,3),(1,0,3)]),(2,[(2,2,1),(1,0,3)]),(7,[(0,0,1)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,6,7,14,15,16,17,18,19,20],[0,2,5,8,9,10,11,12,13,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 66 66 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,3,2,5,4,6,7,8,9,13,11,10,66,69,29],[12,68,15,67,27,86,71,77,74,70,78,82,76,83,73,80],[121,96,72,87,75,85,23,95,16,17,111,22,79,81,84,109],[97,26,14,40,123,30,31,88,89,98,25,102,104,101,126,125],[33,21,20,19,18,24,117,115,116,106,112,42,47,90,37,100],[41,119,92,49,43,94,99,32,103,118,39,108,38,107,35,34],[127,128,130,129,110,122,120,114,138,28,61,53,51,50,45,36],[55,54,105,44,113,46,91,124,93,56,60,143,144,131,65,57],[52,63,48,64,59,62,135,132,136,139,137,142,140,141,134,133],[58]]
def s28_d_3 : List (List Nat) := [[w9,w89,w185,w196],[w9,w158,w185,w193],[w10,w117,w185,w193],[w134,w152,w173,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 4 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w9,w26,w149,w158,w173],[w9,w89,w134,w173,w196],[w9,w89,w158,w185,w188],[w9,w134,w158,w173,w193],[w10,w89,w117,w185,w188],[w10,w117,w134,w173,w193],[w42,w89,w158,0xff00ffc0ff00ffc0,w191],[w89,0xccc0ccc0ccc0ccc0,w158,w185,w188],[w89,w117,w158,0xff00ffe0ff00ffe0,w188],[w89,w117,w158,0xffa0ffe0ffa0ffe0,w188],[w89,w117,w185,w188,w196],[w89,w134,w152,w173,w188],[w89,w158,w182,w191],[w100,w135,w158,w173,0xffff1010ffff1010],[w100,w135,w158,w185,w188],[w117,w134,w164,w185,w188],[w117,w135,w158,w185,w188],[w117,w158,w164,w185,w188],[w117,w158,w185,0xffeaffeaffeaffea,w188],[w117,w158,w185,w188,w193],[w135,w158,w173,w191],[w149,w152,w158,w173,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 4) (nx := s28_x_3) (decHints s28_P 24 [0xb6b28b3b2b8b2b66,0xe4b34f7b7b13b2b6,0x3b7b0e66b8b0]) s28_cfg (s28_l_3) s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 22 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[0x505000005050,w89,w100,w158,w173,w188],[0xc0c00000c0c0,w42,w89,w158,w173,w191],[w9,w26,w89,w117,w158,w173],[w9,w42,w89,w158,w173,w196],[w9,w50,w89,w158,w173,w196],[w9,w89,w117,w158,w173,0xffff5050ffff5050],[w9,w89,w134,w158,w173,w188],[w9,w89,w149,w158,w173,w196],[w9,w149,w158,w173,w193],[0xe0e00000e0e0,w89,w117,w158,w173,w188],[0xeeee0000eeee,w89,w117,w158,w173,w196],[w10,0xe0e0e0e0e0e0e0e,w89,w117,w173,w188],[w10,w26,w89,w117,w173,w193],[w10,w42,w89,w158,w173,w191],[w10,w42,w89,w158,w173,w193],[w10,w43,w89,w158,w173,w188],[w10,w67,w117,w158,w173,w193],[w10,w89,w100,w158,w173,w193],[w10,w89,w117,w134,w173,w188],[w10,w89,w117,w153,w173,w193],[w10,w89,w117,w158,w173,w191],[w10,w93,w117,w158,w173,w193],[w10,w117,w149,w158,w173,w193],[0xfafa0000fafa,w42,w89,w158,w173,w188],[0xfafa0000fafa,w89,w100,w158,w173,w188],[0xff00fa00ff00fa,w89,w117,w158,w188],[w26,w117,w149,w158,w173,w188],[0x1010101010101010,w100,w135,w158,w173,w188],[w42,w89,w152,w158,w173,w191],[w42,w89,w153,w158,w173,w188],[w42,w89,w158,w173,w191,w196],[w42,w89,w158,w182,w188],[w42,w135,w158,w173,w188],[w50,w89,w158,w173,w191,w196],[0x3c3c3c3c3c3c3c3c,w89,w158,w173,w188],[w67,w89,w100,w158,w182,w188],[w67,w89,w117,w158,w182,w188],[w67,w100,w135,w158,w173,w188],[w67,w100,w158,w173,w188,w193],[0xa0a0e0e0a0a0e0e0,w89,w117,w158,w173,w188],[w89,w93,w100,w158,w173,w188],[w89,w100,w153,w158,w173,w188],[w89,w100,w158,w164,w182,w188],[w89,w100,w158,w173,w191],[w89,w117,w134,w158,w185,w188],[w89,w117,w134,w173,w188,w196],[w89,w117,0xeeee0e0eeeee0e0e,w158,w173,w188],[w89,w117,0xeeeee0e0eeeee0e0,w158,w173,w188],[w89,w117,w152,w158,w173,w191],[w89,w117,w152,w158,w173,w193],[w89,w117,w152,w158,w173,w196],[w89,w117,w158,0xfafa3232fafa3232,w173,w188],[w89,w117,w158,w164,w182,w188],[w89,w117,w158,w173,w188,0xffff0e0effff0e0e],[w89,w117,w158,w173,w188,0xffffe0e0ffffe0e0],[w89,w117,w158,w173,w191,w196],[w89,w117,w158,w185,w188],[w89,w149,w152,w158,w173,w188],[w100,w134,w135,w158,w173,w188],[w100,w135,w158,w164,w173,w188],[w100,w149,w158,w164,w173,w188],[w117,w134,w135,w158,w173,w188],[w117,w134,w158,w164,w173,w188],[w117,w134,w158,w173,w188,w193],[w117,w134,w164,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 22) (nx := s28_x_4) (decHints s28_P 205 [0x11012b6601b7c167,0x108b668b6b3b22cb,0xb0e2f2f113b108c0,0xd2e47713db0f2f22,0xbb10e0ebbb0e68d8,0xb1044661e40e658d,0xb09b1e31e0101d82,0xab0100e6001e300f,0xc044881e3030e600,0xab019b4b8d8d39,0xe7bfb7b7b10e7b11,0xb4b2d4b0c00e7b70,0x8c0770011c18b239,0xd4b2c1009b0110e0,0xb9b3c9b4b4bac4b3,0x4c1e1cb8ceb1c6b9,0x118130c11e818183,0xe20e82bbac3b12c,0x220e44f2d11]) s28_cfg (s28_l_4) s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
set_option maxHeartbeats 0 in
theorem s28_n_5 : 65 = s28_d_5.length := by decide +kernel
def s28_d_6 : List (List Nat) := [[0x303000003030,w10,w89,w117,w158,w173,w188],[0x505000005050,w10,w89,w117,w158,w173,w188],[0x505000005050,w89,w117,w158,w173,w188],[w9,w42,w89,w158,w173,w188],[w9,w67,w89,w117,w158,w173,w188],[w9,w89,w117,w158,w164,w173,w188],[w9,w89,w117,w158,w173,w193],[w9,w89,w117,w158,w173,w196],[w9,w89,w149,w158,w173,w188],[0xeeee0000eeee,w89,w117,w158,w173,w188],[w10,w42,w89,w117,w158,w173,w188],[w10,w42,w89,w158,w173,w188],[w10,w67,w89,w117,w158,w173,w188],[w10,w89,w93,w117,w158,w173,w188],[w10,w89,w100,w158,w173,w188],[w10,w89,w117,0xccccfcfcccccfcfc,w158,w173,w188],[w10,w89,w117,w149,w158,w173,w188],[w10,w89,w117,w158,w164,w173,w188],[w10,w89,w117,w158,w165,w173,w188],[w10,w89,w117,w158,w173,w193],[w10,w89,w117,w158,w173,w196],[0xfafa0000fafa,w89,w117,w158,w173,w188],[0xfcfc0000fcfc,w89,w117,w158,w173,w188],[0xc0c0c0c0c0c0c0c,w42,w89,w158,w173,w188],[0xe0e0e0e0e0e0e0e,w89,w117,w158,w173,w188],[w26,w89,w117,w158,w173,w188],[w26,w89,w117,w158,w173,w188,w193],[0x2a2a2a2a2a2a2a2a,w100,w158,w173,w188],[w42,w67,w89,w158,w173,w188],[w42,w89,w100,w158,w173,w188],[w42,w89,w100,w173,w188],[w42,w89,w117,w158,w173,w188,w196],[w42,w89,0xcfcf0000cfcf0000,w158,w173],[w42,w89,w158,w164,w173,w188],[w42,w89,w158,w173,w188,w191],[w42,w89,w158,w173,w188,w193],[w42,w89,w158,w173,w188,w196],[w42,w89,w158,w173,w191],[w43,w89,w158,w164,w173,w188],[w43,w89,w158,w173,w188],[w50,w89,w117,w158,w173,w188,w196],[w50,w89,w158,w173,w188],[w50,w89,w158,w173,w188,w196],[w67,w89,w100,w117,w158,w173,w188],[w67,w89,w100,w158,w173,w188],[w67,w117,w158,w164,w173,w188],[w67,w117,w158,w173,w188,w193],[0x5555505055555050,w89,w117,w158,w173,w188],[w89,0xaaaaeeeeaaaaeeee,w117,w158,w173,w188],[w89,w93,w117,w158,w173,w188],[w89,0xaeaeaeaeaeaeaeae,w117,w158,w173,w188],[w89,w100,w117,w158,w164,w173,w188],[w89,w100,w135,w158,w173,w188],[w89,w100,w149,w158,w173,w188],[w89,w100,w158,w164,w173,w188],[w89,w100,w158,w165,w173,w188],[w89,w100,w158,w173,w188,w193],[w89,w100,w158,w173,w188,w196],[w89,w100,w158,w182,w188],[w89,0xc8c8c8c8c8c8c8c8,w158,w164,w173,w188],[w89,0xc8c8c8c8c8c8c8c8,w158,w173,w188],[w89,0xccccc0c0ccccc0c0,w158,w173,w188],[w89,0xccccc0c0ccccc0c0,w158,w173,w188,w196],[w89,w117,w134,w158,w173,w188],[w89,w117,w135,w158,w173,w188],[w89,w117,w149,w158,w173,w188,w196],[w89,w117,w152,w158,w173,w188],[w89,w117,w153,w158,w173,w188],[w89,w117,w153,w158,w173,w188,w193],[w89,w117,w158,0xf0f0fcfcf0f0fcfc,w173,w188],[w89,w117,w158,w173,w188,w191],[w89,w117,w158,w173,w188,0xffff5050ffff5050],[w89,w117,w158,w173,w188,0xfffffafafffffafa],[w89,w117,w158,w173,w191],[w89,w117,w158,w182,w188],[w100,w135,w158,w173,w188],[w117,w135,w158,w173,w188],[w117,w149,w158,w164,w173,w188],[w117,w149,w158,w173,w188,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 65) (nx := s28_x_5) (decHints s28_P 1407 [0x4e6a2503f101ab00,0x62ba0e20e54f3bc,0xe31e12e374402e1,0x503303b1133000e1,0xb0f2201260bb0e25,0xc0f0e010e066102,0x11660e1db1e10e,0x2e064f66b661e011,0x60e7b3c15c0e0d0f,0x7b7beb2e7b3b06,0x1e09d01010e07b7b,0x23227c22db223312,0x32449c5e03323c1e,0xe100e10e213f13f2,0x112e013f13f01c0,0xad001661007700ab,0x74cadad71d00441e,0x20eaadad0440adad,0xf1048c12a0c0e52,0xd00441ebd3e012be,0xd1e07002cbdbd8d8,0x12010bdbd0440bdb,0xccb3dcdf0f119c10,0x1e0aa8c170442d0b,0x1f01f0caacd0ea55,0x4ac01f01f4c2c000,0xf11f4e001f01ffb4,0xe211f0e411f4e511,0xf23f230ebc001101,0xd21f0ea22aa0e223,0xf1e05e123f23f44d,0x101131f31f111e31,0x141f1031f31f440e,0x46e133112e02e33e,0x2461f00e51f0e400,0xf51f114451f51f0e,0xe11e5000e5cb451,0xe1440e33f0e4004,0x4433f33f2e571f04,0x81f481f81f6b81f,0x808822fb20ebc011,0xe0de30e13e81e33e,0x650365312e684e15,0xd0110e33e16162e5,0x5d2e35e1ed012e04,0xe11e01e31e01b0e3,0xc00fe07e35e14e33,0xe074e14403b70e05,0x71e43f3e11e73e10,0xe186640e11e43f5e,0xdd401e74f0e11e62,0xb1e71e11b1b00e14,0xe71d6c75e11b1,0x1e1664e102e15e1b,0x84f663466cc4c1e7,0x91f91f0e076c0011,0xe91f31e47791f2e5,0xe71e1b114d5e1470,0xf1e1b1e11e1b3e10,0x640e11e1b78b6ca1,0x21efd0e11e22e106,0x1e11efdde106e11e,0x5c1efd42d421efd,0x6dde106e1440eb70,0x1f445e71e6d1e11e,0x776d2e56d6d0e07b,0x1101e1471e6d1e4,0xf1e188441dc00f12,0xf2e5d1f52b501ec1,0x1f20f11810fc1fc1,0xf4e453f53f4e10ec,0x5e263f63f1e12253,0xf224220c20e610f0,0xe232530e54e61163,0x12e6556655225242,0xe01e324473f3e033,0xea1e622a22a1e612,0xe0f1e294f94f2300,0xe32e53e03313e6,0xece1f18830f1212e,0x840f80e02e814401,0x1e00e12e00e38d1f,0xe100331e01e310e8,0x1e00e10e033130f2,0x840f331e01e31448,0x2f2e1f1ff1f0e52e,0x1f402ef1f0e4f1f0,0x41f1010e31e10042,0x12f12f10f83e07e3,0x12f12f5e011e00e8,0x11e12f42b422f2c0,0x401e532f32f55001,0x1e40032f32f772e0,0xb02f4b3e0401e32f,0x5d3e02e34b20f4,0x50e65e03e31e00e3,0x83f2e14483f83f2e,0xe01e33e83e01e21e,0xe02e32e5be09e316,0xe542f42f7e0be316,0xe40042f42f770e03,0x1052f1e1401e42f1,0x50f50f1172f62f1e,0x17c2e180e12e882f,0x1e50fa2f50f92f31,0xdfc50f50f09cb2f0,0x1e321210e082e13,0x1e01e31e1011887e,0x493f1c04fc103c12,0xe0c0f33212109d14,0x1e30e00e371e0773,0x30e0d0f00110c2f0,0xf1010a3fa3f3ebc3,0xebc0ea3f322cc22,0x2ac550e2103f03f0,0x1e0143e042e31e52,0x5e11b1b111e01e3,0xb5c0e76e00e70e1b,0xe52114e1b0e00e7a,0x25532e522552bb26,0xe601e62e5244660e,0x3f2a4f223231e411,0x14d2e11e1b9e122b,0xf1e1b1e1771b1b5e,0x1f2e9b1e1b005cc2,0x5d6e02e39b00f9be,0x85e01e31e00e32e0,0x840fc3f9e0ed000e,0x8ae03e31e03e3d3f,0xe311252f7e0ed2e0,0x130f115e01e31e03,0x1001e272f62f3e21,0x1122e3fe3f11e3f1,0x1182f10e0db01e10,0x271f2cd1e03e2f3f,0x11f3f]) s28_cfg (s28_l_5) s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
set_option maxHeartbeats 0 in
theorem s28_n_6 : 79 = s28_d_6.length := by decide +kernel
def s28_d_7 : List (List Nat) := [[w9,w89,w117,w158,w173,w188],[w10,w89,w117,w158,w173,w188],[0xc0c0c0c0c0c0c0c,w89,w117,w158,w173,w188],[w42,w89,w117,w158,w173,w188],[w42,w89,w158,w173,w188],[w66,w89,w117,w158,w173,w188],[w67,w89,w117,w158,w173,w188],[w89,w100,w117,w158,w173,w188],[w89,w100,w158,w173,w188],[w89,w117,w149,w158,w173,w188],[w89,w117,w158,w164,w173,w188],[w89,w117,w158,w165,w173,w188],[w89,w117,w158,w173,w188,w193],[w89,w117,w158,w173,w188,0xffffccccffffcccc],[w89,w117,w158,w173,w188,w196]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 79) (nx := s28_x_6) (decHints s28_P 635 [0xb4f3e010e0c2f0e0,0xb0e04e30e0c4f0e0,0x2e31eb1bb10e0d,0x1e307e3003b5e07c,0xf1daa1e32e03c00,0x12b12d00aa6b8bc,0xa0a0c09ab95e7d2e,0xe9ac992e7dafba2c,0xe7d0cb1c03d4c00,0xd2e9ab0e93e7d1e0,0xe010e0d0f0e01e7,0xe32e56e08e30e10d,0x15e03e35e0dd7e02,0xfd4f1e13e5b0e3ae,0xe11e5bbe1991e1e4,0x74e5b1dd1e16ccc3,0xc5d01e5b113b0e17,0xd6ccc1e10e5b001,0x1ed71d1f41f11e5b,0x20f12e5b1a1f1b1f,0x5b77cb00f71e5b71,0x7e3110011004e10e,0x36e16e01e35e17e0,0x51e1020bfc25e03e,0xb2f4f2025edc0e10,0xedc2e0bfc4e0b026,0x92f4d0b0b2f0f221,0xc1eb121edca1f155,0xf0e01edc5fb521ed,0x1f2e00b01005f072,0x2e314d1b0f100806,0x5b2e315f2e316e0,0xe30e06ccc1e05c7e,0x25fe1f6e03e32e05,0xd892f8b2f80d3f8,0x335b6ccc08a2f02e,0xd03e0d1e00d33c3f,0x104f9e10e0d004c9,0xf4e114f111e60f2e,0xf0e182f11db9e161,0xc0e1004e60f0e121,0xc24f01e60f119,0xc5e0b104f110e60f,0x21eec0b0bfc0b0bf,0x6b1f144b2fb0f1e,0xf10f11021130f40f,0xeec1e1bb121eec73,0xd2f2025eec42c421,0xf00fe11eec028c2,0x6e15b4e15c3e11e7,0x70f43d400e70f0e3,0x1e70f11cd0e1005e,0xb0bf0f4e0b114f11,0xa2f2e03e0b1e80f0,0x7c1e91e80f20f101,0xe91e80f110011009,0xb2d2f245f35f9ac1,0xce18e80f2b3f71f6,0xe02e11e0ae11ee2f,0xf5e01e14e01ee2f9,0xf2e50524f1e02ee2,0x2f455f55f1e92e90,0xf5d449d093f514d,0x2f0093c1e91e90f0,0xf02f1e0f001452f6,0xf6e9ab1e93e90f22,0xab995e90]) s28_cfg (s28_l_6) s28_n_6 rfl (by decide +kernel)
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 15 = s28_d_7.length := rfl
def s28_d_8 : List (List Nat) := [[w89,w117,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 15) (nx := s28_x_7) (decHints s28_P 36 [0x7c0b1c0bbb0b9c0b,0x3c90bfb0b2ea0f0b,0x91ea0feb3b6bcbdb,0x98b4c91ea0f92b1d,0xea0f9]) s28_cfg (s28_l_7) s28_n_7 rfl (by decide +kernel)
def s28_x_8 := toC16 s28_d_8
theorem s28_n_8 : 1 = s28_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T : Nat := 16294835041230578210
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s29_B s24_B s24_L (by decide +kernel)
def s29_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s29_s_0
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,5,9,13,14,15],[0,2,3,4,6,7,8,10,11,12])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0x0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 17452277806639804978
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,4,5,9,12,13,14,15],[0,2,3,6,7,8,10,11])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 17501818158466659042
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,5,6,7,9,12,13,14,15],[0,2,3,4,8,10,11])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 1 = s31_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 17501606227600355874
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(18374966859414961920,4,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s32_s_0
  · exact s32_s_1
  · exact s32_s_2
  · exact s32_s_3
  · exact s32_s_4
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(2,[]),(4,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,5,9,12,13,17,21,22,23,25,28,29,30,31],[0,2,3,4,6,7,8,10,11,14,15,16,18,19,20,24,26,27])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 5 5 (Nat.pow 2 18 - 1) 14 18 (Nat.pow 2 18) (mkRep 18 14) (Nat.pow 2 252 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[6,1,2,3,5,4,0]]
def s32_d_4 : List (List Nat) := [[w89,0xcccc0000cccc0000,w117,w158,w173],[w117,w149,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 2 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w89,w117,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 2) (nx := s32_x_4) (decHints s32_P 9 [0x1e654320e10]) s32_cfg (s32_l_4) s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 1 = s32_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 16285264745991299584
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,10,14),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[9,13,14,15],[0,1,2,3,4,5,6,7,8,10,11,12])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := s33_t.mts.map (Nat.pow 2)
def s33_QM : List Nat := s33_t.xts.map (Nat.pow 2)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := []
def s33_d_3 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 1 = s33_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 2161690068878613930
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,26,30),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s34_B s26_B s26_L (by decide +kernel)
def s34_Z : List SliceD := [(17361641481138401520,7,[0,1,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s34_s_0
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,5,7,8,10,11,12,14,15,16,17,18,19,20,21,22,23,24,26,27,28],[0,2,4,6,9,13,25,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := s34_t.mts.map (Nat.pow 2)
def s34_QM : List Nat := s34_t.xts.map (Nat.pow 2)
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 (Nat.pow 2 10 - 1) 22 10 (Nat.pow 2 10) (mkRep 10 22) (Nat.pow 2 220 - 1) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_7 : List (List Nat) := [[w89,w117,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x1efe0]) s34_cfg (LevelN_nil true s34_T 6) rfl rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 1 = s34_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 14774846973815737610
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s35_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s35_B s22_B s22_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,3,[1,2,3],true),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s35_s_0
  · exact s35_s_1
  · exact s35_s_2
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(2,[(2,2,1)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,8,10,11,14,15],[0,2,4,5,6,7,9,12,13])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := s35_t.mts.map (Nat.pow 2)
def s35_QM : List Nat := s35_t.xts.map (Nat.pow 2)
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 4 4 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,5,4,2,3,6]]
def s35_d_3 : List (List Nat) := [[w89,w117,0xfaf0faf0faf0faf0,w173],[w89,w121,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 2 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w11,w89,w117,w158,w173],[w45,w89,w158,w173],[w81,w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 2) (nx := s35_x_3) (decHints s35_P 7 [0x13550e02]) s35_cfg (s35_l_3) s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 3 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w89,w117,w158,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 3) (nx := s35_x_4) (decHints s35_P 13 [0xe126e043463e11e0,0x1]) s35_cfg (s35_l_4) s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 1 = s35_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 941196290196229386
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (12297829382473034410,4,[1,2,3,4],true) := mkSlice (w := 1) s36_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (18374966859414961920,4,[0,1,2,4],true) := mkSlice (w := 8) s36_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s36_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (187647121205930,3,[1,2,3],true) := mkSlice (w := 1) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s36_B s17_B s17_L (by decide +kernel)
def s36_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],true),(18374966859414961920,4,[0,1,2,4],true),(281470681808895,6,[0,1,2,3],false),(4919131752989213764,3,[2,3,4],false),(187647121205930,3,[1,2,3],true),(217020518514230019,4,[0,3,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  simp only [s36_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s36_s_0
  · exact s36_s_1
  · exact s36_s_2
  · exact s36_s_3
  · exact s36_s_4
  · exact s36_s_5
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(1,[]),(4,[]),(2,[(2,3,1)]),(0,[]),(2,[(2,0,2)]),(2,[]),(5,[(1,1,2)]),(5,[(1,0,2)]),(2,[(0,1,3)]),(2,[(1,0,2)]),(2,[(2,3,2)]),(2,[(0,0,3)]),(2,[(2,0,1)]),(2,[(1,1,3)]),(2,[(2,0,3)]),(2,[(1,2,3)]),(2,[(1,0,2),(2,3,1)]),(2,[(1,2,3),(2,4,1)]),(2,[(2,3,1),(2,0,2)]),(2,[(2,0,3),(1,1,4)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,8,10,11,14,15,16,17,18,19,24,26,27],[0,2,4,5,6,7,9,12,13,20,21,22,23,25,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := s36_t.mts.map (Nat.pow 2)
def s36_QM : List Nat := s36_t.xts.map (Nat.pow 2)
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 22 22 (Nat.pow 2 18 - 1) 14 18 (Nat.pow 2 18) (mkRep 18 14) (Nat.pow 2 252 - 1) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,1,2,5,3,4,23,6,22,30,37,28,34,9,25,8],[35,31,24,32,27,26,36,39,29,33,16,12,14,13,7,38],[18,41,44,46,45,10,20,19,21,59,49,54,50,55,56,47],[57,58,40,51,53,48,52,42,15,43,17,60,11]]
def s36_d_3 : List (List Nat) := [[w43,w158,w173,0xffff00faffff00fa],[w159,w164,w173,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 2 = s36_d_3.length := rfl
def s36_d_4 : List (List Nat) := [[w17,w43,w158,w173,w188],[0x3200320032003200,w158,w164,w173,w188],[w43,w158,w164,w173,0xffff3232ffff3232],[w45,w89,w158,w173,w190],[w45,w158,w164,w173,w192],[w45,w159,w164,w173,w188],[w68,w117,w158,w173,w189],[w89,0xc8fac8fac8fac8fa,w158,w173,w188],[w89,w117,w158,w173,0xffff0f0affff0f0a],[w89,0xcd00cd00cd00cd00,w158,w173,w188],[w89,w158,w159,w173,w192],[0xc8fac8fac8fac8fa,w158,w164,w173,w188],[w117,w158,w161,w173,w189],[w117,w158,w164,w173,0xffff00aaffff00aa],[w117,w158,w164,w173,0xffff00faffff00fa],[w121,w158,w164,w173,w188],[0xccfeccfeccfeccfe,w158,w164,w173,w188],[0xcd00cd00cd00cd00,w158,w164,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 2) (nx := s36_x_3) (decHints s36_P 10 [0x811660680]) s36_cfg (s36_l_3) s36_n_3 rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 18 = s36_d_4.length := rfl
def s36_d_5 : List (List Nat) := [[w11,w117,w158,w164,w173,w188],[w17,w117,w158,w164,w173,w188],[w22,w45,w158,w173,w188],[w22,w68,w117,w158,w173,w188],[w22,w117,w158,w161,w173,w188],[w22,w117,w158,w173,0xff0aff0aff0aff0a,w188],[w22,w117,w158,w173,w181,w188],[w22,w117,w158,w173,w189],[w22,w117,w164,w173,w188],[w24,w45,w89,w158,w173,w188],[w24,w89,w117,w158,w173,w190],[0xf0a0f0a0f0a0f0a,w89,w117,w158,w173,w188],[w34,w117,w158,w173,w181,w188],[w43,w89,w158,w173,w188],[w43,w158,w164,w173,w188],[w45,w68,w89,w158,w173,w188],[w45,w89,w158,w159,w173,w188],[w45,w89,w158,w164,w173,w188],[w45,w89,w158,w173,w192],[w45,w158,w164,w173,w188],[w48,w89,w158,w173,w188],[0x3330333033303330,w89,w158,w173,w188],[w68,w89,w102,w158,w173,w188],[w81,w89,w102,w158,w173,w188],[w81,w117,w158,w164,w173,w188],[w89,w117,w129,w158,w173,w188],[w89,w117,w138,w158,w173,w188],[w89,w117,w158,0xf0faf0faf0faf0fa,w173,w188],[w89,w117,w158,w161,w173,w188],[w89,w117,w158,0xf5f0f5f0f5f0f5f0,w173,w188],[w89,w117,w158,0xfa00fa00fa00fa00,w173,w188],[w89,w117,w158,0xfaf0faf0faf0faf0,w173,w188],[w89,w117,w158,w173,0xffff00aaffff00aa],[w89,w117,w158,w173,w189],[w89,w117,w158,w173,w190],[w89,w117,w158,w173,0xffff2222ffff2222],[w89,w117,w158,w173,w192],[w89,w121,w158,w173,w188],[w117,w158,0xfa00fa00fa00fa00,w164,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 18) (nx := s36_x_4) (decHints s36_P 174 [0x10184bb04c145b0a,0xe11b0bbcbc1102e,0x12b711b12b1e1010,0x4b5053b10331100,0x41300116b0e10449,0x43831147bcb6004,0x4b118b0e1db19b8b,0xeb609b4b51ab55,0x1311005c5c115cab,0x31002cccc00111e0,0x11033031101103,0xb11e2b0e2115b0e1,0xe2b3b0e4b12b710,0xc0e21a0e52e4b0e1,0x360d]) s36_cfg (s36_l_4) s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
set_option maxHeartbeats 0 in
theorem s36_n_5 : 39 = s36_d_5.length := by decide +kernel
def s36_d_6 : List (List Nat) := [[w11,w89,w117,w158,w173,w188],[w22,w89,w117,w158,w173,w188],[w22,w117,w158,w173,w188],[w24,w89,w117,w158,w173,w188],[w34,w89,w117,w158,w173,w188],[w45,w89,w117,w158,w173,w188],[w45,w89,w158,w173,w188],[w68,w89,w117,w158,w173,w188],[w81,w89,w117,w158,w173,w188],[w89,w102,w158,w173,w188],[w89,w117,w149,w158,w173,w188],[w89,w117,w158,w164,w173,w188],[w89,w117,w158,w173,w181,w188],[w89,w117,w158,w173,w184,w188],[w89,w117,w158,w173,0xfff0fff0fff0fff0,w188],[w117,w158,w164,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 39) (nx := s36_x_5) (decHints s36_P 353 [0xe201fc000e1ec2e1,0x21e18111efb0dfb1,0x7111d22104e1fb1e,0x10b100903e11e72d,0x9b1092e0100e713b,0x7b6e00e7db71ab1,0x221e013311e79e,0x6b3e01e0c3d0c8b5,0x210e02e10c0c0020,0x1e11e1c5d1c114d2,0x10110e01c1c11b00,0x1e11e56d5112e04e,0x14c2e12e500116e0,0x16ccb00e57d551e0,0x56b2201e5a22107b,0x411038d00110e37e,0x4e1a7c4420e43b2e,0x2118c0e2c0e4019d,0x9e02c2c19c2c2c12,0xe053e01eac7c229c,0x114413003e11eacb,0x13e02e422ad1e010,0x3e01e43838c0e090,0x32e422bd10cb05b3,0x2022330e230b31b,0x1e422eb220cd2122,0xdd3e05110e22e100,0x23e021e03221003e,0xe02efd1e2020e0ed,0xf5e093e06c2e0bb6,0x5e10f36300]) s36_cfg (s36_l_5) s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 16 = s36_d_6.length := rfl
def s36_d_7 : List (List Nat) := [[w89,w117,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 16) (nx := s36_x_6) (decHints s36_P 33 [0xb907b6aeb00ab8b0,0x5b6b2e01e3cdb81,0x3b0bb00e3c00b9b,0x4e3c]) s36_cfg (s36_l_6) s36_n_6 rfl (by decide +kernel)
def s36_x_7 := toC16 s36_d_7
theorem s36_n_7 : 1 = s36_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 14774865253196553642
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s37_B s27_B s27_L (by decide +kernel)
def s37_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  simp only [s37_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s37_s_0
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,5,7,8,10,11,12,14,15,17,19,24,26,27,30,31],[0,2,4,6,9,13,16,18,20,21,22,23,25,28,29])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := s37_t.mts.map (Nat.pow 2)
def s37_QM : List Nat := s37_t.xts.map (Nat.pow 2)
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_6 : List (List Nat) := [[w89,w117,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0x1dfe0]) s37_cfg (LevelN_nil true s37_T 5) rfl rfl (by decide +kernel)
def s37_x_6 := toC16 s37_d_6
theorem s37_n_6 : 1 = s37_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 17505740245292868096
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,10,14),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s38_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s38_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s38_B s33_B s33_L (by decide +kernel)
def s38_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(281470681808895,4,[0,1,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  simp only [s38_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s38_s_0
  · exact s38_s_1
  · exact s38_s_2
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[9,13,14,15,20,21,22,23,25,28,29,30,31],[0,1,2,3,4,5,6,7,8,10,11,12,16,17,18,19,24,26,27])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := s38_t.mts.map (Nat.pow 2)
def s38_QM : List Nat := s38_t.xts.map (Nat.pow 2)
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 3 3 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[1,4,0,2,3]]
def s38_d_4 : List (List Nat) := [[w10,w89,w117,w158,w173],[w34,w117,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 2 = s38_d_4.length := rfl
def s38_d_5 : List (List Nat) := [[w89,w117,w158,w173,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 2) (nx := s38_x_4) (decHints s38_P 6 [0x431e210]) s38_cfg (s38_l_4) s38_n_4 rfl (by decide +kernel)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 1 = s38_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 6 := lowSearch s38_B s38_l_5 (by decide +kernel)

def stop_T : Nat := 941003831637630378
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,17,21),(3,0,8),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,6,[1,2,3,4,5],true) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,9,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,6,[0,1,2,4,5],true) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,8,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294967295,7,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446744069414584320,6,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4919131752989213764,5,[2,3,4,5],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (9838263505978427528,4,[2,3,4,5],true) := mkSlice (w := 3) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (5787213827046133840,6,[1,3,4,5],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (6124988953138320640,4,[1,2,4,5],true) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (93823560602965,5,[1,2,3,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12297829379609722880,4,[1,2,3,4],true) := mkSlice (w := 33) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3689292520605548544,5,[0,2,3,5],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085086035472220160,5,[0,1,3,5],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (264913582878960,7,[0,1,3,5],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18374686483949813760,4,[0,1,2,5],true) := mkSlice (w := 24) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4629771061636907072,4,[3,4,5],false) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (9259542123273814144,3,[3,4,5],true) := mkSlice (w := 7) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (75058848482372,4,[2,3,5],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (5764695485306654720,3,[1,4,5],true) := mkSlice (w := 12) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (88304527626320,4,[1,3,5],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (2694881440,3,[1,3,4],true) := mkSlice (w := 5) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (2863267840,3,[1,2,3],true) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3311419785987,4,[0,3,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (50529027,3,[0,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3855,4,[0,1,3],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (280375465082880,3,[0,1,2],true) := mkSlice (w := 40) stop_B s24_B s24_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4,5],false),(12297829382473034410,6,[1,2,3,4,5],true),(17361641481138401520,9,[0,1,3,4,5],false),(18374966859414961920,6,[0,1,2,4,5],true),(281470681808895,8,[0,1,2,3,5],false),(18446462603027742720,8,[0,1,2,3,5],false),(4294967295,7,[0,1,2,3,4],false),(18446744069414584320,6,[0,1,2,3,4],true),(4919131752989213764,5,[2,3,4,5],false),(9838263505978427528,4,[2,3,4,5],true),(5787213827046133840,6,[1,3,4,5],false),(6124988953138320640,4,[1,2,4,5],true),(93823560602965,5,[1,2,3,5],false),(12297829379609722880,4,[1,2,3,4],true),(3689292520605548544,5,[0,2,3,5],false),(858993459,5,[0,2,3,4],false),(1085086035472220160,5,[0,1,3,5],false),(264913582878960,7,[0,1,3,5],false),(4042322160,6,[0,1,3,4],false),(18374686483949813760,4,[0,1,2,5],true),(4294901760,6,[0,1,2,3],false),(4629771061636907072,4,[3,4,5],false),(9259542123273814144,3,[3,4,5],true),(75058848482372,4,[2,3,5],false),(5764695485306654720,3,[1,4,5],true),(88304527626320,4,[1,3,5],false),(2694881440,3,[1,3,4],true),(2863267840,3,[1,2,3],true),(3311419785987,4,[0,3,5],false),(50529027,3,[0,3],false),(808464432,4,[0,3,4],false),(3855,4,[0,1,3],false),(280375465082880,3,[0,1,2],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
  · exact stop_s_30
  · exact stop_s_31
  · exact stop_s_32
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(15,[]),(8,[]),(30,[]),(21,[]),(32,[]),(23,[]),(28,[]),(3,[]),(10,[]),(10,[(0,0,1)]),(14,[]),(1,[]),(20,[(2,3,1)]),(18,[]),(11,[]),(24,[]),(13,[]),(27,[]),(7,[]),(18,[(2,2,1)]),(22,[]),(9,[]),(29,[]),(6,[]),(10,[(0,0,1),(1,2,4)]),(10,[(2,1,3)]),(1,[(0,0,2)]),(19,[]),(26,[]),(3,[(1,0,1)]),(31,[]),(3,[(0,1,4)]),(8,[(1,1,2),(0,0,4)]),(2,[(0,1,2),(1,0,5)]),(2,[(2,2,1),(1,4,5)]),(0,[(0,2,4)]),(0,[(2,2,4),(0,0,2)]),(10,[(0,1,3)]),(6,[(0,0,3)]),(4,[(0,1,3)]),(5,[(0,1,3)]),(2,[(1,2,4),(2,5,1)]),(28,[(1,0,2)]),(2,[(2,2,4),(2,2,1)]),(2,[(2,2,1)]),(2,[(0,1,2)]),(2,[(1,2,4),(0,1,5)]),(2,[(0,1,2),(2,2,1)]),(2,[(0,1,2),(2,2,0)]),(2,[(1,0,4),(0,2,5)]),(2,[(2,2,1),(1,2,4)]),(2,[(1,0,2),(2,5,1)]),(2,[(1,0,2),(0,1,5)]),(2,[(1,0,2),(0,1,2)]),(21,[(1,0,1)]),(6,[(2,0,3)]),(2,[(1,2,4)]),(2,[(2,2,4)]),(2,[(2,1,4),(2,2,5)]),(2,[(1,0,4)]),(2,[(0,1,2),(2,2,4)]),(2,[(1,0,1),(0,1,2)]),(5,[(2,3,1)]),(2,[(2,1,4),(2,2,1)]),(2,[(1,0,2)]),(2,[(2,2,4),(1,0,5)]),(2,[(1,0,4),(2,2,1)]),(2,[(0,1,2),(1,0,4)]),(2,[(2,2,1),(2,2,0)]),(2,[(2,2,0),(1,4,5)]),(2,[(0,1,2),(2,2,1),(1,4,6)]),(2,[(2,1,4)]),(2,[(2,1,2)]),(2,[(2,2,0)]),(2,[(1,0,1),(0,2,5)]),(5,[(0,1,3),(2,3,0)]),(2,[(1,0,4),(2,5,2)]),(2,[(2,2,1),(0,1,2),(1,0,6)]),(2,[(1,1,4)]),(2,[(1,1,2)]),(2,[(1,0,1)]),(7,[(2,0,1)]),(2,[(2,1,0)]),(2,[(2,2,1),(1,0,2)]),(2,[]),(5,[(0,0,3),(0,1,3)]),(2,[(0,1,2),(2,0,5)]),(5,[(1,0,1),(0,3,5)]),(17,[(0,1,2)]),(12,[(0,0,1),(0,2,4)]),(4,[(0,1,3),(2,3,0)]),(2,[(2,2,0),(1,0,4)]),(2,[(1,0,1),(1,0,4)]),(2,[(1,0,1),(0,2,5),(1,0,2)]),(2,[(1,0,4),(2,2,4)]),(2,[(1,2,4),(2,1,4)]),(2,[(0,1,2),(1,2,4)]),(5,[(0,1,3),(2,3,4)]),(5,[(2,3,1),(1,4,5)]),(2,[(2,2,0),(1,0,2)]),(2,[(1,0,2),(2,5,4)]),(2,[(1,0,1),(1,0,2)]),(5,[(2,3,4)]),(2,[(1,2,4),(2,2,4)]),(28,[(1,1,2)]),(2,[(1,0,4),(2,1,4)]),(2,[(2,2,1),(2,1,2)]),(23,[(0,0,1)]),(4,[(2,3,1)]),(2,[(1,0,4),(2,2,5)]),(2,[(1,0,2),(1,4,5)]),(2,[(1,1,2),(2,5,4)]),(5,[(0,1,3),(1,0,4)]),(2,[(1,0,1),(2,5,4)]),(5,[(1,3,4)]),(5,[(2,3,0)]),(2,[(2,2,1),(2,4,5)]),(18,[(0,0,2)]),(4,[(2,3,4)]),(5,[(2,0,1),(2,3,5)]),(5,[(1,0,3)]),(5,[(1,0,1)]),(2,[(1,2,4),(2,5,0)]),(20,[(0,0,3)]),(4,[]),(5,[]),(10,[(1,1,3)]),(5,[(2,3,0),(2,3,1)]),(4,[(1,3,4)]),(4,[(2,3,0)]),(2,[(2,1,4),(1,2,5)]),(2,[(2,1,4),(1,0,5)]),(2,[(2,1,2),(1,0,5)]),(2,[(1,1,2),(0,1,2)]),(5,[(2,0,4),(0,1,3)]),(2,[(1,0,1),(2,5,2)]),(10,[(2,3,1)]),(6,[(2,0,3),(1,1,5)]),(25,[(0,0,1)]),(17,[(0,1,2),(1,0,2)]),(5,[(1,0,4)]),(4,[(1,0,3)]),(2,[(2,2,4),(1,1,2)]),(2,[(1,0,1),(1,2,4)]),(5,[(1,0,4),(0,3,5)]),(5,[(0,1,3),(2,3,1),(1,4,6)]),(4,[(1,0,4)]),(2,[(2,2,0),(2,2,4)]),(2,[(1,0,2),(2,2,4)]),(2,[(2,2,4),(1,1,5)]),(2,[(1,0,2),(2,1,4)]),(1,[(2,3,2)]),(5,[(0,0,3)]),(5,[(2,0,1)]),(2,[(1,0,1),(2,2,4)]),(5,[(2,0,3),(1,4,5)]),(5,[(1,0,3),(2,5,1)]),(5,[(2,0,1),(1,4,5)]),(5,[(0,1,3),(2,4,0),(2,3,6)]),(5,[(1,1,3)]),(5,[(2,0,3)]),(4,[(2,3,4),(1,0,5)]),(4,[(1,3,4),(2,5,0)]),(5,[(2,0,3),(1,1,5)]),(5,[(1,0,3),(2,0,1)]),(2,[(2,2,1),(1,0,4),(2,2,4)]),(2,[(2,2,1),(1,2,4),(2,1,4)]),(17,[(0,1,2),(2,2,0)]),(17,[(1,0,1),(0,2,4)]),(5,[(1,0,1),(0,3,5),(2,3,1)]),(5,[(2,0,4)]),(5,[(1,0,1),(2,5,3)]),(2,[(2,2,1),(1,4,5),(1,2,4)]),(2,[(1,0,1),(0,2,5),(1,2,4)]),(18,[(2,0,2)]),(2,[(2,2,1),(1,0,2),(2,6,4)]),(4,[(0,1,3),(2,4,0),(2,3,6)]),(14,[(1,0,3)]),(2,[(1,0,1),(1,0,4),(2,6,2)]),(2,[(1,0,1),(0,2,5),(1,0,4)]),(16,[]),(5,[(2,3,4),(1,0,4)]),(5,[(0,0,3),(2,3,4)]),(5,[(0,3,4),(0,1,3)]),(2,[(2,2,0),(2,1,4)]),(5,[(2,0,1),(1,0,4)]),(31,[(2,2,1)]),(2,[(1,0,4),(2,5,2),(0,1,4)]),(2,[(0,1,2),(2,2,0),(1,0,4)]),(5,[(0,1,3),(2,0,5),(2,3,1),(1,4,7)]),(12,[(0,0,1),(2,2,4)]),(5,[(1,1,4)]),(5,[(2,3,4),(1,1,5)]),(5,[(2,3,4),(2,0,5)]),(5,[(2,1,4),(1,3,4)]),(5,[(0,0,3),(1,3,4)]),(4,[(0,1,3),(2,4,0)]),(5,[(0,1,3),(2,4,0)]),(2,[(0,1,2),(0,0,2),(2,2,4)]),(2,[(0,1,2),(2,2,4),(1,0,6)]),(2,[(2,2,0),(1,0,4),(2,2,4)]),(2,[(1,0,1),(2,2,4),(1,0,4)]),(2,[(1,0,2),(2,5,1),(2,2,4)]),(5,[(0,0,3),(1,4,5)]),(2,[(1,0,1),(0,2,5),(2,2,4)]),(2,[(1,0,4),(2,5,2),(2,1,4)]),(2,[(0,1,2),(1,0,5),(2,2,0)]),(2,[(1,0,2),(0,1,2),(1,0,6)]),(14,[(2,3,0)]),(2,[(1,0,2),(1,0,1),(0,1,2)]),(2,[(0,1,2),(2,2,4),(1,0,6),(0,0,2)]),(2,[(1,0,1),(0,2,5),(2,2,4),(1,0,4)]),(5,[(1,0,2),(2,3,1)]),(17,[(0,1,2),(1,0,4)]),(5,[(0,1,3),(0,0,4)]),(2,[(0,1,2),(2,2,4),(1,0,4)]),(2,[(0,1,2),(2,0,2),(2,2,4)]),(2,[(0,1,2),(1,0,4),(2,2,6)]),(5,[(2,0,3),(2,3,4)]),(2,[(1,0,1),(2,5,2),(2,2,4)]),(2,[(2,1,4),(2,2,5),(1,2,4)]),(20,[(0,1,3),(2,3,1)]),(2,[(2,1,4),(2,2,5),(1,0,4)]),(2,[(1,0,4),(0,2,5),(2,2,1)]),(5,[(2,3,1),(2,4,5),(0,1,3)]),(17,[(0,1,2),(0,0,2)]),(2,[(0,1,2),(1,3,5),(1,0,2)]),(2,[(0,1,2),(1,3,5),(2,2,0)]),(2,[(1,0,4),(0,2,5),(0,1,2)]),(2,[(0,1,2),(1,0,2),(2,6,4)]),(5,[(0,0,3),(1,0,4)]),(5,[(2,0,1),(2,4,5),(0,1,3)]),(2,[(0,1,2),(0,0,2),(2,2,4),(1,0,4)]),(5,[(0,0,3),(2,3,4),(1,0,4)]),(5,[(2,0,3),(1,1,5),(2,3,4)]),(17,[(2,2,1),(2,2,1),(1,3,5)]),(17,[(0,1,2),(2,0,2),(1,3,5)]),(17,[(0,1,2),(0,0,2),(1,0,2)]),(5,[(2,0,2),(2,3,1)]),(2,[(0,1,2),(0,0,2),(1,0,2),(2,7,4)]),(17,[(1,0,1),(0,2,4),(1,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,8,10,11,12,14,15,17,19,24,26,27,30,31,32,33,34,35,36,37,38,39,40,42,43,44,48,49,50,51,56,58,59],[0,2,4,6,9,13,16,18,20,21,22,23,25,28,29,41,45,46,47,52,53,54,55,57,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 241 241 (Nat.pow 2 28 - 1) 36 28 (Nat.pow 2 28) (mkRep 28 36) (Nat.pow 2 1008 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,4,5,2,7,3,10,14,11,12,16,6,9,17,21],[18,8,24,23,26,27,29,25,15,31,20,32,13,19,22,30],[36,39,38,40,35,28,33,34,42,54,55,241,243,258,89,62],[284,75,244,297,308,285,81,87,245,268,263,43,242,249,256,272],[510,348,90,246,247,277,289,250,254,259,265,262,281,416,384,390],[326,85,108,298,294,302,252,275,283,251,260,264,266,261,270,318],[366,474,98,37,48,276,288,304,306,274,253,290,493,321,398,311],[356,322,367,386,394,267,299,293,269,282,307,248,273,279,287,255],[271,291,320,492,509,360,317,319,408,325,333,328,345,368,374,499],[498,479,70,77,521,578,41,286,296,300,257,280,346,420,495,337],[338,370,491,506,371,372,436,336,385,395,469,339,344,413,347,353],[363,355,357,359,362,358,375,379,381,427,450,425,475,439,899,63],[118,61,44,124,303,278,352,421,430,389,387,448,496,137,452,457],[312,316,315,373,397,455,119,334,331,327,329,335,330,428,354,365],[458,310,376,396,401,422,438,423,478,340,444,447,467,463,464,343],[614,623,97,581,571,797,886,903,905,45,301,305,295,309,292,446],[313,314,403,433,462,451,476,484,486,508,453]]
def stop_d_3 : List (List Nat) := [[0xf0f3fff020a22aa,w44,w173,w206],[w44,w154,w173,w200],[w127,w154,w173,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 3 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w4,w45,w89,w155,w197],[w5,w63,w138,w158,w188],[w7,w62,w138,w158,w188],[w7,w81,w102,w154,w212],[w7,w89,w111,w154,w197],[w7,w117,w138,w155,w212],[w8,w81,w102,w154,w197],[w21,w44,w154,w173,w197],[0xf0a3faa0f0a3faa,w102,w163,w173,w197],[w28,w102,w123,w158,w188],[w39,w154,w173,w205,w216],[w39,w154,w173,w207],[0x3200220032002200,w154,w163,w173,w197],[w44,w68,w154,w173,w197],[w44,w127,w154,w173,w197],[w44,w154,w162,w173,w197],[w44,w154,w163,w173,w206],[w44,w154,w173,w181,w197],[w44,w154,w173,w187,w197],[w44,w154,w173,w206],[w45,w89,w155,w197,w215],[w45,w138,w140,w154,w197],[w45,w138,w140,w155,w197],[w45,w138,w155,w163,w197],[w45,w138,w155,w181,w197],[w45,w138,w155,w197,w212],[w45,w138,w156,w188,w212],[w45,w140,w154,w173,w207],[w46,0x33ff33ff33aa33aa,w150,w158,w188],[w55,w140,w154,w173,w197],[w55,w154,w163,w173,w197],[0x33fa33aa33fa33aa,w154,w163,w173,w197],[w68,w102,w154,w173,w201],[w68,w102,w154,w173,w205],[w68,w117,w154,w173,w205],[w81,w92,w102,w154,w197],[w89,w102,w154,w173,w200],[w89,w102,w154,w173,0xffffffff0f0a3faa],[w89,w102,w154,w173,w203],[w89,w102,w154,w173,w208],[w89,w102,w154,w173,w209],[w89,w127,w154,w173,w197],[w102,w129,w154,w173,w205],[w102,w138,w154,w181,w197],[w102,w138,w155,w181,w197],[w102,w140,w154,w173,w198],[w102,w140,w154,w173,w203],[w102,w149,w154,w173,w198],[w102,w154,w160,w173,w201],[w102,w154,w162,w181,w197],[w102,w154,w162,w187,w197],[w102,w154,0xfaf0ea00faf0ea00,w181,w197],[w102,w154,w163,w173,w198],[w102,w154,w163,w173,0xffffffff00fa00aa],[w102,w154,w163,w173,w200],[w102,0xf5f0d500f5f0d500,w163,w173,w197],[w111,w140,w154,w173,w197],[w111,w149,w154,w173,w197],[w111,w154,w163,w173,w197],[w117,w129,w154,w173,w205],[w117,w138,w155,w173,w198],[w117,w138,w155,w173,0xffffffff0a0a0aaa],[w117,w138,w155,0xff0affaaff0affaa,w197],[w117,w140,w154,w173,w198],[w121,w140,w154,w173,w197],[0xccfaccaaccfaccaa,w154,w163,w173,w197],[w127,w154,w163,w173,w197],[w129,w140,w154,w173,w197],[0xddffcc00ddffcc00,w138,w158,w181,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 3) (nx := stop_x_3) (decHints stop_P 34 [0xc3c3c4eb0df3c10f,0xb0dfeb0df1b1d0c0,0xd1e3c3d1d3d3c3ce,0xc3d7e0cec1b1b0c0,0x1b1e0c10f3d3de]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 69 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w0,w89,w102,w154,w173,w197],[w1,w68,w102,w154,w173,w197],[w1,w117,w138,w155,w173,w197],[w3,w19,w117,w129,w158,w188],[0xdd00dd00,w45,w129,w158,w188,w212],[w4,w45,w89,w158,w195,w197],[w4,w45,w138,w158,w188,w212],[w4,w89,w117,w155,w173,w197],[w5,w45,w138,w158,w188,w197],[w5,w63,w140,w158,w173,w188],[w5,w102,w138,w158,w188,w217],[w7,w11,w89,w102,w154,w197],[w7,w19,w45,w150,w158,w188],[w7,w29,w117,w138,w158,w212],[w7,w31,w117,w138,w158,w188],[w7,w45,w129,w158,w188,w212],[w7,w45,w137,w150,w158,w188],[w7,w45,w138,w158,w188,w212],[w7,w62,w81,w102,w158,w188],[w7,w62,w140,w158,w173,w188],[w7,w62,w149,w158,w173,w188],[w7,w81,w89,w102,w154,w197],[w7,w81,w99,w102,w158,w188],[w7,w81,w102,w158,w194,w212],[w7,w89,w102,w154,w173,w212],[w7,w89,w111,w158,w194,w197],[w7,w89,w117,w138,w155,w197],[w7,w102,w138,w158,w188,w212],[w7,w102,w138,w158,w188,w216],[w7,w117,w138,w158,w195,w212],[w8,w29,w117,w138,w158,w197],[w8,w45,w129,w158,w188,w197],[w8,w45,w138,w158,w188,w197],[w8,w58,w81,w102,w158,w188],[w8,w81,w102,w158,w194,w197],[w8,w89,w102,w154,w173,w197],[w8,w102,w138,w158,w188,w197],[0xf0f0000030f0,w45,w89,w157,w173,w207],[w10,w45,w89,w157,w173,w207],[w10,w102,w140,w158,w173,w203],[w11,w102,w140,w154,w173,w197],[w11,w102,w149,w154,w173,w197],[w11,w102,w154,w163,w173,w197],[w11,w117,w138,w155,w173,w197],[w11,w117,w140,w154,w173,w197],[0xfa00aa00fa00aa,w102,w154,w163,w173,w197],[w19,w37,w117,w158,w173,w188],[w19,w45,w46,w150,w158,w188],[w19,w112,w117,w129,w158,w188],[w19,w117,w145,w158,w173,w188],[w21,w89,w102,w154,w173,w197],[w21,w102,w154,w163,w173,w197],[0xa0a0aaa0a0a0aaa,w117,w138,w155,w173,w197],[w23,w68,w102,w154,w173,w197],[w23,w102,w154,w160,w173,w197],[w23,w102,w154,w173,0xff0affaaff0affaa,w197],[w23,w102,w154,w173,w181,w197],[w23,w102,w154,w173,w201],[w23,w102,w163,w173,w197],[w25,w68,w89,w102,w154,w197],[w25,w89,w102,w154,w173,w202],[w25,w89,w102,w154,w181,w197],[w25,w89,w102,w154,w202],[w25,w89,w102,w186,w197],[0xf0a3faa0f0a3faa,w89,w102,w154,w173,w197],[w27,w89,w102,w154,w173,w197],[w27,w102,w140,w154,w173,w197],[w28,w46,w102,w158,w188,w212],[w28,w117,w123,w158,w173,w188],[0x1122112255aa55aa,w117,w158,w173,w188,w197],[w29,w102,w138,w158,w181,w197],[w31,w45,w138,w158,w188,w197],[0x11ff11ffee00ee00,w89,w117,w158,w173,w188],[0x11ff11ffff00ff00,w89,w117,w138,w158,w188],[w33,w46,w102,w158,w188,w212],[w33,w98,w102,w158,w188,w197],[0x22002200ee00ee00,w117,w158,w173,w188,w212],[w34,w102,w154,w173,w181,w197],[w34,w140,w154,w173,w197],[w38,w45,w158,w173,w188,w212],[w38,w102,w158,w173,w188,w212],[w39,w45,w154,w173,w197],[w39,w57,w62,w158,w173,w205],[w39,w63,w158,w173,w188,w207],[w39,w68,w102,w154,w173,w197],[w39,w68,w117,w154,w173,w197],[w39,w102,w129,w154,w173,w197],[w39,w102,w154,w173,w181,w197],[w39,w102,w154,w173,w205],[w39,w117,w129,w154,w173,w197],[w39,w117,w154,w173,w181,w197],[w39,w117,w154,w173,w205],[w39,w140,w154,w173,w197],[w39,w149,w154,w173,w197],[w39,w158,w173,w194,w205,w216],[w39,w158,w173,w194,w207],[w40,w102,w158,w173,w188,w205],[w40,w102,w158,w173,w188,w212],[w41,w89,w149,w154,w173,w197],[w44,w89,w154,w163,w173,w197],[w44,w89,w154,w173,w197],[w44,w154,w163,w173,w197],[w44,w154,w173,w197],[w45,w46,w137,w150,w158,w188],[w45,w68,w89,w102,w154,w197],[w45,w72,w89,w157,w173,w188],[w45,w89,w102,w154,w173,w207],[w45,w89,w102,w154,w181,w197],[w45,w89,w102,w154,w207],[w45,w89,w138,w155,w173,w197],[w45,w89,w138,w155,w197],[w45,w89,w138,w156,w188,w197],[w45,w89,w140,w154,w173,w197],[w45,w89,w158,w195,w197,w215],[w45,w128,w129,w158,w188,w212],[w45,w129,w158,w167,w188,w212],[w45,w136,w138,w158,w188,w212],[w45,w138,w140,w158,w194,w197],[w45,w138,w140,w158,w195,w197],[w45,w138,w158,w167,w188,w212],[w45,w138,w158,w181,w195,w197],[w45,w138,w158,w195,w197,w212],[w45,w140,w154,w173,w197],[w45,w140,w158,w173,w194,w207],[w46,w48,w150,w158,w173,w188],[w46,w68,w102,w158,w188,w212],[w46,w73,w89,w102,w158,w188],[w46,w81,w102,w158,w188,w212],[w46,w89,w102,w123,w158,w188],[w46,w89,w102,w158,w188,w198],[w46,w89,w102,w158,w188,w210],[w46,w89,w102,w158,w188,w211],[w46,w117,w129,w158,w188,w212],[w46,w117,w138,w158,w188,w212],[w48,w89,w102,w154,w173,w197],[w49,w81,w102,w158,w188,w197],[w55,w89,w102,w154,w173,w197],[w55,w89,w154,w173,w197],[w55,w140,w158,w173,w194,w197],[0x33aa33aaffaaffaa,w81,w102,w158,w188,w197],[w56,w89,w154,w173,w197],[0x33f0330033f03300,w89,w154,w173,w197],[0x33f0330033f03300,w89,w154,w186,w197],[w57,w81,w92,w102,w158,w197],[w57,w102,w129,w158,w173,w205],[w57,w102,w138,w158,w181,w197],[w57,w102,w140,w158,w173,w198],[w57,w102,w140,w158,w173,w203],[w57,w111,w140,w158,w173,w197],[w57,w129,w140,w158,w173,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 402 [0x7b71a3f0d10c3b3b,0x13b4dd10f10f0d1b,0x7d7da2f40e1deb1a,0x1d80f3b3bdda7d7b,0xf8d90f90feb80f1d,0x3fb3fb2f81f0c4c5,0xcf0cfbf3b73d3cc,0xd3c91fd2f0c4c2f4,0x3f4a0f4e3f01d3f3,0x1b04f3c1cfd5f1bf,0xb0f14f0c1ba1f98f,0x3c3c0c7b0c0c7b0c,0xc3c3c7bb0f7b3c7b,0xdf0e7b1b1b3c3c0,0xcec7bec4ec1b0eb6,0xc1b1b6e3cec3c3ce,0xa8f1b1bab0e1bece,0x9d0c424fecec20f4,0x2cfc0fc0f00c434f,0xb9d7b440c7bbbbb3,0xc1b1b0c0c0447b7,0x1e4b1f40c0e1b2e,0xcd1f9d0cc1f0ce2f,0x3c3c47b0c0c7b0c0,0xf0c3c3c447bd1f7b,0x40e0c4e5f3c3c4e1,0x47be5f7b3c3c2e0c,0x9d7b0e40c0c3c3c4,0x1b1b440c7b1b0e7b,0xc0c7b1b1b7b7b44,0xb1fdb0df433e1f04,0xd0e400db0dfdb0df,0x1b0e3de3f0c2e1b3,0xe3c3dd0f3d2d3d0e,0x3cf5ff3ff2f1b1b2,0x3de0f30f1b1b3d3c,0xe0f3d1e1b1e3c04f,0xee3cf1f3c3d44f3d,0xc1e0c7b0ced40c4a,0xfd4e0cf0f774a6e3,0xd22f0c12f0c02f0c,0xf22f0c0c7b7ba3f0,0x448d7b12ff0ffd01,0x1e3c0c01f1b1b4ed,0xb406f410c0f010ed,0x2e0c32f411f440c3,0xf3ab0c0c54f0c0c4,0xdf0e1b41b1b4432,0xb60df1b1bb60dfb6,0xdf1b1b3cabab1b1e,0x60df1b1bb60dfb60,0x333cabab1bb60dfb]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[0x33ff220033ff2200,w138,w140,w158,w173,w197],[w60,w140,w158,w173,w188,w197],[w61,w140,w158,w173,w188,w204],[w62,w138,w158,w173,w188,w197],[w62,w140,w158,w173,w188,w205],[w62,w142,w158,w173,w188,w197],[w62,w149,w158,w173,w188,w205],[w63,w89,w138,w158,w188,w197],[w63,w89,w157,w173,w188],[w63,w138,w140,w158,w188,w197],[w63,w140,w158,w173,w188,w207],[0x33ff33ff33aa33aa,w122,w150,w158,w173,w188],[w64,w81,w89,w102,w158,w188],[w68,w89,w102,w154,w186,w197],[w68,w102,w140,w154,w173,w197],[w68,w102,w154,w163,w173,w197],[w68,w102,w154,w173,w197,w212],[w68,w102,w158,w173,w194,w205],[w68,w117,w158,w173,w194,w205],[w70,w89,w102,w154,w173,w197],[0x5550550055505500,w89,w102,w154,w173,w197],[0x5550550055505500,w89,w102,w154,w186,w197],[w72,w89,w102,w158,w169,w188],[w73,w89,w102,w154,w173,w197],[w73,w89,w102,w157,w173,w188],[w73,w89,w102,w158,w169,w188],[0x99aa99aa55aa55aa,w117,w158,w173,w188,w197],[w81,w89,w102,w154,w186,w197],[w81,w89,w102,w154,w197,w217],[w81,w89,w102,w157,w188,w217],[w81,w92,w102,w158,w194,w197],[w81,w102,w117,w154,w181,w197],[w81,w102,w140,w154,w173,w197],[w81,w102,w154,w163,w173,w197],[w81,w102,w154,w173,w197,w212],[w81,w102,w154,w181,w197],[w81,w117,w140,w154,w173,w197],[w83,w89,w102,w158,w188,w207],[0xaaa0aa00aaa0aa00,w89,w102,w154,w186,w197],[w89,w92,w102,w154,w173,w197],[w89,0xafaabfaaafaabfaa,w102,w154,w173,w197],[w89,w97,w102,w154,w173,w197],[w89,w102,w111,w154,w173,w197],[w89,w102,w117,w154,w173,w198],[w89,w102,w121,w154,w173,w197],[w89,w102,w129,w154,w173,w197],[w89,w102,w131,w154,w173,w197],[w89,w102,w138,w154,w173,w197],[w89,w102,w138,w155,w173,w197],[w89,w102,w142,w154,w173,w197],[w89,w102,w154,0xf0fac0aaf0fac0aa,w173,w197],[w89,w102,w154,w160,w173,w197],[w89,w102,w154,0xf5f0d500f5f0d500,w173,w197],[w89,w102,w154,w162,w173,w197],[w89,w102,w154,0xfaf0ea00faf0ea00,w173,w197],[w89,w102,w154,w170,w173,w197],[w89,w102,w154,w171,w173,w197],[w89,w102,w154,w173,w197,w198],[w89,w102,w154,w173,w197,w210],[w89,w102,w154,w173,w197,w211],[w89,w102,w154,w173,w198],[w89,w102,w154,w173,w201],[w89,w102,w154,w173,w202],[w89,w102,w154,w173,w204],[w89,w102,w154,w173,w205],[w89,w102,w154,w173,w207],[w89,w102,w158,w173,w194,w203],[w89,w102,w158,w173,w194,w208],[w89,w102,w158,w173,w194,w209],[w89,w106,w117,0xf0f0c000f0f0e000,w173,w197],[w89,w111,w117,w154,w173,w197],[w89,w111,w154,w173,w197],[w89,w117,w138,w155,w186,w197],[w89,w117,w138,w155,w197,w217],[w89,w117,w154,w173,w205],[w89,w117,w155,w166,w173,w197],[w89,w117,w155,w173,w197,w215],[w89,w117,w158,0xfaf0aa00fef0ee00,w173,w197],[w102,w129,w158,w168,w188,w205],[w102,w129,w158,w173,w194,w205],[w102,w138,w140,w154,w173,w197],[w102,w138,w140,w155,w173,w197],[w102,w138,w140,w158,w188,w207],[w102,w138,w158,w181,w194,w197],[w102,w138,w158,w181,w195,w197],[w102,w139,w158,w173,w188,w198],[w102,w140,w151,w158,w173,w203],[w102,w140,w154,w173,w181,w197],[w102,w140,w158,w166,w173,w197],[w102,w140,w158,w173,w188,w208],[w102,w140,w158,w173,w188,w209],[w102,w140,w158,w173,w194,w198],[w102,w140,w158,w173,w194,w203],[w102,w146,w158,w173,w188,w198],[w102,w149,w154,w173,w181,w197],[w102,w149,w158,w173,w194,w198],[w102,w154,w162,w163,w173,w197],[w102,w154,w163,w173,w181,w197],[w102,w154,w163,w173,w187,w197],[w103,w146,w158,w173,w188,w198],[w111,w140,w158,w173,w194,w197],[w111,w149,w158,w173,w194,w197],[w117,w129,w158,w169,w188,w212],[w117,w129,w158,w173,w194,w205],[w117,0xee00ee0022002200,w158,w173,w188,w212],[w117,w137,w158,w173,w188,w198],[w117,w138,w140,w154,w173,w197],[w117,w138,w140,w155,w173,w197],[w117,w138,w155,w158,w181,w197],[w117,w138,w155,w163,w173,w197],[w117,w138,w155,w173,w181,w197],[w117,w138,w155,w173,w197,w212],[w117,w138,w155,w181,w197],[w117,w138,w156,w173,w188,w212],[w117,w138,w158,w169,w188,w212],[w117,w138,w158,w173,w195,w198],[w117,w140,w158,w166,w173,w197],[w117,w140,w158,w173,w194,w198],[w121,w140,w158,w173,w194,w197],[w129,w140,w158,w173,w194,w197],[0xddffcc00ddffcc00,w138,w140,w158,w173,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 287 [0xb60dfd3f10f441d3,0x2fab4d0f1bd5f49d,0xab40b60df1bc1fe,0xd0e7b3ba2f2abab2,0x7b3cf7b5dab7dab3,0xfabecab0c0cab7b,0xecec40c4a2fab7b9,0xf7bc2f447b8d0e0c,0x49d0c0c0cf0c7bb2,0xad77b0c5d47b3b0c,0xc1b1bab1b7b7b0c,0x1b03f1b1bec1bd5f,0xbec3d1b3cf1b7b0c,0xcab7b7bc3f7bc5f1,0x14f7b1e3cecab0c0,0x1eec3e3c0c3c3c7b,0x3c3c0c0e3c441e3c,0xc447be2f7b3c3c44,0xc3cb1f40c443c3c0,0x1e3c0ea0e3c0c0c3,0xc7711f3306f324f3,0xb3f7b8d0e7b81f40,0xc1b3bdd1eab7b7b,0xbc1f7b3c3c440c3b,0x3722f0c1b1b0c447,0x7b7b5d01f7b7bd1f,0xd32fad335d31adfd,0xc34f3c5f3177b35,0x4f30ff2f1bb2f45d,0xf1b03f20f54f2d6,0x381f8d64f20f40fe,0xfd7b73b01f7b4e5f,0xf0fad3b1b02f1b3b,0x3b7bad3b80f12f0c,0x3f3b3bec3b0c0c3b,0xd0cfc2f37fbf30ba,0x7b9]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 271 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w39,w102,w158,w173,w188,w197],[w0,w89,w102,w158,w173,w194,w197],[w1,w68,w102,w158,w173,w194,w197],[w1,w89,w102,w154,w173,w197],[w1,w117,w138,w158,w173,w195,w197],[w2,w10,w45,w89,w158,w173,w207],[w2,w45,w72,w89,w158,w173,w188],[w2,w63,w89,w158,w173,w188],[w2,w73,w89,w102,w158,w173,w188],[w2,w81,w89,w102,w158,w188,w217],[w3,w19,w34,w117,w158,w173,w188],[w3,w19,w117,w149,w158,w173,w188],[w3,w45,w63,w89,w158,w173,w188],[w3,w45,w95,w158,w173,w188],[w3,w45,w150,w158,w173,w188],[w3,w63,w89,w158,w173,w188],[w3,w73,w89,w102,w158,w173,w188],[w3,0x55ff55ff55005500,w89,w117,w158,w173,w188],[w3,w81,w89,w102,w158,w188,w217],[w3,w81,w95,w117,w158,w173,w188],[w3,w89,w117,w133,w158,w173,w188],[w3,w89,w124,w158,w173,w188],[w3,w117,w129,w158,w173,w188,w212],[w3,w117,w138,w158,w173,w188,w212],[0xdd00dd00,w39,w102,w158,w173,w188,w197],[0xdd00dd00,w39,w102,w158,w173,w188,w205],[0xdd00dd00,w45,w89,w129,w158,w188,w197],[0xdd00dd00,w117,w129,w158,w173,w188,w212],[w4,w30,w89,w117,w158,w173,w188],[w4,w45,w89,w138,w158,w188,w197],[w4,w89,w117,w158,w173,w195,w197],[w4,w102,w140,w158,w173,w188,w197],[w4,w117,w138,w158,w173,w188,w212],[w5,w27,w102,w158,w173,w188,w197],[w5,w39,w140,w158,w173,w188,w197],[w5,w45,w140,w158,w173,w188,w197],[w5,w102,w138,w158,w173,w188,w197],[w5,w102,w140,w158,w173,w188,w217],[w5,w117,w138,w158,w173,w188,w197],[w7,w10,w45,w89,w158,w173,w207],[w7,w11,w58,w89,w102,w158,w188],[w7,w11,w89,w102,w158,w194,w197],[w7,w11,w102,w140,w158,w188,w197],[w7,w11,w117,w138,w158,w188,w197],[w7,w27,w45,w158,w173,w188,w212],[w7,w29,w89,w117,w138,w158,w197],[w7,w30,w89,w117,w138,w158,w188],[w7,w32,w45,w158,w173,w188,w212],[w7,w34,w45,w158,w173,w188,w212],[w7,w34,w102,w158,w173,w188,w212],[w7,w39,w45,w158,w173,w188,w197],[w7,w39,w102,w158,w173,w188,w205],[w7,w39,w102,w158,w173,w188,w212],[w7,w39,w140,w158,w173,w188,w197],[w7,w45,w72,w89,w158,w173,w188],[w7,w45,w76,w89,w158,w173,w188],[w7,w45,w89,w102,w158,w188,w207],[w7,w45,w89,w102,w158,w188,w212],[w7,w45,w89,w124,w158,w173,w188],[w7,w45,w89,0xccffccffff00ff00,w158,w173,w188],[w7,w45,w89,0xd0f0d0f0d0f0d0f0,w173,w188,w197],[w7,w45,w89,w129,w158,w188,w197],[w7,w45,w89,w138,w158,w188,w197],[w7,w45,w89,w150,w158,w173,w188],[w7,w45,w89,0xf000f000f000f000,w158,w188,w207],[w7,w45,w117,w150,w158,w173,w188],[w7,w45,w140,w158,w173,w188,w197],[w7,w45,w149,w158,w173,w188,w212],[w7,w45,w150,w158,w173,w188],[w7,w48,w89,w119,w158,w173,w188],[w7,w57,w81,w89,w102,w158,w197],[w7,w58,w81,w89,w102,w158,w188],[w7,w62,w89,w102,w158,w173,w188],[w7,w62,w89,w117,w158,w173,w188],[w7,w64,w89,w102,w158,w173,w188],[w7,w76,w89,w117,w158,w173,w188],[w7,w81,w89,w102,w158,w188,w213],[w7,w81,w89,w102,w158,w194,w197],[w7,w81,w92,w102,w158,w188,w197],[w7,w81,w102,w117,w158,w188,w212],[w7,w81,w102,w140,w158,w188,w197],[w7,w81,w102,w158,w188,w212],[w7,w89,w99,w102,w158,w173,w188],[w7,w89,w102,w111,w158,w188,w197],[w7,w89,w102,w121,w158,w188,w197],[w7,w89,w102,w138,w158,w188,w197],[w7,w89,w102,w154,w173,w197],[w7,w89,w102,w158,w173,w194,w212],[w7,w89,w117,w124,w158,w173,w188],[w7,w89,w117,w138,w158,w195,w197],[w7,w95,w117,w118,w158,w173,w188],[w7,w102,w138,w140,w158,w188,w197],[w7,w102,w140,w158,w173,w188,w212],[w7,w102,w140,w158,w173,w188,w216],[w7,w102,w149,w158,w173,w188,w212],[w7,w117,w129,w158,w173,w188,w212],[w7,w117,w131,w158,w173,w188,w212],[w7,w117,w138,w158,w173,w188,w212],[w7,w117,w138,w158,w188,w212],[w7,w117,w142,w158,w173,w188,w212],[w8,w27,w45,w158,w173,w188,w197],[w8,w32,w45,w158,w173,w188,w197],[w8,w34,w45,w158,w173,w188,w197],[w8,w34,w48,w158,w173,w188,w197],[w8,w34,w102,w158,w173,w188,w197],[w8,w34,w110,w158,w173,w188,w197],[w8,w39,w102,w158,w173,w188,w197],[w8,w45,w89,w102,w158,w188,w197],[w8,w45,w89,w122,w158,w173,w188],[w8,w45,w149,w158,w173,w188,w197],[w8,w58,w89,w102,w158,w173,w188],[w8,w81,w102,w117,w158,w188,w197],[w8,w81,w102,w158,w188,w197],[w8,w89,w102,w158,w173,w194,w197],[w8,w102,w140,w158,w173,w188,w197],[w8,w102,w149,w158,w173,w188,w197],[w8,w117,w129,w158,w173,w188,w197],[w8,w117,w130,w158,w173,w188,w197],[w8,w117,w131,w158,w173,w188,w197],[w8,w117,w138,w158,w173,w188,w197],[w8,w117,w138,w158,w188,w197],[w8,w117,w142,w158,w173,w188,w197],[w10,w27,w102,w140,w158,w173,w197],[w10,w45,w89,w158,w169,w173,w207],[w10,w45,w89,w158,w173,w207,w217],[w10,w56,w89,w158,w173,w197],[w10,w83,w89,w117,w158,w173,w197],[w10,w89,w117,w144,w158,w173,w197],[w10,w89,w117,w147,w158,w173,w197],[w10,w89,w117,w158,w169,w173,w207],[w10,w89,w117,w158,w173,0xffaaffaa33223322,w197],[w10,w102,w138,w140,w158,w173,w197],[w10,w117,w138,w140,w158,w173,w197],[w11,w46,w89,w102,w158,w188,w197],[w11,w57,w102,w140,w158,w173,w197],[w11,w89,w102,w117,w154,w173,w197],[w11,w89,w102,w154,w173,w197],[w11,w102,w139,w158,w173,w188,w197],[w11,w102,w140,w158,w173,w194,w197],[w11,w102,w146,w158,w173,w188,w197],[w11,w102,w149,w158,w173,w194,w197],[w11,w117,w137,w158,w173,w188,w197],[w11,w117,w138,w158,w173,w195,w197],[w11,w117,w140,w158,w173,w194,w197],[w12,w81,w92,w117,w158,w188,w197],[w13,w73,w89,w117,w158,w173,w188],[w14,w45,w146,w158,w173,w188,w197],[w14,w102,w146,w158,w173,w188,w197],[w14,w103,w146,w158,w173,w188,w197],[w14,w117,w137,w158,w173,w188,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 271) (nx := stop_x_5) (decHints stop_P 541 [0xfabab7b7e3c10f0d,0x10f7b3c3c0e47b4c,0x33b3b3c3ca440e7b,0x24f66fbaabe0df1d,0xf81df42e0a016f14,0xf2021ff91df41e24,0xeb03f7d034f2126,0x400e104400200efb,0x440eb04401efb1a4,0x2e212a212021f422,0x13f3b62214b4b226,0xf0b19f1df36f7d01,0xdd9c9c0dd14b5c46,0xdfb8f614b4c5cf88,0xdf7b780f90f39a0,0x1b71b404f80f4c4b,0xf00b90f13b8f1df,0xfc0f9be1f20f2b02,0x2f0ebaa0b20f11e1,0xdfa2d10b3b0b1f01,0xb6cfd0f790df790,0x3f30f174f5c30f1a,0x5c156f5c146f5c12,0x12a5c10a1100a15c,0x2d114b30f114b00a,0xa2d12e022c2c11a,0x2cf2ff5f001e2c11,0xd7cf231f00b0aa1e,0x22f3b2e0ff1febf,0xb201f02fc8f02002,0xd22002109e0df5c0,0xf2e0f2202f21e5ce,0xdf1012f5c1fd8e0d,0xd8f7bed5c9b9bae0,0x3c44abab7e3c7b0d,0xa3c3cf0fb1f01f3c,0xa02f7b4abab4e3ca,0xa3f32f3b3b012f0f,0xedf1f2bd3f5c9b00,0x10ed22f1d3ff1f2b,0xb2ded1108030f,0xf32f0b0b5ced0b0b,0x3d0df0b44f0b0bd0,0x5c40f14f0b13d0df,0xfeb14f4b20e5c40f,0x5ca0f22110e5c9e2,0xfe0df2e2f22c1f2e,0x140fa0fa0fa2fc1f,0xca0f99110b14fa0f,0xf2b90eac0b54f3b5,0xa80df40e31e43406,0x675d0df33430e477,0x6f0e6775d0df2b0e,0x4dc1df30f8fe8f06,0xad42b1df47b3b1df,0x8cf0e7b0c7be3f7b,0xab1b7b9b1df7b9cf,0x1f44ababacf09f1e,0xc0cab1e7bd1f7b1,0xf0bcf4bb1fabecab,0xcf4b11f302e1df76,0x719f0e3fdcf84f0c,0xecf094f5d386f3b,0x10ccf4b019b9bad3,0x19f00ae1df]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w14,w117,w146,w158,w173,w188,w198],[w14,w121,w146,w158,w173,w188,w197],[w15,w46,w89,w117,w158,w188,w197],[w18,w45,w89,w138,w158,w188,w197],[w18,w89,w117,w144,w158,w173,w188],[w19,w34,w112,w117,w158,w173,w188],[w19,w45,w122,w150,w158,w173,w188],[w19,w45,w150,w158,w173,w188,w197],[w19,w46,w89,w117,w158,w188,w212],[w19,w89,w105,w117,w158,w188,w197],[w19,w112,w117,w149,w158,w173,w188],[w19,w117,w129,w158,w188,w197],[w19,w117,w129,w158,w188,w197,w212],[w20,w89,w92,w117,w158,w173,w188],[w20,w89,0xaaffaaffffaaffaa,w117,w158,w173,w188],[w20,w89,w117,w118,w158,w173,w188],[w20,w89,w117,0xccffccffffccffcc,w158,w173,w188],[w20,w89,w117,w149,w158,w173,w188],[w23,w89,w102,w154,w173,w197],[w23,w102,w154,w173,w197],[w25,w89,w102,w154,w173,w197],[w25,w89,w102,w154,w197],[w27,w45,w158,w167,w173,w188,w212],[w27,w57,w102,w140,w158,w173,w197],[w27,w63,w89,w158,w173,w188,w197],[w27,w89,w102,w158,w173,w194,w197],[w27,w89,w125,w158,w173,w188,w197],[w27,w102,w140,w151,w158,w173,w197],[w27,w102,w140,w158,w173,w194,w197],[w27,w111,w158,w173,w188,w197],[w28,w46,w89,w102,w158,w188,w197],[w28,w46,w117,w158,w173,w188,w212],[w28,w78,w117,w158,w173,w188,w197],[0x1144114411441144,w56,w89,w158,w173,w188,w197],[0x1155115511001100,w63,w89,w158,w173,w188,w197],[0x11cc11cc11cc11cc,w89,w102,w158,w173,w188,w197],[w29,w89,w102,w138,w158,w173,w197],[w29,w89,w117,w138,w158,w197,w217],[w29,w102,w138,w140,w158,w173,w197],[w29,w117,w138,w140,w158,w173,w197],[w29,w117,w138,w158,w173,w181,w197],[w29,w117,w138,w158,w173,w197,w212],[w29,w117,w138,w158,w181,w197],[0x11ff000055ff0000,w89,w117,w137,w158,w173,w197],[0x11ff000055ff0000,w117,w137,w146,w158,w173,w197],[w30,w45,w89,w138,w158,w188,w197],[w31,w117,w138,w158,w173,w188,w197],[0x11ff11ff11001100,w45,w89,w158,w173,w188,w197],[w32,w45,w158,w167,w173,w188,w212],[w33,w46,w89,w102,w158,w188,w197],[w33,w46,w117,w158,w173,w188,w212],[w33,w98,w117,w158,w173,w188,w197],[0x22002200ee00ee00,w89,w117,w158,w173,w188,w197],[w34,w45,w158,w167,w173,w188,w212],[w34,w46,w117,w158,w173,w188,w212],[w34,w49,w117,w158,w173,w188,w197],[w34,w57,w102,w158,w173,w181,w197],[w34,w57,w140,w158,w173,w197],[w34,w89,w102,w154,w173,w197],[w34,w92,w102,w158,w173,w188,w197],[w34,w102,w158,w173,w181,w194,w197],[w34,w117,w158,w169,w173,w188,w212],[w34,w140,w158,w173,w194,w197],[w35,w116,w158,w173,w188,w205],[w35,w148,w158,w173,w188,w197],[0x2222222233223322,w89,w114,w158,w173,w188,w197],[w37,w89,w117,w158,w173,w188,w217],[w37,w117,w158,w173,w188,w212],[w38,w45,w89,w158,w173,w188,w197],[w38,w89,w102,w158,w173,w188,w197],[w38,w117,w158,w173,w188,w212],[w39,w40,w102,w158,w173,w188,w197],[w39,w45,w158,w173,w194,w197],[w39,w56,w158,w173,w188,w197],[w39,w57,w68,w102,w158,w173,w197],[w39,w57,w102,w129,w158,w173,w197],[w39,w57,w102,w158,w173,w181,w197],[w39,w57,w102,w158,w173,w205],[w39,w57,w140,w158,w173,w197],[w39,w62,w102,w158,w173,w188,w205],[w39,w62,w117,w158,w173,w188,w205],[w39,w63,w158,w173,w188,w197],[w39,w68,w102,w158,w173,w194,w197],[w39,w68,w117,w158,w173,w194,w197],[w39,w89,w102,w154,w173,w197],[w39,w89,w117,w154,w173,w197],[w39,w92,w102,w158,w173,w188,w197],[w39,w102,w129,w158,w173,w194,w197],[w39,w102,w154,w173,w197],[w39,w102,w158,w168,w173,w188,w197],[w39,w102,w158,w168,w173,w188,w205],[w39,w102,w158,w171,w173,w188,w197],[w39,w102,w158,w173,w181,w194,w197],[w39,w102,w158,w173,w188,w205,w216],[w39,w102,w158,w173,w188,w207],[w39,w102,w158,w173,w194,w205],[w39,w117,w129,w158,w173,w194,w197],[w39,w117,w154,w173,w197],[w39,w117,w158,w173,w181,w194,w197],[w39,w117,w158,w173,w188,w205,w216],[w39,w117,w158,w173,w194,w205],[w39,w140,w158,w173,w194,w197],[w39,w149,w158,w173,w194,w197],[w40,w89,w102,w158,w173,w188,w197],[w41,w89,w149,w158,w173,w194,w197],[w41,w140,w158,w173,w188,w197],[w45,w46,w89,w150,w158,w173,w188],[w45,w46,w89,w158,w173,w188,w207],[w45,w46,w89,w158,w173,w188,w212],[w45,w46,w117,w150,w158,w173,w188],[w45,w46,w150,w158,w173,w188],[w45,0x33003300ffaaffaa,w89,w122,w158,w173,w188],[w45,0x33003300ffaaffaa,w89,w158,w173,w188,w197],[w45,w49,w89,w158,w173,w188,w197],[w45,0x33cc33ccffccffcc,w89,w158,w173,w188,w197],[w45,w57,w140,w158,w173,w197],[w45,w62,w89,w158,w173,w188,w197],[w45,w63,w89,w102,w158,w188,w207],[w45,w63,w89,w158,w173,w188,w207],[w45,w68,w89,w102,w158,w194,w197],[w45,w72,w89,w158,w167,w173,w188],[w45,w72,w89,w158,w169,w173,w188],[w45,w81,w92,w158,w173,w188,w197],[w45,w83,w89,w158,w173,w188,w197],[w45,w83,w89,w158,w173,w188,w207],[w45,w85,w89,w158,w173,w188,w207],[w45,w89,0xaaffaaff22002200,w158,w173,w188,w207],[w45,w89,w102,w154,w173,w197],[w45,w89,w102,w154,w197],[w45,w89,w102,w158,w169,w188,w207],[w45,w89,w102,w158,w171,w188,w197],[w45,w89,w102,w158,w173,w194,w207],[w45,w89,w102,w158,w181,w194,w197],[w45,w89,w102,w158,w188,w197,w210],[w45,w89,w102,w158,w188,w207,w217],[w45,w89,w102,w158,w194,w207],[w45,w89,w104,w158,w173,w188,w207],[w45,w89,w112,w158,w173,w188,w210],[w45,w89,w114,w158,w173,w188,w207],[w45,w89,w114,w158,w173,w188,w212],[w45,w89,w116,w158,w173,w188,w207],[w45,w89,w117,w157,w173,w188,w207],[w45,w89,w122,0xddffddff55005500,w158,w173,w188],[w45,w89,w122,w137,w158,w173,w188],[w45,w89,w122,w158,w171,w173,w188],[w45,w89,w122,w158,w173,w188,w210],[w45,w89,w124,w158,w167,w173,w188],[w45,w89,w125,w158,w173,w188,w207],[w45,w89,w128,w129,w158,w188,w197],[w45,w89,w129,w158,w167,w188,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 271) (nx := stop_x_5) (decHints stop_P 822 [0x29f10019fae1df1,0xb0f03f100b14b33f,0x2f019bb2f01291df,0xb0f7edb34f19b10f,0xb1b7b3e1b13edb7d,0xf3c7b4ab1dfabab7,0xb1bb3f1b7b6e3c39,0x1e3c7b91f7b8d7b1,0xd5f7b1bb3f6e1b0c,0x6e3c81f3c7b1cf7b,0x1df7b00fe3cee0df,0xbab0e1b7b7b64ffa,0xe3cfcf3cfbf0e3ca,0xc0e1be5feca1fec5,0xec3e3cc2fab1b1be,0xf3c3c1bc2f3e1b2e,0xf41f0a4f0ffe3c98,0x3049f0233f30481d,0xd1df1b2b2b102d2f,0xf3f303e1df50f34d,0xd096f66112b4b4b1,0x1a1df9d2cf7c7c19,0x1b37b7b10233f00b,0x7ff1df3790df343f,0x343f0e31b743f0e3,0x33b0e3790dfd0f0e,0xdf790df343f0f0df,0x1b754f790df33790,0x44f59f1914b133f7,0x6f1b71b453f01100,0xf79f113b79f69f0a,0x4f3371b4069f1a1d,0x2e30189f0b53f0b,0x2e1b7b0e40e341f3,0x1df47b4b6fabab7b,0xb1b44c4f43b1e46c,0x40c1b1b0e47b42f1,0x3b42f37b24b1b1b4,0x7b77b50f7b0e013f,0x80b0b77c4f74007b,0x27edb0044144000e,0x4410100e3bb4f4b1,0xe023f0074f034f4b,0xcbdbdcbcb74f23f1,0x730e44e35c5c46f5,0x1e763f7400c6f03,0x3e3d6f41f327e60,0x41df034edc03d6f3,0x30e42e341f300e33,0x9f0341df0e6f0e03,0x83e4441df5edb009,0x51f3991dfe4f3d4f,0x6fabab7b2e1b7b44,0x4f47b2e4a9f47b4b,0x4f7b05f7b1e1b44f,0x1b440c1b1b1e47be,0xabab7b2e1b5e0c1b,0xc2e41d1df47b4b9f,0x7b0e1b1e0cc9f0c0,0xb1b1e47b51f7bd9f,0x1df50f024b40c0c1,0x3e1b4f4f4e9f336d,0xf9f47be9f7b05f7b,0x3c1b1b63f0e1b5e4,0x337b8f6f018100fe,0xf305e6010af0005f,0x7b1e4441df033c6,0xe344007b6d1df7b,0xdfdcdcf9fdc400af,0xe4c9f441af330ee1,0xb1af7bd9f7b3e1b0,0x3f3e1b5e4c41df47,0xd9f303de3c1b1b6,0x344003ee1df2e30e,0xdcdcc41dfdc40330,0x732e7b77b50f7b00,0x44330077f4f74007,0xe077c9f74007737b,0xdb10007f0056f5c0,0xc117e0110e01100e,0x2aa1e2cb2f17f1e2,0x8f0e320020024b02,0x9b21e41e340e303e,0x27f115f31e0200e1,0x7b203a22af3709b1,0x7f2e3c7bd2f0b1df,0xc47f2e3c8c1df3c3,0xc1b1b463f40c57f3,0xe0cde3c15f0c60f0,0xfe3cd51df6e3ca41,0xf33c61df0220100f,0xe00e3a0060f37b37,0xfd51df190df40a33,0xb014b00190df190d,0xe024b3a004b00114,0xf14b67f14b0e14b0,0x153]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w45,w89,w136,w138,w158,w188,w197],[w45,w89,w137,w158,w173,w188,w197],[w45,w89,w138,w158,w167,w188,w197],[w45,w89,w138,w158,w173,w195,w197],[w45,w89,w138,w158,w188,w197,w215],[w45,w89,w138,w158,w188,w197,w217],[w45,w89,w138,w158,w195,w197],[w45,w89,0xee00ee00eeeeeeee,w158,w173,w188,w197],[w45,w89,w140,w158,w173,w194,w197],[w45,w89,w144,w158,w173,w188,w197],[w45,w89,w147,w158,w173,w188,w197],[w45,w89,0xeeffeeffee00ee00,w158,w173,w188,w197],[w45,w89,0xf000f00030003000,w158,w173,w188,w207],[w45,w89,0xf000f000f000f000,w158,w188,w207,w217],[w45,w89,0xf0f0f0f000f000f0,w158,w173,w188,w207],[w45,w89,0xf0f0f0f030003000,w158,w173,w188,w217],[w45,w89,w157,w158,w173,w188,w207],[w45,w89,w157,w173,w188,w197],[w45,w89,w157,w173,w188,w207],[w45,w89,0xf0f0f0f0b0a0b0a0,w173,w188,w197],[w45,w89,0xf0f0f0f0b0a0b0a0,w173,w188,w207],[w45,w89,0xf0f0f0f0b0b0b0b0,w173,w188,w197],[w45,w90,w158,w173,w188,w197],[w45,w90,w158,w173,w188,w207],[w45,w95,w158,w173,w188,w207],[w45,w102,w138,w140,w158,w188,w197],[w45,w102,w140,w158,w173,w188,w207],[w45,w102,w140,w158,w188,w207],[w45,w122,w137,w150,w158,w173,w188],[w45,w122,w140,w158,w173,w188],[w45,w129,w158,w173,w188,w197,w212],[w45,w129,w158,w181,w188,w197],[w45,w129,w158,w188,w197,w212],[w45,0xddaaddaaddaaddaa,w158,w173,w188,w197],[w45,w137,w146,w158,w173,w188,w197],[w45,w137,w150,w158,w173,w188,w197],[w45,w138,w140,w158,w173,w188,w197],[w45,w138,w140,w158,w188,w197],[w45,w138,w158,w173,w188,w197,w212],[w45,w138,w158,w181,w188,w197],[w45,w138,w158,w188,w197,w212],[w45,w140,w158,w173,w188,w197,w207],[w45,w140,w158,w173,w188,w207],[w45,w140,w158,w173,w194,w197],[w45,w146,w158,w173,w188,w207],[w45,w148,w158,w173,w188,w197],[w45,w149,w158,w167,w173,w188,w212],[w45,w150,w158,w173,w188,w207],[w45,0xeeffeeffeeaaeeaa,w158,w173,w188,w197],[w46,w48,w89,w119,w158,w173,w188],[w46,w48,w89,w158,w173,w188,w197],[w46,w68,w89,w102,w158,w188,w197],[w46,w68,w117,w158,w173,w188,w212],[w46,w73,w89,w117,w158,w173,w188],[w46,w78,w89,w102,w158,w188,w197],[w46,w81,w89,w102,w158,w188,w197],[w46,w81,w117,w158,w173,w188,w212],[w46,w89,w98,w102,w158,w188,w197],[w46,w89,w102,w158,w173,w188,w212],[w46,w89,w102,w158,w181,w188,w197],[w46,w89,w102,w158,w188,w212],[w46,w89,w102,w158,w188,w217],[w46,w89,w117,w123,w158,w173,w188],[w46,w89,w117,w129,w158,w188,w197],[w46,w89,w117,w138,w158,w188,w197],[w46,w89,w117,w158,w171,w188,w212],[w46,w89,w117,w158,w173,w188,w198],[w46,w89,w117,w158,w173,w188,w204],[w46,w89,w117,w158,w173,w188,w207],[w46,w89,w117,w158,w173,w188,w210],[w46,w89,w117,w158,w173,w188,w211],[w46,w89,w117,w158,w176,w188,w197],[w46,w89,w121,w158,w173,w188,w197],[w46,w89,w158,w173,w188,w207],[w46,w117,w149,w158,w173,w188,w212],[w47,w89,w158,w173,w188,w207],[w48,0x33223322ff22ff22,w89,w158,w173,w188,w197],[w48,w89,w102,w158,w173,w194,w197],[w48,w89,w114,w158,w173,w188,w197],[w48,w102,w140,w158,w173,w188,w197],[w48,w119,w150,w158,w173,w188],[w48,w130,w158,w173,w188,w197],[0x33223322ff22ff22,w89,w117,w158,w173,w188,w197],[w49,w81,w117,w158,w173,w188,w197],[w49,w89,w102,w158,w173,w188,w197],[w53,w140,w158,w173,w188,w197],[w53,w148,w158,w173,w188,w197],[w54,w73,w89,w117,w158,w173,w188],[w54,w89,w116,w158,w173,w188],[w55,w58,w89,w158,w173,w188,w197],[w55,w89,w101,w158,w173,w188,w197],[w55,w89,w102,w158,w173,w194,w197],[w55,w89,w158,w173,w194,w197],[w55,w102,w140,w158,w173,w188,w197],[w55,w140,w158,w173,w188,w197],[0x33aa33aaffaaffaa,w89,w102,w158,w173,w188,w197],[w56,w57,w89,w158,w173,w197],[w56,w89,0xbbeebbeebbeebbee,w158,w173,w188,w197],[w56,w89,w122,w158,w173,w188],[w56,w89,w140,w158,w173,w188,w197],[w56,w89,w151,w158,w173,w197],[w56,w89,w158,w173,w188,w207],[w56,w89,w158,w173,w194,w197],[w56,w140,w158,w173,w188,w197],[w57,w62,w89,w158,w173,w197],[w57,w63,w89,w158,w173,w197],[w57,w68,w102,w140,w158,w173,w197],[w57,w68,w117,w140,w158,w173,w197],[w57,w73,w89,w102,w158,w173,w197],[w57,w81,w89,w102,w158,w197,w217],[w57,w81,w102,w140,w158,w173,w197],[w57,w81,w102,w158,w181,w197],[w57,w89,w92,w102,w158,w173,w197],[w57,w89,w102,w111,w158,w173,w197],[w57,w89,w102,w129,w158,w173,w197],[w57,w89,w102,w138,w158,w173,w197],[w57,w89,w102,w158,w173,w198],[w57,w89,w102,w158,w173,w204],[w57,w89,w102,w158,w173,w205],[w57,w89,w102,w158,w173,w207],[w57,w89,w111,w158,w173,w197],[w57,w102,w138,w140,w158,w173,w197],[w57,w102,w140,w158,w173,w181,w197],[w57,w102,w149,w158,w173,w181,w197],[w57,w117,w138,w140,w158,w173,w197],[w57,w117,w140,w158,w173,w181,w197],[w58,w81,w102,w158,w181,w188,w197],[w58,w89,w102,w158,w173,w188,w198],[w58,w89,w111,w158,w173,w188,w197],[w59,w89,w102,w158,w173,w188,w197],[w59,w89,w102,w158,w173,w188,w198],[w59,w89,w117,w158,w173,w188,w198],[0x33ff33ff11001100,w89,w102,w158,w173,w188,w197],[w60,w89,w102,w158,w173,w188,w197],[w60,w89,w117,w158,w173,w188,w197],[w61,w89,w102,w158,w173,w188,w204],[w61,w89,w117,w158,w173,w188,w204],[w62,w68,w102,w158,w173,w188,w197],[w62,w68,w117,w158,w173,w188,w197],[w62,w81,w102,w158,w173,w188,w197],[w62,w81,w117,w158,w173,w188,w197],[w62,w89,w102,w158,w173,w188,w205],[w62,w89,w117,w158,w173,w188,w205],[w62,w140,w158,w173,w188,w197],[w62,w149,w158,w173,w188,w197],[w63,w81,w89,w102,w158,w188,w197],[w63,w89,w97,w158,w173,w188,w197],[w63,w89,0xbbffbbffbbaabbaa,w158,w173,w188,w197],[w63,w89,w102,w158,w173,w188,w207],[w63,w89,w117,w158,w173,w188,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 271) (nx := stop_x_5) (decHints stop_P 727 [0xb37039a0df77f14b,0xf33961df771a4f14,0x3abbbb3af14be51d,0xf3af0e397f387f3e,0xdff51df9a0dfec80,0x37b7b1229a0df9a0,0x42242110010047f3,0x4402020024f2a322,0x622a8f216f21e022,0x600fb226261b2622,0x1efb1e03efb00446,0x9d1df2b002e2c1e0,0x13c61df10373a7f1,0x7f103e41004b4b10,0x3e60e04b4b1013a1,0x10e4b18830f53f00,0x8dd67f1e140f8661,0x375e62b1efb13e68,0x10e372b01f5f103a,0xf6620f4b387f665e,0xe4b12b1bbbb2da4,0x114f4b633961df11,0x9f4b90f77f397f1e,0x3e60e01efb103e65,0xf0c61df770076f7b,0x1001e757f70e43a7,0xfb00e4b660e01efb,0x3e60e01efb1a4f5e,0xbb09efb00e4b0a,0x2f096f020114af02,0xb0066f73f52f0115,0x25f1125f0a6f1b79,0xeb52f25f110eb69f,0xdfeb9d79febeb1eb,0x73feb1e0445e0171,0x1df0122cf144a0e0,0x35f0e4b089f1117,0x1e0101166f110b17,0xc110e0110a6f096f,0xe235f01b4f1e21e2,0xb7f333b05af01262,0xb133b100e1df02,0x6611664af3b66110,0x17af00117af6af11,0xfb00e4b441e10ebb,0xab19b2244000b07e,0xf0e3c7f0bc1df003,0xab0e31b300e3971d,0xf00ababa71dfabec,0xe133c7f1101e1d,0x1df0011664e100e1,0x1b411443e042e3c7,0x1b30060e2110e45e,0x440ebb11b1bd7f0e,0x1e20233002240e2,0x1f244002e241e244,0x37b2e31b72203304,0xf223323383fde0df,0x3041f003e8f7b031,0xe0df37b3383f0337,0xe24edc33233f8fc,0x32e430e201e23edc,0x8fa80df0e30e201e,0xb70e2a80dfa80dfe,0x83f383f383f0e31,0xe1e2f123300e3037,0x1df102881df18120,0x229b1029b2200298,0xe6f008af1e0f293f,0xe6f9b10099f0e02,0xf00f1f2e40e9b93f,0x22f2e40e9b93f099,0xdf9af00a2033f19b,0xe010e02a441]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w63,w89,w140,w158,w173,w188,w197],[w63,w89,w149,w158,w173,w188,w197],[w63,w89,w158,w173,w188,w207],[w63,w140,w158,w173,w188,w197],[0x33ff33ffaaaaaaaa,w89,w102,w158,w173,w188,w212],[w64,w89,w102,w158,w173,w188],[0x4488448844884488,w74,w117,w158,w173,w188,w197],[0x44aa44aa44aa44aa,w102,w140,w158,w173,w188,w197],[0x5500550011001100,w89,w102,w158,w169,w188,w197],[w68,w89,w102,w117,w154,w173,w197],[w68,w89,w102,w122,w158,w173,w188],[w68,w89,w102,w154,w158,w173,w197],[w68,w89,w102,w154,w173,w197],[w68,w89,w102,w157,w173,w188,w197],[w68,w89,w102,w158,w169,w188,w197],[w68,w89,w102,w158,w173,w188,w207],[w68,w89,w122,w158,w173,w188,w207],[w68,w101,w102,w158,w173,w188,w212],[w68,w102,w107,w158,w173,w188,w197],[w68,w102,w112,w158,w173,w188,w212],[w68,w102,w117,w158,w173,w188,w205],[w68,w102,w140,w158,w173,w194,w197],[w68,w102,w158,w173,w188,w205],[w68,w102,w158,w173,w194,w197,w212],[w68,w112,w117,w158,w173,w188,w198],[w68,w113,w117,w158,w173,w188,w198],[w68,w114,w117,w158,w173,w188,w212],[w68,w117,w120,w158,w173,w188,w197],[w70,w89,w102,w158,w173,w194,w197],[w72,w89,w102,w158,w173,w188,w207],[w72,w89,w117,w158,w169,w173,w188],[w72,w89,w122,w158,w173,w188,w207],[w73,w89,w101,w102,w158,w173,w188],[w73,w89,w102,w112,w158,w173,w188],[w73,w89,w102,w158,w173,w194,w197],[w73,w89,w112,w116,w158,w173,w188],[w73,w89,w114,w117,w158,w173,w188],[w73,w89,w117,w158,w169,w173,w188],[0x55aa55aa00000000,w74,w117,w158,w173,w188,w197],[w74,w112,w117,w158,w173,w188,w197],[0x55ff000011ff0000,w83,w89,w117,w158,w173,w197],[0xaa00aa0022002200,w89,w102,w158,w169,w188,w197],[w81,w89,w101,w102,w158,w188,w217],[w81,w89,w102,w112,w158,w188,w217],[w81,w89,w102,w117,w154,w173,w197],[w81,w89,w102,w154,w173,w197],[w81,w89,w102,w157,w173,w188,w197],[w81,w89,w102,w158,w169,w188,w197],[w81,w89,w102,w158,w194,w197,w217],[w81,w89,w117,w157,w173,w188,w197],[w81,w90,w102,w158,w173,w188,w197],[w81,w92,w102,w117,w158,w188,w197],[w81,w92,w102,w158,w173,w188,w197],[w81,w92,w102,w158,w188,w197],[w81,w99,w102,w158,w173,w188,w197],[w81,w101,w102,w158,w173,w188,w212],[w81,w101,w102,w158,w181,w188,w197],[w81,w102,w112,w158,w173,w188,w212],[w81,w102,w112,w158,w181,w188,w197],[w81,w102,w117,w158,w181,w194,w197],[w81,w102,w139,w158,w173,w188,w197],[w81,w102,w140,w158,w173,w194,w197],[w81,w102,w140,w158,w188,w197,w217],[w81,w102,w146,w158,w173,w188,w197],[w81,w102,w158,w173,w194,w197,w212],[w81,w102,w158,w181,w194,w197],[w81,w114,w117,w158,w173,w188,w212],[w81,w116,w148,w158,w173,w188,w197],[w81,w117,w140,w158,w173,w194,w197],[w83,w89,w102,w158,w173,w188,w197],[w83,w89,w117,w151,w158,w173,w197],[w83,w89,w117,w158,w169,w188,w197],[w83,w89,w117,w158,w173,w188,w207],[w83,w89,w117,w158,w173,0xffffaa00ffffee00,w197],[w83,w89,w117,w158,w175,w188,w197],[w83,w90,w102,w158,w173,w188,w197],[w84,w89,w102,w158,w173,w188,w197],[w85,w89,w117,w158,w173,w188,w207],[w89,w92,w102,w158,w173,w194,w197],[w89,w95,w117,w158,w169,w173,w188],[w89,w97,w102,w158,w173,w194,w197],[w89,w97,w125,w158,w173,w188,w197],[w89,0xbbffbbffaa00aa00,w102,w158,w173,w188,w197],[w89,w101,w102,w158,w173,w188,w198],[w89,w101,w102,w158,w173,w188,w210],[w89,w101,w102,w158,w173,w188,w211],[w89,w101,w111,w158,w173,w188,w197],[w89,w102,w105,w158,w173,w188,w197],[w89,w102,0xcc00cc00ffaaffaa,w158,w173,w188,w197],[w89,w102,0xcc88cc88ffaaffaa,w158,w173,w188,w197],[w89,w102,0xccaaccaa00aa00aa,w158,w173,w188,w197],[w89,w102,w111,w158,w173,w194,w197],[w89,w102,w112,w158,w173,w188,w198],[w89,w102,w112,w158,w173,w188,w210],[w89,w102,w112,w158,w173,w188,w211],[w89,w102,w113,w158,w173,w188,w198],[w89,w102,w117,w154,w173,w181,w197],[w89,w102,w117,w158,w173,w194,w198],[w89,w102,w120,w158,w173,w188,w197],[w89,w102,w121,w158,w173,w194,w197],[w89,w102,w124,w158,w173,w188,w197],[w89,w102,w129,w158,w173,w194,w197],[w89,w102,w131,w158,w173,w194,w197],[w89,w102,w137,w158,w173,w188,w197],[w89,w102,w138,w158,w173,w194,w197],[w89,w102,w138,w158,w173,w195,w197],[w89,w102,w138,w158,w188,w197,w217],[w89,w102,0xeeaaeeaa00aa00aa,w158,w173,w188,w197],[w89,w102,w140,w154,w173,w197],[w89,w102,w140,w158,w173,w188,w207],[w89,w102,w141,w158,w173,w188,w197],[w89,w102,w142,w158,w173,w194,w197],[w89,w102,w144,w158,w173,w188,w197],[w89,w102,w147,w158,w173,w188,w197],[w89,w102,w149,w154,w173,w197],[w89,w102,w154,w158,w173,w181,w197],[w89,w102,w154,w163,w173,w197],[w89,w102,w154,w173,w181,w197],[w89,w102,w154,w173,w184,w197],[w89,w102,w154,w173,w186,w197],[w89,w102,w154,w173,w197,w212],[w89,w102,w154,w173,w197,w217],[w89,w102,w154,w186,w197],[w89,w102,w157,w173,w188,w212],[w89,w102,w157,w173,w188,w217],[w89,w102,w158,w169,w188,w207],[w89,w102,w158,w169,w188,w212],[w89,w102,w158,w169,w188,w217],[w89,w102,w158,w170,w173,w194,w197],[w89,w102,w158,w171,w173,w194,w197],[w89,w102,w158,w173,w188,w203],[w89,w102,w158,w173,w188,w208],[w89,w102,w158,w173,w188,w209],[w89,w102,w158,w173,w194,w197,w198],[w89,w102,w158,w173,w194,w197,w210],[w89,w102,w158,w173,w194,w197,w211],[w89,w102,w158,w173,w194,w198],[w89,w102,w158,w173,w194,w204],[w89,w102,w158,w173,w194,w205],[w89,w102,w158,w173,w194,w207],[w89,w104,w138,w158,w173,w188,w197],[w89,w104,0xee00ee00eecceecc,w158,w173,w188,w197],[w89,w104,w142,w158,w173,w188,w197],[w89,w104,w158,w173,w188,w204],[w89,w104,w158,w173,w188,w207],[w89,w105,w117,w158,w171,w188,w197],[w89,w106,w117,w158,w173,0xffffcc00ffffee00,w197],[w89,w110,w158,w173,w188,w207],[w89,w110,w158,w173,w188,w208],[w89,0xccaaccaa00000000,w111,w158,w173,w188,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 271) (nx := stop_x_5) (decHints stop_P 853 [0x12033f22033fbb11,0x9af0ebb102e2c001,0xb2e4c0f0bb091df0,0xa0eb7cf1e0a00b,0xc0cb9f420202b44,0xf51f3b4d2f5b1df4,0x6f4abab1b441b115,0xb64fbb1df1b4d2fb,0xdf40d1c1df47b7b1,0x7b91f691dfe4f591,0x5f10f791dfab7bab,0x2e5f491dff70df1,0x2beb52f02b120202,0x3991df1e1eb52f08,0xe12b591df050f3,0x1df0222b22d4f110,0xdf88010b80b8ab79,0x27f027f12af0a91,0xdfab073feb073feb,0x227276af821fe91,0x47bcd4eb7cfeb122,0xaf7be7f47b8b1df4,0xf1b47bbaf0e7b0ca,0xf7f46d7b1b7bdb1d,0xb7b8a1df7bcaf47b,0xb08f7babaa1dfab7,0xa1dfec2a1df0c0c7,0x27026f22022701f3,0x2273a1dfab12202,0xe5c9b2214b4b2272,0x2d0df31fc8f22110,0x9beb25f1fd22d0df,0xb25f1eb3abc71df1,0x7aaf7b3beb7af21e,0x722caf7b1b77b11b,0x7b62fab02f08f21b,0xfab7b1e37babab7b,0x1b781c1f0eabaa1d,0x1df42370e7f1b77b,0x227372af3a02034d,0xdf0e30d8f030c8f0,0x9b3ab66f1bcf10b1,0x19b3ab14ba6f196f,0x7b76feb10101131,0xf9b66f21ccf8cf33,0x3b66f21ccfa6f196,0xcaaf42f5e1dfd9f,0xf3ecfb7fabab460f,0xb10202b1df337bdc,0xb4b03b1df0e394fe,0xf3bb6f3050f00234,0x362f07b379b05b1d,0x8f0e318f77bbaf37,0x4f47b441033fbb82,0x1fdafcaf1e1b0e4f,0xb47f47b2e4591df1,0x1e4d2fababbaf1e1,0x88b1df302e11b1b,0xdf1b1b44c9f47b44,0xb0c407f0e4e3f5e1,0x1e4d2fababbaf1e1,0x1b41b41bec7b1b1b,0x1df0e1bb3f1b7b3e,0xc691dfd1f8e1df8a,0xdf3c551dfeaf7e3,0xbabfaf1b1b7b7b4d,0xf05fdaf0e3c464fa,0xbaa1dfab7b8d8e1d,0x71dfab60fab6daba,0xb1ba1faba71dfab9,0xa2fab4abab0cfaba,0xdfabab7b1b1b44ab,0x3cabd7fab4ab4a91,0xfabab2a1df1e1b8e,0xbb91dfabab7b491d,0x1e1be71dfab1bab1,0x45e3c0eab1bc2fab,0xc3c791df08f3c3c4,0xbff0fce3ca1e47b3,0x3c3c447b4ab0dab0,0x1dfabab7bab3a1df,0xab7e3caa0e4aa4e9,0xabda1df9e1bab41e,0xf71df7e3cc91dfab,0x22005e3cc2f3e3c,0x26f00224222e020e,0x1df20e020f91df22,0x4227f211000e42f8,0x20022443e022006e,0xbf4cf0e4220e021f,0xe1df63349f2e19b0,0x1df2261e25af2e10,0x2bc1df110e22e11e,0x7f1c1df09f3e261e,0xb1e3ab7b7b2e1dff,0xe30e0ababacfab7,0x7b00dcdc6c1dfdc4,0xa9fdc40e3007bd4f,0xe433c6f0300dcdc,0x8c1df190df4a00e3,0xbbb0e0190df190df,0x704220114411271b,0x2201e100cc1df337,0x14b67e20e4b4]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w89,w111,w112,w158,w173,w188,w197],[w89,w111,w117,w158,w173,w194,w197],[w89,w111,w122,w158,w173,w188],[w89,w111,w122,w158,w173,w188,w197],[w89,w111,w158,w173,w188,w207],[w89,w111,w158,w173,w194,w197],[w89,w112,w117,w133,w158,w173,w188],[w89,w112,w117,w138,w158,w188,w217],[w89,w114,w121,w158,w173,w188,w197],[w89,w116,w138,w158,w173,w188,w197],[w89,w116,0xeecceeccee00ee00,w158,w173,w188,w197],[w89,w116,w142,w158,w173,w188,w197],[w89,w117,0xcceeccee00ee00ee,w158,w173,w188,w197],[w89,w117,w124,w158,w167,w173,w188],[w89,w117,w129,w158,w169,w188,w197],[w89,w117,w136,w138,w158,w188,w217],[w89,w117,w136,w158,w173,w188,w215],[w89,w117,0xee00ee0022002200,w158,w173,w188,w197],[w89,w117,w138,w149,w155,w173,w197],[w89,w117,w138,w155,w158,w173,w197],[w89,w117,w138,w155,w173,w197],[w89,w117,w138,w156,w173,w188,w197],[w89,w117,w138,w158,w167,w188,w217],[w89,w117,w138,w158,w169,w188,w197],[w89,w117,w138,w158,w175,w188,w197],[w89,w117,w138,w158,w183,w188,w197],[w89,w117,w138,w158,w195,w197,w217],[w89,w117,0xee00ee00eecceecc,w158,w173,w188,w197],[w89,w117,w140,w154,w173,w197],[w89,w117,0xeecceeccee00ee00,w158,w173,w188,w197],[w89,w117,w144,w151,w158,w173,w197],[w89,w117,w147,w151,w158,w173,w197],[w89,w117,w158,w173,w194,w205],[w89,w117,w158,w173,w195,w197,w215],[w89,w119,w158,w173,w188,w208],[w89,0xcceeccee00ee00ee,w121,w158,w173,w188,w197],[w89,w124,w158,w173,w188,w207],[w89,w125,w158,w173,w188,w207],[w92,w117,w129,w158,w173,w188,w197],[w95,w117,w158,w169,w173,w188],[w95,w117,w158,w173,w188,w204],[w95,w117,w158,w173,w188,w207],[w102,w111,w140,w158,w173,w188,w197],[w102,w111,w149,w158,w173,w188,w197],[w102,w117,w129,w158,w173,w188,w205],[w102,w117,w138,w158,w181,w188,w197],[w102,w117,w140,w158,w173,w188,w198],[w102,w117,w140,w158,w173,w188,w203],[w102,w121,w140,w158,w173,w188,w197],[w102,w129,w140,w158,w173,w188,w197],[w102,w129,w158,w173,w188,w197,w205],[w102,w129,w158,w173,w188,w197,w212],[w102,w129,w158,w173,w188,w205],[w102,w131,w140,w158,w173,w188,w197],[w102,w131,w158,w173,w188,w197,w212],[w102,w137,w139,w158,w173,w188,w197],[w102,w137,w146,w158,w173,w188,w197],[w102,w138,w140,w151,w158,w173,w197],[w102,w138,w140,w158,w173,w188,w197],[w102,w138,w140,w158,w173,w194,w197],[w102,w138,w140,w158,w173,w195,w197],[w102,w138,w140,w158,w188,w197,w217],[w102,w138,w158,w173,w188,w197,w212],[w102,w138,w158,w173,w188,w197,w216],[w102,w138,w158,w181,w188,w197],[w102,0xee88ee88ee88ee88,w140,w158,w173,w188,w197],[w102,0xeeaaeeaa00aa00aa,w140,w158,w173,w188,w197],[w102,0xeeaaeeaaee00ee00,w140,w158,w173,w188,w197],[w102,w140,w142,w158,w173,w188,w197],[w102,w140,w154,w173,w197],[w102,w140,w158,0xff00ff0011001100,w173,w188,w197],[w102,w140,w158,w170,w173,w188,w197],[w102,w140,w158,w171,w173,w188,w197],[w102,w140,w158,0xff00ff00ee00ee00,w173,w188,w197],[w102,w140,w158,w173,w181,w194,w197],[w102,w140,w158,w173,w188,w197,w198],[w102,w140,w158,w173,w188,w197,w203],[w102,w140,w158,w173,w188,w197,w210],[w102,w140,w158,w173,w188,w197,w211],[w102,w140,w158,w173,w188,w197,w215],[w102,w140,w158,w173,w188,w198],[w102,w140,w158,w173,w188,w203],[w102,w140,w158,w173,w188,w204],[w102,w140,w158,w173,w188,w205],[w102,w140,w158,w173,w188,w207],[w102,w142,w158,w173,w188,w197,w212],[w102,w149,w158,w173,w181,w194,w197],[w102,w149,w158,w173,w188,w197,w198],[w102,w149,w158,w173,w188,w198],[w102,w149,w158,w173,w188,w205],[w102,w154,w163,w173,w197],[w105,w117,0xeeaaeeaaffaaffaa,w158,w173,w188,w197],[w106,w117,w140,w158,w173,w188,w197],[w111,w140,w158,w173,w188,w197],[w111,w149,w158,w173,w188,w197],[w112,w117,w129,w158,w173,w188,w212],[w112,w117,w138,w158,w173,w188,w212],[w113,w117,w146,w158,w173,w188,w198],[w116,w138,w148,w158,w173,w188,w197],[w117,w128,w129,w158,w173,w188,w212],[w117,w129,w140,w158,w173,w188,w197],[w117,w129,w146,w158,w173,w188,w197],[w117,w129,w158,w167,w173,w188,w212],[w117,w129,w158,w171,w188,w197,w212],[w117,w129,w158,w173,w180,w188,w197],[w117,0xddccddcc55005500,w158,w173,w188,w212],[w117,w131,w158,w167,w173,w188,w212],[w117,w136,w138,w158,w173,w188,w212],[w117,w138,0xee00ee00eeaaeeaa,w158,w173,w188,w197],[w117,w138,w140,w151,w158,w173,w197],[w117,w138,w140,w158,w173,w194,w197],[w117,w138,w140,w158,w173,w195,w197],[w117,w138,w158,w167,w173,w188,w212],[w117,w138,w158,w173,w181,w195,w197],[w117,w138,w158,w173,w188,w197,w198],[w117,w138,w158,w173,w188,w198],[w117,w138,w158,w173,w195,w197,w212],[w117,w138,w158,w174,w188,w197],[w117,w138,w158,w181,w195,w197],[w117,w140,w154,w173,w197],[w117,w140,w158,w173,w188,w198],[w117,w140,w158,w173,w188,w204],[w117,w140,w158,w173,w188,w205],[w117,w140,w158,w173,w188,w207],[w117,w141,w158,w173,w181,w188,w197],[w117,w142,w158,w167,w173,w188,w212],[w117,w145,w158,w173,w188,w212],[w117,w146,w158,w173,w176,w188,w197],[w117,w146,w158,w173,w188,w198],[w117,w146,w158,w173,w188,w204],[w117,w146,w158,w173,w188,w207],[w117,w149,w158,w167,w173,w188,w198],[w117,w149,w158,w169,w173,w188,w212],[w117,w150,w158,w173,w188,w207],[w121,w140,w158,w173,w188,w197],[w121,w146,w158,w173,w188,w197],[w129,w140,w158,w173,w188,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 271) (nx := stop_x_5) (decHints stop_P 742 [0xc1df0e7b84f0214b,0x660024b4b110e4bd,0xe10e2110e4b2214b,0xeab7b7b76f2efb01,0xb12f0eab9cfab7b2,0x1108271bbbb014b4,0x5cf6cf3b11013f20,0xb7b73b0c733736f0,0xec745f73b3bab0c7,0x70e7b1b7b7b1b3ec,0x3f4f1df75d7b755f,0xb5d7f1df5f1df3bc,0x70c728f71d6f1df3,0xe51df0c0c28f7b7b,0x1b7b2d1df1bf51df,0xc2bf3b04f1bf0e3b,0x8f1df0b0ba3f3bfe,0xb0b4c224b0dfb8f2,0x74b4b1e109f1df93,0xc4f43b0e403bf33b,0x3bad3be7f1e1b0e4,0xd1e1b47f43b3e42e,0xe41b002e3bababc,0x3003991df30041b,0x3afdcdc1d1dfdc43,0xb00661120e3b1bf7,0x12e0220e66e24b4,0x20e04b03e23e410e,0x224efb0e02e2c1e0,0xf81e8f76f107e2c0,0x3b11e3ee1df11384,0xf1333b11e3ecf133,0x8001141f50f13394,0x1df0e12b2b118001,0xf6f2b2b0011d6f6d,0x39b1b79b1b7033b8,0x70e12b41b1b65f0e,0x2f1b7a7f7b7b2b1b,0x1df87f7b7b7d1df6,0x1df88d1df18f1b78,0xbbbed93f1bbe1f09,0xf62f2e1bbd3f93f4,0xbb2b2b43f18f1183,0xf4f4480e12b11a0f,0x1df3e1b1e457f3e4,0xfe3cf3f11fdaf7d,0xfdaf62fc7f0e19b0,0xe1df1e1881df881d,0xdf1e12b2b12bf8f2,0xd1df9b9b481df3e1,0x4981df0e03e606fd,0x40012be6f0e03e64,0x19d1df9af0e03e64,0x5e1df062f38af1e4,0xe606612b3dcf1188,0x1b440012b99f0e02,0xdf1b1b4bf651df8e,0xdf7e1bb3f3e1b4d0,0x3c3cfc5f9e1df7e1,0xb12b00113370115e,0x189f0b6612b882b2,0x8014b135fb4fb0f0,0x80cb67f00b1b74b8,0x4b880053f0100e10,0xb77f01eac001e80,0xf1df334333b1103b,0x3b37a7f7b0341b3b,0x5f3b387f7b71f1df,0x961df18f3b0ba4f5,0x12e2b0e0b15f1df3,0xf97f0b0b63386f3e,0xe10e2b3b32f6f1d,0x1e3b7b18f996333b,0xe3b7f1df3b45f1e3,0x1e457f6e4c4f2e41,0xe3bad3b1f1df3e1b,0x10660e12e2b9e3c2,0x100110e044101001,0x1010011044000e10,0xe0b36f106af440e,0xf1ccf0e1003f0b44,0x1001104410660b19,0x1109f1df36f04410,0xe2b004e6001100,0x5e2b660066]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 737 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[0x33003300,w89,w102,w158,w173,w188,w197],[0x33003300,w89,w108,w158,w173,w188,w197],[0x44444444,w45,w89,w158,w173,w188,w197],[w0,w45,w89,w158,w173,w188,w197],[w0,w89,w102,w117,w158,w173,w188,w197],[w0,w89,w102,w158,w173,w188,w197],[w1,w45,w68,w158,w173,w188,w197],[w1,w57,w89,w102,w158,w173,w197],[w1,w68,w102,w117,w158,w173,w188,w197],[w1,w68,w102,w158,w173,w188,w197],[w1,w89,w102,w158,w173,w194,w197],[w1,w94,w117,w158,w173,w188,w197],[w1,w102,w140,w158,w173,w188,w197],[w1,w102,w149,w158,w173,w188,w197],[w1,w117,w138,w158,w173,w188,w197],[w1,w117,w140,w158,w173,w188,w197],[w2,w45,w89,w117,w158,w173,w188,w207],[w2,w45,w89,w158,w173,w188,w197],[w2,w45,w89,w158,w173,w188,w207],[w2,w46,w89,w158,w173,w188,w197],[w2,w68,w89,w102,w158,w173,w188,w197],[w2,w81,w89,w102,w158,w173,w188,w197],[w2,w81,w89,w117,w158,w173,w188,w197],[w2,w89,w102,w158,w173,w188,w212],[w2,w89,w102,w158,w173,w188,w217],[w3,w18,w45,w89,w158,w173,w188],[w3,w18,w68,w89,w117,w158,w173,w188],[w3,w18,w81,w89,w117,w158,w173,w188],[w3,w19,w89,w117,w158,w173,w188],[w3,w34,w89,w117,w158,w173,w188,w217],[w3,w34,w117,w158,w173,w181,w188,w197],[w3,w34,w117,w158,w173,w188,w212],[w3,w45,w47,w89,w158,w173,w188,w197],[w3,w45,w68,w89,w158,w173,w188,w197],[w3,w45,w71,w89,w158,w173,w188],[w3,w45,w89,w91,w158,w173,w188,w197],[w3,w45,w89,w117,w158,w173,w188,w217],[w3,w45,w89,w122,w158,w173,w188],[w3,w45,w89,w158,w173,w188,w207],[w3,w45,w89,w158,w173,w188,w212],[w3,w45,w89,w158,w173,w188,w217],[w3,w47,w89,w158,w173,w188,w197],[w3,w48,w89,w158,w173,w188,w197],[w3,w68,w89,w102,w158,w173,w188,w197],[w3,w68,w117,w158,w173,w188,w212],[w3,w73,w89,w117,w158,w173,w188],[w3,w81,w89,w102,w158,w173,w188,w197],[w3,w81,w89,w117,w158,w173,w188,w217],[w3,w81,w117,w158,w173,w188,w212],[w3,w83,w89,w117,w158,w173,w188,w197],[w3,w84,w89,w117,w158,w173,w188,w197],[w3,w89,w95,w117,w158,w173,w188],[w3,w89,w102,w158,w173,w188,w212],[w3,w89,w102,w158,w173,w188,w217],[w3,w89,w117,w129,w158,w173,w188,w197],[w3,w89,w117,w138,w158,w173,w188,w197],[w3,w89,w117,w158,w173,0xff33ff33ff00ff00,w188],[w3,w89,w117,w158,w173,w178,w188],[w3,w89,w121,w158,w173,w188,w197],[w3,w89,w126,w158,w173,w188],[w3,w95,w117,w158,w173,w188],[w3,w117,w149,w158,w173,w188,w212],[0xcceeccee,w89,w121,w158,w173,w188,w197],[0xdd00dd00,w89,w117,w129,w158,w173,w188,w197],[w4,w89,w117,w138,w158,w173,w188,w197],[w5,w89,w102,w140,w158,w173,w188,w197],[w5,w89,w102,w158,w173,w188,w197],[w5,w102,w140,w158,w173,w188,w197],[w5,w117,w140,w158,w173,w188,w197],[w6,w18,w89,w117,w158,w173,w188],[w6,w45,w89,w158,w173,w188,w197],[w6,w89,w102,w149,w158,w173,w188,w197],[w6,w89,w102,w158,w173,w188,w197],[w6,w89,w117,w138,w158,w173,w188,w197],[w7,w11,w89,w102,w117,w158,w188,w197],[w7,w11,w89,w102,w158,w188,w197],[w7,w11,w117,w149,w158,w173,w188,w197],[w7,w12,w81,w89,w117,w158,w188,w197],[w7,w15,w89,w117,w158,w188,w197],[w7,w18,w89,w92,w117,w158,w173,w188],[w7,w18,w89,w117,w118,w158,w173,w188],[w7,w18,w89,w117,w149,w158,w173,w188],[w7,w20,w89,w117,w158,w173,w188],[w7,w27,w45,w89,w158,w173,w188,w197],[w7,w32,w45,w89,w158,w173,w188,w197],[w7,w34,w45,w89,w158,w173,w188,w197],[w7,w34,w89,w102,w158,w173,w188,w197],[w7,w34,w92,w117,w158,w173,w188,w197],[w7,w34,w117,w158,w173,w181,w188,w197],[w7,w34,w117,w158,w173,w188,w212],[w7,0x2222222233223322,w89,w117,w158,w173,w188,w197],[w7,w38,w89,w117,w158,w173,w188,w197],[w7,w39,w89,w102,w158,w173,w188,w197],[w7,w39,w102,w158,w173,w188,w197],[w7,w39,w117,w158,w173,w188,w197],[w7,w45,w46,w89,w158,w173,w188,w197],[w7,w45,w66,w89,w158,w173,w188,w197],[w7,w45,w68,w89,w158,w173,w188,w197],[w7,w45,w71,w89,w117,w158,w173,w188],[w7,w45,w71,w89,w158,w173,w188],[w7,w45,w77,w89,w158,w173,w188,w197],[w7,w45,w79,w89,w158,w173,w188,w197],[w7,w45,w81,w89,w158,w173,w188,w197],[w7,w45,w87,w89,w158,w173,w188,w197],[w7,w45,w89,w92,w158,w173,w188,w197],[w7,w45,w89,w97,w158,w173,w188,w197],[w7,w45,w89,w102,w158,w173,w188,w197],[w7,w45,w89,w102,w158,w188,w197],[w7,w45,w89,w114,w158,w173,w188,w197],[w7,w45,w89,w117,w122,w158,w173,w188],[w7,w45,w89,w117,w158,w173,w188,w207],[w7,w45,w89,w117,w158,w173,w188,w212],[w7,w45,w89,w118,w158,w173,w188,w197],[w7,w45,w89,w122,w158,w173,w188],[w7,w45,w89,w149,w158,w173,w188,w197],[w7,w45,w89,w158,w173,w188,w207],[w7,w45,w89,w158,w173,w188,w212],[w7,w48,w89,w117,w158,w173,w188,w197],[w7,w48,w89,w158,w173,w188,w197],[w7,w57,w89,w102,w158,w173,w197],[w7,w58,w89,w102,w158,w173,w188],[w7,w68,w89,w102,w158,w173,w188,w197],[w7,w68,w117,w158,w173,w188,w212],[w7,w71,w89,w102,w158,w173,w188],[w7,w71,w89,w117,w118,w158,w173,w188],[w7,w71,w89,w117,w158,w173,w184,w188],[w7,w73,w89,w117,w158,w173,w188],[w7,0x55555555ff00ff00,w89,w117,w158,w173,w188],[w7,w75,w89,w117,w158,w173,w188,w197],[w7,0x88888888ff88ff88,w89,w117,w158,w173,w188,w197],[w7,w81,w89,w102,w117,w158,w188,w197],[w7,w81,w89,w102,w158,w173,w188,w197],[w7,w81,w89,w102,w158,w188,w197],[w7,w81,w92,w117,w158,w173,w188,w197],[w7,w81,w117,w158,w173,w188,w212],[w7,w87,w89,w102,w158,w173,w188,w197],[w7,w89,w92,w102,w158,w173,w188,w197],[w7,w89,w95,w117,w158,w173,w188],[w7,w89,w96,w117,w158,w173,w188,w197],[w7,w89,w102,w108,w158,w173,w188,w197],[w7,w89,w102,w117,w158,w173,w188,w212],[w7,w89,w102,w118,w158,w173,w188,w197],[w7,w89,w102,w140,w158,w173,w188,w197],[w7,w89,w102,w149,w158,w173,w188,w197],[w7,w89,w102,w158,w173,w188,w212],[w7,w89,w102,w158,w173,w188,w213],[w7,w89,w102,w158,w173,w194,w197],[w7,w89,w109,w158,w173,w188,w197],[w7,w89,w110,w158,w173,w188,w197],[w7,w89,w117,w121,w158,w173,w188,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 737) (nx := stop_x_6) (decHints stop_P 2105 [0x10075f02e34e42e1,0x6001e1213e05e41e,0x232df403e6010e06,0xfb441103e3aa3e24,0x1102efb224b4e28e,0x9b24b23bcb901100,0x21b44209ba03df9b,0xf4b4b9b9b0d9b5e,0x121e80e19d0df221,0x44e31e6000e1220e,0xb30e01e22e44e24e,0x85c2df88333b2e13,0x221d11000e12b21e,0x333dfabab7b7e42b,0x1d7b0e07b1e680df,0xd680df40e3000e7b,0xe21e0680df680df7,0xbbb2b9e410e01e11,0x2b1b772b093dfb,0xb1e0440012b000e1,0x12b000e1001bbb,0xdfbb0e105b3df044,0xd3e12e2b911bbeb3,0xbb17e40b0b66003d,0x44000e10116e3bbb,0xdf6112df14b162df,0xf4b00a0e0372f412,0x400e6001104b332d,0xe0330aa1e24e22df,0xf55f4e22e420e022,0x1124b432df4b225b,0xf22dfd22df20e622,0xe02232272f72f2e2,0x2860df860df90f22,0xe0a22e0aa03e280f,0xb2b03e22e420e024,0xdf0c2df2b2b9b9b2,0xf2df020270f6d1c2,0xf1e2df615e2df108,0xf220227361f2e2d,0xdf4e2df6191990c,0x42e010e0202273bc,0xb3e2133df24e23df,0x24222e020e022002,0x33df24f23df44e02,0xf22c0f0075f1e22,0xe00e4204f20e0202,0xb230ff2f22440eb0,0xb2d44002004bd0f4,0x2eb5e2a1f1f0b4b4,0xe1220e00e2dc0df,0x1e20b22e1fb1f0e2,0xb4b22f2149fdc0df,0x440e05af104b0e03,0x1101001fd1e1439f,0x110201e1f4b44100,0x402e102023b4b880,0x201044221000e1a4,0xb08e601001ebeb02,0x2e34e42e12eaebe,0x862df1244220044f,0x66112e07e21e61e1,0x1e13e266122110e2,0xe266002201f20e10,0x2e015e26a0df2eb0,0xe11e21e6a0df4b2,0x6e60e244020e05e2,0xb880226611001be2,0xfb2e0b2021c2df59,0xe200e0b01e11e20e,0xb0b3b3b11220efb2,0x110b0b8d2df0bf,0xff2df00efbf5f22,0xe0f2202272e2df51,0x221e0f22d22c0df1,0x20e120e11e266121,0xdfdf2df10102263e,0x6e020e1202370af2,0xb22f1f7e4203df44,0xe00efb021e4baa20,0x2b1e2133df26e410,0x224222e010e02200,0x75f1e2233df26e4,0xf20e020f5f22e0f0,0x53df83b8800e4230,0xf0463df00210fd07,0xb0063df163dfa53d,0x63e00b02371002f0,0x1e01e0b12e24e49e,0xe621e1223e4200e2,0x422660e10e018e22,0xfe41e30cfe609fe,0xb22f1f9e4073df0,0x1e0d0f2e02efbaa2,0x7c3df10e01e27e4,0x101001e14dc3df44,0x1e1b1f0b4400102f,0x266111e218e22e62,0xf2edcb9c01f63df2,0xd3be53df601982a3,0x54f32f214f0b0b3c,0xe9bc1f2e00bd3f22,0x20e01e2007e2ce41,0xbbb40f7e422441e0,0x9b9b1b771bf83dfb,0x2fa0f1e0a2f0c1f0,0xb8e4a8f4409b9b0e,0xfa2f0906e3bbbbb0,0x24400e200b4eac24,0x41e200110e00e90e,0x22661e1007e29e6,0x2007e29e49b9b10e,0xb0202122441e0100,0xf110b0233b1091e3,0x9b22ad0df5c0b0e4,0x441df5c5c0e2119b,0xe3f0e5cd1f000e5c,0xb03b8d0df211f22,0x21e4b0e25cd6f05d,0xb491dfbd0df20b4e,0x2d4fd9f0691df0e0,0x82491df2000be6f,0xb1e23e1c02691df,0x14b02a11c0e2001e,0x2c14b02a1ada298f,0x1b2f5ca22aa1ffbf,0xa2a1f214b12bc1df,0xc1f7f12cc1df1b0f,0xc8212203f5c0b025,0xcbcbdc1dfcbbd809,0xb1ecb8100dcdc00,0xf03fcbcb0cbc6fcb,0xcb0bd8bdbdcbcbb0,0x881bd028c1df110,0xdd1df112ee1df1bd,0x5c5c91f025c5c10d,0x37e41f0f9cf10c3f,0x3cf5c5c091f88377,0xcb10884e464f4400,0x3ecb8837737e40e,0xeb00220880e464f,0x814b01120110a202,0xc1e80a0069f1e028,0xe2c1e2002cd5f1e2,0x4b4b0a204b4b0aa1,0xc1102df02a1a25c1,0x10e2a2214b2a22a5,0x112e0a214b4b1a22,0x55a22a64ff3f0200,0xe40e1a014b4b14e0,0x8d0225c5c5537733,0x2e00ea440081f1e0,0xf20113e02eb10044,0xdf11200162df10d2,0x212df208b8d01112,0xfb0f9df9f0b0bcb1,0x4b11e01ea20e0181,0x220ea34e2ce5f14b,0x2c020ea2cfac2f00,0x2622df11214baa2e,0x1225bf55f2198f9d,0xe2b22df66214b4b1,0x220cf1cf2aa28d19,0xdf211e245f3e206f,0x281fadb2f13e25a0,0x21e5a0dfaa22b3f2,0xb62df112106bf03e,0x61e0b112962df102,0x20b26af8e2ac0df6,0x432d82df6e2ac0df,0x2002243f2e40e27e,0x8b2df079f0e2002,0xe021e4341df2e420,0x1024400a011f59f1,0xdf2e0b2885c2b9b0,0x6f53e28c0df0bdc2,0xe250b0b0e20b0b4,0x24e41e81e28c0df,0xa05c5c0e00e50e,0xb7d2df2e0ba0044,0xe0b007edb3b3bdb,0xe0221e05edb1e1c0,0xf5c0b116e2df0020,0x7e2df02016b0df74,0xc05c050e20227bf1,0xc5c8e2df5cc4f5c5,0x3f03e5c51f1e5115,0xf42f5c263f25c5c2,0xdf6c0df59fb4f43,0xf21221c4f221226c,0xcbeaf13e2cb25f2d,0x263f274f20ecb2cb,0x220219b3e21ecb2,0xb02202c4f10e25c,0x6edb080b03e1c04e,0xe0221e01edb0e2aa,0xcb0b12e0202a0010,0x225b0df74f03f0af,0xb9b2b0201081f6cf,0x91fe13df9b9b22b9,0x2251f0f4fd1f23f,0xafcb323df11219b,0x100dc2001221251f,0x3f25cc3ff4f2b0e2,0xcf2205f281f00226,0x3e42201e27d0df25,0xe420022b4f0e00e2,0x7b10f103df7b0e24,0x2f00abab1e7bf7e4,0x40020aa0005fe3f4,0xbab07bf7bfe9f7bf,0x2003e27e40ecb10a,0xe41e0b10e2442200,0x1e42201e0b003e26,0x3df110153df111e2,0x2e4f55]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w7,w89,w117,w129,w158,w173,w188,w197],[w7,w89,w117,w131,w158,w173,w188,w197],[w7,w89,w117,w138,w158,w173,w188,w197],[w7,w89,w117,w138,w158,w188,w197],[w7,w89,w117,w142,w158,w173,w188,w197],[w7,w89,w121,w158,w173,w188,w197],[w7,w95,w117,w158,w173,w188],[w7,w102,w140,w158,w173,w188,w197],[w7,w117,w140,w158,w173,w188,w197],[w7,w117,w149,w158,w173,w188,w212],[w8,w34,w117,w158,w173,w181,w188,w197],[w8,w34,w117,w158,w173,w188,w197],[w8,w45,w89,w117,w158,w173,w188,w197],[w8,w45,w89,w158,w173,w188,w197],[w8,w48,w89,w117,w158,w173,w188,w197],[w8,w48,w89,w158,w173,w188,w197],[w8,w68,w117,w158,w173,w188,w197],[w8,w81,w117,w158,w173,w188,w197],[w8,w89,w102,w117,w158,w173,w188,w197],[w8,w89,w102,w158,w173,w188,w197],[w8,w89,w110,w117,w158,w173,w188,w197],[w8,w89,w110,w158,w173,w188,w197],[w8,w117,w149,w158,w173,w188,w197],[0xffccffcc,w45,w89,w158,w173,w188,w197],[0xffccffcc,w71,w89,w117,w158,w173,w188],[0xffccffcc,w89,w102,w158,w173,w188,w197],[w11,w46,w89,w117,w158,w173,w188,w197],[w11,w57,w89,w102,w158,w173,w197],[w11,w58,w89,w102,w158,w173,w188,w197],[w11,w68,w112,w117,w158,w173,w188,w197],[w11,w89,w101,w102,w158,w173,w188,w197],[w11,w89,w102,w112,w158,w173,w188,w197],[w11,w89,w102,w117,w158,w173,w194,w197],[w11,w89,w102,w158,w173,w194,w197],[w11,w89,w114,w117,w158,w173,w188,w197],[w11,w91,w117,w158,w173,w188,w197],[w11,w102,w117,w140,w158,w173,w188,w197],[w11,w102,w140,w158,w173,w188,w197],[w11,w102,w149,w158,w173,w188,w197],[w11,w117,w138,w158,w173,w188,w197],[w11,w117,w140,w158,w173,w188,w197],[w11,w117,w146,w158,w173,w188,w197],[w11,w117,w149,w158,w167,w173,w188,w197],[0xaa00aacceeccee,w89,w117,w158,w173,w188,w197],[0xaa00aaffaaffaa,w89,w117,w158,w173,w188,w197],[w12,w45,w89,w122,w158,w173,w188],[w12,w45,w89,w158,w173,w188,w207],[w12,w89,w92,w117,w158,w173,w188,w197],[w12,w89,w117,w138,w158,w173,w188,w197],[w12,w89,w117,w158,w173,w188,w204],[w12,w89,w117,w158,w173,w188,w207],[0xcc00ccaaeeaaee,w89,w117,w158,w173,w188,w197],[w13,w45,w89,w158,w173,w188,w197],[w13,w68,w89,w117,w158,w173,w188,w197],[w13,w81,w89,w117,w158,w173,w188,w197],[w13,w89,w117,w158,w173,w188,w212],[w13,w89,w117,w158,w173,w188,w217],[0xcc00ccffccffcc,w89,w117,w158,w173,w188,w197],[w14,w117,w146,w158,w173,w188,w197],[w15,w89,w102,w149,w158,w173,w188,w197],[w15,w89,w112,w117,w158,w173,w188,w197],[w15,w89,w117,w138,w158,w173,w188,w197],[w15,w89,w117,w143,w158,w173,w188,w197],[0xee00eeeeeeeeee,w89,w117,w158,w173,w188,w197],[w18,w27,w45,w89,w158,w173,w188,w197],[w18,w45,w89,w97,w158,w173,w188,w197],[w18,w45,w89,w117,w158,w173,w188,w207],[w18,w45,w89,w149,w158,w173,w188,w197],[w18,w45,w89,w158,w173,w188,w207],[w18,w89,w117,w138,w158,w173,w188,w197],[w18,w89,w117,w142,w158,w173,w188,w197],[w18,w89,w117,w158,w169,w173,w188],[w18,w89,w117,w158,w173,w188,w204],[w18,w89,w117,w158,w173,w188,w207],[0xff00ff00220022,w89,w117,w158,w173,w188,w204],[w19,w34,w117,w158,w173,w188,w197],[w19,w34,w117,w158,w173,w188,w197,w212],[w19,w52,w89,w117,w158,w173,w188,w197],[w19,w89,w112,w117,w158,w173,w188],[w19,w89,w112,w117,w158,w173,w188,w212],[w19,w89,w115,w117,w158,w173,w188,w197],[w19,w117,w149,w158,w173,w188,w197],[0xff00ffaaaaaaaa,w89,w117,w158,w173,w188,w212],[w20,w89,w117,w158,w173,w188],[w27,w45,w89,w158,w167,w173,w188,w197],[w27,w45,w89,w158,w173,w188,w197,w217],[w27,w45,w158,w173,w181,w188,w197],[w27,w45,w158,w173,w188,w197,w212],[w27,w89,w102,w158,w173,w188,w197],[w27,w89,w129,w158,w173,w188,w197],[w27,w102,w117,w140,w158,w173,w188,w197],[w27,w102,w140,w158,w173,w188,w197],[w28,w46,w89,w117,w158,w173,w188,w197],[w29,w89,w117,w138,w158,w173,w197],[w30,w89,w117,w138,w158,w173,w188,w197],[w32,w45,w89,w158,w167,w173,w188,w197],[w32,w45,w158,w173,w181,w188,w197],[w32,w45,w158,w173,w188,w197,w212],[0x2200220033003300,w85,w89,w117,w158,w173,w188,w197],[w33,w46,w89,w117,w158,w173,w188,w197],[0x22002200aaaaaaaa,w45,w122,w158,w173,w188],[0x22002200aaaaaaaa,w45,w158,w173,w188,w197],[w34,w45,w89,w158,w167,w173,w188,w197],[w34,w45,w158,w173,w181,w188,w197],[w34,w45,w158,w173,w188,w197,w212],[w34,w46,w89,w117,w158,w173,w188,w197],[w34,w48,w158,w173,w181,w188,w197],[w34,w57,w89,w102,w158,w173,w197],[w34,w89,w102,w158,w173,w194,w197],[w34,w89,w104,w158,w173,w188,w197],[w34,w89,w112,w117,w158,w173,w188,w217],[w34,w89,w116,w158,w173,w188,w197],[w34,w89,w117,w158,w169,w173,w188,w197],[w34,w92,w117,w158,w173,w188,w197],[w34,w95,w117,w158,w173,w188,w197],[w34,w102,w117,w158,w173,w181,w188,w197],[w34,w102,w140,w158,w173,w188,w197],[w34,w102,w158,w173,w181,w188,w197],[w34,w102,w158,w173,w188,w197,w212],[w34,w110,w158,w173,w181,w188,w197],[w34,w110,w158,w173,w188,w197],[w34,w112,w117,w158,w173,w181,w188,w197],[w34,w112,w117,w158,w173,w188,w212],[w34,w117,w140,w158,w173,w188,w197],[w34,w117,w146,w158,w173,w188,w197],[w34,w117,w158,w167,w173,w181,w188,w197],[w34,w117,w158,w167,w173,w188,w212],[w34,w117,w158,w171,w173,w188,w197,w212],[w34,w117,w158,w173,w179,w181,w188,w197],[w34,w117,w158,w173,w180,w188,w197],[w34,w117,w158,w173,w188,w197,w218],[w34,w140,w158,w173,w188,w197],[w35,w89,w116,w158,w173,w188,w197],[w35,w116,w158,w173,w188,w197],[w35,w116,w158,w173,w188,w197,w217],[w35,w117,w158,w173,w188,w197,w217],[w36,w45,w158,w173,w188,w197],[w36,w102,w158,w173,w188,w197],[w37,w89,w117,w158,w173,w188,w197],[w38,w89,w117,w158,w173,w188,w197],[0x2233223322222222,w95,w117,w158,w173,w188,w197],[0x22aa22aa22222222,w89,w104,w158,w173,w188,w197],[w39,w45,w102,w158,w173,w188,w197],[w39,w45,w102,w158,w188,w197],[w39,w45,w158,w173,w188,w197],[w39,w57,w89,w102,w158,w173,w197],[w39,w57,w102,w158,w173,w197],[w39,w57,w117,w158,w173,w197],[w39,w68,w102,w117,w158,w173,w188,w197],[w39,w68,w102,w158,w173,w188,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 737) (nx := stop_x_6) (decHints stop_P 2600 [0xf0c6f001121f63df,0x21946f01121988a1,0xf51f056f5d0b0011,0x110b990e0b022a98,0xf0b0b5d2e0b00e10,0x5f1af5c51f0b0b07,0xdfcc0df0b34f0b0c,0x10beaf011214bcc0,0x1ecbc63df1120ecb,0x21ecb220e4fcb6e2,0xe1c002d9f02e0b3e,0x2aa6edb080b01e26,0xe27e1c2aa02e52e4,0xb83df9b9b40f1e01,0x1f0bbbb1b771b3e4,0xd1fc41df1e0f3f09,0xb2e0bbbb0e40c9f,0x3f01e0b37732e42e,0xb0e0bbbb0e41e0bf,0xbcb10e0b100dc2e0,0x7f56f0e0b9d0afc,0xb9c0df9c0df1e0b,0x817f16fa7f0bbb0b,0x77fcb1e91100cbcb,0x88cbcb4bf15f1ecb,0xb0b0bcb0110023b0,0x1df160f4bfe51df3,0x21b44204b4b1127f,0x260f551df651df7e,0xfa0df4b0e2d51df2,0xcb3b112003b1221e,0xc23b117f3b3b0b0b,0x23b0e2917f7e26ea,0x9987f3e8220eac0e,0x221ecb223b0e2822,0x2b8f1ecb2cbcb97f,0x110221ecb2247f,0xbb8f15f53fcb9011,0xf009b9b060f3b223,0x7f7e21b44201b03d,0xf9b0e247f25c37f6,0xdf2f51df223af260,0xcb901100110225e0,0x4b4b1e0b04b216f9,0x1e2916f97e21eac0,0x9111e0220eac0e29,0x4f9e51df53fcbcb9,0xbbbbacac99961dfa,0x122661e1007e29e6,0xb14410220e12e43e,0x1002003e29e419b9,0xf0562df3b22441e0,0xf4e335f11910f52d,0xe21b443592dfe82d,0xdf37b300e2192df2,0x3321ea80dfb7fa80,0xfd92df01e92df022,0xfad2df11f120c92d,0x3df98bc2df1ec2d,0x71df0603df903dfd,0x943dfeb3ab35f1a,0x1df0f03df01513df,0xa43dfeb35f221c7,0x1f0413df07b613df,0xe7b7af337bd7f33,0xab2e7be43dfe03df,0xababb33df833df4e,0x7b1e3ab1e7bc7f00,0xf0e3f0eab971dfab,0x905b0153df01553d,0x15b5b0e2101e1911,0x2b973df04b62e20e,0xb1e331f110773df0,0x38f2b6a3df373df2,0xf2b01b77bbbb2e2b,0x1002b2b993df493d,0x2b112b2bb7fc7f2e,0x3df473df1d1fbb2b,0xdf0a3dfbbbb0e17a,0xb3d7f1188bbbb1a3,0xbb3df12e90e16612,0xdf3e12e2b11cb3df,0x3df0e15dbb633f71,0xb3e392e69100e1fc,0x12e2b0010b1c3df0,0xd3df0e10b0b665e,0xf0b3e392e69100e1,0xc71df110010b9c3d,0xc3df0b0669e71df1,0xe20e1be22e626e1c,0x1100e3b02266111,0x22cbcb3b08e24ecb,0xf72df10223b0e23b,0x12442e03e36e41e1,0xe05e23e61e1282df,0x6f9bcb99cbcb9661,0x1371bbbb012b2b0d,0x44118e22e42b001e,0x116e22e475f001e1,0x6e2de61e41010e0,0x14b4b09f1df04410,0x4020e020e08e22e4,0x7104b02029110224,0xe2440e010e02022,0xe02241e20e02200,0x910e42e283f1e244,0x22422006e29e419,0xe8f10d3df1881df,0x773991b441b941f0,0xb9c3df0b781df03,0x1ff8f481df890efc,0x2b1011eea0df0e94,0x102553df00e1bb1,0xb11eb981df21905b,0xb0013ab1129912b2,0x29e40e0b900b00b0,0x1dfbaf1e242200ae,0xbfa2df0293f14bf9,0x14b2b2df14b4b114,0x4b2df2e0f02df112,0x93f2422df11014b,0xdf4b225b2df94f22,0x4e22e2c1124b532,0xf33df119003e2c2e,0x202a93fbbbb00b0b,0x63df110143df114b,0xe0073df203df0204,0x2e2c1e020e01e5b2,0xe010e8173df81e0,0x6e21e40243df0011,0xb273df0b00223e4,0x343df00110e0110,0x1008e2c1e04e21e4,0xe12010e8173df88,0xeb4e24edb243df02,0x801e8008823edb22,0x291df1e89880e10e,0x4edbe1f8af1edb88,0xdbdfc7cf010110bd,0x91df8810101001b,0xb0e1ebeb1efc9eb8,0x9affcfc0eeb11ebe,0xffc22eb4bebeb8af,0xb0df0eeb0efcbb0d,0xf4b8010110bb0dfb,0x89101011004bf81d,0x9900bbbb02eb0e4b,0xbb88bb0e1bb0e9bb,0xdf99bbbbb1f9afbb,0x1e810b0ebb1e2b0,0xb002201e83b02edb,0x91df082591df23ed,0x8d4f01e25e1c027,0xaa02e52e42aa6edb,0x12df02201e27e1c2,0xa2222df27f14b02f,0xe1bbbb1a1df822df,0xe185f4b1442dfbb0,0x3e64b4b26f4b1bb0,0xf342df0e1551df4b,0xe19b1aa11000e18b,0xe1bbfbad27f2efb2,0x33df23e32b2e62b2,0xb9b0e19b9b100125,0xe163321f0e19b19,0xe80e12b2b6612b2b,0x3df660e19b0e8110,0x3b10873dfe73dfda,0x9b1d3dfa73df9b33,0xb779b38f9b1b440e,0x9ba93df593df9b01,0x91df3a1df2e1009b,0x2a1dfe2f9b10e9be,0xaf97c262df7c157f,0xcd0e3c8faaf4b4bc,0x1bd8f1e38a0df3cd,0x1df338cffa1df1e3,0x3e7f1e31be7f330b,0xc224c331e8a0df1e,0x2f33df119c5f2af4,0xf4c4cab6f03b010b,0xab0dfab0df434fd3,0xf14b022ac12df022,0x2df88c32df82e128,0xb2b12b2b6611e8e3,0x9bf2e1651df85e62,0xb1efb1a02e1d32df,0xf001e8b2f28f5e62,0xb73b1b490010003d,0xf0e1ab1df0362df1,0x2e2c3e18b1df9b1d,0x7e6dea0e02e2c7e1,0xea06fe600afe11e3,0x14b02c12df022029,0x11e8c32df84e1faf,0x4bf85e62b2b12b66,0xa00e1d32df9bf4e1,0x8b0ffaf5e6066100,0xdf462df0b16bf11e,0x1df0e190062dfc52,0x88e62df0e80e10db,0x7f83e62b2b12b661,0xf82df2232e44e31,0x344031e0292df03,0x3440e030bf0009f,0x3dfabab7b2e47b1e,0xe0c33df07b01e781,0xe07bacf00fcf03b1,0x71c1df74000e3440,0x800e72e82e48007,0xe0880882e0243df,0x4bf43df5b0b44144,0xe76edb0b0b004b,0x88009080e05b5b08,0xdf23b221441440e0,0xe4b10139f1902753,0x1e4b0e5b4bf63df2,0xb000efbf7f0ecb81,0x73df0802aa1e84ef,0xb02e880df1e92e01,0x4a0df11bbbb804ef,0xfbbbb2b4e42b00e3,0xb93df02b01e7a73d,0xe7fcf70012e412e0,0x44002b2b0e0709f0,0x2e14edb0e2b1bb2b,0x2b15f81e2b0bfacf,0x42e00e2bc73df2b0,0xb0e4b1e803f8e414,0xf8037735e2b116ed,0xfe1b07fe2b990816,0x14b04cf80b5e009,0xe018a3df0e17c3df,0x1e301014db1df441,0xbbb12e40e18af4b4,0x2c3df03e3da3dfb,0x11e02e3013e4114e,0xc3df12e40e144001,0xc3df02e31ea3df18,0x8801e30100112e0a,0x9c9c0e3b8cb04400,0xaf3e49cfa3df9c00,0xb3df010e80cb2e4f,0xe4b8cb0bd8107c0,0xfb440e02e4b1b3df,0xe4b6edb0e4b0e13e,0xe2b0e08cbaedb001,0xe2b6e9ee2b1d3df6,0xe3b000b0b03773b,0x800e76edb0b0b00,0xdb00a9f081e05b5b,0x9f0441442e00e76e,0x6c1df000e76edb0a,0x5e008fe1b13e45e0,0x7e4180e07edb0b0b,0xe09edb807881b1e8,0x18078831e87e4185,0x7e49ea06fe600afe,0xafe1b0e100fe2b,0x8e3b22bb1dfce45e,0xe10e05af0113b0e0,0xb01100990449f440,0xd2ecb883377304ec,0xfcc1dfcbbddc1dfb,0x4efb0088cbcbbc1d,0xe0173df0802aa1e8,0x804efb440e081e92,0xf0800e72e82e4800,0x40e0880882e0243d,0xe38e685f02e14414,0xbf32e42e05e1df02,0x3e11e01e37e41e32,0xe47e66e1b5e16e1b,0x6fe600e60dfe106f,0xe47e30864f801e30,0x92df030f82df2232,0x400f6f036e1b1e03,0x1e031d1df31bf31e,0x1e40f6f01e300344,0xd1df032d1df31bf3,0xfe4306fe1b1e04,0xee43302fe1b11fe3,0x62f01101e17c2df9,0xc2df21e819b0e833,0x7733e2b1e11e2b29,0xd1df112b2b80d803,0x2b2b1d1df9]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w39,w89,w102,w158,w173,w194,w197],[w39,w89,w117,w158,w173,w194,w197],[w39,w102,w117,w129,w158,w173,w188,w197],[w39,w102,w117,w158,w173,w181,w188,w197],[w39,w102,w117,w158,w173,w188,w205],[w39,w102,w129,w158,w173,w188,w197],[w39,w102,0xdd55dd5500000000,w158,w173,w188],[w39,w102,w140,w158,w173,w188,w197],[w39,w102,w149,w158,w173,w188,w197],[w39,w102,w158,w173,w181,w188,w197],[w39,w102,w158,w173,w184,w188,w197],[w39,w102,w158,w173,w188,w197,w205],[w39,w102,w158,w173,w188,w197,w212],[w39,w102,w158,w173,w188,w197,w217],[w39,w102,w158,w173,w188,w205],[w39,w102,w158,w173,w194,w197],[w39,w117,w140,w158,w173,w188,w197],[w39,w117,w158,w173,w188,w197,w217],[w39,w117,w158,w173,w194,w197],[w39,w140,w158,w173,w188,w197],[0x22aa22aaaaaaaaaa,w102,w158,w173,w188,w197],[w41,w89,w102,w149,w158,w173,w188,w197],[w41,w89,w102,w158,w173,w188,w197],[w41,w89,w117,w158,w173,w188,w197],[w41,w89,w149,w158,w173,w188,w197],[0x22ff22ff22222222,w89,w117,w158,w173,w188,w197],[0x3300330022002200,w89,w117,w158,w171,w173,w188,w197],[w45,w46,w89,w117,w122,w158,w173,w188],[w45,w46,w89,w117,w158,w173,w188,w197],[w45,w46,w89,w122,w158,w173,w188],[w45,w46,w89,w158,w173,w188,w197],[w45,w47,w89,w158,w173,w188,w197],[w45,w56,w89,w158,w173,w188,w197],[w45,w57,w89,w102,w158,w173,w197],[w45,w57,w89,w102,w158,w197],[w45,w63,w89,w117,w158,w173,w188,w197],[w45,w63,w89,w158,w173,w188,w197],[w45,w65,w89,w158,w173,w188,w197],[w45,w66,w89,w158,w173,w188,w197,w217],[w45,w68,w79,w158,w173,w188,w197],[w45,w68,w89,w102,w158,w173,w188,w197],[w45,w68,w89,w102,w158,w188,w197],[w45,w68,w89,w112,w158,w173,w188,w197],[w45,w68,w89,w122,w158,w173,w188],[w45,w68,w89,w122,w158,w173,w188,w197],[w45,w68,w89,w158,w167,w173,w188,w197],[w45,w68,w89,w158,w173,w188,w197,w207],[w45,w68,w89,w158,w173,w188,w207],[w45,w68,w97,w158,w173,w188,w197],[w45,w68,w158,w173,w188,w197,w212],[w45,w69,w89,w158,w173,w188,w197],[w45,w71,w89,w158,w173,w188,w207],[w45,w72,w89,w158,w173,w188,w197],[w45,w72,w89,w158,w173,w188,w197,w207],[w45,w72,w89,w158,w173,w188,w207],[w45,w73,w89,w158,w173,w188,w197],[w45,w75,w89,w158,w173,w188,w197],[w45,w76,w89,w158,w173,w188,w197],[w45,0x88888888cccccccc,w89,w158,w173,w188,w197],[w45,w79,w89,w158,w167,w173,w188,w197],[w45,w80,w89,w158,w173,w188,w197],[w45,w81,w89,w158,w167,w173,w188,w197],[w45,w81,w158,w173,w188,w197,w212],[w45,w82,w158,w173,w188,w197],[w45,w85,w89,w117,w158,w173,w188,w197],[w45,w85,w89,w158,w173,w188,w197],[w45,w89,w91,w158,w173,w188,w197],[w45,w89,w92,w158,w173,w188,w197],[w45,w89,w94,w158,w173,w188,w197],[w45,w89,w95,w158,w173,w188,w197],[w45,w89,w97,w158,w167,w173,w188,w197],[w45,w89,w97,w158,w173,w188,w197,w217],[w45,w89,w102,w122,w158,w173,w188],[w45,w89,w102,w122,w158,w188],[w45,w89,w102,w140,w158,w173,w188,w197],[w45,w89,w102,w140,w158,w188,w197],[w45,w89,w102,w158,w173,w188,w197,w207],[w45,w89,w102,w158,w173,w188,w197,w212],[w45,w89,w102,w158,w173,w188,w207],[w45,w89,w102,w158,w173,w194,w197],[w45,w89,w102,w158,w181,w188,w197],[w45,w89,w102,w158,w188,w197,w207],[w45,w89,w102,w158,w188,w197,w212],[w45,w89,w102,w158,w188,w197,w217],[w45,w89,w102,w158,w188,w207],[w45,w89,w102,w158,w194,w197],[w45,w89,w104,w158,w173,w188,w197],[w45,w89,w108,w158,w173,w188,w197],[w45,w89,w108,w158,w188,w197],[w45,w89,w110,w158,w173,w188,w197],[w45,w89,w111,w158,w173,w188,w197],[w45,w89,w112,w117,w158,w173,w188,w217],[w45,w89,w112,w158,w173,w181,w188,w197],[w45,w89,w112,w158,w173,w188,w207],[w45,w89,w112,w158,w173,w188,w212],[w45,w89,w112,w158,w173,w188,w217],[w45,w89,w114,w158,w173,w188,w197],[w45,w89,w115,w158,w173,w188,w197],[w45,w89,w116,w158,w173,w188,w197],[w45,w89,w117,w122,w158,w173,w188,w217],[w45,w89,w117,w158,w167,w173,w188,w207],[w45,w89,w117,w158,w167,w173,w188,w212],[w45,w89,w117,w158,w169,w173,w188,w197],[w45,w89,w117,w158,w169,w173,w188,w207],[w45,w89,w117,w158,w171,w173,w188,w197],[w45,w89,w117,w158,w173,w188,w197,w210],[w45,w89,w117,w158,w173,w188,w207,w217],[w45,w89,w122,w150,w158,w173,w188],[w45,w89,w122,w158,w173,w181,w188],[w45,w89,w122,w158,w173,w181,w188,w197],[w45,w89,w122,w158,w173,w188,w207],[w45,w89,w122,w158,w173,w188,w212],[w45,w89,w122,w158,w173,w188,w217],[w45,w89,w124,w158,w173,w188,w197],[w45,w89,w125,w158,w173,w188,w197],[w45,w89,0xd0f0d0f0d0f0d0f0,w173,w188,w197],[w45,w89,w129,w158,w173,w188,w197],[w45,w89,w129,w158,w188,w197],[w45,w89,w132,w158,w173,w188],[w45,w89,0xddffddff00000000,w158,w173,w188],[w45,w89,w138,w158,w173,w188,w197],[w45,w89,w138,w158,w188,w197],[w45,w89,w140,w158,w173,w188,w197],[w45,w89,w146,w158,w173,w188,w197],[w45,w89,w149,w158,w167,w173,w188,w197],[w45,w89,w149,w158,w173,w188,w197,w217],[w45,w89,0xeeffeeff00000000,w158,w173,w188],[w45,w89,w150,w158,w173,w188,w197],[w45,w89,w158,w167,w173,w188,w207],[w45,w89,w158,w167,w173,w188,w212],[w45,w89,w158,w169,w173,w188,w197],[w45,w89,w158,w169,w173,w188,w207],[w45,w89,w158,w170,w173,w188,w197],[w45,w89,w158,w171,w173,w188,w197],[w45,w89,w158,w172,w173,w188,w197],[w45,w89,w158,w172,w188,w197],[w45,w89,w158,w173,w177,w188],[w45,w89,w158,w173,w180,w188,w197],[w45,w89,w158,w173,w181,w188,w207],[w45,w89,w158,w173,0xffccffcc33003300,w188,w197],[w45,w89,w158,w173,w188,w197,w198],[w45,w89,w158,w173,w188,w197,w199],[w45,w89,w158,w173,w188,w197,w203],[w45,w89,w158,w173,w188,w197,0xffffffff22002200],[w45,w89,w158,w173,w188,w197,w204],[w45,w89,w158,w173,w188,w197,w210],[w45,w89,w158,w173,w188,w197,0xffffffff88888888],[w45,w89,w158,w173,w188,w197,0xffffffff88aa88aa],[w45,w89,w158,w173,w188,w197,w211],[w45,w89,w158,w173,w188,w197,0xffffffffbbaabbaa]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 737) (nx := stop_x_6) (decHints stop_P 2813 [0x3dfabab7b2e47b00,0xe0d33df07b01e781,0xdf7b1e40084f07b2,0xe77b9d1df7b3e1,0x7718f74000e3442e,0xe7b9fabab32e45e3,0x3f332e0963df0301,0x2f39e1df30e41e31,0x403303442e00e736,0x573dfda3df77bcf7,0xbbb9110337e1df11,0x1010339e1df112b2,0x12a3df1103c3df01,0x15e42b573df0e2b1,0xae1df01e376f300,0x3e30011e407d1df,0xd3dfa73df2b44101,0xd73dfb73df3e82b1,0xfdaf0e12b2b0e188,0xf8037733e2b2d1d,0x2e42b002b02b2b8f,0xf830cfe419e45e2b,0xdfbbbb2b1e430d0d,0xc93df02b01e7a73,0xe784f700111e42e,0x1e710e2b4e47f6f,0xdf01bbbb0e01441e,0x313f3004e60e02a3,0x41e02e3812b5e41e,0xe14edb0e2b1bb2b4,0x7735e2b1bf3e1df3,0xbf107e601837f803,0x3df2b02b1e0be1b3,0x3fe41442e01e2bb7,0x8f0f80e1df83cf80,0x2b117373031b0df0,0x42e00e2bc73df2b0,0xd82e1dfc3fee414,0x807edb081173738,0x831e87e48d1df82e,0xe2bc93df2b2b8078,0x2e2b003e2bd73df6,0x1dfdcdcdcfdc00e1,0xdc6d1dfdcccfdc4d,0xe1df31b0df83ae2b,0xdf31b0df3812f81,0xe1df7b1e4084f01b,0xdcf000e77bdaf7b3,0xe40e7442bf0e45e0,0xe01e71e02e765f77,0xdf9915e42b2b3e15,0x15e03c3df03e3da3,0x43e3001002e6000e,0xe09edb441e05e35e,0x8078831e87e4185,0x9e1df31e40e013f0,0x76f000e737e1df3,0xe40e72e42bf3e45e,0x1e71e02e78e1df77,0xfe2b1d3df6e2b8e0,0x9bc1f9b037731102,0x70891f803773be2b,0x1b0e100fe2b7e403,0x336f1019b7e00afe,0x81e00e76edb114e0,0x1440e0880019f0,0xe05e34e40e15e044,0xe14414e4880e12,0xe03edb19b881e12e,0xdf03771e816e485,0x40e0880880e01e88,0x17c2443df084e484,0x4f1df0100162df02,0x5f3e0100162df0e0,0xeb14b4b10e05bfa5,0xa1f1df0ea33e2ceb,0xa2e2c0eb0ea5f1df,0x4b1a25bf255f2e0a,0xeaebeb2ea3e2c14b,0xebeb0ea1e2ca45f1,0x2a6e62862df212e0,0x6e600ebeb6be302,0x72df012282df23e3,0x6e36602201e3be6f,0xa031e0492df031e4,0x3de45e386f034e1b,0xf2013fe47e34e47e,0xf2fa010011002b2d,0x2c8f91dffa2df800,0x5b2dfa94f2ea001e,0xe04e2c14b4b11ea,0x1a55e2c11a94f2ea,0x12e485f101100e10,0x3e61e0330aa300,0xf88112b3efb1e101,0x1011e6223e8e32d,0xe1db2df2c2df2b9b,0x2b113f70df5514b2,0x6e61e4b112b5e12b,0xb4b104bc02df01e3,0xb63350f6614b14,0x14b14b0012df04b8,0xe4bdb2df13c2df4e,0xb1e33e604b512df0,0x3c2df2e64b4b114,0x14b04b812df004b8,0xc2df0e288021014b,0xe11e28224ba224b3,0x4efb3c2df12c2df4,0x1121502df224b2e3,0x4b0e19b4e4b1e622,0xb111e6221121e10e,0xe4b0088011e4b224,0x9e602e15e23efb50,0xe100334e2c0e15ea,0x2402df224efb0e02,0xefb9b4e10a0e65e3,0x21227e32202df226,0x2d2df1cfff1df3e6,0xf10d2df4e11e22e1,0x2302df224efb2d2d,0xf002df3e621222e3,0x730e56efb54e4b90,0x1005edb1e2022337,0x2201e39e600660e,0x2e300660e1003e6,0xfa0e6be300ea5e6a,0xe02e30e40e101d5,0x20220446ea2204e6,0xe30be60e40e1010,0xe2022a0220441e0,0x22102e121e1220e1,0x216fe607e13e20e6,0x1100003df2e09e,0xb4b1a402df1e0aa1,0xe2c4b4b5ea3e2c14,0x61e200e104e11ea3,0xb66e34b22202df1e,0x4b102df1e4b9b4e4,0x33773011a1efb24b,0x200e104e11efb022,0x4b6602201e35e61e,0xedb4ea2e85efb06e,0xdf0202203edb4ea6,0x5f02e102214b1403,0x1e1a32df03e31e47,0xe4330aa37e41e100,0x3e12e41003e11e37,0xb9b2b0afe41e1be4,0x100023df2b10e2b9,0x2e3522df14b14b10,0xb12e08e1b8e102e1,0x42df0011441e09e1,0x2df0500ea22a3a16,0x221029b2b2e08dd0,0x2a3a4b114b713df,0x4b95f81f0bf1df22,0x2df11001e36e654b,0xdf31e65e1742df73,0x22a0e372f72f3a02,0xdf802df1e33e694f,0xb21f303df7b00d02,0x33df0a02df05e1b7,0x3842df0522df2e0e,0x450f3b02df302bf0,0x3e7602df76e4332e,0x14e4b20e12b111e0,0xe63b02df110efb0e,0xe00e1560f501e33,0x6e303fe44e14e011,0x1fe411e03e100e1,0x14e0d02df01e83e3,0xe453e00ea4404b55,0x12e75f5e15075535,0x2e4ce1832df1003e,0xd02df00e3e02df3,0x6e1ba05e37e6ecf,0x7e05e1b6e0e02df0,0x2e7702df7443e03,0xf07e1b0e83b3b85e,0x14b2e0343df0f02d,0x1e11e45ea0e55e4,0xea3e65eace62211e,0x2e1ae2c6ea1afe65,0x12e0643df0118e1b,0x115e40e30ce685f0,0x2b3efb1126f0e12b,0xc43df12d43df23e3,0xb3e185f4b11b43df,0x2021e602206e33ef,0xdf22014b2943df10,0x2e2c2e14b4b8f1,0xa7e6942dfa1102e3,0x20e1aa63e3255f22,0x2efb0e14b4b0e100,0xe022eb4b661a45fa,0xebaeb0e2c4b4baa2,0x5b0112df00223e2c,0x400212df014b005b,0xeb440e01e70a111e,0x5b5b03312e40e1eb,0x6e34b2204e6a00e1,0xdf07e1b0e80b0b84,0xdf04b1e05b5b0312,0x1e700e55e4101a42,0x1002a00200774e4,0x23b9c0121a002201,0xafafb42df653df20,0x1a0e010010020e02,0x107c20101802df2,0x2df0103b3b295f1,0x2df0010102012dfc,0x1a3e122312df2ad0,0xb14b2e60e02e102e,0xf1e61f1dfa663e34,0xe162e34beb4b612d,0x14bb43df4b1eb120,0x6f1df4b4b00e4b1e,0x14b2c43df1e37e6,0xbd51df4b07f1df22,0x6c42dfa3e3006e64,0xa2e61e3255f22a9e,0xb2e10020e11e300a,0x6a45fa2efb0e14b4,0x1e3eb4b4b712df4e,0xe2c4b14b1aa3e022,0x2e15ea5e2cebaeb2,0xdf233fb713df1efb,0xefb1e1a4b0e12d63,0x12df0e69e34b2204,0x81a1df403df8b3f9,0x12df02abab23e40e,0x2df04b2e0e63df0a,0x37700e55e4101d4,0x15500dd0df57e410,0xdf1e315fe61b1b7e,0x2b5e11e38fbf8ab0,0x1e10e81e12b6612b,0xe619bf1188c32df8,0xdf1e33e602201e33,0x2df0afe18a1f8c12,0x1e60e1d32dfae1c3,0x7e68a3f8b12df1e3,0xe65e2c3e10de11e3,0xe10de11e300fe2c9,0xe300fe2c9e65e2c3,0xdf1e12b12b2b5e11,0x442dfbb2e185f142,0x2df33e61342df1e1,0x33e602200e3aa302,0xf98f222dff12df1e,0x8bfae1a5f0afe193,0xe3322df331e60e1,0xb6f32f122dfd12df,0x6e12b111e33e61e3,0xb4b3e600e1002b2b,0x38e6014b2e34b114,0xe106e11e602201e,0x4e2c2e34b14b2e60,0x4b266e34b22e12df,0x2f12df0210b42df1,0x22df2a222dfbbbb0,0xe65e2c3e10ee1227,0xe106e11e300fe2c9,0xb4b3e34b14b2e600,0x4b22e12df1e60114,0xea2201c2fa0e69e3,0xcff1df24b2211e00,0xa227f28f8e24e2,0x2c00220101912df2,0xb2210ea23e02e22e,0xea3e2116e24e2c24,0x10ea033df2802df0,0x2922df002df24b22,0x222e19e2c61df262,0x295f02219e201fe6,0x41b4b20221712df2,0xe01e19e2fd0df242,0xfe6de201fe600112,0x215fe6007e19e024,0xe0222e4b100e4b9e,0xdf2120e19e23e2c1,0xefb10e4b0e121d43,0xe29e6a0112e07e26,0xe200fe626e124e1a,0x220020220020000f,0xfe208fe6219e24e4,0xfe208fe62100,0x2c02df00fe208fe6,0x4fedb0221812df2,0xe19e202fe6003e2,0x62219e2cefb3e122,0xe211220e19e201fe,0x261efb032df7efb0,0x11a21e35e]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w45,w89,w158,w173,w188,w197,w213],[w45,w89,w158,w173,w188,w198],[w45,w89,w158,w173,w188,w203],[w45,w89,w158,w173,w188,0xffffffff22002200],[w45,w89,w158,w173,w188,w204],[w45,w89,w158,w173,w188,w207,w212],[w45,w89,w158,w173,w188,w207,0xffffffffbbaabbaa],[w45,w89,w158,w173,w188,w207,w217],[w45,w95,w117,w158,w173,w188,w197],[w45,w95,w158,w173,w188,w197],[w45,w102,w140,w158,w173,w188,w197],[w45,w102,w140,w158,w188,w197],[w45,w117,w122,w150,w158,w173,w188],[w45,w117,w140,w158,w173,w188,w197],[w45,w117,w146,w158,w173,w188,w197],[w45,w117,w150,w158,w173,w188,w197],[w45,w122,w150,w158,w173,w188],[w45,w140,w158,w173,w188,w197],[w45,w146,w158,w173,w188,w197],[w45,w149,w158,w173,w181,w188,w197],[w45,w149,w158,w173,w188,w197,w212],[w45,w150,w158,w173,w188,w197],[0x3300330033223322,w89,w158,w173,w188,w197],[0x3300330077007700,w89,w117,w158,w173,w188,w197],[w46,w68,w89,w117,w158,w173,w188,w197],[w46,w78,w89,w117,w158,w173,w188,w197],[w46,w81,w89,w117,w158,w173,w188,w197],[w46,w89,w98,w117,w158,w173,w188,w197],[w46,w89,w102,w158,w173,w188,w197],[w46,w89,w102,w158,w188,w197],[w46,w89,w117,w149,w158,w173,w188,w197],[w46,w89,w117,w158,w173,w181,w188,w197],[w46,w89,w117,w158,w173,w184,w188,w197],[w46,w89,w117,w158,w173,w188,w212],[w46,w89,w117,w158,w173,w188,w217],[w47,w89,w117,w158,w173,w188,w197],[0x3311331133003300,w89,w158,w173,w188,w197],[0x3322332233003300,w89,w158,w173,w188,w197],[w48,w89,w102,w158,w173,w188,w197],[w48,w89,w110,w158,w173,w188,w197],[w48,w89,w112,w158,w173,w188,w197],[w48,w89,w117,w158,w167,w173,w188,w197],[w48,w89,w117,w158,w173,w179,w188,w197],[w48,w89,w119,w158,w173,w181,w188],[w48,w89,w119,w158,w173,w188],[w48,w89,w119,w158,w173,w188,w197],[w48,w89,w158,w167,w173,w188,w197],[w48,w89,w158,w173,w179,w188,w197],[w48,w89,w158,w173,w181,w188,w208],[w48,w89,w158,w173,w188,w197,w208],[w48,w89,w158,w173,w188,w208],[w49,w89,w117,w158,w173,w188,w197],[w51,w68,w89,w102,w158,w173,w188,w197],[w51,w89,w102,w158,w173,w181,w188,w197],[w52,w89,w102,w158,w173,w188,w197],[w52,w89,w102,w158,w173,w188,w197,w212],[w52,w89,w117,w158,w167,w173,w188,w212],[w52,w89,w117,w158,w171,w173,w188,w197],[w53,w68,w89,w158,w173,w188,w197],[w53,w73,w89,w158,w173,w188,w197],[w53,w89,w102,w158,w173,w188,w197],[w53,w89,w112,w117,w158,w173,w188,w217],[w53,w89,w112,w158,w173,w188],[w53,w89,w112,w158,w173,w188,w217],[w53,w89,w116,w158,w173,w188,w197],[w53,w89,w158,w173,w188,w207],[0x3333333333223322,w89,w158,w173,w188,w197],[0x33333333cccccccc,w89,w117,w158,w173,w188],[w54,w89,w117,w158,w173,w188,w217],[w55,w89,w102,w158,w173,w188,w197],[w55,w89,w158,w173,w188,w197],[w56,w89,w102,w158,w173,w188,w197],[w56,w89,w117,w158,w173,w188,w197],[w56,w89,w117,w158,w188,w197],[w56,w89,w158,w173,w188,w197],[w57,w68,w89,w102,w117,w158,w173,w197],[w57,w68,w89,w102,w158,w173,w197],[w57,w81,w89,w102,w158,w173,w197],[w57,w89,w102,w117,w158,w173,w181,w197],[w57,w89,w102,w140,w158,w173,w197],[w57,w89,w102,w149,w158,w173,w197],[w57,w89,w102,w158,w173,w181,w197],[w57,w89,w102,w158,w173,w184,w197],[w57,w89,w102,w158,w173,w197,w212],[w57,w89,w102,w158,w173,w197,w217],[w57,w89,w117,w140,w158,w173,w197],[w57,w102,w140,w158,w173,w197],[w57,w117,w140,w158,w173,w197],[w58,w68,w89,w102,w158,w173,w188,w197],[w58,w81,w89,w102,w158,w173,w188,w197],[w58,w89,w102,w158,w173,w181,w188,w197],[w62,w89,w102,w158,w173,w188,w197],[w62,w89,w102,w158,w173,w188,w197,w212],[w62,w89,w117,w158,w173,w188,w197],[w62,w89,w117,w158,w173,w188,w197,w212],[w63,w89,w102,w158,w173,w188,w197],[w63,w89,w117,w158,w173,w188,w197],[w63,w89,w158,w173,w188,w197],[w65,w75,w89,w158,w173,w188,w197],[0x4400440055005500,w89,w108,w117,w158,w173,w188,w197],[0x5500550011001100,w89,w117,w158,w169,w173,w188,w197],[w68,0x55005500ffaaffaa,w117,w158,w173,w188,w197],[w68,w74,w117,w158,w173,w188,w197],[w68,w89,w101,w102,w158,w173,w188,w197],[w68,w89,w102,w112,w158,w173,w188,w197],[w68,w89,w102,w117,w158,w173,w194,w197],[w68,w89,w102,w158,w167,w173,w188,w197],[w68,w89,w102,w158,w173,w188,w197,w213],[w68,w89,w102,w158,w173,w188,w197,w214],[w68,w89,w102,w158,w173,w194,w197],[w68,w89,w104,w117,w158,w173,w188,w197],[w68,w89,w104,w158,w173,w188,w197],[w68,w89,w108,w117,w158,w173,w188,w197],[w68,w89,w112,w117,w158,w173,w188,w217],[w68,w89,w114,w117,w158,w173,w188,w197],[w68,w89,w116,w117,w158,w173,w188,w197],[w68,w89,w116,w158,w173,w188,w197],[w68,w89,w117,w122,w158,w173,w188],[w68,w89,w117,w158,w169,w173,w188,w197],[w68,w89,w117,w158,w172,w173,w188,w197],[w68,w89,w117,w158,w173,w188,w207],[w68,w89,w126,w158,w173,w188,w197],[w68,w102,w117,w140,w158,w173,w188,w197],[w68,w102,w117,w158,w173,w188,w197,w212],[w68,w102,w140,w158,w173,w188,w197],[w68,w102,w158,w173,w188,w197,w212],[w68,w112,w117,w158,w173,w188,w212],[w68,w117,w158,w167,w173,w188,w212],[w68,w117,w158,w173,w188,w197,w198],[w68,w117,w158,w173,w188,w198],[0x55005500ddccddcc,w89,w117,w158,w173,w188,w197],[w69,w89,w102,w158,w173,w188,w197],[w70,w89,w102,w158,w173,w188,w197],[w71,w89,w117,w158,w169,w173,w188],[w71,w89,w117,w158,w173,w188,w207],[w72,w89,w117,w158,w173,w188,w207],[w73,w89,w102,w117,w158,w173,w188,w197],[w73,w89,w102,w158,w173,w188,w197],[w73,w89,w112,w117,w158,w173,w188],[w73,w89,w112,w117,w158,w173,w188,w217],[w73,w89,w116,w117,w158,w173,w188,w197],[w73,w89,w116,w158,w173,w188,w197],[w73,w89,w117,w158,w167,w173,w188],[w74,w117,w158,w173,w188,w197],[0x55ff55ff00aa00aa,w117,w158,w173,w188,w197,w212],[0x55ff55ff55005500,w89,w117,w158,w173,w188,w197],[0x6666666666666666,w117,w158,w173,w188,w197],[0x7700770033003300,w89,w117,w158,w173,w188,w197],[w75,w89,w102,w158,w173,w188,w197],[w75,w89,w102,w158,w188,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 737) (nx := stop_x_6) (decHints stop_P 2664 [0xe4221e0221e020e0,0xfe12b9e17e205e28,0xdf7e19e204fe6501,0xe19e2be608fe1533,0x2b7e19e216fe62b7,0xe12120e19e216fe6,0x8efb0e122d63df22,0xd63df212125e19e2,0xfb132df6efb0e122,0xf1172f21e35e261e,0x3df2a12dfaa2d02d,0xaf22a22df4b221e6,0xe21eca0df2c22df4,0x73df04b2ea08efbb,0x5ea0e5005efb2e02,0xe05efb52e40d0f00,0x6edb0ea532df3ea0,0x2b0e207e5de2c4ea,0xdf05e1b373df9b9b,0xe4112e0d93df0732,0xe0786f0e7842df73,0xe07e1b114b632df0,0xf01e36efb85f85f2,0xe406fe1b12e0832d,0x6efbec3df00e100f,0xfb0044f00aa02e30,0xdf4402e30011005e,0xdf03e308efb444f1,0x11005efb2e04c3,0xe308efb3e61e0101,0x5efb2e0bc3df03,0x8efb441e01010011,0xefb2e0ec3df03e30,0xf00aa01e30011005,0x42dfad2f02e60044,0x8e2c4e30e05efbac,0x4b932df5e2c5f1df,0xea37e2c0ea34b99f,0x44b6a3df0e4b2b10,0x2df642df1e32e1b4,0x2df1efba32df0374,0xb037730e1fba5f14,0x3773de85f4ba2f4,0x5efb0370bbf3fbb,0x2c0ea942dfa2e30e,0xea4bf8f4bf32df1e,0x4b1bb2e19eabe2c5,0x442dfbb0e4b7a3df,0xf4b5e685f4b1bbbb,0xf4b4b2e102e1e51d,0xa0e100e4b8bf342d,0x1bbbb9db42df3e6a,0x42dfa2e30e05efb1,0xf4b042df1e2c0eac,0x5eade2c115ea4b33,0x216fe60ae12ea2cf,0xe04b08e1b16e4b9e,0xe40e204b0e02efb2,0xf0262df0e1901191,0x11caf19052df152d,0x52df0f52df0562df,0xdf1b70e193b3b013,0xdf452df552df0362,0xbf42df04b4b19ab1,0xa0019b9b1652df0e,0xdf3e0ebeb08e1b11,0x52df35f852df452,0xb01e79e4a00752df,0xf8b1df1e0a52df0e,0xbe1b352dfc8f652d,0x5e1b6e0a52df00,0x119be401fe0952df,0x2df1553df11bb1df,0x4b1981dfd52df076,0xf42df0852df1fc4b,0x19b1df0a0e01ebeb,0x11edc045f221aaf1,0xdf762df11b52dfeb,0xe0152df552dfdb1,0x1c45f0952df752df,0x1dfebebe52dfaa1e,0xdfeb4e1cebeb22f8,0xc1eeba52dfeb0252,0x5e60e01e11ea1e1,0xeb44000e100be31e,0xe19e216fe60ce1eb,0xe622e19e216fe60a,0x12633df23e30e54,0x2df39e69c62df110,0xe3c90dfc90df3a6,0xfb2e1011663b223b,0x2743df23e30e2b3e,0x32efb2e10e911001,0xb100210efb223b5e,0x223b7e693b0e10e5,0x20ebeb63e32f42df,0xb0202201213b0202,0x3b04b1eb121e1213,0xdf3e13e3aeac110e,0x1d62df3e106e1b63,0xe42dfebeb3b1e6ce,0x21100211e37e61e3,0x3b9e693b1e1b63df,0x3b2e63e32f42df22,0x3b2211e3eb6afeb,0x3b221008e2beac20,0xdf2120e18e2beac2,0x25e62e0b0e121743,0xb1b63df21e1215e,0x3dfae100fe27e66e,0xbe6de1b63df3e163,0x3b102e3b03b3b9e2,0xb08e3b1101eac011,0x2df0e3b072df4cf3,0xbacac3b3b8f1df17,0xf2202b9b9b880ebe,0x3df2212e44e1c03d,0x901002b2b02e32a0,0x4400330e01440e0,0x123b02001e290020,0xb4e10e2443df2010,0x2213e0b02e36efb2,0x830e56efb54e4b66,0x13edb0e21e0b330b,0x11e075f03e38e42e,0x30aa3009e6272df0,0x5e2c3e1010225e43,0xfe2c9e65e2c4e1,0x5b1aa00ebeb221e3,0xe2c5baeb0e2c4b5b,0x5e40e80b0b80ea35,0xf00b0e01e5b02772,0xaa00e53e4101372d,0x175fae1557e41003,0xae19e20cfe65b3e,0xfe60afe49e216fe6,0xf5b3e1c1e5b1e30c,0x572df5b0ebeb472d,0x622e10111e1c5b5b,0x12733df23e30e54e,0xe1b72dfa72df1100,0x72df3872df33e655,0x672df22772df1e39,0x4fe6501fe10ce166,0xbe1b0e19b9b19e20,0x1482df0082df2e0,0x82df70011e4003bf,0x1440e07d72df0e73,0x9e62e0de1b7e51e,0xe01e37e42e300110,0xcfe69e41e39e61,0x1b18a1dfe72df11e,0x2037730e00e11b44,0x31e50221e36edb02,0x9e22e452f74182df,0x3882df03300e303b,0xa0df70f6d1e70f0e,0x7a0df33f82df0227,0x1df782df0220331e,0x1b3372e30e23231d,0x2df0e31e0df37b33,0x22070f31b4430309,0x32c82df233b82df0,0xdf3b43fa82df3322,0xe30bf892df3a92,0x40e0f6f03be1b303,0xfb7f792dfb82df1e,0x2df1e40e32e4782d,0xf2e37e1b1e032209,0xdf1e40e30e03892d,0xdf2ab21e0323092,0xdf231bf792df2eb8,0x80df2e3270f22c82,0xf303e37e1b3e21eb,0x3e244027e4d72d,0x2df25e031e030022,0x3e24405e24e458,0x20982df2232a82df,0xb3e25e4682df20e0,0xdf32e43309f33ce1,0x3036e03882df3a92,0xf05fe1b1e01e31e4,0x2df5e1b86f3e1bf6,0x4e91dfb7f792df69,0xf6e1b09f0bfe1bde,0xa92df992df5e1b86,0xf02b9b9b880de433,0xb71519e2df10503d,0x3df22059fb92df1,0x51df0672dfb92dfb,0x3df2211e4224e0f,0x2b2b0aa2df03772a,0xa2df00ca2df09b00,0xbf1df440e06a2df8,0x5cf6e4582df20e4,0x4225e01e209b0020,0xba2df0377312215e,0xf00da2df09b00110,0xdf440e07a2df9a2d,0x10e06cf6e424bf1,0x42219b9b10e209b0,0x75f01b2df037737e,0x86b2df03b2df1e0,0x52e45ea2df08d1df,0xa00682df200ea00,0x51991553e4004f0e,0x11a2b2df2ea5e47e,0xa0e53e484b2df0e0,0x2df852e4030f005e,0xf3ea005e2c808f0b,0x2c4ea6edb0ea5b2d,0xe2b00e10e207e5de,0x19111e43e1000e10,0x4b0e202af2df119b,0xedb3e23e14bbb2df,0x2939834edb119111,0xf09b2b01edb23e82,0xdf4c2df2b9b0703d,0x3df09b8070f6d052,0x2df56c2df2b9b001,0x1f913df033b9f005,0xcb2df50f362f3b02,0x2202201e2880220,0x21f813df0abab011,0x1e6d7b7b1b441b0,0xdf8c2df010f933df,0xac2dfab7bab7b9d1,0x70f70ff70df50f1d,0x6d6dfb2df6deb2df,0x3b802203b800180,0x11edb0e28e3b3edb,0x9104b4b7c12b192e,0xb800180dc2df05b0,0x23edb00b80221900,0xedb222e81e0b0277,0x2e3b2e35eac4e4b1,0x1009661db2df3b11,0xe22e11c2df10e202,0x14e0b2e38efb12b0,0xfb660b0b12c2df22,0x1552213e3b02e38e,0x73df011da3df0661,0xb4b882df3b1009be,0x23b23b09bf73df16,0x526c2df4b7a2df2,0x9b9b1d3dfa73df8,0x2b2b1b441b02e9b0,0xb09b693df01b771b,0x82df8c2df4b4b2b2,0xdfec0df0e20e9b7,0x80e29b9bc73dfec,0xf2ac2df4b4b00550,0xb0df26a2df224c2d,0xb3df3b82253e20ec,0x2200e4b01e13b3b2,0x2dfacac152df0eac,0xb3b3df4beb2efb6c,0xac0e23b0050e23e3,0xdf223e0b1e14e22e,0x10b9e23e6b122bc2,0xe0b30b83113edb1e,0x3cc2df1e33e51e61,0x111e0b09e2be6b12,0x20e8011037736edb,0x7735e42e2b12edb2,0x13e411e02b113e03,0x2101e36edb9b101,0x633fc2df111e219b,0xe0110220e012020,0x228efb002e2c1e0a,0xb07e2c04e32003df,0x222e32bf2df228ef,0xe0b110d2df0e0b1,0x1009800b1d2df1e6,0xb3b2a0df3b589001,0xb8022f5f4d2df4b0,0x20377388004edb09,0xdf4b4b2252e89b02,0x20f3d2df982df5d2,0xe3b00111e3b3edb,0xf252df0eac0b0beb,0xf472df4b0efb4d2d,0x900b8011804b6d2d,0x80220b6d2df0b4b8,0x81e0b027726edb0b,0xedb0b6d2df55220e,0xb0b3edb83f3b7e23,0xab836edb119b2df0,0x33e51e68229d2df3,0xe2be6b123ad2df1e,0x22fc222e6b0e0119,0xdb1104e53e21e6b1,0xb2d3b550e26e3b6e,0x4b5e01e320fe63ed,0xb000e14b08e1b16e,0x2e2b1442ea0e02ef,0x10e02b1e07e1b1e1,0xe2b1e09e1b112e2b,0x6fe4be2bbe48e1b4,0x0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[0x7733773355005500,w89,w117,w158,w173,w188,w197],[w76,w89,w117,w158,w173,w188,w197],[0x7777777777007700,w89,w117,w158,w173,w188,w197],[0x88888888ff88ff88,w89,w117,w158,w173,w188,w197],[0xaa00aa0022002200,w89,w117,w158,w169,w173,w188,w197],[w81,w89,w101,w102,w158,w173,w188,w197],[w81,w89,w102,w112,w158,w173,w188,w197],[w81,w89,w102,w117,w158,w173,w194,w197],[w81,w89,w102,w117,w158,w188,w197,w217],[w81,w89,w102,w158,w167,w173,w188,w197],[w81,w89,w102,w158,w173,w188,w197,w213],[w81,w89,w102,w158,w173,w194,w197],[w81,w89,w102,w158,w188,w197,w217],[w81,w89,w104,w117,w158,w173,w188,w197],[w81,w89,w104,w158,w173,w188,w197],[w81,w89,w112,w117,w158,w173,w188,w217],[w81,w89,w114,w117,w158,w173,w188,w197],[w81,w89,w116,w117,w158,w173,w188,w197],[w81,w89,w116,w158,w173,w188,w197],[w81,w89,w117,w158,w169,w173,w188,w197],[w81,w89,w117,w158,w173,w188,w197,w199],[w81,w89,w117,w158,w173,w188,w197,w213],[w81,w92,w117,w158,w173,w188,w197],[w81,w95,w117,w158,w173,w188,w197],[w81,w102,w117,w140,w158,w173,w188,w197],[w81,w102,w117,w158,w173,w188,w197,w212],[w81,w102,w117,w158,w181,w188,w197],[w81,w102,w140,w158,w173,w188,w197],[w81,w102,w158,w173,w188,w197,w212],[w81,w102,w158,w181,w188,w197],[w81,w112,w117,w158,w173,w181,w188,w197],[w81,w112,w117,w158,w173,w188,w212],[w81,w115,w117,w158,w173,w188,w197,w212],[w81,w117,w140,w158,w173,w188,w197],[w81,w117,w146,w158,w173,w188,w197],[w81,w117,w158,w167,w173,w188,w212],[w81,w117,w158,w173,w180,w188,w197],[w82,w102,w158,w173,w188,w197],[w83,w89,w117,w158,w173,w188,w197],[w84,w89,w117,w158,w173,w188,w197],[w85,w89,w102,w158,w173,w188,w197],[w85,w89,w102,w158,w188,w197],[w85,w89,w117,0xeecceeccffccffcc,w158,w173,w188,w197],[w85,w89,w117,w158,w173,w184,w188,w197],[0xaa88aa88ffccffcc,w89,w117,w158,w173,w188,w197],[w87,w89,w114,w117,w158,w173,w188,w197],[0xaaaaaaaa22222222,w89,w117,w158,w169,w173,w188,w197],[0xaaaaaaaa22aa22aa,w102,w158,w173,w188,w197],[w88,w89,w112,w117,w158,w173,w188,w217],[w88,w89,w116,w117,w158,w173,w188,w197],[w88,w89,w116,w158,w173,w188,w197],[w89,w90,w102,w158,w173,w188,w197],[w89,w91,w102,w158,w173,w188,w197],[w89,w91,w117,w158,w169,w173,w188,w197],[w89,w91,w117,w158,w173,w175,w188,w197],[w89,w92,w102,w117,w158,w173,w188,w197],[w89,w92,w102,w158,w173,w188,w197],[w89,w92,w114,w117,w158,w173,w188,w197],[w89,0xaaccaaccaaccaacc,w117,w158,w173,w188,w197],[w89,w94,w102,w158,w173,w188,w197],[w89,0xaaffaaffaa00aa00,w117,w158,w173,w188,w197],[w89,w95,w102,w158,w173,w188,w197],[w89,w96,w102,w158,w173,w188,w197],[w89,w96,w102,w158,w188,w197],[w89,w96,w117,w158,w173,w188,w197,w217],[w89,w97,w102,w158,w173,w188,w197],[w89,0xbbbbbbbbaaaaaaaa,w102,w158,w173,w188,w197],[w89,w99,w102,w158,w173,w188,w197],[w89,w101,w102,w158,w173,w181,w188,w197],[w89,w101,w102,w158,w173,w188,w212],[w89,w101,w102,w158,w173,w188,w217],[w89,0xcc00cc0088008800,w117,w158,w171,w173,w188,w197],[w89,w102,w107,w158,w173,w188,w197],[w89,w102,w108,w158,w173,w188,w197],[w89,w102,w111,w117,w158,w173,w188,w197],[w89,w102,w111,w158,w173,w188,w197],[w89,w102,w112,w158,w173,w181,w188,w197],[w89,w102,w112,w158,w173,w188,w212],[w89,w102,w112,w158,w173,w188,w217],[w89,w102,w117,w129,w158,w173,w188,w197],[w89,w102,w117,w138,w158,w173,w188,w197],[w89,w102,w117,w154,w173,w197],[w89,w102,w117,w158,w170,w173,w188,w197],[w89,w102,w117,w158,w171,w173,w188,w197],[w89,w102,w117,w158,w173,w181,w194,w197],[w89,w102,w117,w158,w173,w188,w197,w198],[w89,w102,w117,w158,w173,w188,w197,w210],[w89,w102,w117,w158,w173,w188,w197,w211],[w89,w102,w117,w158,w173,w188,w198],[w89,w102,w117,w158,w173,w188,w204],[w89,w102,w117,w158,w173,w188,w205],[w89,w102,w117,w158,w173,w188,w207],[w89,w102,0xcccccccceeeeeeee,w158,w173,w188,w197],[w89,w102,w118,w158,w173,w188,w197],[w89,w102,w121,w158,w173,w188,w197],[w89,w102,w122,w158,w173,w188],[w89,w102,w129,w158,w173,w188,w197],[w89,w102,0xdd55dd5500000000,w158,w173,w188],[w89,w102,w131,w158,w173,w188,w197],[w89,w102,w132,w158,w173,w188],[w89,w102,w138,w140,w158,w173,w188,w197],[w89,w102,w138,w149,w158,w173,w188,w197],[w89,w102,w138,w158,w173,w188,w197],[w89,w102,0xee22ee22ee22ee22,w158,w173,w188,w197],[w89,w102,w139,w158,w173,w188,w197],[w89,w102,w140,w158,w173,w184,w188,w197],[w89,w102,w140,w158,w173,w188,w197,w217],[w89,w102,w140,w158,w173,w194,w197],[w89,w102,w142,w158,w173,w188,w197],[w89,w102,w146,w158,w173,w188,w197],[w89,w102,w149,w158,w173,w188,w197,w217],[w89,w102,w149,w158,w173,w194,w197],[w89,w102,w154,w158,w173,w197],[w89,w102,w154,w173,w197],[w89,w102,w157,w173,w188,w197],[w89,w102,w158,w167,w173,w188,w212],[w89,w102,w158,w169,w173,w188,w197],[w89,w102,w158,w169,w188,w197],[w89,w102,w158,w170,w173,w188,w197],[w89,w102,w158,w171,w173,w188,w197],[w89,w102,w158,w173,w177,w188],[w89,w102,w158,w173,w180,w188,w197],[w89,w102,w158,w173,w181,w194,w197],[w89,w102,w158,w173,w184,w194,w197],[w89,w102,w158,w173,w188,w197,w198],[w89,w102,w158,w173,w188,w197,w204],[w89,w102,w158,w173,w188,w197,w205],[w89,w102,w158,w173,w188,w197,w207],[w89,w102,w158,w173,w188,w197,w210],[w89,w102,w158,w173,w188,w197,w211],[w89,w102,w158,w173,w188,w197,w216],[w89,w102,w158,w173,w188,w197,0xffffffffeeeeeeee],[w89,w102,w158,w173,w188,w198],[w89,w102,w158,w173,w188,w204],[w89,w102,w158,w173,w188,w205],[w89,w102,w158,w173,w188,w207],[w89,w102,w158,w173,w194,w197,w212],[w89,w102,w158,w173,w194,w197,w217],[w89,w102,w158,w178,w188,w197],[w89,w103,w158,w173,w188,w197],[w89,w103,w158,w173,w188,w197,w212],[w89,0xcc00cc00cc88cc88,w158,w173,w188,w197],[w89,w104,0xeeaaeeaaeeeeeeee,w158,w173,w188,w197],[w89,w104,w149,w158,w173,w188,w197],[w89,w105,w117,w158,w173,w188,w197],[w89,w105,w117,w158,w173,w188,w197,w212],[w89,w106,w117,w158,w173,w188,w197],[w89,w107,w117,w158,w173,w188,w197],[w89,w108,w117,0xeeaaeeaaffaaffaa,w158,w173,w188,w197],[w89,w108,w117,w158,w173,w181,w188,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 737) (nx := stop_x_6) (decHints stop_P 2816 [0x1e16611887e3bde6,0x13e4ce31e05e60e0,0x16e4b69f4e4a0e01,0x43edb0e0337736e4,0x337731e09efb84e,0xe202270b0b0efb3e,0x1a13df01cd2df10,0xf1fe2df0803df1b7,0x1f452dfae2dfbe2d,0x701123df0dd2df36,0xdf12f2df0113df1b,0xf452df55ce2dfde2,0xb223df003cd0ed2d,0xee2df37f2df1b707,0x3c0df580bfd2df33,0xdf02201e0fed2df,0x2202755c1e20227b,0x3df0e7b15b4f0e20,0x2e61f6d2e7b07bb1,0xf07ba33df01b1b7b,0xb4f2dfab7b7b0f2d,0xf7b1e37b3f2df7ba,0x2df61f61f0e2df61,0x8801e8abf2242f3e,0xe2df81e52281f2df,0xdfc0fdd2dfa82df3,0x63df055c1edb8ea2,0xe81b708143df0014,0x80e75edb08043df0,0xb11221e80224c4c2,0xd2dfeb3b4ca7c0ed,0x2df05b1b7014b01e,0x453df001663df05f,0x8353df0e8191b708,0x2201b280e75edb0,0xdbdb11222e86f2df,0xe2df10e202279001,0x2202720220022712,0xe2cbcb1e4b225220,0x8e2df7e2df6e2df3,0xb0e81ecb102dfd6f,0xc4c280ea5edb04b4,0xf1f7c55111e80224,0xd83df001900b4edb,0x90e37f2df11b702b,0x7c36e0df2be93df1,0x4f2ce2df19a2df22,0x150e2b4e19bbf157,0x51e63ee2df1e6221,0x566123de2df1e31e,0x2b02b2b138f01b8f,0x72b2b9b2e2bab2df,0x2b793df01b1b2b0e,0x2bb82df0f2df1e10,0x3f1f2df2b2b2211e,0x2b02e2b22b2bcbf2,0x22ae2df23f2df112,0x63f1e20e2b28a2df,0x6e2bdbf2b11e2522,0x4f2dfab30e1be2b5,0xf22be2dfc82df3ab,0x2547f5e5be2bb92d,0xdf2ad2df15c3df1e,0x3e17c1ebde2df072,0x2df7c6622fc0e14b,0xbeb661ce2df17c55,0x9112b2e12110e4be,0xb01b317731192e6,0xe166220e10e2b00b,0xc4c317731192e692,0x61e212f2df00b0b4,0xc3b3b01e9c6c3df6,0xe21e82f0e27c20e9,0xe200e9c29c1e4b5,0x40e1de2b7e42e82f,0x221e913e05e506fe,0x2df3991b441b0110,0x220e3bd2df0e7cf,0x202df8f2df299299,0x390099e673f9f2df,0x9b1661ff2df1e25e,0x5c2e0337737e419b,0xdf5e4a0e09b5c9b,0xb0dfe90dfe90df0b,0xf7e45c9b9b5c1e00,0xdfe90dfe90df0b0d,0xdfe90df5cbe40b0,0xa3e01010fe49be9,0x4412e05e31e09e6,0x2110b05b0b0b010b,0x7e41010e2020e0b2,0xafe1b0e100fe2b,0x80b0010b015b4b5e,0x76edb080b0e810b0,0xdbdb11220e83e0b7,0x41e79b225e2df7e4,0xe01e79b228f2df9e,0x5e41e21e044004b2,0x12e01e79b228f2df,0xaf2df92210e24400,0x2212df2df9110102,0x2dff7f9bcb913b3b,0xdf3b0011001106e,0xf9bdd1df9b224b1a,0xb020e9b8e2df7e2d,0x5c2009b9b441b019,0xf4b4b0223377305c,0xdf7c0dfd82df103d,0xdf00cb115bcb97c0,0x39e61e21e105b8c1,0x1e21e01edb02201e,0x12e00e70e8115e4,0x6edb0110226e5440,0x3edb0b7c552e0b77,0x819e42abab2e87e4,0x2e156e452e03771e,0x9e1b12e08e1b8e10,0x9e6be49e1b3e11e0,0x9b9b1e10e0206fe4,0x4e600e1209b9b2e1,0x3df110222e30112,0x2217e49b11e06333,0x1e0440011e02e39b,0x39b2217e49b9e2df,0x341df6e44b2e0377,0xdf852dfbe2df2b9b,0xebeb772df2abc72,0xc2dfae2df002b010,0x952df752df442e04,0xb441e0a47b2df0e4,0xfebebdd2df1e0ebe,0xa52dfeb440e03d2d,0xa0e0a08b2dfeb0e0,0x2090df4b19c91e4a,0xf2b2e00e2b01000e,0x2b5e40e1002b5c2d,0xb100441e0377310e,0xe437737e44e19b19,0xf22b2b473df014b5,0xdf2b11001103a43d,0x73df3e2b6a3df373,0x111e2b0e52e2b103,0xfabe43dfabe03df3,0x2903df592df3e82d,0x7730e14e2bd92df2,0xb441df52b2b02203,0x852df12de2df2b9,0x11e0ebeb172df22,0x14e06c2dfce2df2b,0x414952df752df6e4,0xbebed2df1e0ebeb4,0xe0a0e0ebeb4d2dfe,0xeb0a52dfeb2e4aa0,0x33b9f1e1da3df1e4,0x33cd11bbf019110,0x3df4563df0e43711,0xf2e48e1df4bcf40c,0x3e1b441c1df4523d,0x2df7af313dffd2df,0xdf00fe3c4dee3ccb,0x2df602df1e3c923,0x33b2e13b04fe3c7,0x90df10109c91101,0xf9e1df3b95f10102,0xdf33ee2dfacff93d,0x3dfa62dfabab0b02,0x90df2b0a3df10b31,0xf1fc22fcfc22fc3b,0x23b891010121f03d,0x3dfc02df3b22023b,0x3bc0df10b1010201,0x13df13a2df22027c,0x3df773df0e101021,0xe2b111a3df4e11c,0xdf3413df33e60e5,0xdf22fc0e3b90dfb9,0x3213df4e323e60a2,0x45e12c3df0116612,0xd90dfd90df30014e,0x12e45a2df220330,0x3df0114410103e30,0xe2b112a3df4e13c,0xdf30015e42b7c2df,0xe4ba2df2201e3963,0x114410103e30012,0xf30014e47e14c3df,0x2b2df22033072f72,0x1e410103e30012e4,0x212b5e40e104e100,0xe101e100441e02e3,0xdf11441e01e39e40,0x3e6227e1fc3df973,0xa0df3a0df3613df3,0x23e629f2229f0e33,0xde4e4f56602104e3,0x9e01e3db2dfebeb1,0xb30e0dfeb30cfe41,0x81e2b1d3dfa73df2,0x2b118c73df2e800e,0xbf82df813df0e12b,0x42b2b022037733e2,0x30cfe417e05e2bde,0xe19e73df130d0df8,0x68aa1df8f73df883,0x1e35edb3913df1e,0x17e05e2bde466021,0xe2b37e0df830cfe4,0x112b1b71e19b9b00,0x138f133721819b10,0xfbb0e2b1038f1e2b,0xe10e2bcbf2bbbdb,0x111e2b092dfb13df,0x1b3e7f0e7c13df3,0x10051fabf2b2b022,0x10e0bbbb2e00e2b0,0x1e01e710e2b3e40e,0xba71df9bfe2df9e4,0x13df3e44b6e01e79,0x2b1441e01e79b22a,0xb112b082df9bbbbb,0xbbbbb2bbb1f2df89,0x222b202abf3b2df9,0x1e40e084f07b009b,0x2dfc7f393df0f2df,0x522df07b2e01e78c,0x1fababb13df2e1b0,0x77f13df741e01e72,0x3dfbbbb4e1d83df1,0x1e63223df11881e9,0x7e46602102e3002b,0xe79bc71df9b2f2df,0xb22a13df3e416e01,0xdfbbbb8441e01e79,0x2423df20bbabf4b2,0xf93df0013f030012,0x1e40e3036f0e0d7f,0x1e721fababb13df,0x4ce1b77523df741e,0xdf7b2e0df7b1b1e,0x402fe1b4d02fe43e,0x3dff13dfbe41b1b4,0x723df1b465f18fe8,0xba91df991df3a3df,0x971df823df0e2df1,0xb447db23df4fb2df,0x44d702df602df0e1,0x1bd23dfa23df1b1e,0x1e3c1bc91dfb91df,0x2df7e43ce9fc23df,0xf000e720c2df221e,0xb9e0e22df6e0e23d,0x18e0f23df0000fe1,0x1002e26e422e0220,0x1c2df222e2df9b22,0x4e200fe420122e02,0x400e2233df7e275f,0x72bb2df22cd2df7e,0x1b07fe0133df000e,0xdf4e0033df0000fe,0x2333df0e19e2b093,0xe1df193df7e25e2b,0x295f12209b201012,0xe0df24241b2433df,0xe40e1de2b7e49e24,0xe422e022005e20cf,0x7b3e1df393df9e29,0xfab6dabab4f2dfab,0x2dfab872dfabb02d,0xb623df41b41b2297,0x3afab05eab823dfa,0xfc2dfabab7b00ab,0x3df5e1b382dfab03,0x2b493df1e05e1b92,0xf2833df115e2b22b,0xdf220c92df22603d,0xe000fe26e2b2e92,0xee203fe4114e2b,0x3fe417e00e2b0022,0xb2210220e100ee20,0x29e4526e0a1e0119,0x6e8693df6e26e01e,0x3df2933df8c02df,0x2aedb21a2df22027,0x3df114e2b793df3e,0xa2df2202803df2a3,0xe01e2009e24e2b22,0x2e08e25e4222e020,0x3df2b17e24e60e01,0xb30e19e2b59e2b99,0xdf192df3abb33dfa,0xe2be2bf92df22603,0x105fe2bb93df2b09,0xdfdcdcc33dfdc00e,0xbe2b4a2df22dc292,0xf9e2bc93df2b09e2,0xc00e12e46e2b9c2d,0xc392dfdcdcd33dfd,0x9e2be2baa2df22d,0x5e1df1d93df023df,0x1e312c2df1223e60,0xdf00e11e40d2df22,0xdf3190dfe33df190,0xb2df1b2df22a0492,0xe2033df2e2be75f5,0xc2df3f2df001e200,0xf43e020a1e07b00a,0xdf070dfb23df070d,0xab433df05f4e4070,0x7b02e070df0ab10f,0xfabab7bab3e2df00,0xb4aa0e020aa05d2d,0xeab5e4ababc23dfa,0x2abab2e87e4ab07,0xe41e07e50afe457e,0xafe1b1ae00e72e87,0xee412e9b00227e00,0x1b1102fe2b7e48e2,0xe0bb2e3b7e008fe,0x3b22f33df1e44b08,0xe0bbbb0e0100446e,0x3b22f33df1e41180,0xdf5e14a3df11446e,0x602201e37e601a03,0x96620e31e6a03df6,0xf0e21022020019b0,0x5a3df11091df443d,0x73543df34e68e2b0,0x6622e12b02200e37,0xe01e3b2b2b116e0,0x1914401105e3b8e6,0x1101122e1019b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w89,0xcc44cc44cc00cc00,w158,w173,w188,w197],[w89,0xcc88cc88cc00cc00,w158,w173,w188,w197],[w89,0xcc88cc88ffaaffaa,w117,w158,w173,w188,w197],[w89,w111,w117,w158,w173,w188,w197],[w89,w111,w158,w173,w188,w197],[w89,w112,w116,w158,w173,w188,w217],[w89,w112,w117,w129,w158,w173,w188,w197],[w89,w112,w117,w138,w158,w173,w188,w197],[w89,w112,w117,w149,w158,w173,w188,w217],[w89,w112,w117,w158,w171,w173,w188,w212],[w89,w112,w117,w158,w173,w176,w188,w197],[w89,w112,w117,w158,w173,w188,w198],[w89,w112,w117,w158,w173,w188,w204],[w89,w112,w117,w158,w173,w188,w207],[w89,w112,w117,w158,w173,w188,w210],[w89,w112,w117,w158,w173,w188,w211],[w89,w112,w117,w158,w173,w188,w218],[w89,w112,w121,w158,w173,w188,w197],[w89,w112,w158,w173,w188,w207],[w89,w113,w117,w158,w173,w188,w198],[w89,w114,w117,w158,w173,w181,w188,w197],[w89,w114,w117,w158,w173,w188,w212],[w89,w114,w117,w158,w173,w188,w217],[w89,w115,w117,w158,w171,w173,w188,w197],[w89,w116,w148,w158,w173,w188,w197],[w89,w116,w149,w158,w173,w188,w197],[w89,0xcccccccccc88cc88,w158,w173,w188,w197],[w89,w117,w119,w158,w173,w181,w188],[w89,w117,w120,w158,w173,w188,w197],[w89,w117,w121,w158,w167,w173,w188,w197],[w89,w117,w122,w158,w173,w181,w188],[w89,w117,w122,w158,w173,w188,w207],[w89,w117,w124,w158,w173,w188,w197],[w89,w117,w128,w129,w158,w173,w188,w197],[w89,w117,w129,w158,w167,w173,w188,w197],[w89,w117,0xddccddcc55005500,w158,w173,w188,w197],[w89,w117,w131,w158,w167,w173,w188,w197],[w89,w117,w133,w158,w173,w188,w197],[w89,w117,w136,w138,w158,w173,w188,w197],[w89,w117,w137,w158,w173,w188,w197],[w89,w117,w138,w143,w158,w173,w188,w197],[w89,w117,w138,w149,w158,w173,w195,w197],[w89,w117,w138,w158,w167,w173,w188,w197],[w89,w117,w138,w158,w173,w188,w197,w215],[w89,w117,w138,w158,w173,w188,w197,w217],[w89,w117,w138,w158,w173,w195,w197],[w89,w117,w138,w158,w188,w197,w217],[w89,w117,0xee00ee00eeeeeeee,w158,w173,w188,w197],[w89,w117,0xee22ee22ee22ee22,w158,w173,w188,w197],[w89,w117,w140,w158,w173,w194,w197],[w89,w117,w141,w158,w173,w188,w197],[w89,w117,w142,w158,w167,w173,w188,w197],[w89,w117,w142,w158,w173,w188,w197,w217],[w89,w117,w144,w158,w173,w188,w197],[w89,w117,w145,w158,w173,w188,w197],[w89,w117,w147,w158,w173,w188,w197],[w89,w117,w149,w158,w167,w173,w188,w217],[w89,w117,w149,w158,w169,w173,w188,w197],[w89,w117,w149,w158,w173,w175,w188,w197],[w89,w117,w149,w158,w173,w183,w188,w197],[w89,w117,w157,w173,w188,w197],[w89,w117,0xf0f0f0f0b0b0b0b0,w173,w188,w197],[w89,w117,0xf0f0f0f0f0a0f0a0,w173,w188,w197],[w89,w117,w158,w167,w173,w188,w198],[w89,w117,w158,w167,w173,w188,w204],[w89,w117,w158,w167,w173,w188,w207],[w89,w117,w158,w167,w173,w188,w210],[w89,w117,w158,w167,w173,w188,w211],[w89,w117,w158,0xff00ff0011001100,w173,w188,w197],[w89,w117,w158,w168,w173,w188,w197],[w89,w117,w158,w168,w173,w188,w204],[w89,w117,w158,w169,w173,w188,w207],[w89,w117,w158,w169,w173,w188,w212],[w89,w117,w158,w169,w173,w188,w217],[w89,w117,w158,0xff00ff00bb00bb00,w173,w188,w197],[w89,w117,w158,0xff00ff00ee00ee00,w173,w188,w197],[w89,w117,w158,w173,0xff22ff2222222222,w188,w197],[w89,w117,w158,w173,0xff33ff33aa22aa22,w188,w197],[w89,w117,w158,w173,0xffaaffaa00aa00aa,w188,w197],[w89,w117,w158,w173,0xffaaffaa33223322,w188,w197],[w89,w117,w158,w173,w181,w188,w207],[w89,w117,w158,w173,w181,w188,w208],[w89,w117,w158,w173,0xffccffcc33003300,w188,w197],[w89,w117,w158,w173,0xffccffccaa88aa88,w188,w197],[w89,w117,w158,w173,w188,w203],[w89,w117,w158,w173,w188,w208],[w89,0xcceeccee00000000,w121,w158,w173,w188,w197],[w89,w121,w158,w167,w173,w188,w197],[w89,w122,w158,w173,w188,w207],[w89,w125,w158,w173,w188,w197],[w89,0xccffccffcceeccee,w158,w173,w188,w197],[w89,0xccffccffcceeccee,w158,w173,w188,w197,w212],[w90,w102,w158,w173,w188,w197],[w90,w117,w158,w173,w188,w197],[w95,w102,w158,w173,w188,w197],[w102,w117,w138,w140,w158,w173,w188,w197],[w102,w117,w140,w158,w173,w181,w188,w197],[w102,w117,w149,w158,w173,w181,w188,w197],[w102,w138,w140,w158,w173,w188,w197],[w102,w139,w158,w173,w188,w197],[w102,w140,w149,w158,w173,w188,w197],[w102,w140,w158,w173,w181,w188,w197],[w102,w140,w158,w173,w184,w188,w197],[w102,w140,w158,w173,w188,w197,w212],[w102,w140,w158,w173,w188,w197,w216],[w102,w140,w158,w173,w188,w197,w217],[w102,w140,w158,w173,w194,w197],[w102,w146,w158,w173,w188,w197],[w102,w149,w158,w173,w181,w188,w197],[w102,w149,w158,w173,w188,w197,w212],[w109,w149,w158,w173,w188,w197],[w110,w140,w158,w173,w188,w197],[w112,w117,w149,w158,w173,w188,w212],[w116,w148,w158,w173,w188,w197],[w116,w148,w158,w173,w188,w197,w217],[w117,w129,w158,w173,w181,w188,w197],[w117,w129,w158,w173,w188,w197,w212],[w117,w130,w158,w173,w181,w188,w197],[w117,w131,w158,w173,w181,w188,w197],[w117,w131,w158,w173,w188,w197,w212],[w117,w137,w146,w158,w173,w188,w197],[w117,w138,w140,w158,w173,w188,w197],[w117,w138,w158,w173,w181,w188,w197],[w117,w138,w158,w173,w188,w197,w212],[w117,w138,w158,w181,w188,w197],[w117,w140,w158,w173,w184,w188,w197],[w117,w140,w158,w173,w188,w197,w217],[w117,w140,w158,w173,w194,w197],[w117,w142,w158,w173,w181,w188,w197],[w117,w142,w158,w173,w188,w197,w212],[w117,w146,w158,w173,w184,w188,w197],[w117,w148,w158,w173,w188,w197],[w117,w148,w158,w173,w188,w197,w217],[w117,w149,w158,w167,w173,w188,w212],[w117,w149,w158,w173,w174,w188,w197],[w117,w149,w158,w173,0xff88ff88ff88ff88,w188,w197],[w117,w149,w158,w173,w188,w197,w198],[w117,w149,w158,w173,w188,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 737) (nx := stop_x_6) (decHints stop_P 2572 [0xe1b1ae00e72e87e4,0x102fe2b7e45e008f,0xe4b6e15e008fe1b1,0x11c03df5e3b9e600,0x7a3df3e104b11662,0x1e35e68e50e2b11,0x43df1e31e51e6022,0x2b6a3df2b1661239,0xf3ab4b311de2b59e,0x9e2be2b4b22843d,0x4405b5b6d2df5b1e,0x4aa0a0572df5b0eb,0x808a3df11ea3df1e,0x1905b10c52df80b8,0xb663df3b9a3df3b0,0xd52df263dfbb1df3,0x9f4b053df05b3710,0x19c1ebeb053df4b4,0xf4bebe52df13b3b0,0xbf220462df218c3d,0x9c3dffc11ebeb106,0xc1e62211bc2df4e1,0x3df2e32f52df22f,0xf011eb4b66120e3f,0x62df224e45e1ac3d,0xb44002e30102e320,0xe47e1bc3df011ebe,0x12e42e32162df224,0x93b3b1e411004e30,0xac262df0eac22e3b,0xac11012df013dfac,0x7c66222e17c100ac,0xe1113df17c362df,0x3bebeb4b0e3b0066,0xeeb3b3beb0eac20e,0xf111eeb1eac14b11,0xf1e6223e10d3df29,0x1002e32562df2229,0x2217e2cebeb66121,0xf1ea2e40b222e30b,0xf119e2be2c13ea5b,0xc2df4e19c3dfaa3d,0x52df22fc1e62211c,0x6120e3213df2e32f,0xdf06bf11019ebeb6,0xdf0010100ebebb62,0x18b442e0dc2df5f2,0xf5bebeb44212df01,0x44eeb4405b5b7d2d,0x80e00e4b101091e,0xbb6f2df1e40e0a9f,0xe44b082e01e70bbb,0x1e01e70b22253df1,0xe0bbbb001010044,0x70b22253df1e4118,0xb16e09e99e41e01e,0x110e3b115e008fe1,0xc2e104b0ebeb2e3b,0x1e1fcfc1e13e37ea,0x1513df224e1ec2df,0xeb69e302202e620e,0x3b11021012129feb,0x4b0ebeb2e3b110e,0xdf03e13e37eac2e1,0x17e41e15b06e1ec3,0x3e60e011003e301,0xe36e43e32162df22,0x113e4b1e104b3e11,0x1f22e36713df6622,0xdf0e69e302201e60,0x3df011b3dff9f653,0xdf088cb2b12df0ca,0x12df0fa3df9c11b3,0xb1e801e80880210c,0xedb1010e3b2b3df3,0x3b3df19dbdb5e3b7,0xbdbd0e804e80210,0x2ff43df2edb10108,0x1ee70df37735edb2,0xb3df3b0193edb028,0x4ca3cd0b2d12df04,0xe901853df4c953df,0x99e71df0e9e71df0,0xe12dfa13df10107c,0x1eb70df3991b441b,0xf01103b70df2b1df,0xb010991901e570d,0x3b370e0b00b3a00b,0xb53df0e3ab37b37,0xf12df09b3df3b19,0xbf53df0b022a021,0x1253df122df2190b,0xe0b02953df2a63df,0xdf222dfabf2ebb00,0xbf53df3b202a1253,0x1df378b3df70e7b0,0xffb3dfab3df3b7f7,0xdf7dddb3df3bf71d,0x33c13df7b3737c13,0xdfcdcd322df022df,0xa2e34b0df7b7b4b0,0xcdc53dfa54fa63df,0xaf363dfcdcdd53df,0xb0b91e0bbb0e0b1,0xb10e0b053df8abf,0xb0853df2af363df1,0xb1eda0df3b3b0b0,0xbbbb2e01e3b000b,0xb2211e4422df085e,0xbbbb2e03e11e46e3,0x1e01e36e60e015e0,0xe40e0fcf03b0e044,0x6e3b31f3b7f2df1,0xd2e1b0522df03b3e,0x563df746e3bababc,0x5c3df0e17c7c1177,0xe61123df1e17c7c1,0x3df14b66e390e7c1,0x1453dfbbbb02106c,0x5e0b122663df200b,0x1b622df323df1010,0x2e0b7730114c4c44,0x6e0e6f0b25f763df,0x4e64e07c3df0110b,0xb49e30b22a53df,0xb0bbb0e0b102e0b,0x2df423df810100b0,0xb77310010b441b72,0x3b171df863df2e0,0xc3df19d4f2f53df2,0x63df121a53df01d,0xdf2163df13b3b112,0x2263df1019122463,0x4e2df5e4122663df,0xf7e00e5b3e4c0b22,0xe5b02fe4c5e0e22d,0x32df6e002fe92e00,0xb02fe908fe4c5e02,0xccc3df10fe4c56e1,0x82f22121fc0225e9,0xe422e02e9c09e23e,0xe0a003b202206e24,0xe23b1e86e27e2c2,0xe27c00112e22eac,0x1013e3b03e21e82f,0x13e2115e24eac22,0x3e82f2210109c201,0x102e9c13e2116e2,0xb2219e23e82f221,0x2012101a201d2df2,0x424860df1e2033df,0x139fdc3df9e266f2,0x133df200e20e02e2,0x6e2ed0df2dcdc1e2,0x233df200e208d2df,0xcd0df21e860df1e2,0x122e02e911e22e0,0x1024e13e09e1b21e,0x21e07e28e6221e,0x9e424e011ae27e42,0x224e0b9c9c0b9e2,0x22118e25e82f101,0xb221210e20222e0b,0x12211ae296f24241,0x2643df20222e0b2e,0xb2e15e25e6220e12,0xe122743df21222e0,0x11004e15e25e6220,0x227e16e2be4111e0,0x533df07fe19e27e6,0xdf07fe19e2be69e1,0x9e2be62e5b6e1633,0x6223e10d3df29f11,0x2e32562df2229f1e,0xe9c1ebeb66121100,0xe23e82f0012129f2,0xe323c2df2217e2c9,0xbf1ea2e42d2df221,0x20e04eabe2c13ea5,0xae02abab2e87e41e,0x7fe11e07e508fe41,0xe120e19e20afe600,0xf7e49e2ce600e4b0,0xdf7e01e79b22ef2d,0x95e000fe1b7e0332,0xb5e0332df6e002fe,0xab2e87e45e000fe1,0x7e50afe457e02ab,0xf992df7b3df0e11e,0xf1b7632df2b0d83d,0xb2bbba92df3b11bb,0x18bbfc62dfbbbb04,0xf3e2b0bbf012b33b,0x83dfa5f142df632d,0x1b441b2b2b692df4,0xdf0e7583df1b9b9b,0x40f893df01b1bda1,0x83df9bbbdbfbb9b0,0x83dfa6f283dfa0f8,0x3dfbe4a9e0c41df6,0xe41e79ba71df9b08,0xf9b00e15e01e700f,0x8f3e4bbbb1e01119,0xb441e01e79bbbbb3,0xdfbba72df4b4b2b2,0xb9b792df393dfb72,0xb41b9b9bbbbbdbfb,0x2b2bfc0dffc0df41,0xe1bb67fbb01b771b,0xa83df00482dfbb01,0x2b2e09e1b9bbbbb,0xbcbfca2df9b6e04b,0xdff4fbe41e9b09b9,0x71b71bbb9b9b193,0x2df9b2e04b09b02b,0x1e9b09b9b883dfca,0xb9b9b293dfc9f6e4,0xbb0809b071b71bb,0xbb683df6b2dfbb2e,0x49bbbbbc83dfa8f0,0xbb071b71b1ebb7e,0x1b00842df3e084f0,0xfc7f393df483df6e,0x83df77e41e1b3a1d,0xa02fe01e71e02e7e,0xb481df9b183dfbe4,0x85e01e700fe41e79,0x9b892dff93df2e18,0xbb00bb0bbbbdbfbb,0x3fbb111d0df1d0df,0xda2df9b4e0119b05,0xf5e41e9b09b9bcbf,0x1e31ffe611bbbb0a,0xe99e485f6e02b7e0,0x405af18e000fe1b9,0xdf10100e14762df4,0xf009af4b440019a3,0x1e45e0a42df6e0a9,0xe41e70bbbbbba3df,0xe0bb086e01e700f,0xbb7e45e0b372df0b,0xb1880b070b0b1b1e,0xdb03e8c32df812ed,0x6b9b11c73df77f2e,0x32df9bf11c73df6b,0xca3df11fd8a3dfd,0x3df1e6b008800ed0,0xf7cf880b3dfc6ffa,0xf811e83efb88291d,0x11a7f2edb1e8e62d,0xf73df661187fcedb,0xe600110016b6b0e6,0x10101e846f3b3df1,0xdf941ff32df183df,0xf1eb70df3991e570,0xb0b4c4cb70df3b1d,0x2e570df9941f9900,0x8f992b2b101038f0,0x41b11a5f142df113,0x8f0e78b3df3111b4,0x9110e900b0b01b3d,0xb0b0b89f6b3df24f,0xbbdbfbbbbf2b1bbb,0xe1bbbb442dfbb1bb,0xd50dffa1dfab3df2,0xb0b3b33b3b3113e,0xbf2b11cbfa4fbbbb,0x9a3df8bf342df11c,0xb1dfdb3df1e902f,0xb1df99014f04b3df,0xb9b3df1e3b0df95,0xf11bb1e907f0b56f,0xe91e62b1bb1dbfbb,0xed50df10b13b1e33,0xf33bfb3df3b30e11,0x50df2eac0b0b3b8c,0xe3b39961df5e97ed,0xbefb85f0e1001100,0xb5e0bb082e01e300,0xebb7e45e0b272df0,0xfcf2e00b070b0b31,0xf6e1b2e0842df6e0,0x3e46e3b31f3b7b3d,0x1e71e02e70c3df7,0xfb119912ebb0e15e,0xe93df1197f4b113e,0xefb1101994b4b0e1,0x11bbfbeaf6c3df3,0x1e3007efba0e10e,0xe95e0a42df6e096e,0xe0bb086e000fe1bd,0xb7e45e0b372df0b5,0x3b00b070b0b1b1eb,0xdf2e3b0b42df003b,0xb3b00b1e41e3b9b3,0xbb1e3b0bbbb11bb3,0xe6003b0bbbbeb3df,0xa3df1100de61e0b2,0xf3e64e1bb3df4e10,0x13e30ebb0b0bcc3d,0x1cb3dfee11a3df5e,0xb0bcc3df1e3be69e,0x1e3bb0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5)))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 888 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[0xcc00cc,w89,w117,w158,w173,w188,w197],[0x33003300,w45,w89,w158,w173,w188,w197],[0x33003300,w89,w117,w158,w173,w188,w197],[0x44444444,w89,w117,w158,w173,w188,w197],[w0,w89,w117,w158,w173,w188,w197],[w1,w12,w89,w117,w158,w173,w188,w197],[w1,w45,w89,w158,w173,w188,w197],[w1,w68,w117,w158,w173,w188,w197],[w1,w89,w102,w117,w158,w173,w188,w197],[w1,w89,w102,w158,w173,w188,w197],[w1,w117,w149,w158,w173,w188,w197],[w2,w89,w102,w158,w173,w188,w197],[w2,w89,w117,w158,w173,w188,w197],[w3,w11,w89,w117,w158,w173,w188,w197],[w3,w18,w89,w117,w158,w173,w188],[w3,w34,w89,w117,w158,w173,w188,w197],[w3,w45,w89,w117,w158,w173,w188,w197],[w3,w45,w89,w158,w173,w188,w197],[w3,w51,w89,w117,w158,w173,w188],[w3,w68,w89,w117,w158,w173,w188,w197],[w3,w71,w89,w117,w158,w173,w188],[w3,w81,w89,w117,w158,w173,w188,w197],[w3,0xaaaaaaaa22222222,w89,w117,w158,w173,w188,w197],[w3,w89,w91,w117,w158,w173,w188,w197],[w3,w89,w102,w158,w173,w188,w197],[w3,w89,w117,w149,w158,w173,w188,w197],[w3,w89,w117,w158,w169,w173,w188,w197],[w3,w89,w117,w158,w173,w175,w188,w197],[w3,w89,w117,w158,w173,w181,w188,w197],[w3,w89,w117,w158,w173,w184,w188,w197],[w3,w89,w117,w158,w173,w188,w212],[w3,w89,w117,w158,w173,w188,w214],[w3,w89,w117,w158,w173,w188,w217],[w6,w89,w117,w149,w158,w173,w188,w197],[w6,w89,w117,w158,w173,w188,w197],[w7,w11,w89,w117,w158,w173,w188,w197],[w7,w12,w89,w117,w158,w173,w188,w197],[w7,w18,w89,w117,w158,w173,w188],[w7,w34,w89,w117,w158,w173,w188,w197],[w7,w45,w89,w117,w158,w173,w188,w197],[w7,w45,w89,w158,w173,w188,w197],[w7,w66,w89,w117,w158,w173,w188,w197],[w7,w68,w89,w117,w158,w173,w188,w197],[w7,w71,w89,w117,w158,w173,w188],[w7,w77,w89,w117,w158,w173,w188,w197],[w7,w81,w89,w117,w158,w173,w188,w197],[w7,w87,w89,w117,w158,w173,w188,w197],[w7,w89,w92,w117,w158,w173,w188,w197],[w7,w89,w102,w117,w158,w173,w188,w197],[w7,w89,w102,w158,w173,w188,w197],[w7,w89,w114,w117,w158,w173,w188,w197],[w7,w89,w117,w118,w158,w173,w188,w197],[w7,w89,w117,w149,w158,w173,w188,w197],[w7,w89,w117,w158,w173,w181,w188,w197],[w7,w89,w117,w158,w173,w184,w188,w197],[w7,w89,w117,w158,w173,w188,w212],[w7,w89,w117,w158,w173,w188,w217],[w8,w89,w117,w158,w173,w181,w188,w197],[w8,w89,w117,w158,w173,w188,w197],[0xffccffcc,w89,w117,w158,w173,w184,w188,w197],[0xffccffcc,w89,w117,w158,w173,w188,w197],[0x44004400440044,w89,w117,w158,w173,w188,w197],[w11,w45,w89,w158,w173,w188,w197],[w11,w68,w117,w158,w173,w188,w197],[w11,w89,w102,w117,w158,w173,w188,w197],[w11,w89,w102,w158,w173,w188,w197],[w11,w89,w112,w117,w158,w173,w188,w197],[w11,w89,w117,w158,w167,w173,w188,w197],[w11,w117,w149,w158,w173,w188,w197],[w12,w34,w89,w117,w158,w173,w188,w197],[w12,w45,w89,w117,w158,w173,w188,w197],[w12,w45,w89,w117,w158,w188,w197],[w12,w45,w89,w158,w173,w188,w197],[w12,w68,w89,w117,w158,w173,w188,w197],[w12,w81,w89,w117,w158,w173,w188,w197],[w12,0xaa22aa22aa22aa22,w89,w117,w158,w173,w188,w197],[w12,w89,w94,w117,w158,w173,w188,w197],[w12,w89,w102,w158,w173,w188,w197],[w12,w89,w117,w149,w158,w173,w188,w197],[w12,w89,w117,w158,w173,w188,w197,w212],[w12,w89,w117,w158,w184,w188,w197],[w13,w89,w117,w158,w173,w188,w197],[w15,w89,w117,w149,w158,w173,w188,w197],[w15,w89,w117,w158,w173,w188,w197],[w18,w34,w89,w117,w158,w173,w188,w197],[w18,w45,w89,w117,w158,w173,w188,w197],[w18,w45,w89,w158,w173,w188,w197],[w18,w68,w89,w117,w158,w173,w188,w197],[w18,w81,w89,w117,w158,w173,w188,w197],[w18,w89,w102,w158,w173,w188,w197],[w18,w89,w117,w149,w158,w173,w188,w197],[w19,w89,w117,w158,w173,w188,w197],[w19,w89,w117,w158,w173,w188,w197,w212],[0xff00ff00cc00cc,w89,w117,w158,w173,w188,w197],[w27,w45,w89,w158,w173,w188,w197],[w27,w89,w117,w158,w173,w188,w197],[w32,w45,w89,w158,w173,w188,w197],[w34,w45,w89,w158,w173,w188,w197],[w34,w66,w117,w158,w173,w188,w197],[w34,w89,w102,w117,w158,w173,w188,w197],[w34,w89,w102,w158,w173,w188,w197],[w34,w89,w112,w117,w158,w173,w188,w197],[w34,w89,w117,w158,w167,w173,w188,w197],[w34,w89,w117,w158,w173,w188,w197,w217],[w34,w117,w158,w173,w181,w188,w197],[w34,w117,w158,w173,w188,w197,w212],[w36,w117,w158,w173,w188,w197],[w39,w89,w102,w117,w158,w173,w188,w197],[w39,w89,w102,w158,w173,w188,w197],[w39,w102,w117,w158,w173,w188,w197],[w39,w102,w158,w173,w188,w197],[w39,w117,w158,w173,w188,w197],[0x3300330000000000,w45,w89,w158,w173,w188,w197],[w45,w51,w89,w158,w173,w188,w197],[w45,w66,w89,w158,w173,w188,w197],[w45,w68,w89,w117,w158,w173,w188,w197],[w45,w68,w89,w158,w173,w188,w197],[w45,w71,w89,w117,w158,w173,w188,w197],[w45,w71,w89,w158,w173,w188,w197],[w45,w77,w89,w158,w173,w188,w197],[w45,w79,w89,w158,w173,w188,w197],[w45,w81,w89,w158,w173,w188,w197],[w45,w86,w89,w158,w173,w188,w197],[w45,w89,w97,w158,w173,w188,w197],[w45,w89,w102,w117,w158,w173,w188,w197],[w45,w89,w102,w117,w158,w188,w197],[w45,w89,w102,w158,w173,w188,w197],[w45,w89,w102,w158,w188,w197],[w45,w89,w112,w117,w158,w173,w188,w197],[w45,w89,w112,w158,w173,w188,w197],[w45,w89,w117,w122,w158,w173,w188],[w45,w89,w117,w122,w158,w173,w188,w197],[w45,w89,w117,w158,w167,w173,w188,w197],[w45,w89,w117,w158,w173,w181,w188,w197],[w45,w89,w117,w158,w173,w188,w197,w207],[w45,w89,w117,w158,w173,w188,w197,w212],[w45,w89,w117,w158,w173,w188,w197,w217],[w45,w89,w117,w158,w173,w188,w207],[w45,w89,w122,w158,w173,w188],[w45,w89,w122,w158,w173,w188,w197],[w45,w89,w149,w158,w173,w188,w197],[w45,w89,w158,w167,w173,w188,w197],[w45,w89,w158,w173,w181,w188,w197],[w45,w89,w158,w173,w184,w188,w197],[w45,w89,w158,w173,w188,w197,w207],[w45,w89,w158,w173,w188,w197,w212],[w45,w89,w158,w173,w188,w197,w214],[w45,w89,w158,w173,w188,w197,w217],[w45,w89,w158,w173,w188,w207],[w46,w89,w117,w158,w173,w188,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 888) (nx := stop_x_7) (decHints stop_P 6952 [0xe20df0e010e090e0,0x72e86e44e71e57e4,0x65e008fe1b5ae00e,0xe64a2df3a2df03fe,0x7e10d7e1cccc4e30,0x3003fe69e20cfe6a,0x6e10d07fe1cccc7e,0xe9009e2be62e5b,0xe4c14df41e06b42e,0x8c71e0924df0e050,0xd6e09e9ae46c31e0,0x3e95e000fe1b5e01,0x921b0e940e900e91,0xe5b30e970e9130df,0xb80fdd1efb02fe90,0x1e5b23b3b27d4b2f,0xdf01e19e2bed60df,0xb1f19e29e41e1ab1,0xe16e22e42b001e1,0x1504fe64411e01e8,0xdf4e30e11a2df0e,0x190f01fe12b9e124,0x3df6b6b9e2be6a7e,0x1e1996e6b57e6b81,0x6082202e3b113edb,0xe390f126c0f20f1e,0x3e19e2be6b1213b1,0xdf112e01e1cd3df0,0xf5513e42b2b115a3,0xe130f01002e3b93d,0xe2b20f0e2b11d0f4,0xdfaa0df30015e40,0xe03e30016e4330aa,0xe2b193df2b2e0441,0xb3df2b2b158e2b00,0xb2b1b2b2b170e2bf,0x9e2bf2f2b0340df2,0xdf00e12e47e2bc0f,0x4f3680dfe1f680,0x64dfce19e2be2b1e,0x4fee1d0f5e196e15,0xb01e300fe606e14,0xfc73df1e00e3000b,0xe0873df2b1e0b34d,0xf44bb3df41e0bc44,0x8c71e4eb3dfdb3d,0x22f2201fae46c71e,0xe02d6e002f000e72,0x98e0f0f0000fe1ba,0xb44e06b11e0c34df,0x30df44b14df41e06,0x8e46c31e08c71e0a,0xe5b001e70b22fd,0xb0000fe1b7e02d7e,0x2b1df220e12e00e5,0x1e1aa1df121e1022,0xe1b3f1e18e22e62,0xe10015b5b5e22e60,0xfe42266111e21222,0xe4fbf3cf4e49cf03,0x22ed9e45b7e4e5f5,0x1e012f6e02aa2a3f,0x1e1112df101e27e4,0xe37f1df884e410e0,0xb02e321cf2210e48,0xf01154f0e11e05b5,0x2f442e011010e040,0x4a001e16d2df1043,0x6e1bae3382df552e,0x1007e61e05b5b011,0xf440e10e0101001,0xf11c32dfe3f14f4a,0x48f0111d0f52dfa2,0x2f92df250522d04e,0x1e32e1b447e31ea3,0x2e68b0a8f0224f20,0xf0206f21e32e2f22,0xf2211f3e2be48fc1,0xfe06f2df0e01e212,0xbe1b11fe18dae103,0xb0b533df0b0b990,0x60b3b1e0b190b0b0,0x3923df550b8b0df6,0x40b0110220e33b3b,0x5b0b0b03773111b4,0xd0b0b212100b0b5b,0xb10b0be2f5d0b0ba,0xa3f0b8b0df8b0df0,0xb3e4833dfbe415e0,0xb11e48e081f9e05,0x41e0c1f6e01e30b1,0x3df164f0e13aa37e,0xd1e67c7c4e101007,0xb1e6ae3c53df55f,0x10e5b111b3177311,0x34f12b0f21122100,0x910edb2f660e17c1,0xae3773df887e41e1,0x5b5b03e30b2210e4,0xe01005b5b01222e0,0xdf4e41e14e00b441,0x2e01e74e73df4f73,0xb2203f6e41e5b22,0x41e0a2f2e01e11e7,0x2b0e0d73df1e00b4,0xb3df1e05ee48b2e0,0xf8e44e70e0eb3dfd,0xc3f000e725d2234,0x91f3e20afe448f6e,0x10e010e01e12e022,0xdf4914df2e4514df,0xa1f0110b8e34814,0x321d5f5e4100110e,0xf000b441e00e102e,0x2e4a00773df0e73d,0x2212e2000e20e052,0xe21e048f24e020b,0xe5b0e05b5b4e27e4,0xe29e480f73df001,0xe020b2213e2a30df,0x1e5b9e448f23e022,0x6b120e9211e015e2,0x203e2690df6623b2,0xb3e2e24df2255052,0x221e0b0e20b54f0,0xdf2122d1f210102,0xe10225b5b8e23e69,0x13e2134df2e24e41,0x6e29e448f0e1004e,0x8b8b012e5b111e01,0xf1e5b0960df1e5b0,0x1a1f116b9e5b724d,0xd0b22b0f1e61140f,0x6f101c3f5e41e3a,0x60df5b12e5b01010,0xe5bd3f0e5b3e2be9,0x1e009fe16b04fe01,0xb2e5b3e06e304fe6,0x3e5b0f50df1e5b08,0x2f0b0cc9e5b824df,0xb22b2f1ef50df0b3,0xe5b0e0b2c0df0b20,0xfa0f2291f2e4c5f0,0xb12e5b1e860df211,0x1e2002e2bef50df5,0xb1e60e00e12e01e1,0x91192e15e3b0b3b0,0x6cf1e60e159f1e19,0x13b0b663e102e326,0xe5b001e11e01e91,0xe5b50e5b1b5b0e4,0xe30e5b70e5b324df,0x490e5b4e3b221e66,0x101043f1015cf2e,0xb3e2be170df10010,0xb1df221e5b6af0e5,0x21ecb08f11219923,0xcbcb8af41f0ecb6e,0xb5b5e22ecb481df0,0xcb221ecbb4f8b225,0x5e21ecb2269f279f,0xb4e27e412baf209f,0x22e4c30df00cb0b0,0xe244221e02242f6e,0x8274f262f5341df1,0x52e26e1c00223f00,0xf003fe599fa71df5,0xe52e42aa6edb0863,0xdf112e27e1c2aa02,0xb5bcb2212dfcbc41,0xecb8f1dfcb05f1ec,0x83773001ecb01101,0x1df222ecb0b0b008,0xcb0e5bcb02aa278,0xdcbcbf9f00b0b08b,0x51fe9f0ecbbd1afb,0x2df8b1120880cbcb,0xd0214b4b13e08b93,0xf0d51df1121147f2,0x53773001e00fd72d,0x1e00f22cb0b0bcb5,0xe5bf51df02aa200,0x67f551df8b0e51df,0xe00f07fb8f46f51f,0xa2aa220260f37f01,0x120550ea1e00fa22,0x15f12aa2d29bfc6f,0xe00f117f7d2062df,0x4f0e5321ea320ea5,0xf651df441df16fe,0xa2c30df60f37f1e0,0xe00f3afa253f2a2a,0xf2a2aa256f224bf1,0xea22de00feafa277,0xb0b0e02ea1e5a220,0x6e41e0b10e011210,0xc7f223e42e0b3773,0xf00b0b00b3e02aa2,0xb0b992000b0e446,0xb990b0b19901126b,0xb523df110b6b0b0,0x3b3b33b3b390df66,0xdf00b881df2e0b3,0xb0b02aa2cbcb1e39,0x20e0b8b0b0b5b5b0,0x6f97f0b0b57f0b0b,0x50b0b390df390df5,0xe0bcbcb8b25f0b0b,0xb6e1c000b4af0010,0x58b6e40e5b4caa0,0xb2ecb0cb0b03e8b,0xf1e44c4caa4c0bcb,0xa4eaf07f452fc61d,0x4caa4c6e1c4c4ca,0x5b02c43df066f0e,0x8837737e419910e,0xa2171df223e4cbcb,0xb8b005b5b0e02a,0x80e4551df01ecb0e,0x109928bcb8b11208,0xecb9f53df935f0e,0xc7c1ecb953df11fd,0xe6f01e5361f61f37,0x60dfcb20b2ecb0cb,0xe5bcb058f2cb0e6,0x7f2cbcb220b8b0cb,0x42f89fa6f96fcb2b,0xb0df6b0df1ecb4bf,0x1ecb90b0b7c557c6,0xc0b1ecbbbf111e5b,0xe0b31c0df1c0df39,0x20b222ecb0cb0b01,0x8b0b0b5b5b1e0baa,0xb5b5b0e0bcbcb0b,0xb80b0bcbcb17f7af,0xf4b4b0b1ecb3e5b0,0xb140dfcbcb0b283d,0xb1a0df3b3b0b3b3,0x5b5b0e0b35f05f2e,0xe140df0bd9f0b00b,0xb5b1e0baa20228b1,0xf15f971df8b0b0b5,0x74f0b0b140df140d,0x8b0e01dd083df10b,0xf0e71df3e01128b0,0x733e40e00d026a3d,0xcbf81df00b05537,0xf96f0e9f31f000af,0xf1e41e0d7f79,0xb0e058f200e660df,0x37f0222e48b005b5,0x554e427bf7bf060f,0xf2183df971df2b20,0xdfc71df002b7af80,0x5ec30df000d2293,0xe51b21e7bf1b20e,0xc9ff4f33ff71df0,0xf2289fa6f1ec30df,0xf2027bf7bf297f69,0x37f0e40c61df02d6,0x7bff8f7bf000f60f,0x961df0083f00a4f2,0x1e502e2bec30df,0xbbbf5b283df5b0e2,0x71b2e41e5b1e0105,0xb0b05f3df5b5b1b7,0x2aa08b225e45b0c,0x5b0e400d51df2e,0x45b1e03e5b14b4b1,0xdf0c0df300590df4,0xbcb0bcb5b5b30c0,0x7fe71df5b5b4af5b,0x228b1e590df5b5b4,0xdf590df02202aa20,0xb0b15b23f5b0590,0x5b0b2011010b0b99,0x14df0b0b11210b0b,0xe0b3773001b440b4,0x1df0b0bb4f2e0b00,0x67f31fcbcb0b0b09,0x3f981df0b1ea90df,0xbaa20bc4f20b0b9,0xf0b0a90dfa90df2e,0x3f3df111e0b10b63,0xd24df1e2490df662,0xe0b0e20bf9f0b3e2,0x7f2a7f22e8f20221,0x55b5bae23e490df8,0xb442011014b4b10e,0x2f20b22cb3e22e01,0x80df00f200f0e205,0xf2e5b14e5bde25ee,0xe8be50df2e5b4f3d,0x91df0bcb6b9e5b0,0x22b7f2ecb0b1afcb,0xf0e8b2cb0b257f0b,0x8f22d6fd7f1ee50d,0x25b0df5b0df277fb,0x5b2e2bee50df1e5b,0x2e5b5f3dfbe5b52e,0x86b4e5b0e8b760df,0xe0b80b6edb0b80b,0x3e51e760df73f0e5,0x7e760df7e52abab2,0xe22eac111e0b18e5,0xf990e299af93e203,0xdf2b91df2299791d,0x691df2591df22c91,0xe90e5b1e58e23eac,0xb00e5b10e5bcbcb0,0xe50e5b1b0e5b40e5,0xe530e5b70e5b020,0xeac291dfcb27f9cb,0x3b791df922d4fcb2,0xdf1e460df90e5b3e,0x1df7cf22a91df991,0x60df1e5b23b3b249,0xe61e250e5b3e2be4,0x1df110e2ae303e29,0x90b3e18e23e611e9,0xe5b001e10010e5b,0xe50e5b1b5b0e4,0x221e66e30e5b7233,0xe4f91df1e5b2e30b,0x1010e91df10121f2,0x3e2bef60df100100,0xf00e9000e2050e5b,0xe9ce48e717e4430d,0xe15e008fe1b56e09,0x31e54e63e19f2df0,0xa1e34b2df9a2df6e,0x502fe12b9e15a2df,0xf913df559e204fe6,0xdf333df02fe5243d,0x113edb1e191e5433,0xe33e51e682293983,0xe19e2be6b12326f1,0x110112e3df393df0,0x2e6002b2b117a3df,0x31a3dfe93df2e355,0x4e1fa1dfe7f11003,0xe60e52e2b11da1df,0xa0df0a0df3caf33,0x4e323e6fc22fc0e3,0xe2b179f566123aaf,0x57e2b3e3df493df1,0x2b2b011b2b2b171e,0xf01e2bdc3df5c3df,0xb5ae2b2af2b11c3d,0xab8a1dfab30e19e2,0x3a1df22c8f2a1df3,0xe11e2569f5e5be2b,0x110e01e1bf3dffc3,0xe33b2e600e10f3df,0xc110015bae3df5b3,0x221126f6e10b1dff,0x2e321a1df22fc1e6,0x9cebeb66120e3aaf,0x9c9c634dfcf3df1e,0x6e2d24df22e82f00,0x5e9c8cf00e2e14df,0x3e82f22121fcfc22,0x196e1d44df5e19e2,0xf9e1864df764df4e,0xbe69e1d8fee1da1d,0x1e3bbb4fbb8cf1e3,0x10e01e1432df10,0xe84e63e02e32e42b,0xe12e08b1df02e31,0x1bf2df104414e488,0x2e32e4f20df001e,0x9b1df03e308e61e,0xe37e43e30e09e62e,0xf002e1cf2df13e01,0x51e029fe69e0f20d,0xdf0e5df2dfd32df5,0xdf40e655010e5162,0x503550a2300e1a60,0xb442e1a0e5aa2df5,0x6f025b1df21e32e1,0xa60df0221e36edbb,0x2f92f1e81e19e2be,0xb0b0b533b3b4edb9,0x37733edb0110223,0xedb155220e51022,0xe33e62b12e838f88,0xe88e67c5d53df51,0x10e5102201b31773,0x191042f566115522,0xbe42e32e42b2e01e,0xe01e22e01e31e81,0x483df001e13e0441,0x41e24e01e7011e40,0xedb4e00e70e8115e,0xe02b0e0483df0e00,0x8ce45e71e57e46b0,0xafe1b57e00e72e,0x1068f0010e01e15e,0xe13e02e32e4f04df,0xf2e60e010e0bbbb1,0xe900441e02e32628,0x22e4340df006b100,0x921e08b005b5b5e,0x1002200c24df21e,0x46b1ae08e2ce423e,0x410e094e01ffe6de,0xe48e7a30df0e01be,0xe72faf22db1dfa,0xb7e0bb1df9e04cf0,0x1e14e00bf0000fe1,0x39f68f1f7f2e11e9,0xb0b01e33e6a40df1,0xf7f0e1911994e100,0xf1e33e639f1e61e1,0x1e9110b0b66123fc,0x5bc055116b11e511,0xdf330e11b50e60e,0x600e55b0e5331eba,0x51e69222e391e56e,0x1e5123acf1e3513e,0x25c4f5e56e780df3,0x10088632df81e01e,0xe010e89f1df800e,0x7881e404f1df0011,0x2aa2e82e481e037,0xe0880882e02bf08,0xdf042df0085e4844,0x104bbb2df4b00313,0x72df001001155001,0x83b3b82ea551e403,0xa3bfa49f2ea3e40e,0x5ea0e55e485af01e,0x2df55053e4012f00,0xf262df1e5413df14,0xe2cc52df11e5cb2d,0xa9f8c1df85ea1e57,0xbc1df3ea0e01e2c8,0xe5de2c4ea6edb0ea,0x990e8443df882ea7,0xdf51c23df1556b88,0xe3b3edb5223df123,0xe28e3b3edb03b85,0xf880b4edba3f3b55,0x10e8063df0e8583d,0x753df653df50e155,0x89c5361f61f3edb5,0xea5edb08dc1df0e,0x55221e80224c4c28,0x3df1e07c4edbed7c,0x63df2b1e0d34df68,0x54e40e0834df0e0e,0xab2e8ae41b0e071e,0x7e50afe457e02ab,0xf00110e01100e94e,0xdf3b1e0111e08d3d,0x3e3b00b1e43be04,0x5af080e0bb2e3b,0x4e3b22cc1df1e4,0x463f3e43b6af3b3b,0xf11e511e58b8b1e5,0xe54d3df01e5934d,0xe530e573e51b0e54,0x8d1df9801e56b6b1,0x592e52edb92d1df8,0x51ec40df92282892,0xf22f6ffc2abab23e,0x5b7e5dec40dffcd3,0xdf1206b121e912e2,0x4c4425d3df021a34,0xdf228b226b6b6e2,0x990e21e9221bf913,0xf227d1df26d1df22,0xb1e24ec40df24d1d,0xe090e03e21e90e25,0x17e4bc2e08b2e010,0x31e81de430e070e0,0xe05e506fe45be01e,0xe6692df592dfde63,0xe35b2dfba2df6e30,0xde165fae1b92dfa1,0xe60e1daf6e1dd1df,0xf441dfbcf18f1e3b,0x9e3a40dfde61e3a9,0x9e18b01e1334df5b,0x9e165f4e1995e199,0x2e3b0b0b3b1e3be6,0x6092df61e1cc67e1,0xd31e6292df192df6,0xca2df1e171f31e14,0xe1492dfa1e16b2df,0xe17e1dfde12b0e69,0xf1e3be60e18e1df6,0xdf2e11e38e4f8dc,0x192df1e1502fe633,0xda2df6e30e1292df,0xe1392dfa1e37b2df,0xe1ee1dfde12b0e6a,0x13f1e3be60e136f6,0x543df0e11e3851f8,0x5e01e318fe40efe1,0xe468f11f04df00e1,0x3df03e3893df5511,0x3e1202df012e02a,0xdf30016e4186f0e1,0x16e4330990df990,0x2b2b0e0441e03e30,0xf2b2b158e2b0b3df,0x1b30e70e2b9a3d,0x2bec3df6c3df2b2b,0x1df2b2b0ca3df01e,0x2becf7e2ba02dfbf,0x5f700e16e2b94f6e,0x73be2b0e0755f774,0xe103708e9f8037,0xdf69e3df4e6514df,0x2e0be3df02e365e3,0x1002df5e1302df01,0xf881e42e0102df01,0xf44002e30103e319,0x9c4e43b3b0045f1d,0x229c0e0101b24df0,0x4df09c02aa2104df,0x2df09003b3b2e0f1,0x9c9c402df010180,0xe413f3e40e0502df,0xb0b2e08003770cb4,0x80e5b802aa6edb0,0x8551550ee70df18b,0xbdbd8800e8404df8,0x1df2edb18895f881,0x81886f1df8032f5f,0x8cb78831e806edb1,0x6b6b254df6e6b991,0x1ecf86fde6b454df,0x1df50f04bee1df18,0xdf1e31f1df1081ff,0x8303fe6b354f3002,0x8f9f8402df34a0df,0x5f8702df34a0df83,0x4a0df38291df9af9,0x4df6e6b9914a0df3,0x2e6b1e08b08e6b35,0xf0101036f10194f0,0x10010e040f00102d,0xb0df9b0df302fe6b,0x1afbdbd502df039,0x1df1bf995f9602df,0x9b0df9930bdbd02d,0x1012df008fe6b0e1,0xfe1c1010f02df10,0xe0900e15e8b37730,0x13e42b2b1168f110,0x3a3df03e3893df55,0xf113e0d22df014e0,0xdf13e42b2b11522d,0x7e41e31b12df1022,0x16e41e3e12df3001,0xb2b0e0441e03e300,0x3df2b2b158e2bbc2,0x2b001b30e70e2b9a,0x1e2bfc3df7c3df2b,0x22df2b2b00aa3df0,0xf8e2b02b2b032df4,0xe2bc12df0e2b622d,0x922df2b001b30e70,0xf700e12e2b000e2b,0xb0e07812df77d12d,0x3708f4f803773be2,0x2df0e0bc0d22df00,0xf1022df13e42b052,0xe0122df01e31f12d,0xe7f22df71e014e46,0x22dfce40e7a12df2,0xe4612df512df1e47,0xf5e01e701fe45e70,0xf2e2bbc032df422d,0xb772b222df2b622d,0xf02bb22df822df01,0x12df2e650df0322d,0x2df70712df612df5,0xdf0e07912df77c2,0xa22df01b771bbe65,0xcfe6b01b700c9f,0x10712df101650df,0x2df03773be6b1e01,0xf03fe6037000afe2,0xa4e30e6572df472d,0x6e2c3e107e1470df,0xe1b5f2e19ea08fe6,0xf1e15ee65ea4e10c,0xc4e30e1572df472d,0x60ce19ea08fe62e2,0x1a8e350e6a5f04fe,0x1e3be600fe11d0e,0x1e10e30046f342df,0x11990e1991e16b6b,0x3df0b3e392f4e66b,0x1e4b823df3b10bb2,0xdf4b4b1e14b4ba5f,0x82df01e32e64b952,0xe64b14b4b2e104b6,0xf1e3566642df8bf3,0xf8111e63e2f3742d,0xf4b4ba5f4b18552d,0x64b442df4b4bd42d,0x2e392f642df8bf0e,0x942df3c42dfb42df,0x15e440df0e5842df,0xa4b331ef70df330e,0x53e6a87d4bea2df8,0xf1e42df4b2e3510e,0xdf53de440df4b90,0xdf3556f5a42df3f7,0x3df01e1f70df3f70,0xf03e308e6001e1a4,0x2e1aa0012e0933d,0x52df551e40752df0,0xe30011004e608e3d,0x7f2e40c1f00aa01,0xe1a014b652df4b11,0x52dfa2e30e06442,0xa5058e2c240df2ea,0x4b14b2e68eae52df,0xaf5eaee2c10ea3e3,0x6fe600e6be12eae,0xf5e30e1552df0e15,0x1e30cfe6a0e3fa2d,0x6ce10e308551df80,0x2df0e1506fe62b0e,0xe30b2df5e30e155,0x3be65e1442df6e1a,0xe38651df8852df1e,0xdf05fe62b02fe11,0x171f31e14d31e144,0xe53e1a0e11b2df0e,0x3be60e1b52df5e10,0x11e354bf5a52df1e,0xdf0e1506fe6000fe,0x7e12e2c4e30e1f42,0x83dfde19ea01fe2c,0xe68e1d42df04fe1a,0xdf5e30e1a5f0e155,0x2df1e3be6a0e32b2,0x38c1df16f462df36,0x3df0115e1b53e11e,0x9e10c2df012e04a,0x6e43304d4d33e450,0x1e37e41010e00e1,0x4e001fe16b03e11e,0x1fe411fe1b00fe1,0x2b165f1a83df12b1,0x1b31e71e1b1e41b1,0xc3dfb62df962df00,0x562df00d10d3df8,0x92df762df108a3df,0x2df114c2dfdb2df7,0xf53e6a5f0712df51,0x31642df8bf15d62d,0xef20df003a62df1e,0x3a04d4dc62df7304,0xb2df0a071f3e32df,0x300fef20dfa02d03,0x7f072df500331e73,0xdf1e103700560f3,0x72dfe62df2e34ef2,0xb2df862df05bf031,0xbf1e32e60612df1e,0x2df77272df73e436,0x3707ef20df0e07f3,0xe304e6134df02e10,0xc2df012e0ce3df03,0xdf552e448f007e11,0x2e300114e43e3932,0xa1e14872df4410e0,0x1e32e1b441a8a2df,0xf4ea1f3dfaa72dfa,0x2dfa1a5c2dfa892d,0x2df6972df2e6aaf0,0xc3eab72dfa1e3674,0xe2c8ea9bfa5055e2,0xfae14eac72df3eab,0xf00fe307e6ccef3d,0xe1a8f0e1ade3fb2d,0xf1e65bf562df6e60,0xf4082df2e44e36b6,0xe11e37e60e34832d,0xef3df05e33e45b04,0xe1a06e12c2df06e1,0xe30011005e648f01,0x2e600a8f01e1a01,0x2df3e44e3932df55,0x3b9c0e344e51df08,0xf4382df4e4229c3b,0x2df2ea2e0101a30d,0x92df01ea024dfa18,0x282df014b0013f9,0xbb1df00100a2e40,0xf3e45ea0e020e010,0xe16b110e052ea000,0x3e32e3df5155e690,0x1df3df3b12f24df2,0xe1ee1df116c2df0e,0x500e5d62df55efb1,0x972df4e33e5672df,0xe657cf501e38e623,0xe60e0ef3df08e308,0x32266e62df962dfe,0x124f21e1a72dfa1e,0xdfae648f21e1aa1e,0x49ff51df782df182,0x16b117e3005382df,0x10e5b3e305e690e,0xf3df4b1e1921e18b,0x6f4b4b7c2df0e4bf,0x2e60e0114b4b14b3,0xa1e322666bfa62df,0xf4b1106f211b72df,0x8e61d2114b4be72d,0xb4b582dfb8f282df,0x44c0e80b0b83e354,0xb782df02aa2004c4,0xf80e08b0082df0e5,0xf4b551342df8a92d,0xe5072df501e230d,0x2c72dfa872df2aa2,0x5f72df50a11f2a0f,0x5a57e230df1513e,0x3fe6500f75531e5,0xef3df4e30e64a3df,0x72dfb62df10fe68b,0x2df5e365b1df1e61,0x1e3be63324f0e3a7,0x49ff5f782df482df,0x4dfccb82df1e11e3,0xdf5bf562df0e6173,0xc2df882df1e368a3,0xf6982df2e6a76f33,0x82df2e2c0e36842d,0xdf0ea2ca32df2cd,0x2ccca1e13aa37e47,0xfab82dfa3e30e02e,0xfac92df1ea1a734d,0xf2e6aa84fa1a8c2d,0xfa2e36942df6a82d,0xbfa505ae2c1ac82d,0x2df4ea00fe2c8ea9,0x6b00fe17ea3afad8,0x6c2df01fe168f3e1,0xdf6e61e17c2df6e1,0xa8e351e6692df592,0xdf1e3be61143f0e1,0xe35af67fa92df992,0x52df18f362dfdcf1,0xa012cf92df4e2c8,0xe2c0ead92df3ea0e,0xa52dfa012c6a2df4,0xe92df2ea2a42df22,0x5dea00f03fe2c3ea,0xdd1df117e1df16ea,0x2df55d62df50e611,0xa2df22e33e3df577,0x53e6982dfa82df27,0x54b222e35440df3e,0xe539e505fe350df,0x255491df0e5a233a,0x27fe66b11557e11e,0x1e91df0e1a5e38e5,0xf962df0e62e11e31,0x11a2e368c3dfe62d,0x60ea734dfab82dfa,0xdf22e32b42df222e,0xdf211052dfa128b2,0xc152df252df122b2,0xdf2d92df2e208fec,0xdf2bc1df253f2ab2,0x72f233522d252f92,0xe1a233a23372f233,0xe611daf118e1df1,0x2e3340df6bfa62df,0x211c82dfa28b2df2,0xe6e82df4b122b2df,0x3e42df4b22b52df2,0x6fe240df2ea11a3e,0x2277f22e92df2e20,0x32e2527d2522a2df,0x1008e10ae1a233a2,0xa2df6e21cfe68b6e,0x8fbe352e14a2df03,0x30df8bcf462df814,0x2a2aa25072df51e2,0x2df5d82dfa2ab2df,0x82aa6edb834df5f8,0xdf5452df2e515a22,0x5a0e5a1e507fe230,0x1500f2a2e532e24e,0xf172dfb62df0e62e,0xdfb82df0e360d3d,0x67a2df2e6734df47,0xf39b2df1e36c42df,0x372f72f3becc352d,0x1dfe0fab2df0a2df,0x1ae1df72f372f3bc,0xc2df93e1df9ec2df,0x2df13d2df0f1f01c,0x1b8e1c00cc19bf93,0x5d2df8b1e4c1e71b,0x1c019f1d2df04e8b,0xa1df2d2dfdc2df1e,0x8b4c4c771bbc2df1,0xc2df3e40e8b4d2df,0x2df443d2df0d2dff,0xb03fe1c1e749bf93,0xb5d2df8b0e4c1e71,0x5e8]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w48,w89,w117,w158,w173,w181,w188,w197],[w48,w89,w117,w158,w173,w188,w197],[w48,w89,w158,w173,w181,w188,w197],[w48,w89,w158,w173,w188,w197],[w51,w68,w89,w117,w158,w173,w188,w197],[w51,w89,w102,w158,w173,w188,w197],[w51,w89,w117,w158,w173,w181,w188,w197],[w52,w89,w117,w158,w173,w188,w197],[w52,w89,w117,w158,w173,w188,w197,w212],[w53,w89,w117,w158,w173,w188,w197],[w53,w89,w117,w158,w173,w188,w197,w217],[w53,w89,w158,w173,w188,w197],[w53,w89,w158,w173,w188,w197,w217],[w57,w89,w102,w117,w158,w173,w197],[w57,w89,w102,w158,w173,w197],[w58,w89,w102,w158,w173,w188,w197],[w65,w89,w102,w158,w173,w188,w197],[w65,w89,w117,w158,w173,w188,w197],[w66,w89,w102,w158,w173,w188,w197],[w66,w89,w117,w158,w173,w188,w197,w217],[w66,w117,w149,w158,w173,w188,w197],[0x44444444cccccccc,w89,w117,w158,w173,w188,w197],[0x44cc44cc44cc44cc,w89,w117,w158,w173,w188,w197],[w68,w80,w89,w117,w158,w173,w188,w197],[w68,w89,0xaaffaaff00000000,w117,w158,w173,w188,w197],[w68,w89,w102,w117,w158,w173,w188,w197],[w68,w89,w102,w158,w173,w188,w197],[w68,w89,w112,w117,w158,w173,w188,w197],[w68,w89,w117,w131,w158,w173,w188,w197],[w68,w89,w117,w158,w167,w173,w188,w197],[w68,w89,w117,w158,w173,w184,w188,w197],[w68,w89,w117,w158,w173,w188,w197,w210],[w68,w89,w117,w158,w173,w188,w197,w214],[w68,w89,w117,w158,w173,w188,w197,w217],[w68,w117,w158,w173,w181,w188,w197],[w68,w117,w158,w173,w188,w197,w212],[w69,w89,w117,w158,w173,w188,w197],[w70,w89,w117,w158,w173,w188,w197],[w71,w89,w102,w158,w173,w188,w197],[w71,w89,w117,w158,w173,w184,w188,w197],[0x5555555544444444,w89,w117,w158,w173,w188,w197],[w73,w89,w117,w158,w173,w188,w197],[w73,w89,w117,w158,w173,w188,w197,w217],[w75,w89,w117,w158,w173,w188,w197],[0x8800880088008800,w89,w102,w158,w173,w188,w197],[w77,w89,w102,w158,w173,w188,w197],[w77,w89,w117,w158,w173,w188,w197,w217],[w77,w117,w149,w158,w173,w188,w197],[0x88888888cccccccc,w89,w117,w158,w173,w188,w197],[w80,w89,w117,w158,w173,w188,w197],[w81,w89,w102,w117,w158,w173,w188,w197],[w81,w89,w102,w158,w173,w188,w197],[w81,w89,w112,w117,w158,w173,w188,w197],[w81,w89,w117,w158,w167,w173,w188,w197],[w81,w89,w117,w158,w173,w188,w197,w217],[w81,w117,w158,w173,w181,w188,w197],[w81,w117,w158,w173,w188,w197,w212],[w82,w117,w158,w173,w188,w197],[w85,w89,w117,w158,w173,w188,w197],[w86,w89,w102,w158,w173,w188,w197],[w88,w89,w117,w158,w173,w188,w197,w217],[w89,w91,w117,w158,w173,w188,w197],[w89,w92,w117,w158,w173,w188,w197],[w89,w94,w117,w158,w173,w188,w197],[w89,w95,w117,w158,w173,w188,w197],[w89,w96,w117,w158,w173,w188,w197],[w89,w97,w117,w158,w173,w188,w197],[w89,0xbbbbbbbbaaaaaaaa,w117,w158,w173,w188,w197],[w89,w101,w102,w158,w173,w188,w197],[w89,w102,w112,w158,w173,w188,w197],[w89,w102,w117,w140,w158,w173,w188,w197],[w89,w102,w117,w149,w158,w173,w188,w197],[w89,w102,w117,w158,w173,w181,w188,w197],[w89,w102,w117,w158,w173,w184,w188,w197],[w89,w102,w117,w158,w173,w188,w197,w212],[w89,w102,w117,w158,w173,w188,w197,w217],[w89,w102,w117,w158,w173,w194,w197],[w89,w102,w117,w158,w184,w188,w197],[w89,w102,w140,w158,w173,w188,w197],[w89,w102,w149,w158,w173,w188,w197],[w89,w102,w158,w167,w173,w188,w197],[w89,w102,w158,w173,w181,w188,w197],[w89,w102,w158,w173,w184,w188,w197],[w89,w102,w158,w173,w188,w197,w212],[w89,w102,w158,w173,w188,w197,w213],[w89,w102,w158,w173,w188,w197,w214],[w89,w102,w158,w173,w188,w197,w217],[w89,w102,w158,w173,w194,w197],[w89,w104,w117,w158,w173,w188,w197],[w89,w104,w158,w173,w188,w197],[w89,w108,w117,w158,w173,w188,w197],[w89,w109,w117,w158,w173,w188,w197],[w89,w109,w158,w173,w188,w197],[w89,w110,w117,w158,w173,w181,w188,w197],[w89,w110,w117,w158,w173,w188,w197],[w89,w110,w158,w173,w181,w188,w197],[w89,w110,w158,w173,w188,w197],[w89,w112,w117,w149,w158,w173,w188,w197],[w89,w112,w117,w158,w173,w181,w188,w197],[w89,w112,w117,w158,w173,w184,w188,w197],[w89,w112,w117,w158,w173,w188,w212],[w89,w112,w117,w158,w173,w188,w214],[w89,w112,w117,w158,w173,w188,w217],[w89,w114,w117,w158,w173,w188,w197],[w89,0xcccccccc44444444,w117,w158,w173,w188,w197],[w89,w115,w117,w158,w173,w188,w197],[w89,w115,w117,w158,w173,w188,w197,w212],[w89,w116,w117,w158,w173,w188,w197],[w89,w116,w117,w158,w173,w188,w197,w217],[w89,w116,w158,w173,w188,w197],[w89,w116,w158,w173,w188,w197,w217],[w89,w117,0xcccccccceeeeeeee,w158,w173,w188,w197],[w89,w117,w118,w158,w173,w188,w197],[w89,w117,w121,w158,w173,w188,w197],[w89,w117,w122,w158,w173,w188],[w89,w117,w126,w158,w173,w188,w197],[w89,w117,w129,w158,w173,w188,w197],[w89,w117,w131,w158,w173,w188,w197],[w89,w117,w132,w158,w173,w188],[w89,w117,0xddddddddcccccccc,w158,w173,w188,w197],[w89,w117,w138,w149,w158,w173,w188,w197],[w89,w117,w138,w158,w173,w188,w197],[w89,w117,w140,w158,w173,w188,w197],[w89,w117,w142,w158,w173,w188,w197],[w89,w117,w143,w149,w158,w173,w188,w197],[w89,w117,w146,w158,w173,w188,w197],[w89,w117,0xeeeeeeeecccccccc,w158,w173,w188,w197],[w89,w117,w149,w158,w167,w173,w188,w197],[w89,w117,w149,w158,w173,w188,w197,w217],[w89,w117,w158,w167,w173,w181,w188,w197],[w89,w117,w158,w167,w173,w184,w188,w197],[w89,w117,w158,w167,w173,w188,w212],[w89,w117,w158,w167,w173,w188,w217],[w89,w117,w158,w169,w173,w188,w197],[w89,w117,w158,w170,w173,w188,w197],[w89,w117,w158,w171,w173,w188,w197],[w89,w117,w158,w171,w173,w188,w197,w212],[w89,w117,w158,w172,w173,w188,w197],[w89,w117,w158,w173,w174,w188,w197],[w89,w117,w158,w173,w175,w188,w197],[w89,w117,w158,w173,w176,w188,w197],[w89,w117,w158,w173,0xff33ff33ff00ff00,w188,w197],[w89,w117,w158,w173,0xff44ff44ff44ff44,w188,w197],[w89,w117,w158,w173,w177,w188],[w89,w117,w158,w173,w178,w188,w197],[w89,w117,w158,w173,0xff88ff88ff88ff88,w188,w197],[w89,w117,w158,w173,w179,w181,w188,w197],[w89,w117,w158,w173,w180,w188,w197],[w89,w117,w158,w173,0xffaaffaaff00ff00,w188,w197],[w89,w117,w158,w173,w181,w188,w197,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 888) (nx := stop_x_7) (decHints stop_P 6834 [0xe52e61e90e16b11,0x3b12034df23e3051,0x1f1df1990e1af3df,0xd2df511e54efb1e1,0xe36e6213b1e33e5a,0xfe65591df5dd2df1,0x34df5b9e3010e504,0xd2df0ffe68b01e14,0xe3bd2df8e350e69,0xcd2df1e3be633d1f,0x111f1df11e35a7f5,0xdf5ad2df3e52e699,0xf3b23e2df22e3430,0xdf7e93e53e6ed2d,0xdf0e539e504fe33,0x1df5522e2df233c9,0xdf55cc6e61e25569,0x2df4e2df2e3bc9d2,0xe63fd2df0e2df35e,0xe330df9192e39551,0xf51e2df3c90df53b,0x1c90df3c90df3587,0xe1991e1943df81e,0x323df554e66b1199,0x3b3b18e3b6e66e3b,0xf0e00eac1e17e2df,0xe05be42b0e0b83d,0x2e1b00e70e0293df,0x17e2df18e2df16e4,0x377308fe416e01e3,0x1e1ed3df228e65e0,0xe34b1e3df4b1e155,0xe2df0e4b1e13b3b1,0x3e34eac5e100e4b8,0xdf0e1504fe60e3b0,0x1e16b6b6e30e19d3,0x32e69e2df0afe600,0x5b5b01e3ce65b8e,0x4e6000e16b110e30,0x10e6b2e32ad3df22,0x11990e19110e08b0,0xb22e36ae2df660e0,0x5bbe2df5e6922e15,0xe34d1df5b5bce2df,0xcc9e3000e504fe63,0xe2df0efe6001e1cc,0xe11f2dfa9e350e6f,0x5b5b01e3de65b1,0x1eb5f0e80b0b80e3,0xf2df1e5b02aa21e5,0x510b80b80e08b5b0,0xf2aa21e51eb5f4b5,0x2e5b2f2df5b0f2d,0x55eb5f3e53f2df5,0xcc6e65b5ba5531e5,0xdf5b2e3bcfe2df55,0x552e61f2dfa5b4f2,0xb5fa5b5b2e3de2df,0xb82ea5b5ba3a53be,0x2aa23e51eb5f80b0,0x3f2df5b2f2df2e5b,0xe0baa6edbe20df5b,0xb5f1e5ee2df2e513,0x323ea3e5b3e502fe,0xe1b8c4e70e5ba2e5,0xba03df1b803df07f,0x303df2e0a12df031,0x3103df31e40055f0,0xf00fe43de43ef2df,0x32dfe32df1e4503d,0x2e6c8c3e6c02fe4f,0x3df203df06e850df,0xdf0912df812df90,0xdf403df003df1e85,0x4f603df0ff2df2a1,0xf32dfe32df0e4000,0xdf05e850df1e071f,0xe0c83df1e0a4f703,0x293df0e05be42b0,0x3df6e42e1b00e70e,0x3df3a1dfd03dfc0,0xbfe4a7e01b771bb,0xe0961df1e01b771b,0x883dfcbfae4bcbc4,0xbae06c71e08c71e4,0x1e79b2b9b2b2e42,0xe000fe1b7e0a5f7e,0xe08c71e01ae4bc97,0xf6e000fe99e06c31,0x8f7e000fe1b5e0a5,0xcbf1e05ee46b2e06,0x417e05e70e0883df,0xb16e02e39b19b13e,0x23e40b0b6e00afe1,0x1e0555e02aa2dbf2,0x2df00e0b1080010b,0xb0b7e410b5e034,0x16b3e10b070b0b30,0x15fe61e03e1be05e,0x110002fe65e01e3,0x14e006fe18e07e30,0xfe65e01e301fe43e,0xe18e07e300110002,0xe01e305fe61e005f,0xe8441e912e90e15,0xe8117efb09803773,0x83e4b0b0b833b3b0,0xdb09805b1e84edb9,0xb83e90e0b03e3b3e,0xedb0b110e8993e86,0x53edb0b3b882e3b6,0xb3e16b893df80095,0x65f19bba3df18009,0x3773111b441b008,0x9d23df910ddf93df,0xb2b9b2b96bb12df1,0xf5520fe23df51519,0x70dfc13df3111e92,0x3b180df3ef2df0e3,0xf15511e92f3b0b0b,0xf6d6d70f642df8b,0x2df5df13dfb13df7,0xf809b0e592f92f7e,0x92f2b2b65f9b9a3d,0x1e6d70f70f0e2b5e,0xf9b9c3df809b1b8,0xdf2bf23df9b2b088,0xb52b0e53e2b9bc12,0x33df9b2b9b6d6d2,0xf8bf1e92f9bc0f2b,0xdf6d70f440df642d,0x3dfff2df70f6d023,0xfb03df22fe13dfa1,0xf5abf56d570fbe92,0xe3b6d70f6d70f597,0x893b3b204df3b801,0xf4e3b12eac0110e0,0x193b3b100e3bde3d,0xf3b3b26f1e3b6b3b,0x552eac0b0e3b133d,0xdfb13df3e3bbc2df,0x8ac423df2eac1742,0x608811e918554df8,0xb0e198e89891e33e,0x226610b13b1e39ed,0x2803eac03b304df0,0x3b9c9c00193b3b6b,0xb3b100e3b124df4e,0xf3b3b21e3b6b2193,0xabf1faf10e3b233d,0x53e3b0b4eaca42df,0xe338f8818efb0e3b,0xf110e51226e82201,0xb13b1e3555e6440d,0x93e3b4edb9892210,0x992e8922e800e81e,0xac813b0b3b0e86b2,0x2e38efb3e3b2e87e,0x2100b0b3e102e0b0,0xe0b11f13df3e0b11,0xb1e3566a23df5e60,0x823edb00b80220b0,0xe0b583df2e0b020b,0x423df0e83e510e20,0xb723df0b623df0b,0xe0b6edbde2df510b,0xdf990b0b3b553550,0xefb5e92e6b6e9554,0x4b223b23b3b29e51,0xdf01fe500fe360df,0xe9654df991e25791,0x1efb8b5e908e96b6,0xf4b2fb033dfe23df,0x33df3b23b3b2e42d,0xfeb50df2e4bad221,0x257f22233df2e202,0xb116b6b6e2952e92,0x338e6b001e1003e6,0x3fe6b3e8b00331ea,0xdf101633df06e1c0,0xa8300fe1c1010f42,0x30119902fe67e8b3,0xe10e5ae1990e108e,0xe69e1733df4e1994,0x2e3b0b0b3b1e3b,0x3d3df502fe4340df,0xe0273df173df1e0,0xb2b9b2bae41b0e07,0xe02b2e09b2b9b2b9,0xc0df4c0df0afe4a4,0xdf1e04c0df5c0df5,0x73df228efb2e0c61,0xe3573df102e11e04,0x2fae4a0e1000e108,0x60f91df010e02e35,0xee47e300110002fe,0xe01e307fe6ae07e1,0xe940e900e913e95,0xe970e9180e50e91b,0xee70df0e5b0e930,0x3df2efb5b6e958e9,0x52df4b5fbc33dfb3,0xdf3b4b3b3b2a0df4,0x1edb4bc5f0b0bd33,0xa0df8ea70df2a0df,0xb0b143df3b53b52,0xedb0b80222e3b73f,0x81e212e0b020b826,0x33df0be33df3e50e,0xf54b0b0b043df0bf,0xdf550e0b6edbee2d,0x1173f0b0b3b552a0,0xdf0e10513df03e6b,0xe7338e6b00cc1552,0xb0e05b4b5b800331,0x43df743df000bfe6,0xe01010552df10018,0x171df803773de6b1,0xe4650df2b0e03708,0xc71e4843df743dfa,0xb6e42b6e06c71e08,0xe00afe1b0e100fe2,0x5ee4430df02e2b7,0x70e0843df743df1e,0xfe2b6e42b4e05e,0xe4886e00afe1b0e1,0x81e0555e02aa1e83,0x5e05edb0e08b43df,0xe18078831e87e418,0xe1664df3e1543df3,0x98e01e31dfe63e06,0x643df0e05be4110e,0x1914e494e05e70e0,0xe744752dfbe42e39,0x4110e98e01e7ce46,0x494e08e76b0e01be,0x52dfbe41e31e814e,0xf3e15e01e704fe49,0x11001e1a40df993d,0x2b2b115b3df110,0x1b317731192f2e6,0xdf163df11010a3df,0xdf15363df56e1a63,0x3053df33e6551263,0xf7c0e3890df890df,0xf4e353e67cfde53d,0x153df63334f3f43d,0xe2bfa3df2e2b196f,0xc70e2b192f7e2b00,0xdf2b016c1b0e2b18,0x463df2b100e2bac3,0x5e2b55663df56e2b,0x61f30e14e2b563df,0xdf003df361f453df,0xc03df01f353dfe43,0x5253df361f53be2b,0x61f3589fa6f553df,0xe1114df7c3e161f3,0x31773113b5e60e01,0x15bee3df5b14c4c,0x3df2e1b63df7c110,0xe7c863df7c0e176,0xf3e3dc2df557c2e6,0x3df667c7c0e3f43d,0xf09c214df0227c85,0xe7c121130df25e82,0x4c29c0ea9c23b3b0,0x91e7c2224df29c4c,0xc9c221e9c1d63df2,0x1df17c7c2c63df29,0x82fa52df253df1db,0xe5361f61f3cb7c3e,0xb08314df0e80e7c0,0x80df280e270df5ed,0x21e8443df8802200,0x53df8153df83e512,0xa53dfb2f853df885,0xf8edb15188b53df8,0x61f5531e57c53c0d,0x55e6b1f54df115cb,0xdf5be6b243df56b5,0xf1e38e5663df5363,0xde505fe6b123763d,0xb1064df111e25d4f,0x3df6b6b0ae6b95e6,0x563df263df1e6b34,0x3df7c1e3b52df121,0x121963df1b0f2186,0x22c63df2e202fe6b,0xb116e252250e2b7f,0xdf101e63df006fe6,0xa5300fe1c1010c52,0xcbcb1e9cbcb5e8b3,0x19e1df1373df00,0xb1e4c1ea4c4c8e1c,0xcb992ecb0cb903e8,0x3df007e1c9aa4c99,0xdf00473df273df17,0xc4c4caa0e52dfd52,0x8b0e4c1ea4c01fe1,0xf0e05de41e2b005e,0xae41b0e070e0633d,0xf8306fe418e07e2b,0xb080b0e85e036d0d,0x3e51e294e0baa6ed,0xba73df0b973df0e8,0xedb1510b0bb73df0,0xbb70df553550e0b6,0xe9aa1df9e92e00b0,0x41b1b001e10e05b6,0xe950e9f63df0e91e,0xf4e45b5b3e31e730,0x1010f52df101d73d,0xe380df341b41b1e0,0xe3b000b0b037736,0xf53df3e98f1df4e9,0xf0e910e90995b9e9,0xe910e98b94e140d,0xb991e5b00e970e93,0xffb183df083df1ef,0x3b1a0df062dffbba,0x40df4b0b0b3b4b3b,0xa0df3b3b1a0dfbe1,0xe92e02e3b0b0b3b1,0x1e1099b1f6e959,0x9550e10e91e41b1b,0x45b0e900331e730e,0x162df101483df4e,0x480df31edb1e0101,0xe3b000b0b037736e,0xc0e99f1df0e92e00,0xe90e58063df84e1,0x9003e8b00e91ea4c,0xe91e5185e1c0010e,0x3df08e1c0e91ea30,0x4caa0262df4b5568,0xcde1c8b3cf0e8b4c,0x8ba71df0e8b05a54,0x8e309e6cc16fe12e,0x883dfcbf4e40e15b,0xc7fdbf01e309fe6,0xf3e18e902fe10e30,0x98e301199ae6330d,0x69e1a83df2e10119,0x12e3b0b0b3b1e3be,0xee60e01e13e900fe,0xdf06e1c7e3991199,0x5e8b1e30afe6b83,0x2b0244df01b3df0e,0x43df1e45e0132df0,0xe7a13dfc8fd83dfe,0xdf4e46e0e83df001,0xe08c71e40d2dffc2,0x1e709fe4a6e06c71,0x6b3dfde0f83df00,0x12df02b0a44df,0xaaf593dff43df1e4,0x693df001e7b13df,0x8fe4a8e0e20df5e,0xe00d2dffc2df1e05,0x93df001e7ce44e70,0x9b3e0d22df017e07,0xe0bf1df02b344df0,0x7ff34df163df1e42,0xe4114e01e7d23dfe,0x3df0e7014df70012,0x2b1e068f9b4e0780,0x62df442b3df2e42b,0x3df4e41e74862df7,0x11441e01e715599,0x2e01044df0e06e19,0xdf30012e4432df1,0x2b12e0330970df97,0x93df5e43e30012e4,0x4df91441e02e3519,0x9b2b96b022df19f3,0xf86f2bb44df044df,0x92f55363df519bec,0xdf32e11e530df0e5,0xf870df870df3bd93,0x3b223bd80df3103d,0x62df512211e530df,0x29d2df512e51050d,0xe2df22593df2abab,0x503773113e530df8,0xe1c54df0115991df,0xf300bf2df1014e4d,0x19e4330f90dff90d,0xe3de41010f20df1e,0xb019092e01e31e01,0x4f02bc44df09b006,0x4100e23df263df09,0xc80dfc80dfa0017e,0x5b0e08b00290df30,0x3df113df1e0922e0,0xbfa62df0221e4001,0xf002070df070df06,0xdf22e0c3f0e0693d,0x9e2dfae2df1e0cc3,0x35dd5c93dfd7f6e4,0x8d54df00b011737,0xdf087b3df00e22df,0xe455b33df5515153,0xdf200e270df0052,0xdf5005b0e08b0008,0x72df50222e4313,0xf0e0793df002abab,0x4fe2df502e52e091,0xdf0e05075531e57e,0xe12df0e54df0014,0x5f08b3df2e0f22df,0xd93df053df1e4004,0x4dee41e7c13dfcaf,0x44c3df00fe46c700,0x70e4272dfc62df1e,0xe02e7a93df78e45e,0x5e0ae1be45e01e71,0x6f20df1de0cf2df1,0xdf2b2b02b2e00cfe,0xb5ebc2e0032df422,0xf2b444df9b463df2,0x1e71b1bf23df9b2a,0xf2b644df9b001b1b,0x762df1e40e2b00f2,0xb3df74792df862df,0x5ebc0e07203df774,0xb2b59bfa3dfda3df,0xb1b1e71b1b65f9b2,0xf3fd2fbc3df9b001,0xdf01b771bbebc09b,0x1101b700f71df3b3,0x6b522df11344df9b,0xdf1b44df9b2e61e0,0x1c44df9b2e39bda1,0xdf332df232df0d0f,0xb3df700e10e40532,0xe68f0e07303df778,0xf7f51fa3dfea3df5,0x1b10e711b365f15,0xf015cf59fcc3df10,0x1f7b3df03773be68,0xb42c3dfae4037003,0xdf2abf22253df002,0xcb3df0027b0df7b0,0xe0c30df12fe4aee0,0xe052e20e01b0e070,0x22df2b444df9b2b6,0x2e5663df53e2b9b6,0x9b222b2abab2592f,0xf55d62df51e530df,0x3dfab29f2df58f2d,0x2d83df403df2ab3c,0x504fe530dfd03df2,0xf0e500e570e51b9e,0xf2b3df01e255a91d,0xb6edb0722df1544d,0x4222e3733df1e512,0xf2df5af2df50e12e,0x7503df774c3df70d,0xf34551411b2e50e0,0x10e711b9e56e580d,0xe205521f551055,0xb0922df2b644df9b,0x33df9b22563df2e2,0x2b02070df070df20,0x6bfa62df6e42b2b0,0x1d3df070df0240df,0x83df0603df2070df,0x2bc3df20e002f00e,0x340dfe03dff03df0,0x6f22cb3df2e206fe,0x5280f2520c3df22d,0xe2b721b2721b1e20,0xe13df22353df7e40,0x2b0bc3df4e02772,0x206fe4de03b2df5e,0xd051e083f0e02e,0xf2217e42e01b076e,0xcc3df3e01e32f13d,0x6e213fe415e02b0,0xf3e01b076e00d050,0xa22df8844df3b3d,0x255dbdb553df2edb,0xf2e52b502202abab,0xb05072df51e4c33d,0xf0703df2ab2d3dfa,0x213df50f0f00f83d,0xe060df21e5413df5,0x1b1e204e503e501f,0xb3df05c30df272e5,0xc22dfd12df944df4,0xc3df453df1b441b0,0xb771b023df8a1df3,0xf0e400e1f1d3df01,0xe6c4d272dfc62d,0xc9b3df1b41b41b1e,0xe8c1e42e8cab3df8,0xe8c00f8f2d3df01,0xf08d3df2e01090e0,0x55653df1e4004f1d,0xe500fe41e7123df,0x72df00e5de48e710,0x1e701fe45e70e03,0xe1c0412df7d3df6e,0x71b223df55753df1,0xdf55bc04e1c4c4c7,0x71bee1c1e70cc372,0x119dd3df115e8b57,0x66ed3df7e69613df,0xdf00e8b1e36323df,0xc00110f0e1bc0293,0xf09e1c331ea338e1,0xdf472df11011293d,0xaa302fe1c1010572,0x4df04e6b5e17e8b3,0xe30011000efe60d4,0xfe47e3001100fe47,0x1d44df115e01e303,0x10cc101bc004fe6b,0xf503773be6b1e010,0xb4b1e9103705481d,0xe54b4b50f4b3e96,0x33b3b30e11e55efb,0x2df517e52efb223b,0x4efb223b23b3b2ad,0xe05b91df50377311,0x2b0093e011bc090,0xe395511e400ff1df,0x5de48e7110e5ee42,0xe45e70e0672df00e,0x950f1e95e01e701f,0xf4e51efb7e93e54e,0x23b3b2330df5ad2d,0x504fe430df4b223b,0xf0e500e570e51b9e,0xe44df901e255c91d,0xb9552e2b0ff1df2b,0xf55bc3e42b909772,0xdf0e01e70cc672d,0x5e8f505771bbe43,0x113b7e1901101b7,0xe4112df12e0f44df,0x4e341d2df4a14df2,0xacf16e3df3e40e10,0x3df441e00e101e31,0x3b6b3b193b3b147e,0x3b763df3b002df3b,0xb02d2df222eac24e,0xdf3b3b55053b3b03,0x72df593df3e3b6e2,0x1bd2df3b10103b09,0xdf4e3bebeb116eac,0x164df01100e3bfe3,0xf103d2df224e47e1,0x9e4a0e1004e36d2d,0x111e00e101e3ebeb,0x44df1006b8b10e8b,0x63df1e611102df1f,0xe01e3133df4b14b8,0x1c4d2df8e1c5b5b1,0xdf101693df02e63e,0xe1c1101101010b72,0xe3df4b8e3df3aa3b,0xe3b3f6f6d1df4bf,0xe06f2dfee0ce1be4,0xe8b3e02e100fe1bc,0xe1c05f1df7e3df02,0xc423dfebeb853df1,0xe3df5b973df4caa4,0xe5bd33dfe33df5bf,0xdf3e1c5d2df8e1c0,0xbeb793df01e1c7f2,0x60df0c72df872dfe,0xf2df015b4e3df1e8,0xbe1c1f2df2f2df10,0xe0a5b5b2e4caa4c,0x3f3df953df7e4109,0x3df001e7523df08f,0xe78b0e015e46e04f,0xfe1b7e0d72dfbe08,0xb5e14e05f3df0000,0xe300110011fe63e6,0x8e002fe1b6e1de07,0x1916e492e0118b09,0xac2df0e05ee42e39,0xe4e72dfde45e70e0,0x96e01e700fe40e72,0x963df000e906b01e,0x3aa04b2207efb099,0x4b4402e10e08b00,0x3df5b7e45e5b1e4b,0x179937d1df5b5b6f,0x6b010264df090e01,0x6f1df08f3df2e0,0x7623df55a53df1e4,0x48e7100e500fe41e,0xe70e0f72df00e5de,0xf00b6e01e701fe45,0x80b00e02df08364d,0x455f33df55a73df0,0xe08b002aa00e52e,0xab00e52e41505b5b,0xe5b0e04e3df002ab,0x1b1e57e43f2df505,0x54df7f3df050755,0xe20df0c02dfb02df,0x1b723df55b53df1e,0x55bc3e45b5b01b77,0xdf0e01e70ccf72df,0x5b5b05771bbee20,0xf8154df0b005b5b0,0x3e0b80b6edb0d02d,0x4043df1e50bb73df,0xe3df02abab02e52e,0x5f5b3f2df0e5b004,0xe503e506fee20dfb,0x10e5b72e51b1e204,0xe65b9e15a3df14fe,0xe108e350e6bd3df7,0x5b5b01e3de65b0,0x9e16a3df12fe10e3,0x6e30e00e18b7e65b,0xb5b01e3de65b0e10,0x7a3df1afe60e3005,0xf0e30f3df8e350e6,0x8e350e105e60e3b3,0xf3df1e3de65b0e10,0x6e1c2e11e3541f5c,0xe31823df1df3df1,0xdf1018a3df07e1c,0x3aa304fe1c101047,0xe08e30011001afe6,0xe300115e42e0e5f3,0xe01e300fe41e8b08,0xdfae6b254df7e6b5,0xe6b354df7e6b254,0x811bc9a3df0893df,0x93df3e6b0e1df110,0x192df118119a3df8,0xcf35e3df1e3292df,0xf331eb9f338e6b31,0xb085bc2f5b80004d,0xf8104df3b9f83be6,0xfe1b9f3b9f38781d,0x1654df6e1554df02,0xb03fe6ba3df3e64e,0xe65b0e108e300e16,0x8881df8304df1e3d,0xe45e6b6e1c2e11e3,0x10392df101ca3df6,0xafe13aa304fe1c10,0x11ee46e300fe40,0x1e300fe41e8b08e3,0x11993e10e93e15e0,0x2b4e168fea3df119,0x3e65139f1e1ea3df,0x70df970df3804df3,0x39f4e600b0b00e39,0x36cf3704df1e30e6,0xe12b112b10b0b63,0x99d8f11bc854df99,0x1b54df954df992e6,0xf1a54df92e399d8f,0xbcfa3df0993df944,0x3df1e62b11028f11,0xdf6628f66fa3df99,0x6e3df1e3692df592,0x30e15ea40df3d5f3,0xcdcd8ccdc04dfcd3,0x4df0504df6c3ccf3,0xf05e1df5b0cf5ba0,0x4df3cdcd3bea40d,0x981dfd04dfb04df9,0xb0cd3cd3cc1df93f,0xa02df202df0e9102,0xe9a63df14ebc3e9,0x9931e71b0e9fa1df,0x30df900e930f0e90,0x1bc2e42b1100114,0xebc1e01010792df1,0x7330e10e9a40df95,0xebc005b0e900331e,0xe3b000b0b03773b,0x4df6e1f54df02fe1,0x5e6ae15b3df8e106,0xe108e300e1a40df,0x4df214df1e3de65b,0x3e11e3dc1dfe6f31,0x105e1901192e1990,0xe30b00b2e45b100e,0xe31fcf1704df1e43,0xdf9910e00b441e04,0xb63df14e1c3e9302,0x1e71b0e90b1df0e9,0xe60011003e8b0993,0x892df1016b3df03,0xe9604df99e1c101,0x4fe1c331e730e95,0xfe40afe15e8b3773,0x47e30011de43e100,0x194e3b7e01e303fe,0x64df3b3b8cf3b010,0x2df1e03b3b03b3b4,0xc1df3b3b1014e499,0xe3b22904df03b3b6,0x714df2e3b00b3e47,0x2e0bbb2e0b080e3b,0x2df7b3df88910b19,0xf3df0b00b7e3dfa9,0xb0b444c10b10b0b8,0x50b0bd04dfb04df0,0xe0b8b0e0baa20b5,0xb0b614df0b0b05b,0xef80df10b150b0b1,0xb3000b0b0714df5,0x3b402df3b0b0b70b,0x20221212e3b0e22e,0xac1e2df2cd2df220,0x501fe23b1df0e28e,0x23b229c022000e2,0x209f0e28e4a2025e,0xdf9c464df3b002fe,0x3df9c0016e1c0502,0x42e3b233df3b22c6,0xb3df08b4cf0e8b4e,0xaa2e92df282df22c,0xb04fe1cbe2df2202,0x53e29d1df8b1e205,0x1c08714df01e2522,0x143df2e52aa2e85e,0x2e508b0bf0e8b2e4,0x504fe1c2e502aa0,0x4df08e562f58b1e2,0xf1ea30df07f1df81,0xf9713df12921d43d,0x2772923df22c53d,0xe40833df02724df2,0x92df1382df0012a2,0x2eb3dfdb3df00ccf,0x1e70f92df382df02,0xe004fea30dfa0e0a,0x624df200321e7320,0xdf3e209cf012cccc,0xb0e209cf00e5b824,0xdf11021103b12fe6,0x1a2df121fb3dfb93,0x3307fe6b1213b1e3,0xe2021e5b02337272,0x2f99c99c2e20e5b3,0x992929c9912923e8,0xe130df9229c29c92,0x732df02120093df1,0x2df220c3dfc93df1,0xdf090df22a2df58,0xfe130df7c227c209,0x321e090df320e904,0x20e5b3e2021e5b02,0x22e96b29602df92e,0xf221010990e21e92,0xe2df226f3df28e3d,0xe5b8b5e29e130dfc,0xe44e24e5b1e25222,0x32a23df221001198,0xf3a2dfbe0bc7e01e,0xe0103fe4ae04a2d,0x115e03e25e030e07,0x6e6b55ae6b1564df,0x56d3df504e59e6b5,0x213b1e39c2df512e,0x53225b5e507fe6b1,0x1e2551e5b023370e,0x2e516edb08914df0,0x504e54e422027729,0xe01e70cc512e58b,0x80df240e5441b2e5,0xe51e73205b8e56e2,0xfe6b0e20e01e5b00,0xe511bc505513e510,0x9e3df1e3330df510,0xe536e207fe6b123,0x61e2555b0e502337,0xe1c2e392e512e57e,0x11bc505512e504,0xd0e8b01010b5f511,0x2e502e207fe1c8b8,0x14fe19e8b3370e53,0xdfe6cc4e16b114e5,0xe05b0e105e38e50,0x11c3df006fe6b0e3,0xe1c1012e05a2df10,0x8900e8b33a5300f,0xa292e51590e53edb,0x53d3df5004e1c02a,0xdf512e5fd3df503e,0xb81f0e8b02aa07d2,0x500e5a1e50bfe1c8,0x51e8b01e570e533e,0xfe6b1664df114e8b,0x11430df504e5000e,0x6b1e01010cc51100,0x500331e736e209fe,0x702df90e20e05b0e,0x201213b225e90e29,0xac2e2df2dd2df220,0xe259e25b6e28e,0xd63df3e9802df0e9,0xb222c3df06e1c9e9,0xaa012e904b6a2df4,0x2e9130df208fe1c2,0xb8e8b0e91ea36e21,0x50e3df504e510fe6,0xe1c10108d2df512e,0x370e532e502e20bf,0x20224e0b2e19e8b3,0xe10be2be60e23e10,0x3e20223]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w89,w117,w158,w173,0xffccffcc00000000,w184,w188,w197],[w89,w117,w158,w173,0xffccffcccccccccc,w188,w197],[w89,w117,w158,w173,w183,w188,w197],[w89,w117,w158,w173,w184,w188,w197,w212],[w89,w117,w158,w173,0xffeeffeeffeeffee,w188,w197],[w89,w117,w158,w173,w188,w197,w198],[w89,w117,w158,w173,w188,w197,w199],[w89,w117,w158,w173,w188,w197,w204],[w89,w117,w158,w173,w188,w197,w207],[w89,w117,w158,w173,w188,w197,0xffffffff44444444],[w89,w117,w158,w173,w188,w197,w210],[w89,w117,w158,w173,w188,w197,0xffffffff88888888],[w89,w117,w158,w173,w188,w197,w211],[w89,w117,w158,w173,w188,w197,w213],[w89,w117,w158,w173,w188,w197,0xffffffffeeeeeeee],[w89,w117,w158,w173,w188,w197,w218],[w89,w117,w158,w173,w188,w197,0xffffffffffccffcc],[w89,w117,w158,w173,w188,w198],[w89,w117,w158,w173,w188,w204],[w89,w117,w158,w173,w188,w207],[w89,w121,w158,w173,w188,w197],[w89,w126,w158,w173,w188,w197],[w95,w117,w158,w173,w188,w197],[w102,w117,w140,w158,w173,w188,w197],[w102,w140,w158,w173,w188,w197],[w117,w140,w158,w173,w188,w197],[w117,w146,w158,w173,w188,w197],[w117,w149,w158,w173,w181,w188,w197],[w117,w149,w158,w173,w188,w197,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 888) (nx := stop_x_7) (decHints stop_P 1110 [0xb6e2ae4a4e1008e1,0x11e00ffe11e0ae35,0xe36e201e10cfe46e,0x16edb08a14df9e05,0x5004e1c0277292e5,0xcc512e5e20df504e,0x2271e50cfe1c1e70,0x18e8b0e51e732e50,0xe191e16b0e4b0e,0xfe6240df110e21e,0xdf2115b2118bbe20,0xafe16e3921122234,0xdfe6330df113e50,0x13e35b0e105e38e5,0x333df8e6b1764df1,0x5c3dfe93df06fe6b,0x3df5b1e39a2df121,0xe5b1105b12e5bae,0x2e14df2e208fe6b1,0x5b3352e5b0251e5b,0xe172e5b33b90df2e,0x7720b22d53df5e40,0x1e5b1e00e5b0e0b,0x4fe400fe0aa2df7e,0xb5b011e00e5b3e20,0x2fe6b1e01e5b5e05,0xda2df1016c3df01,0x5b5b010be3df0101,0x208fe6b110011001,0xb2bf1e5b2f14df2e,0xe5b3052e5b424df5,0xe172e5b33d90df2,0xdf2e5b3e30b226e6,0xdf2e492e5b15b933,0x3df01010cc1018c3,0xea12e5b1f3df5bce,0xfeccb5f5b1100111,0xf1e5b2024df2e208,0x3002e5ba30df5b3b,0xe172e5b3372f2e5b,0x6e217fe61e016f,0xc8981e01e15e01e1,0x890e5b2e3b2e82ea,0x3df1e540df92e5b0,0xdf682df229c3dff9,0xde3df5b23b3b2ea2,0xe540df12e5b02e5b,0xe5b22124df2e206f,0x2e5b32e202e5b6b0,0x2e008fe6b7e40e97,0x206fe400fe0fa2df,0x1e5b000e5b0e02e,0xf10fe6b1e01e5b5e,0xb2df121ac3df0a3d,0x2e5bee3df5b1e31,0x2e206fe6b10e5b11,0x130df0e5b22224df,0xe172e5b32e202e5b,0x7720b22e53df5e40,0x2df7e01e5b003e0b,0x20dfe4e20dfce03b,0x1e5b000e5b0e02e,0xdf0afe11e01e5b5e,0xdf6e204fe6ee1cc3,0x95b5bae351e12a24,0xfb8e92e53e995f1e,0x3df5b23b3b23e51e,0x2e59f3df502e5bfe,0xee60df1e55f2df51,0xe56b542e5d14df5b,0xb8c572e56c532e2a,0x5fae12e50ffe10e5,0x5b5bae38e504fe6b,0x33df8e6b1864df11,0x1dc3df1a3df9e6b4,0x32f3df1e34b2df15,0xf3b90df53be6b15b,0xdf5b5b355b5be14d,0xdf2a3df06fe6bb90,0x37b2df18b1df1ec3,0x3be6b15b3be3df1e,0x524df3d90dfd90df,0xdf5b5b31d1df5b5b,0x23df6f24df6e6d90,0xe6a33df5b5b1e36b,0xb1df60d3df4a3df1,0xf3dfce3df1e3cc69,0xf3becc4f2df15b31,0xf5b5b624df372f72,0x6fe6b72f5b5b33b,0xf1e3cc151bc7a3df,0xf53be6b398f3534d,0x358af5634df33a0d,0x556e63a0df33a0df,0x1bc04e1c2e3c23df,0xe5f0e8b01010cc10,0x905e8b3a53be1c8b,0x5063df1e1c9312df,0x4df04e1c09aa4c95,0xa0cb2dfbb2df55d3,0x1c8bfbf0e8b4c4ca,0xb99f0e8b05a54cde,0x7e46bd22df2e02e8,0xe7e54df71e40c2df,0x44df5e00e7a03df2,0xf4e40e0bf1df0e03,0xb2dfdb2df1e4544d,0xfe34df6e45e70e4e,0x41e71e1dfe7ff34d,0xf422df5e01e700fe,0xb2df1e4032df650d,0x4df744c2dfeb2dfd,0xebc0e07903df7794,0xdf2af444df144df1,0xd744df01b771b2e1,0x4df01b771bbebc09,0x44df001b70033f84,0x2e4a02df202df99e,0x2df0c2df0c54dfbc,0x4df1ebc0e01e704c,0x909771b9fa1df985,0xf01b771bbebc92cf,0x1b700f81dfd54d,0xfa44df2e4302df99,0x45c2df1c2df4164d,0x9754df1e1c0e01e7,0xfe1c9771b91c1df,0x6b14e8b4c4c771b0,0x6b44df044df1e66b,0x1e33e9096c2df1bb,0xf954df992e60b13b,0x60dfae9bc5e9b54d,0x3b33b3b30e100fe5,0xb3927f994e3b0b0b,0xc44df2e46b6b10e3,0x4df010107c2df101,0x4df8e90e0a1f00f4,0xf1e018b5e907e9a5,0xf033b3b302fec50d,0xe90091df0b0b464d,0x116e3b8d1df2]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 329 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w1,w89,w117,w158,w173,w188,w197],[w3,w89,w117,w158,w173,w188,w197],[w7,w89,w117,w158,w173,w188,w197],[w11,w89,w117,w158,w173,w188,w197],[w12,w89,w117,w158,w173,w188,w197],[w18,w89,w117,w158,w173,w188,w197],[w34,w89,w117,w158,w173,w188,w197],[w45,w89,w117,w158,w173,w188,w197],[w45,w89,w158,w173,w188,w197],[w51,w89,w117,w158,w173,w188,w197],[w66,w89,w117,w158,w173,w188,w197],[w68,w89,w117,w158,w173,w188,w197],[w71,w89,w117,w158,w173,w188,w197],[w77,w89,w117,w158,w173,w188,w197],[w81,w89,w117,w158,w173,w188,w197],[w86,w89,w117,w158,w173,w188,w197],[w89,w102,w117,w158,w173,w188,w197],[w89,w102,w158,w173,w188,w197],[w89,w112,w117,w158,w173,w188,w197],[w89,w117,w149,w158,w173,w188,w197],[w89,w117,w158,w167,w173,w188,w197],[w89,w117,w158,w173,w181,w188,w197],[w89,w117,w158,w173,w184,w188,w197],[w89,w117,w158,w173,w188,w197,w212],[w89,w117,w158,w173,w188,w197,w214],[w89,w117,w158,w173,w188,w197,w217]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 329) (nx := stop_x_8) (decHints stop_P 1875 [0x6f0e6b6f1df2e6b1,0xdf0e6b112df8e6b3,0x6c6b6b18c0e6bd02,0xb1e1f11b30df6b6b,0xf1e68b7e6b04f8e6,0x1e390f680f6c0f20,0xaa0df3be6b15b18b,0x8b8b5b5b8b3aa0df,0x39f02f6b08b5b5b,0x40df08b8b06bfd7d,0xd0212dfedf2f04e7,0x8c76c0c02dfa3f0,0xf0e40df40f06c78c,0x1f1e740df030f12,0x1b771bf1fd0fd3f,0xf1e4022f05b54f5b,0xb1e742df5f432ff0,0x740df8be0f040f08,0x5b14f5b01b771bbe,0x2f6b5b05b5b044f0,0xf5b6b34fdd5bfcfb,0x4f1d5b7f1df3cff2,0xb4e930df5bee1df6,0x1e660df58f58f0e8,0xd830df8d5b58f58f,0xe930dfe3f24fc3fa,0x58fd1fa2f91fc5f1,0xb8b58f660df660df,0xe930df5d8b5bd5f5,0x6fa0f1cf03fb0f1,0x660df660df58f11f,0x930df8b5b5b8b58f,0xf660df660df58fbe,0xba8f8b8d5b8b8b58,0xdf3e6b18b5b5b8b8,0xe1df1e6b132df8f1,0x1040df7e6b3e1df2,0x6b16c6b6b18c6b6b,0x1e6be22df222df0e,0xe6b12cf11612df8b,0x51d2f0cf9e6bc2f9,0xb3d0f3f3f1e398f1,0x2f59d30a0df53be6,0xb00a0df30a0df35a,0x69fa1f06c1dfb4f6,0xdf0ebfebf42f06b,0x6c0f40df23f54e84,0x2df08b06c78c08c7,0x6afc4f08b00d032,0xb6cf5579f1e840df,0xe40080f74f01b771,0xcf59f43f23f542f1,0xbbe840df0e01e705,0x1b705a0f505771,0x1e8b332dfa9f0e8b,0x2df86f0e8b009f6b,0x8b0e1df65f1e8b23,0x8b8b0830df4e1c0e,0xf08b8b06c8b8b08c,0xf55f9f1e1c0e4fd9,0xf04e1c4c4caa4c05,0xc4caa0e9f51f551a,0x4cde1c8b44f0e8b4,0x12e8ba8f1e8b05a5,0x2df8e6b050df1e6b,0xc0e6bbf1df0e6b31,0x2df0e6b16c6b6b18,0x94f8b1e6bf22df42,0xb15f3e6b07f2e6b1,0x1dfeaf6e6b16f6e6,0x1df1e356f16af155,0x90df3be6b330f365,0x24f17f4bf3990df9,0x1990df3990df3e4f,0x1f16b1c6f149f16b,0xf4af4e78f1f40df3,0x6c30e4d36c1ebf52,0x522dfa71dfb7f8b1,0x8b96fa6f1d1032df,0x6f1d7f1a4f19f1df,0x53f635f1e6167f15,0x5e78fa7f37af1e36,0x31f125f73f52f4af,0x4d171f35cf59f43f,0xf166f171df71f10e,0xbe78f3af12df5ff8,0x6f971df89f34d4d3,0x1df46f4d34d351f0,0xf1e78f961df0afc6,0xf4d4d71febf25f73,0xdf10fe8fd6f47f71,0xdf97f1e78fc7fc71,0x4d4d71f77f98ff71,0xf87f90f83f57f71f,0xdf71f4d4d71fbe78,0x1fe9f11f481dfe71,0x5af8b8b04d71f4d7,0x1ce40df8b06b0e8b,0x1e1df0e1c412df8e,0x8b06c8b8b08c0e1c,0x1e36e6f699f6e68b,0x103af1018af04e1c,0xbe1c8be0f1e8b010,0xdfb91df15e8b3aa3,0x4e250df06b6b0050,0xf1a1f0512df1d4f0,0x6c18c08c16c08c1d,0x8b07d0622df08b0,0x6b07f6b1b91df16b,0x1df3e4192e39192e,0xf1e0101067f10199,0xa91df03773be250d,0x40df08f903700e3f,0x6f9ecf3a1dfd4f90,0x40df98b1dfe91dfc,0xe370df6c90e6b4e9,0xaf8b9180df180df1,0x8bf91dfdd9722dfa,0x6b08f93e6b96b96b,0xdf96b96b96bc2f6b,0x1e940df904f6baa1,0x3f6cfc8f1a1df21f,0xdf370df180df77f5,0xcaf2a1df180df370,0xdfbe940dfe6ff1f,0x80df370df370df18,0xf05fd1f8a1df26f1,0xdf180df370df180d,0xb8b0b30df8b8b370,0xc0e8b28f0e8b50f8,0xc1df0e1c712df5e1,0xb06c8b8b08c0e1c1,0xb96b92e6b06b90e6,0x2e1c6b1e8b09aa6,0x87fa7f0d8fda1df,0xc8b22f0e8b4c4caa,0xd0e8b4c4caa4cde1,0xb250df1e6b12e8b5,0xb1df0e6b812df8e6,0xb06c6b6b08c0e6b2,0xb18b0e6b822df6b6,0x1b6f008fe6bbaf6,0x3be6b1e01010a4f1,0x3700ad5b1df0377,0x7f0e6b202df2e6b1,0xc0e6b1940df7e6b2,0x88f6c0e6b1d70df8,0x8b0e6b922df6b6b1,0xe6b4cf6b6b0e62e1,0x1df9b1df4e6b0bf7,0x1df1e397f179f1ab,0x90df3be6b301f3bb,0xfdb1dffaf3890df8,0x90df3890df3f9fc5,0xf0e6b502df2e6b18,0xe6bb12df8e6bc91d,0xc6b6b08c0e6be7f0,0x6e1c00fe6b8b8b06,0x1c101057f101f7f0,0xf6b05e8b3aa300fe,0xdf432df102dfdc1d,0xb8fe51df6b60f632,0x6d1df9cfb6f0d4f0,0x1b991df0551dfeaf,0xf0cf2bf9b1df1b44,0xf1d1df01b771b21,0xeebf0840df42f002,0xbf76c078f52f4af4,0x91df78c0d70df8c1,0xa22df08b088f6c4,0xf3bf4eebf08b0f2f,0x4af42f09d1df4d1d,0x1e8c6c025f73f52f,0xf0bcf0cc1df06c7,0x1b771bbeebf8af0f,0xf01b700b0f2d1df0,0x51df532dff6f3b1d,0x1eebf791dff51dfd,0x1dfd2f8d1dfab1df,0x62ff7f6c8c8c6c1a,0x73f1eebfda1dfc0f,0xc8cdaf8c6c78f25f,0x1f18fbc1df591df6,0xc8c6cbeebf691dfb,0x3fdd1df7d1df6c8,0x8b8b08c6c8c6c1af,0x6b8b732df8b402df,0xf8e1df08b8b37f8b,0xdfbb1df1e1c0651d,0xc771b2a1dff3f9e1,0x40df2e8b76f8b4c4,0x1f0e1cf12df8e1c7,0xc06c8b8b08c0e1c4,0xf0ae1dfcc1df03e1,0xc84f00e7066f171d,0xf8b4c4c771b01fe1,0x6b6bbaf6b14e8b13,0x91df250df1b91df1,0x392cf1832df92e6b,0x6b19e1f1932df92e,0x4f66d1df9cf1e66b,0x2f38e1df1e3d7f6c,0xdfff1df5e050df31,0xdf341df122df1002,0x970df16c3c6f1441,0x2df18b302df6c10e,0x50df8b1c1fe2fb2,0xdf3970df970df3be,0xf3d9fc3f702df602,0x602df0970df3970d,0xb1ca12df4e1c04bf,0x6f9d802dffaf8b06,0xa02df8b4c4caa4c2,0xe12df8b8b2e40e8b,0xf7d1df08b8b63f8b,0x4caa0e71df89f095,0x8b0930df09fe1c4c,0x8b8b06c8b8b08c8b,0xe8bb02df8b4caa4c,0xb915f6b832df96b6,0xf908f96b6b4cf3e6,0x96b96b96b08f940d,0x1df2bf1e040df96b,0xfccff71df35f558d,0x2df57e1dfdcf5e1d,0x881df781dfa1f512,0xdfd80df93f981df,0xe1dfd80df870df87,0x40df99fd3fc12df9,0xf5d80df0e6b04fe0,0xf591f5802df5870d,0x1e870dfd80dfd80d,0xc22df58b912df6c5,0xdfd80df8b5b3f81f,0x6e6870dfd80df870,0xb1122df16b1c8f55,0xf3022df1e312af16,0x1df4d1df3bf1e6d8,0x1f78f131f123f59d,0x32f3ae1df1e378f3,0x840df504fef40df3,0xf595f3f90df5323f,0xf6c18c38c16c351c,0xfe5fd22df18bd12d,0x90df3f90df38b1fb,0xb916f6b932df96bf,0xbaa1df96b90bf2e6,0xb6b6b8b6b6b96b96,0xf1d1df1eb30df2e8,0x83f7af74f022df62,0xfc80dfc80df290df,0x54f5b5b76f8b290d,0xb22df919f1f1df8b,0xb30df33ff81df7d9,0xdfc80df290df06fe,0xba02df8b290dfc80,0x2dff02df8bd5f5b5,0xdff4fdd9c22df9e0,0x290df8b5b5b8bc41,0xc80df6c98c9290df,0x12df6e60e6bc80df,0xb005b5b1e36caf6c,0xfa1df06b1b22df16,0x10f8f101bcf1e40,0x1e8b040f08b84f01,0xffb0df304fee40df,0x12df005b5b03fb0d,0xb0c9f01d1d22df10,0x8c06c18c16c005b5,0xdf5b1df40f740df0,0x830dfa91df17f702,0xdf8a1df55db1df1e,0xdf270df270df080,0x56bacf8b5b5b8b08,0xb1df8cf6b5c22df,0xd1df2d1df1e830df,0xdf481df971df55d,0x80df270df270df08,0xf8b14f5b5b13f8b0,0x54f1df5f1df55f45,0x91df9af0d5d22df,0x6fe830df291df7cf,0xf8b5270df5080df0,0x5b3e8b8d5b8bb02d,0xc5080df080df8b5b,0x5b270df270df6c58,0x8d930df]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 26 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w89,w117,w158,w173,w188,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 26) (nx := stop_x_9) (decHints stop_P 48 [0x50dfe1f90ff1fd0f,0x8fb1f7d01f44f1e4,0xf88fd70dfd70df8,0x1e450dff2f0d02f3,0xf20f04fddfd2df5f,0xf88fd70dfd70df88,0x450dfc0f10ff0fe0,0xfd70dfd70df88fbe,0x88f80f1d12f22f88,0xd70df88fd70df]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17505740242071921237
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [3, 12]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 9) (p3 := 11) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127400__k13

theorem PEqualNP.Outside.V_meta_127400__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17505740242071921237 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17505740242071921237 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127400__k13.upper, PEqualNP.Outside.V_meta_127400__k13.lower⟩
