import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127114__k13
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 10127624197330734220
def w4 : Nat := 9838263505978427528
def w5 : Nat := 4919131752989213764
def w6 : Nat := 17940362863843014904
def w7 : Nat := 14178673876263027908
def w8 : Nat := 18085043209519168250
def w9 : Nat := 723401728380766730
def w10 : Nat := 5787213827046133840
def w11 : Nat := 18374966859414961920
def w12 : Nat := 18446462603027742720
def w13 : Nat := 17216961135462248174
def w14 : Nat := 1080880403494997760
def w15 : Nat := 3673304496252531450
def w16 : Nat := 6075448601311466576
def w17 : Nat := 14699973487531969536
def w18 : Nat := 5692636791740321536
def w19 : Nat := 14468034567615334600
def w20 : Nat := 3963228146148325120
def w21 : Nat := 14482108531202509050
def w22 : Nat := 12610271374108307200
def w23 : Nat := 3674993371882992384
def w24 : Nat := 6124988953138320640
def w25 : Nat := 3526372316402430192
def w26 : Nat := 18226345803934399728
def w27 : Nat := 17651002172490708212
def w28 : Nat := 12731870419501494448
def w29 : Nat := 13474975696904305408
def w30 : Nat := 3617008641903833650
def w31 : Nat := 17294086455919964160
def w32 : Nat := 18014673391583296000
def w33 : Nat := 360293467831665920
def w34 : Nat := 5764695485306654720
def w35 : Nat := 17721934948970067440
def w36 : Nat := 11596945995831746800
def w37 : Nat := 16927600444109941482
def w38 : Nat := 4539697694678990592
def w39 : Nat := 12587190073825341102
def w40 : Nat := 17510262536618963712
def w41 : Nat := 17197820544983690922
def w42 : Nat := 18062524867779689130
def w43 : Nat := 12658122850304700330
def w44 : Nat := 13889313184910721216
def w45 : Nat := 868082074056920076
def w46 : Nat := 15914838024376868060
def w47 : Nat := 3472328296227680304
def w48 : Nat := 11574427654092267680
def w49 : Nat := 5497853135693827148
def w50 : Nat := 18229723555195321596
def w51 : Nat := 17506321826814554866
def w52 : Nat := 12153149036796881064
def w53 : Nat := 2459565876494606882
def w54 : Nat := 18413248040372076424
def w55 : Nat := 12249977906276641280
def w56 : Nat := 18446727516610621680
def w57 : Nat := 3617008427155468800
def w58 : Nat := 13455271349018343936
def w59 : Nat := 18446515585744318512
def w60 : Nat := 18446742978492890880
def w61 : Nat := 6148820867675914240
def w62 : Nat := 17723341293061797120
def w63 : Nat := 13455272147882261178
def w64 : Nat := 9838300889373780616
def w65 : Nat := 14757451334060670924
def w66 : Nat := 4919150444686890308
def w67 : Nat := 3689348595698578176
def w68 : Nat := 17578661986767729648
def w69 : Nat := 217020505629328128
def w70 : Nat := 9982943851654580874
def w71 : Nat := 12297828652328593920
def w72 : Nat := 6148914326164296960
def w73 : Nat := 3689348801857008432
def w74 : Nat := 12297679118747181568
def w75 : Nat := 17361429344113668096
def w76 : Nat := 18229723349036891340
def w77 : Nat := 13889313391069151472
def w78 : Nat := 13889365961468866752
def w79 : Nat := 3472275519669534768
def w80 : Nat := 52982716575792
def w81 : Nat := 18446639212082995360
def w82 : Nat := 18446473641093696010
def w83 : Nat := 18446650250148948650
def w84 : Nat := 17361640450346250240
def w85 : Nat := 264913582878960
def w86 : Nat := 12297917687000660730
def w87 : Nat := 18229722472863562752
def w88 : Nat := 278159262022908
def w89 : Nat := 12297922102227042046
def w90 : Nat := 280375465148160
def w91 : Nat := 281406257299440
def w92 : Nat := 14757448241684217084
def w93 : Nat := 280581623578416
def w94 : Nat := 18446462809186172976
def w95 : Nat := 12288259087233755784
def w96 : Nat := 17348130476094714048
def w97 : Nat := 281251638476748
def w98 : Nat := 6144129543616877892
def w99 : Nat := 1084258154755919628
def w100 : Nat := 18432388630850633676
def w101 : Nat := 17361658025352429564
def w102 : Nat := 17361376773713952816
def w103 : Nat := 18446518678120772352
def w104 : Nat := 6148839559373590784
def w105 : Nat := 14754073788958179312
def w106 : Nat := 3688504376926679856
def w107 : Nat := 3689292520605548544
def w108 : Nat := 14757451540219101180
def w109 : Nat := 3689345503322124336
def w110 : Nat := 13527611216913742522
def w111 : Nat := 12297652773417781770
def w112 : Nat := 18446649520004508160
def w113 : Nat := 1085102528146640640
def w114 : Nat := 3472328090069250048
def w115 : Nat := 70369817935872250
def w116 : Nat := 18422817605466914560
def w117 : Nat := 17361553176610775200
def w118 : Nat := 11574515958619894000
def w119 : Nat := 18398892232440938240
def w120 : Nat := 18442521884633399280
def w121 : Nat := 67555025218437360
def w122 : Nat := 18388477864458649392
def w123 : Nat := 13511005043687472
def w124 : Nat := 18446743854666219468
def w125 : Nat := 13527593556008217258
def w126 : Nat := 9838301035402668714
def w127 : Nat := 13889366167627297008
def w128 : Nat := 18389322083230547712
def w129 : Nat := 18442520853841248000
def w130 : Nat := 18379188984066604800
def w131 : Nat := 17294087486712115440
def w132 : Nat := 18422818335611355050
def w133 : Nat := 47851476196393130
def w134 : Nat := 12297641735351828480
def w135 : Nat := 187647121205930
def w136 : Nat := 18446687779573189836
def w137 : Nat := 17361376567555522560
def w138 : Nat := 1085086035472220160
def w139 : Nat := 71776119077928960
def w140 : Nat := 12659337080509235200
def w141 : Nat := 1012762419733073422
def w142 : Nat := 17149969068787297792
def w143 : Nat := 1220494122279768304
def w144 : Nat := 1075813776603614958
def w145 : Nat := 1013009672410427118
def w146 : Nat := 18229670572478745804
def w147 : Nat := 16204198715729174752
def w148 : Nat := 17216698429492559872
def w149 : Nat := 18084767257870336000
def w150 : Nat := 17649876255403734256
def w151 : Nat := 6148909172203540560
def w152 : Nat := 16492674420480
def w153 : Nat := 6872310900584307290
def w154 : Nat := 12297834880031174570
def w155 : Nat := 4900000010143288332
def w156 : Nat := 1011636502646099466
def w157 : Nat := 18446686903399861248
def w158 : Nat := 224300372118528
def w159 : Nat := 13542530722122742768
def w160 : Nat := 12150897202622933152
def w161 : Nat := 12322036599842974464
def w162 : Nat := 12249983403834781440
def w163 : Nat := 3746767223218188528
def w164 : Nat := 8574984534393648896
def w165 : Nat := 4899991162510656512
def w166 : Nat := 6147507294877799760
def w167 : Nat := 4919127337762832448
def w168 : Nat := 13245679143948
def w169 : Nat := 18373277983784500986
def w170 : Nat := 14846905667382070794
def w171 : Nat := 18374950366740541440
def w172 : Nat := 14738254668489084040
def w173 : Nat := 9857404096456984780
def w174 : Nat := 6124983455580180480
def w175 : Nat := 12321744061030441200
def w176 : Nat := 6076574518398440532
def w177 : Nat := 12586064156738367146
def w178 : Nat := 14699960293392433152
def w179 : Nat := 14757382013288497344
def w180 : Nat := 864704322795998208
def w181 : Nat := 4918005835902239808
def w182 : Nat := 9839389423065401484
def w183 : Nat := 17215835218375274218
def w184 : Nat := 14754017507706719424
def w185 : Nat := 14757390843741259976
def w186 : Nat := 9838267921204808844
def w187 : Nat := 12297833797699415726
def w188 : Nat := 15924971278159633664
def w189 : Nat := 289360691352306692
def w190 : Nat := 17654379923751630080
def w191 : Nat := 3684563667122271010
def w192 : Nat := 14766965554206919918
def w193 : Nat := 14719114078010526788
def w194 : Nat := 18158790778715962368
def w195 : Nat := 9799982325021313024
def w196 : Nat := 2497847057451721386
def w197 : Nat := 12316969972951591662
def w198 : Nat := 12295014589755599520
def w199 : Nat := 18446738554676574970
def w200 : Nat := 57421771435671756
def w201 : Nat := 15986934255957377024
def w202 : Nat := 1229764173535182848
def w203 : Nat := 17216923606038006988
def w204 : Nat := 15987159432502824140
def w205 : Nat := 17361377598347673840
def w206 : Nat := 3689348814455579170
def w207 : Nat := 14916149567073323520
def w208 : Nat := 52355144812728506
def w209 : Nat := 18374966857988876800
def w210 : Nat := 18422818334185269930
def w211 : Nat := 18388477863301003824
def w212 : Nat := 3472540227093983472
def w213 : Nat := 13455342791504362234
def w214 : Nat := 18389322082089675264
def w215 : Nat := 57421772576539852
def w216 : Nat := 14754016683005872128
def w217 : Nat := 17361376566208102400
def w218 : Nat := 1081145318341409520
def w219 : Nat := 67555026560635120
def w220 : Nat := 18229445395663814656
def w221 : Nat := 3472540226824478880
def w222 : Nat := 18446462601596108800
def w223 : Nat := 3472275313511104512
def w224 : Nat := 18084954904991541930
def w225 : Nat := 18446744069414584320
def w226 : Nat := 3530594505204572330
def w227 : Nat := 14757395257822316680
def w228 : Nat := 14916149568230969088
def w229 : Nat := 18446744072277895850
def w230 : Nat := 14974415776319703690
def w231 : Nat := 17269879238550024106
def w232 : Nat := 3472328295958192160
def w233 : Nat := 18442521884549511920
def w234 : Nat := 13511005312127024
def w235 : Nat := 18427322002801605306
def w236 : Nat := 3688504376909902384
def w237 : Nat := 17361641479790960800
def w238 : Nat := 18229445395950141440
def w239 : Nat := 13889313185180209360
def w240 : Nat := 13889366167896781040
def w241 : Nat := 3689292520319221760
def w242 : Nat := 3472540226824499440
def w243 : Nat := 14757170082708520960
def w244 : Nat := 18229445395933298688
def w245 : Nat := 18432388630565416652
def w246 : Nat := 3472331607377977890
def w247 : Nat := 14974412466062085324
def w248 : Nat := 17307597459889893424
def w249 : Nat := 18442240478292213760
def w250 : Nat := 18229670571063937160
def w251 : Nat := 17578450067422061090
def w252 : Nat := 868294004923223244
def w253 : Nat := 18229670572209261772
def w254 : Nat := 18442520853757340160
def w255 : Nat := 3688504170751468032
def w256 : Nat := 18229723554925833452
def w257 : Nat := 14974412466331569356
def w258 : Nat := 1085086036819640320
def w259 : Nat := 4557377905728555530
def w260 : Nat := 14754017507639609536
def w261 : Nat := 3688504376640414240
def w262 : Nat := 15408315526912409600
def w263 : Nat := 6148914689804861440
def w264 : Nat := 4919131755953538116
def w265 : Nat := 18446744072648392704
def w266 : Nat := 13889101254044418048
def w267 : Nat := 14916202344789114624
def w268 : Nat := 3689348814691368960
def w269 : Nat := 14757395259776093388
def w270 : Nat := 71777214289019050
def w271 : Nat := 4557430888445127210
def w272 : Nat := 14974187289516638208
def w273 : Nat := 3472328297305632880
def w274 : Nat := 14916149567157210880
def w275 : Nat := 14916149568499408640
def w276 : Nat := 18229723553780508840
def w277 : Nat := 217020518497387010
def w278 : Nat := 14757170082422194176
def w279 : Nat := 1085367506069793450
def w280 : Nat := 17361658036889889450
def w281 : Nat := 71776120503992320
def w282 : Nat := 4557642819311413930
def w283 : Nat := 5787125522518507520
def w284 : Nat := 13455254486976735914
def w285 : Nat := 13889313183832768640
def w286 : Nat := 3689573991001008810
def w287 : Nat := 17578393774649966592
def w288 : Nat := 17578661998288347810
def w289 : Nat := 18229710309516177648
def w290 : Nat := 18374966858559310848
def w291 : Nat := 3616990980998308386
def w292 : Nat := 15914820363471342796
def w293 : Nat := 6148914690882797568
def w294 : Nat := 5832250510525092080
def w295 : Nat := 6123845237706867916
def w296 : Nat := 18446744072266754560
def w297 : Nat := 18206026382371769480
def w298 : Nat := 17316604797659443280
def w299 : Nat := 18182382192264793156
def w300 : Nat := 18446744069425725610
def w301 : Nat := 17361641478443520080
def w302 : Nat := 18229670569649128516
def w303 : Nat := 18216159773593488588
def w304 : Nat := 14973624116224786380
def w305 : Nat := 13527612320703490730
def w306 : Nat := 4919131753258697796
def w307 : Nat := 6148914690950186052
def w308 : Nat := 17222027762353630976
def w309 : Nat := 18446462602741415936
def w310 : Nat := 18446744073456844800
def w311 : Nat := 18446744072378953904
def w312 : Nat := 4042260480
def w313 : Nat := 18446744070223048752
def w314 : Nat := 18446744072850558156
def w315 : Nat := 17361641477904543792
def w316 : Nat := 3435973836
def w317 : Nat := 18085043209249680106
def w318 : Nat := 12297829383618359022
def w319 : Nat := 18085043208441215674
def w320 : Nat := 12610359335038549760
def w321 : Nat := 16927529800487840426
def w322 : Nat := 6076556857492915268
def w323 : Nat := 2863311530
def w324 : Nat := 18446744073692839680
def w325 : Nat := 4278255360
def w326 : Nat := 12587260717447442158
def w327 : Nat := 6148914691152281600
def w328 : Nat := 12297829383820454570
def w329 : Nat := 1157442765409226768
def w330 : Nat := 18446744073423220462
def w331 : Nat := 4042322160
def w332 : Nat := 13902824189954408688
def w333 : Nat := 17361641480329937088
def w334 : Nat := 18216212550151634124
def w335 : Nat := 17293822573129236480
def w336 : Nat := 1081144286285725440

def s0_T : Nat := 8391460049216894068
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 4 2 4 85 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 8970181431921507452
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,64]
def s1_QM : List Nat := [1,2,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,3,1]]
def s1_d_1 : List (List Nat) := [[w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w1,w2],[w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3761688987579986996
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16,32]
def s2_QM : List Nat := [1,2,8,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w1,w6],[w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w1,w2],[w5,w1,w2],[w1,w2,w8],[w9,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 4557392478906293328
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(23925738098196565,4,[1,2,4],false),(225176545447116,4,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[6,10,11,12,18,20,29],[2,3,7,8,13,14,15,22,23,31])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [64,1024,2048,4096,262144,1048576,536870912]
def s3_QM : List Nat := [4,8,128,256,8192,16384,32768,4194304,8388608,2147483648]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 1023 7 10 1024 1154048505100108801 (ofL [1152921504606846975,1023]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3]]
def s3_d_5 : List (List Nat) := [[w10,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 8 [570548736]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 1 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 1) (nx := s3_x_5) (decHints s3_P 27 [16149362906316682976,72090656161271825,0]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 15625477333024561368
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,16,128]
def s4_QM : List Nat := [2,4,32]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 3 3 8 73 511 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 1446803456761533460
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,16]
def s5_QM : List Nat := [1,8,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 2 4 16 17 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w13,w8],[w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w1,w8],[w5,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12306]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 16782920098433788136
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64]
def s6_QM : List Nat := [2,4,16]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1679868293765142352
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],true),(3689348814741910323,3,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,1)]),(1,[(0,0,1)]),(1,[(3,0,2)]),(0,[(3,0,2)]),(1,[(0,0,2)]),(0,[(1,0,2)]),(0,[(1,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,6,8,9,10,12],[0,1,2,5,7,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,64,256,512,1024,4096]
def s7_QM : List Nat := [1,2,4,32,128,2048,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 11 11 511 6 9 512 35253226045953 18014398509481983 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,1,3,15,8,12,19,20,11,18,6,24,25,14,17],[21,22,49,4,13,16,7,9,23,10,27,28,29,30,31,34],[35,43,47,5,26,32,33,36,37,38,39,40,41,42,44,45],[46,48,50]]
def s7_d_2 : List (List Nat) := [[w14,w15,w0],[w14,w16,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w18,w0,w1,w2],[w10,w19,w2,w11],[w20,w0,w2,w11],[w15,w0,w2,w11],[w14,w0,w17,w8],[w0,w21,w2,w11],[w0,w22,w17,w2],[w23,w10,w24,w2],[w14,w10,w24,w1],[w14,w10,w0,w17],[w16,w1,w2,w11],[w14,w25,w0,w1],[w16,w17,w2,w11],[w14,w0,w17,w26],[w14,w25,w0,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [26265]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 15 = s7_d_3.length := rfl
def s7_d_4_0 : List (List Nat) := [[w0,w1,w2,w27,w11],[w0,w28,w1,w2,w11],[w0,w29,w1,w2,w11],[w5,w10,w1,w2,w11],[w10,w1,w2,w8,w11],[w0,w19,w2,w8,w11],[w0,w19,w2,w11],[w30,w0,w2,w8,w11],[w0,w17,w2,w8,w11],[w23,w0,w2,w8,w11],[w0,w1,w31,w8,w11],[w14,w0,w1,w8,w11],[w0,w1,w2,w32,w11],[w33,w0,w1,w2,w11],[w34,w0,w1,w2,w11],[w0,w22,w1,w2,w11],[w10,w24,w1,w2,w11],[w10,w0,w17,w2,w11],[w23,w10,w0,w2,w11],[w10,w0,w1,w31,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 15) (nx := s7_x_3) (decHints s7_P 41 [7548145300413649184,4767816960341291827,1344407053632483331]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w14,w10,w0,w1,w11],[w0,w1,w2,w35,w11],[w36,w0,w1,w2,w11],[w23,w24,w0,w2],[w14,w24,w0,w1,w2],[w0,w1,w37,w2,w11],[w38,w0,w1,w2,w11],[w0,w39,w1,w2,w11],[w0,w1,w2,w40,w11],[w0,w1,w41,w2,w11],[w0,w1,w2,w26,w11],[w25,w0,w1,w2,w11],[w14,w0,w17,w1,w2],[w0,w17,w41,w2,w11],[w0,w17,w2,w26,w11],[w25,w0,w17,w2,w11],[w14,w0,w17,w2],[w0,w1,w2,w42,w11],[w14,w0,w1,w31,w2],[w0,w43,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 15) (nx := s7_x_3) (decHints s7_P 56 [12758904122000998791,6569820926517670560,15806708263336739091,13276910780194754995,2110129]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4 : List (List Nat) := (s7_d_4_0 ++ s7_d_4_1)
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append s7_l_4_0 s7_l_4_1)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 40 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w5,w0,w1,w2,w11],[w0,w1,w2,w8,w11],[w10,w0,w1,w2,w11],[w24,w0,w1,w2,w11],[w0,w44,w1,w2,w11],[w45,w0,w1,w2,w11],[w0,w17,w1,w2,w11],[w0,w17,w2,w11],[w23,w0,w2,w11],[w0,w1,w31,w2,w11],[w14,w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 40) (nx := s7_x_4) (decHints s7_P 240 [2317578180091912736,16952184661225782050,2487968327226012651,3459648637432982363,2460130546480655138,2394837600835439611,12836028714997985283,2720539331727073583,991094283769688780,1369097739540901936,3606574267127500737,216222474130501637,3836317844518273027,26235254181250421,13886861648175312400,12876474276886883857,12817661383523971781,1707166625311718695,8868005578518117483,273]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 11 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 11) (nx := s7_x_5) (decHints s7_P 26 [304873862747820546,410135910662058155]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 8536140394893047414
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,16,32,64]
def s8_QM : List Nat := [1,8,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3]]
def s8_d_1 : List (List Nat) := [[w0,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w1,w8],[w47,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12321]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 8502925840827315712
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[9,10,12,13,14],[1,2,4,8,11,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [512,1024,4096,8192,16384]
def s9_QM : List Nat := [2,4,16,256,2048,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 5 6 64 17043521 1073741823 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2016]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 6944656592455360608
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [32,64]
def s10_QM : List Nat := [2,4,16,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 2 4 16 17 255 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,3,2]]
def s10_d_1 : List (List Nat) := [[w48,w44],[w47,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w48,w1,w2],[w47,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [4896]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 13599952493558414524
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,128]
def s11_QM : List Nat := [1,2,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,3,1]]
def s11_d_1 : List (List Nat) := [[w49,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w4,w1,w2],[w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [12321]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 13583063737253805184
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (14757395258967641292,3,[2,0,3],false) := mkSlice (w := 2) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (17361641481138401520,3,[1,0,3],false) := mkSlice (w := 4) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[2,0,3],false),(17361641481138401520,3,[1,0,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[7,10,11,12,13,15],[2,3,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [128,1024,2048,4096,8192,32768]
def s12_QM : List Nat := [4,8,32,64,512,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 5 5 63 6 6 64 1090785345 68719476735 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,2,3,0,4,5]]
def s12_d_3 : List (List Nat) := [[w38,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w0,w44,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 5 [151811]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 19 [1302176178864578608,267282]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 8607636129915893620
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,16,32,256,512]
def s13_QM : List Nat := [1,2,8,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 15 5 4 16 69905 1048575 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 2094205781771558160
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18374966859414961920,3,[1,2,0],true) := mkSlice (w := 8) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[1,2,0],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,8,11],[0,3,5,6,9,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,256,2048]
def s14_QM : List Nat := [1,8,32,64,512,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 63 3 6 64 4161 262143 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,0,1,3]]
def s14_d_3 : List (List Nat) := [[w1,w13,w2,w11],[w14,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [12816]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 13021231110853801140
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,4,7],[0,3,6])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [4,16,128]
def s15_QM : List Nat := [1,8,64]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 7 3 3 8 73 511 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,4]]
def s15_d_1 : List (List Nat) := [[w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 1 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w4,w1,w2],[w0,w13,w2],[w5,w0,w2],[w5,w1,w2],[w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 1) (nx := s15_x_1) (decHints s15_P 2 [0]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 5 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 5) (nx := s15_x_2) (decHints s15_P 5 [274960]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 5129678248253343536
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,3,[1,0,2],true) := mkSlice (w := 8) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],true),(18374966859414961920,3,[1,0,2],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[(3,0,1),(3,0,2)]),(1,[(3,0,1)]),(2,[]),(0,[]),(1,[]),(1,[(3,0,2)]),(3,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,9,10,14],[0,1,2,3,6,7,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,512,1024,16384]
def s16_QM : List Nat := [1,2,4,8,64,128,2048,4096,8192,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 8 8 1023 5 10 1024 1100586419201 1125899906842623 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[5,3,0,2,4,8,9,10,7,1,6]]
def s16_d_3 : List (List Nat) := [[w47,w0,w17,w11],[w47,w23,w0,w11],[w25,w0,w1,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 3 [2338]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 3 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w47,w0,w1,w11],[w0,w17,w1,w2,w11],[w23,w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 3) (nx := s16_x_3) (decHints s16_P 22 [1172716163606712611,6963287]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 3 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (decHints s16_P 16 [9828312416118038592,7703]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 6221254864074593878
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4,16]
def s17_QM : List Nat := [1,8,32]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 7 3 3 8 73 511 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,3,1,2,5]]
def s17_d_1 : List (List Nat) := [[w0,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 1 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w0,w1,w50],[w0,w50],[w45,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 1) (nx := s17_x_1) (decHints s17_P 1 [0]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 3 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 3) (nx := s17_x_2) (decHints s17_P 5 [274960]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 6365935209750747224
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [8,16,64]
def s18_QM : List Nat := [1,2,4,32,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 3 5 32 1057 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3]]
def s18_d_1 : List (List Nat) := [[w0,w51],[w52,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 2 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w4,w0,w2],[w53,w0,w2],[w0,w2,w50],[w45,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 2) (nx := s18_x_1) (decHints s18_P 2 [16]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 4 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 4) (nx := s18_x_2) (decHints s18_P 4 [12816]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 6152573921769182562
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,4,[1,0,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[1,2,0],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,6,8,10,12],[0,2,3,4,7,9,11])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,64,256,1024,4096]
def s19_QM : List Nat := [1,4,8,16,128,512,2048]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 6 6 127 5 7 128 270549121 34359738367 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,3,2,6,0,4,5,7,8,9]]
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [4]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w4,w0,w1,w2,w11],[w0,w1,w13,w2,w11],[w53,w0,w1,w2,w11],[w5,w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 12 [2619932480288]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 4 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 4) (nx := s19_x_4) (decHints s19_P 19 [2162292837555673203,35521505]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 8629028554568398784
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [64,128,512,1024,4096,16384]
def s20_QM : List Nat := [2,4,8,16,2048,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 6 6 64 1090785345 68719476735 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 6877101567236923248
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[4,5,6,8,9,10,12],[0,2,7,13])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,64,256,512,1024,4096]
def s21_QM : List Nat := [1,4,128,8192]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 15 7 4 16 17895697 268435455 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [1504]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 1231546825481606480
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s22_B s7_B s7_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,6,8,10,16,17,18,20,24],[0,1,2,5,9,19,21,22,25,26])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,64,256,1024,65536,131072,262144,1048576,16777216]
def s22_QM : List Nat := [1,2,4,32,512,524288,2097152,4194304,33554432,67108864]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1023 9 10 1024 (ofL [1127000493261825,1049601]) (ofL [1152921504606846975,1073741823]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_7 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [122848]) s22_cfg (LevelN_nil true s22_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 17852541331059046336
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[6,9,10,13,15],[2,4,11])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [64,512,1024,8192,32768]
def s23_QM : List Nat := [4,16,2048]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 7 5 3 8 4681 32767 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 1391633519499809616
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(3689348814741910323,3,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[0,2]],[4,6,8,9,12],[0,1,2,5,7,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,64,256,512,4096]
def s24_QM : List Nat := [1,2,4,32,128,1024,2048,8192,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 2 2 511 5 9 512 68853957121 35184372088831 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,3,1,2]]
def s24_d_3 : List (List Nat) := [[w23,w0,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (decHints s24_P 4 [12816]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 16091607007031779152
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[4,6,8,9,10,12],[0,2,5,7,13])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [16,64,256,512,1024,4096]
def s25_QM : List Nat := [1,4,32,128,8192]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 31 6 5 32 34636833 1073741823 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 2107426447025968432
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,5,[3,1,2,4],false) := mkSlice (w := 1) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (18374966859414961920,4,[4,1,2,0],true) := mkSlice (w := 8) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (18374686483949813760,3,[1,2,0],true) := mkSlice (w := 24) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (56294136361779,3,[0,3,2],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,5,[3,1,2,4],false),(18374966859414961920,4,[4,1,2,0],true),(47851476196393130,3,[1,2,4],false),(18374686483949813760,3,[1,2,0],true),(281470681808895,5,[0,1,3,2],false),(1085102592571150095,4,[0,1,3,4],false),(217020518514230019,3,[0,3,4],false),(56294136361779,3,[0,3,2],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,2)]),(5,[]),(6,[]),(7,[]),(4,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,5,8,10,12,16,17,18,24,27],[0,2,6,9,11,13,14,25,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,32,256,1024,4096,65536,131072,262144,16777216,134217728]
def s26_QM : List Nat := [1,4,64,512,2048,8192,16384,33554432,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 9 9 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,5,6,1,2,3,7,8,4,9,10]]
def s26_d_5 : List (List Nat) := [[w55,w1,w2,w11,w12],[w0,w1,w2,w11,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 16 [7012704219858027264]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 2 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 2) (nx := s26_x_5) (decHints s26_P 31 [2603961439829923552,4847950894111856166,3]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 9169468756315897664
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[6,10,12],[2,3,4,7,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [64,1024,4096]
def s27_QM : List Nat := [4,8,16,128,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 31 3 5 32 1057 32767 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 1672893747911151616
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s28_B s7_B s7_L (by decide +kernel)
def s28_Z : List SliceD := [(18374966859414961920,7,[0,1,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[12,14,17,18,20,21,24,25],[1,2,4,6,8,13,19,22,27,29])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4096,16384,131072,262144,1048576,2097152,16777216,33554432]
def s28_QM : List Nat := [2,4,16,64,256,8192,524288,4194304,134217728,536870912]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_7 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [110560]) s28_cfg (LevelN_nil true s28_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 17863237543385298918
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
def s29_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[1,2,5,6,7,8,9,10,12,15],[0,3,4,11])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,32,64,128,256,512,1024,4096,32768]
def s29_QM : List Nat := [1,8,16,2048]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 15 10 4 16 73300775185 1099511627775 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [1504]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 5136076306416861744
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s30_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (1080880403494997760,3,[1,0,4],false) := mkSlice (w := 8) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (56294136361779,4,[3,0,2],false) := mkSlice (w := 0) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s30_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (5787213827046133840,4,[1,4,3],true) := mkSlice (w := 4) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (18374686483949813760,3,[1,0,2],true) := mkSlice (w := 24) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (18374966859414961920,5,[2,1,0,4],false) := mkSlice (w := 8) s30_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (67555025218437360,4,[0,1,4],true) := mkSlice (w := 4) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (3689348814741910323,6,[2,3,0,4],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (71776119077928960,3,[1,0,2],true) := mkSlice (w := 16) s30_B s4_B s4_L (by decide +kernel)
def s30_Z : List SliceD := [(2459565876494606882,4,[2,3,4],false),(23925738098196565,4,[1,2,4],false),(1080880403494997760,3,[1,0,4],false),(56294136361779,4,[3,0,2],false),(1229782938247303441,4,[3,2,4],false),(71777214294589695,6,[0,1,2,4],false),(5787213827046133840,4,[1,4,3],true),(18374686483949813760,3,[1,0,2],true),(47851476196393130,4,[1,2,4],false),(18374966859414961920,5,[2,1,0,4],false),(67555025218437360,4,[0,1,4],true),(3689348814741910323,6,[2,3,0,4],false),(187647121205930,4,[1,2,3],false),(71776119077928960,3,[1,0,2],true)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[]),(2,[]),(0,[(2,1,2)]),(3,[(2,0,1)]),(4,[(2,0,2)]),(3,[(0,0,1)]),(5,[(0,0,1),(1,1,2)]),(6,[(3,1,2),(1,3,0)]),(4,[(1,0,2)]),(3,[]),(7,[]),(8,[]),(4,[]),(0,[]),(1,[(3,0,1)]),(5,[]),(9,[]),(10,[]),(6,[(1,1,2)]),(10,[(3,0,1)]),(5,[(0,0,3),(1,1,2)]),(5,[(3,0,3),(1,1,2)]),(6,[(3,1,2)]),(11,[]),(6,[(1,0,2)]),(12,[]),(5,[(3,1,3)]),(9,[(3,2,3)]),(6,[]),(9,[(1,0,1)]),(12,[(3,0,1)]),(3,[(2,1,2)]),(5,[(3,1,2)]),(8,[(3,0,1)]),(11,[(0,0,1)]),(13,[]),(11,[(3,0,1)]),(11,[(1,0,1)]),(11,[(2,0,1)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,5,9,16,17,18,22,24,25,30],[0,1,2,6,7,8,10,11,12,13,14,15,19,20,21,23,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,512,65536,131072,262144,4194304,16777216,33554432,1073741824]
def s30_QM : List Nat := [1,2,4,64,128,256,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,268435456,536870912,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 40 40 1048575 10 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1048575]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[10,13,14,2,17,24,16,18,0,11,25,9,6,12,4,3],[1,5,26,19,15,33,29,40,42,51,55,20,52,53,56,36],[41,43,45,48,49,54,44,46,47,50,58,59,69,27,57,60],[62,70,71,30,61,63,64,65,66,67,68,72,73,74,75,82],[83,84,35,95,99,104,108,111,8,31,76,77,78,81,85,86],[87,88,89,90,91,92,93,94,102,103,105,107,109,110,118,119],[23,32,79,80,96,97,98,38,100,101,106,112,113,114,115,116],[117,120,133,7,21,22,28,34,37,39,121,122,123,124,125,126],[127,128,129,130,131,132,134]]
def s30_d_3 : List (List Nat) := [[w47,w57,w58,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [8]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w53,w47,w0,w59,w60],[w61,w1,w2,w62,w60],[w63,w50,w11,w12,w59],[w64,w65,w50,w12],[w66,w65,w50,w12],[w47,w67,w0,w68,w12],[w69,w47,w67,w0,w12],[w47,w58,w1,w12],[w47,w67,w63,w12],[w47,w67,w70,w12],[w47,w67,w0,w59],[w47,w67,w71,w12],[w47,w67,w72,w12],[w47,w67,w73,w0,w12],[w74,w1,w75,w2,w12],[w71,w1,w2,w76,w12],[w67,w0,w2,w76,w12],[w69,w0,w77,w1,w12],[w64,w78,w1,w2,w12],[w79,w64,w1,w2,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 57 [17888046392309134776,9456217037163154384,9448133345760032819,12912814091039083315,4144358646160142513,855851]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 20 = s30_d_4.length := rfl
def s30_d_5_0 : List (List Nat) := [[w53,w47,w0,w11,w12,w59],[w80,w53,w47,w0,w11,w12],[w53,w47,w0,w12,w60],[w0,w1,w2,w81,w60],[w0,w1,w2,w82,w60],[w9,w61,w1,w2,w60],[w0,w1,w2,w62,w12,w60],[w71,w1,w2,w83,w60],[w0,w1,w84,w2,w83,w60],[w61,w71,w1,w2,w60],[w61,w0,w1,w84,w2,w60],[w47,w63,w50,w11,w12],[w47,w0,w50,w11,w12,w59],[w47,w0,w50,w12,w60],[w85,w86,w1,w50,w11,w12],[w72,w1,w2,w50,w12,w60],[w0,w1,w84,w50,w12,w60],[w0,w1,w2,w87,w12,w60],[w88,w89,w1,w50,w11,w12],[w71,w1,w50,w12,w60]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 20) (nx := s30_x_4) (decHints s30_P 143 [12718166138271484705,9272912182724573312,13141700734413179312,833360242245931184,16743123102361717606,9910464551244749889,12804214990510455192,13297875286163685560,3612207800490268848,9273105353014500108,12755191999585328688,12804608107937313200,635415607473]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w72,w1,w50,w12,w60],[w0,w1,w87,w50,w12,w60],[w0,w65,w50,w12],[w63,w1,w2,w11,w12,w59],[w47,w63,w1,w11,w12,w56],[w90,w47,w63,w1,w2,w12],[w70,w1,w2,w11,w12,w59],[w90,w47,w70,w1,w2,w12],[w70,w1,w2,w12,w60],[w0,w1,w2,w59,w60],[w91,w47,w0,w1,w11,w12],[w47,w0,w92,w11,w12],[w47,w67,w0,w2,w12],[w47,w63,w1,w11,w12,w59],[w47,w63,w1,w12,w60],[w90,w47,w63,w1,w12],[w47,w70,w1,w11,w12,w59],[w47,w70,w1,w12,w60],[w90,w47,w70,w1,w12],[w93,w47,w0,w1,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 20) (nx := s30_x_4) (decHints s30_P 151 [13420461062010669115,7763162781878872888,13105508390091320139,4058575264132018973,10622596459942578955,3676735203657515832,3459666388251063635,590174083799068672,14064322963808967470,3595195539604905533,12935236313514555059,13385554741788980016,5425486712557771574,12900021551]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_2 : List (List Nat) := [[w47,w0,w1,w11,w12,w94],[w47,w0,w1,w59,w60],[w47,w67,w0,w11,w12],[w47,w71,w1,w12,w60],[w47,w72,w1,w12,w60],[w47,w67,w0,w12,w60],[w47,w67,w0,w12],[w95,w1,w96,w2,w12],[w97,w95,w1,w2,w12],[w97,w98,w1,w2,w12],[w97,w0,w1,w96,w2,w12],[w97,w99,w0,w1,w2,w12],[w0,w92,w2,w100,w12],[w97,w0,w1,w2,w101,w12],[w97,w0,w1,w102,w2,w12],[w74,w1,w2,w12,w103],[w104,w1,w2,w12,w103],[w0,w1,w75,w2,w12,w103],[w0,w105,w1,w2,w11,w12],[w106,w107,w0,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_2 : LevelN true s30_T 5 s30_d_5_2 := levelStep_fast (nl := 20) (nx := s30_x_4) (decHints s30_P 200 [4074825495953486595,1174940544560988163,3689257920346398209,9345163504055857947,3725008075861582259,14067894054364593027,3108449030124465,3675433739371088648,43922434872361772,593912993292484844,2466077287715054080,12759508880123435803,3499362403948774547,13367169205198520350,9888657633464521697,10644604699920775963,44133542601]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_3 : List (List Nat) := [[w0,w1,w108,w2,w11,w12],[w109,w110,w1,w2,w11,w12],[w86,w1,w92,w2,w11,w12],[w111,w1,w92,w2,w11,w12],[w111,w1,w2,w12,w60],[w0,w1,w2,w76,w11,w12],[w71,w1,w2,w112,w60],[w67,w71,w1,w2,w12],[w71,w1,w84,w2,w12],[w67,w72,w1,w2,w12],[w67,w0,w1,w84,w2,w12],[w113,w67,w0,w1,w2,w12],[w114,w67,w0,w1,w2,w12],[w67,w0,w1,w2,w68,w12],[w69,w67,w0,w1,w2,w12],[w67,w0,w77,w1,w2,w12],[w0,w1,w2,w76,w12,w60],[w64,w1,w65,w2,w12],[w66,w1,w65,w2,w12],[w0,w78,w1,w65,w2,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_3 : LevelN true s30_T 5 s30_d_5_3 := levelStep_fast (nl := 20) (nx := s30_x_4) (decHints s30_P 152 [10462745051611141665,12993792070157808395,11002497346755461601,12732153004787506073,8870714588004462769,4915876886234216627,4268156341823682873,233071802366769976,559293887218725635,4341385654304521524,1953272765807795008,16123416316203703083,13020386681628504496,14115332093700649908,28783]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_4 : List (List Nat) := [[w79,w0,w1,w65,w2,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_4 : LevelN true s30_T 5 s30_d_5_4 := levelStep_fast (nl := 20) (nx := s30_x_4) (decHints s30_P 6 [31957936971]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := ((s30_d_5_0 ++ s30_d_5_1) ++ (s30_d_5_2 ++ (s30_d_5_3 ++ s30_d_5_4)))
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append (LevelN_append s30_l_5_0 s30_l_5_1) (LevelN_append s30_l_5_2 (LevelN_append s30_l_5_3 s30_l_5_4)))
def s30_x_5 := toC16 s30_d_5
set_option maxHeartbeats 0 in
theorem s30_n_5 : 81 = s30_d_5.length := by decide +kernel
def s30_d_6_0 : List (List Nat) := [[w53,w47,w0,w11,w12],[w53,w0,w1,w2,w12,w60],[w0,w1,w2,w11,w12,w81],[w48,w0,w1,w2,w12,w60],[w30,w0,w2,w11,w12],[w115,w0,w1,w2,w12],[w0,w1,w2,w11,w12,w82],[w9,w61,w1,w2,w11,w12],[w9,w0,w1,w2,w12,w60],[w0,w1,w2,w116,w12],[w0,w1,w117,w2,w11,w12],[w0,w1,w2,w83,w60],[w118,w0,w1,w2,w11,w12],[w0,w1,w2,w119,w12],[w61,w0,w1,w2,w60],[w47,w0,w50,w11,w12],[w85,w0,w1,w50,w11,w12],[w88,w0,w1,w2,w11,w12],[w0,w1,w2,w50,w12,w60],[w88,w0,w1,w50,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 81) (nx := s30_x_5) (decHints s30_P 570 [1230184278312161809,12693080014815501979,829515552622493113,578787366656280579,15819738150613288960,158493594478620672,12903171674818253570,231593639707609856,3509210670807860272,1233459778415931571,12763519244865469985,13437186766045061415,12962624307186873010,3322031654312232002,2353716936234843673,2382762946896632096,1306924676226818321,12696539240259595102,52280200314486960,12936643465261105328,12817446509121878144,136239378043114166,2675737555408143390,4121639253887569445,9223405572102030003,9264054003598662108,10059225765306173584,5919158305378900329,3324538402067727906,136241577330614752,6592715701789017118,137531898646660064,3364779064103267486,1225854318009473969,11792430575466389778,2498389997312280480,729143356463061938,22827107622314032,6776338841148411909,9275176080040992266,16154460456117570312,523610655866844101,360377149584243735,135287073657200240]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w0,w1,w50,w11,w12,w60],[w0,w1,w50,w12,w60],[w90,w0,w1,w50,w12],[w47,w63,w1,w2,w11,w12],[w63,w1,w2,w11,w12],[w47,w70,w1,w2,w11,w12],[w70,w1,w2,w11,w12],[w47,w0,w1,w2,w11,w12,w59],[w0,w1,w2,w11,w12,w59],[w80,w0,w1,w2,w11,w12],[w47,w0,w1,w11,w120,w12],[w121,w47,w0,w1,w11,w12],[w47,w0,w1,w11,w12,w56],[w85,w47,w0,w1,w11,w12],[w47,w0,w1,w2,w12,w60],[w90,w47,w0,w1,w2,w12],[w47,w63,w1,w11,w12],[w47,w70,w1,w11,w12],[w47,w0,w1,w11,w122,w12],[w123,w47,w0,w1,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 81) (nx := s30_x_5) (decHints s30_P 584 [15137188583615543307,8804097811829239848,9273439887433953290,828891785777383435,8707601843959629016,15019512130476357376,5434487982984207877,2526824919692495723,2382934696751457041,4310757529084441106,1234585661152771599,2455061177087131169,12910426160355287329,3328460987391193783,3594360298743722973,3535292641534262062,6583133687531584058,361748241941650131,216178302187082259,7232782995227477253,6917582985887945476,3906374199465227844,3723161150919154339,2393194080662007923,3474249164571227410,3977656734431012659,9325661964188631,6124948506927957253,9008132822290075653,844644781798656,18233724121914663099,235367919159287299,3184048443442824075,7134233002721096416,5462139584210012007,11195393812923763499,1432275524652845931,16209318119216165393,2387490687519104545,3679374864990211873,3404456534392639777,2277416182355525142,2387360368549109297,17513007135482665651,8588667001710522482,12818215627366002739,188268603423161]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := [[w47,w0,w1,w11,w12,w59],[w80,w47,w0,w1,w11,w12],[w47,w0,w1,w11,w12,w60],[w47,w0,w1,w12,w60],[w90,w47,w0,w1,w12],[w95,w1,w2,w11,w12],[w98,w1,w2,w11,w12],[w0,w1,w96,w2,w11,w12],[w97,w0,w1,w2,w11,w12],[w95,w1,w2,w100,w12],[w98,w1,w2,w100,w12],[w0,w1,w96,w2,w100,w12],[w99,w0,w1,w2,w100,w12],[w0,w1,w2,w100,w12,w56],[w85,w0,w1,w2,w100,w12],[w0,w1,w2,w12,w124],[w97,w0,w1,w2,w100,w12],[w97,w0,w1,w2,w12],[w0,w1,w2,w12,w103],[w85,w23,w0,w1,w2,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 81) (nx := s30_x_5) (decHints s30_P 607 [12817297316540117263,2234635359642325532,2459827426603266050,14408198875263251,3328216413937336323,3533218152969150000,3481370824540365089,17884671576472814607,2233788438865294112,9223612958781931522,16168195561545052160,13234806826360320504,12730354562401351354,504719178925667510,5022660366939757422,2397517969912109854,2387490415106646546,10600983218257732114,6098456723245122483,6081063527738570326,2410732312574585429,6144704546558338322,4611768775656890452,4630897013151236100,5905378085826625044,5052790574468411876,2454991834835980833,12939719423485550113,2254650990263213635,4931709258465432645,1738189638184010916,4657571543216705826,11137949317784138660,720581461828182305,1239090444018272558,3765854078494699573,13273762455349113610,323700501005205552,7372711534325407236,5052835046982134325,9362988023469262004,484501529182150468,4921343243919056992,503845391074505184,1083960169680910347,517356221438593432,13936232806617853696,504491140960756260,474627]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := [[w125,w1,w2,w11,w12],[w126,w1,w2,w11,w12],[w0,w127,w1,w2,w11,w12],[w0,w1,w2,w128,w12],[w107,w0,w1,w2,w11,w120,w12],[w121,w107,w0,w1,w2,w11,w12],[w106,w0,w1,w2,w11,w12],[w91,w0,w1,w2,w11,w12],[w85,w0,w1,w2,w11,w12],[w0,w1,w2,w129,w12],[w109,w0,w1,w2,w11,w12],[w0,w1,w2,w12,w56,w60],[w85,w86,w1,w2,w11,w12],[w86,w1,w2,w11,w12],[w85,w111,w1,w2,w11,w12],[w111,w1,w2,w11,w12],[w85,w0,w1,w92,w2,w11,w12],[w0,w1,w92,w2,w11,w12],[w85,w0,w1,w2,w12,w60],[w85,w90,w0,w1,w2,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 81) (nx := s30_x_5) (decHints s30_P 447 [1306362823724634657,9079787578190864674,2413377839055310817,5766125149733520673,16176931941096372704,7224301697854615110,17704481642550309988,1306435709640668304,4919434196836264772,2182762004620548357,1306450593011712759,4919735119056065269,10683851439902389318,6918936750737990420,4861413561708095044,16149418844413747230,13484391014041150529,6216204436441664017,4469667463634224384,1018188982192905,17444608924904861849,14067771321591473105,10584322233050149684,1331714377139853235,5490938710557015583,4195719809688902307,18239356087259339322,3468089472791687393,6142358070853709824,3683387044241104901,6932131233290991544,229687077152790084,13166716290499758435,656966551308156421,0]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_4 : List (List Nat) := [[w0,w1,w2,w130,w12],[w71,w1,w2,w11,w12],[w72,w1,w2,w11,w12],[w67,w0,w1,w2,w11,w12],[w0,w1,w84,w2,w11,w12],[w71,w0,w1,w2,w12,w60],[w71,w1,w2,w12,w60],[w72,w1,w2,w12,w60],[w67,w0,w1,w2,w12,w60],[w67,w0,w1,w2,w12],[w0,w1,w84,w2,w12,w60],[w113,w0,w1,w2,w12,w60],[w0,w1,w65,w2,w12],[w0,w1,w2,w12,w60],[w0,w1,w131,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_4 : LevelN true s30_T 6 s30_d_6_4 := levelStep_fast (nl := 81) (nx := s30_x_5) (decHints s30_P 476 [208430029353165280,16232739165278692398,4734305418708992303,4121325895655119646,11764548060660753467,816951777462407226,208295946073704516,2387259921864600832,5063299661548352839,8374782448841548574,793490547908063300,1948663475567887974,1984359656682731443,810842235980760220,12905921299490452619,5314733488486428856,13046701281135146107,4734287819188355553,3726873502296197903,5166820134651377787,13372231895001391027,12890493150265552451,6933136887448603458,5207290316327501830,3332663938784428335,830926503992902191,233945224697869380,9225636484053229664,829645312531429344,4540836853313358019,459442078908400388,253058404510349635,5240136286408556659,320287958832726900,5434520199345756958,7358324023932400431,17830929042976997382,9224229121436156003,4818902487526162432,4611774331848386078,4612888885863932992,0]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := ((s30_d_6_0 ++ s30_d_6_1) ++ (s30_d_6_2 ++ (s30_d_6_3 ++ s30_d_6_4)))
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append s30_l_6_0 s30_l_6_1) (LevelN_append s30_l_6_2 (LevelN_append s30_l_6_3 s30_l_6_4)))
def s30_x_6 := toC16 s30_d_6
set_option maxHeartbeats 0 in
theorem s30_n_6 : 95 = s30_d_6.length := by decide +kernel
def s30_d_7_0 : List (List Nat) := [[w0,w1,w13,w2,w11,w12],[w53,w0,w1,w2,w11,w12],[w48,w0,w1,w2,w11,w12],[w0,w1,w2,w8,w11,w12],[w9,w0,w1,w2,w11,w12],[w10,w0,w1,w2,w11,w12],[w0,w1,w2,w11,w132,w12],[w133,w0,w1,w2,w11,w12],[w134,w0,w1,w2,w11,w12],[w0,w1,w2,w11,w12,w83],[w135,w0,w1,w2,w11,w12],[w61,w0,w1,w2,w11,w12],[w0,w1,w2,w50,w11,w12],[w0,w1,w50,w11,w12],[w47,w0,w1,w2,w11,w12],[w47,w0,w1,w11,w12],[w0,w1,w2,w11,w100,w12],[w0,w1,w2,w100,w12],[w23,w0,w1,w2,w12],[w0,w1,w2,w11,w12,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 95) (nx := s30_x_6) (decHints s30_P 1139 [16507190916791210469,1230069915077185821,8863614796060299542,2184293285024694395,1234374567525421393,6130900068244459873,13251221483940916757,13098068655689325474,1301912894981604786,77083535073154070,4195729983632667617,1230066930517029562,8868170488557433106,2473128352154722834,1302139672641806929,2497148835750154514,12835824509974078054,2166480699370156583,6994443581705760277,7932983060480180497,13437186972204261852,5846276728598087090,7071287353885921762,1234617486866362914,1306362827922084375,4195729989574992162,1310005617745408698,1306361793309908578,2472795403408533026,3869403910903308577,2450633728638478137,1248307786461357490,3103285902702613169,16241776198582075665,3909658968433497703,3320593381809613370,14128180962111459605,16247683512363523609,6603033723363464629,2387225703388118538,2455061228877254945,2472795131663749665,13981865035076149841,3143151568187502126,1535186676994155184,4711181998537905454,16001292766295449873,6599947191170275883,2819857075428991520,7358357066955758626,12767072870725657313,1306326544290029858,3108066626353897762,2184774323635740702,2454780728874967569,6195674239830401313,8791161126201568855,11531084716844254151,2184377745369218423,18110417902713774369,11334715894877026277,15069815294745707991,3761691176692210972,12818652040005603334,2387225707683123547,15252349322460783905,1094391683341319478,17442495194773782529,1295547933808071408,2184283169099527983,17329378653734311371,2386433230006193984,3599521132331820577,16510514276069413154,7234019472110343786,6147476194364563270,7058341301148075622,2388912289816372548,2242324627580917791,4615098567254733897,6220005766675494927,2387222633922098150,2184405209938469153,1234569181351977249,13858983496571293986,7412956903862749588,384284125890146368]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w107,w0,w1,w2,w11,w12],[w0,w1,w2,w11,w120,w12],[w121,w0,w1,w2,w11,w12],[w0,w1,w137,w2,w11,w12],[w0,w1,w2,w11,w12,w56],[w85,w0,w1,w2,w11,w12],[w138,w0,w1,w2,w11,w12],[w0,w1,w2,w11,w12,w60],[w0,w1,w2,w12,w60],[w90,w0,w1,w2,w12],[w139,w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 95) (nx := s30_x_6) (decHints s30_P 667 [16352852971038573073,436038823902708997,2399950621819936576,929186359382450465,9080065125669590357,2599736290789008058,7870737657080980500,17506710303946466406,3667691405338844207,4901154875884595770,6058507136097583860,5135306723960308852,6569400237418721348,8607271250498428515,2277101734029846483,7234596928332523119,3995572548037435494,3449845276886463287,18035237697138928,12085937847172857958,11718824353233186464,12824281480225751713,8227923719925663600,11245369386879879834,4012981361698302215,4592302813606049713,2104657961971564306,8617132335872082000,10408723875076224944,13975515233406185481,544937629884944240,2310351211220381703,434316245015203872,16883439062512713536,3317598697769958002,7159363519323528711,4805502125778166886,22309371212939073,7369655245228672215,7377264823526310368,3333313811460809828,6663927109962194535,8929365959287224000,6122560423913126592,4818940601851043776,3441014500450322447,11886941793918930691,3124097031534278374,17320122911711832923,4701831640371302192,4919413210802635330,7378936214999483463,3098509955711054304,136829851515905760,27485693470]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := (s30_d_7_0 ++ s30_d_7_1)
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append s30_l_7_0 s30_l_7_1)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 31 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 31) (nx := s30_x_7) (decHints s30_P 46 [14302513692344175797,13962825621203348940,6901295648016673874,15842210336790074637,1919571173666268]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 6291624682010466128
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[4,6,8,9,10],[0,2,5,11])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [16,64,256,512,1024]
def s31_QM : List Nat := [1,4,32,2048]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 15 5 4 16 69905 1048575 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 16100614343727570800
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (17361641481138401520,4,[1,3,0],true) := mkSlice (w := 4) s32_B s10_B s10_L (by decide +kernel)
def s32_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[1,3,0],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[4,5,6,8,9,12,15],[0,1,2,7,13])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,32,64,256,512,4096,32768]
def s32_QM : List Nat := [1,2,4,128,8192]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 3 3 31 7 5 32 1108378657 34359738367 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2]]
def s32_d_5 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 15 [16150717908338610656,7713]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 17725982319992329984
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s33_B s32_B s32_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[8,9,10,12,16,17,18,24,29,31],[0,1,2,4,11,13,25,27])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [256,512,1024,4096,65536,131072,262144,16777216,536870912,2147483648]
def s33_QM : List Nat := [1,2,4,16,2048,8192,33554432,134217728]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [151520]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 18365959522719170272
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
def s34_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[5,6,9,10,12],[1,2,4,8])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [32,64,512,1024,4096]
def s34_QM : List Nat := [2,4,16,256]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 15 5 4 16 69905 1048575 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [736]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 18194820125499128960
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s35_B s6_B s6_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[7,10,11,12,13,14],[3,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [128,1024,2048,4096,8192,16384]
def s35_QM : List Nat := [8,32,64,256,512]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 31 6 5 32 34636833 1073741823 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [992]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 18329333828316749824
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s36_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (6148914691236517205,5,[3,1,2,4],false) := mkSlice (w := 0) s36_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (71776119077928960,4,[0,2,1],false) := mkSlice (w := 16) s36_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (3689348814741910323,6,[3,0,2,4],false) := mkSlice (w := 0) s36_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s36_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (18446462603027742720,5,[0,2,3,1],false) := mkSlice (w := 16) s36_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (71777214294589695,5,[0,2,1,4],false) := mkSlice (w := 0) s36_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s36_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_9 : SliceProp true s36_R s36_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s36_B s4_B s4_L (by decide +kernel)
def s36_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false),(6148914691236517205,5,[3,1,2,4],false),(71776119077928960,4,[0,2,1],false),(9838263505978427528,3,[2,3,4],false),(3689348814741910323,6,[3,0,2,4],false),(6124988953138320640,4,[1,2,4],false),(18446462603027742720,5,[0,2,3,1],false),(71777214294589695,5,[0,2,1,4],false),(14757395258967641292,4,[0,2,3,4],false),(3472328296227680304,3,[0,3,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_9
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[(1,0,2)]),(3,[]),(4,[]),(5,[]),(6,[(1,0,3)]),(7,[(1,0,2)]),(8,[]),(4,[(0,0,2)]),(7,[]),(0,[]),(2,[]),(9,[]),(2,[(1,1,2)]),(6,[]),(4,[(3,0,2)]),(4,[(0,2,3)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[13,14,17,18,19,20,22,25,26,28,30,31],[2,3,5,6,9,10,11,12,16,23,24])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [8192,16384,131072,262144,524288,1048576,4194304,33554432,67108864,268435456,1073741824,2147483648]
def s36_QM : List Nat := [4,8,32,64,512,1024,2048,4096,65536,8388608,16777216]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 18 18 2047 12 11 2048 (ofL [36046397799139329,1126449931223104,2]) (ofL [1152921504606846975,1152921504606846975,4095]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[1,4,5,11,3,10,0,13,15,8,2,7,12,9,19,18],[6,21,20,22,24,25,26,23,14,29,31,32,17,27,28,30],[16,33,34]]
def s36_d_4 : List (List Nat) := [[w140,w13,w2,w11,w12],[w10,w13,w31,w2,w12],[w118,w13,w2,w11,w12],[w138,w61,w13,w2,w11],[w141,w0,w142,w2,w12],[w143,w0,w13,w2,w12],[w144,w0,w13,w2,w12],[w145,w0,w2,w11,w12],[w121,w0,w2,w146,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 9 [5979283462]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 9 = s36_d_4.length := rfl
def s36_d_5 : List (List Nat) := [[w10,w13,w2,w11,w12],[w61,w13,w2,w11,w12],[w0,w147,w13,w2,w11,w12],[w141,w0,w13,w2,w11,w12],[w0,w142,w13,w2,w12],[w0,w148,w13,w2,w11,w12],[w0,w13,w31,w2,w12],[w0,w13,w137,w2,w11,w12],[w138,w0,w13,w2,w11,w12],[w0,w1,w2,w149,w11,w12],[w0,w140,w1,w2,w11,w12],[w10,w0,w1,w31,w2,w12],[w118,w0,w1,w2,w11,w12],[w138,w61,w0,w1,w2,w11],[w121,w0,w1,w137,w2,w12],[w0,w137,w2,w146,w11,w12],[w0,w2,w146,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 9) (nx := s36_x_4) (decHints s36_P 111 [2572193399057022993,12980500328350200849,114291214457877157,7215937746333548726,12872431890885030070,7393516004663406770,12011300337357504682,1975681314920811289,52876930899737530]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 17 = s36_d_5.length := rfl
def s36_d_6 : List (List Nat) := [[w0,w13,w2,w11,w12],[w0,w1,w2,w8,w11,w12],[w10,w0,w1,w2,w11,w12],[w61,w0,w1,w2,w11,w12],[w0,w1,w31,w2,w12],[w121,w0,w1,w2,w12],[w0,w1,w137,w2,w11,w12],[w138,w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 17) (nx := s36_x_5) (decHints s36_P 245 [4277863294379622673,14668899683680041339,13452448240713307577,301184871017723317,3684882663955044628,3819080594642993861,288235547355808851,14155967639430542336,266838300809179732,3438535355429684224,12858373226630388523,13448560690962573870,1980072770748625714,8192865475938703843,4629731939609676892,3699857803238468753,542835539705968757,6283426758382915652,8823038202714241141,2184]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 8 = s36_d_6.length := rfl
def s36_d_7 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 8) (nx := s36_x_6) (decHints s36_P 34 [218336874418227985,14642200031661852677,3656539212213]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 6872348378468940912
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s37_B s19_B s19_L (by decide +kernel)
def s37_Z : List SliceD := [(12297829382473034410,6,[2,1,3,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[4,5,6,10,11,12,14,16,17,18,20,24],[0,2,3,7,8,15,21])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [16,32,64,1024,2048,4096,16384,65536,131072,262144,1048576,16777216]
def s37_QM : List Nat := [1,4,8,128,256,32768,2097152]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 127 12 7 128 (ofL [72624976668147841,132104]) (ofL [1152921504606846975,16777215]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_6 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [135136]) s37_cfg (LevelN_nil true s37_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 17511388453705937668
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s38_B s8_B s8_L (by decide +kernel)
def s38_Z : List SliceD := [(14757395258967641292,4,[2,3,0],true)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[],[2,8,9,14,15],[0,1,3,6,10,11])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [4,256,512,16384,32768]
def s38_QM : List Nat := [1,2,8,64,1024,2048]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 63 5 6 64 17043521 1073741823 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [2272]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 8609887964089841532
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s39_B s1_B s1_L (by decide +kernel)
def s39_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[],[2,3,4,5,6,8,9,10],[0,7,11])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [4,8,16,32,64,256,512,1024]
def s39_QM : List Nat := [1,128,2048]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 7 8 3 8 2396745 16777215 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [1248]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 1243012464019247424
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s40_B s5_B s5_L (by decide +kernel)
def s40_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[],[6,8,12],[0,2,4,7,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [64,256,4096]
def s40_QM : List Nat := [1,4,16,128,512,1024,8192,16384]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 255 3 8 256 65793 16777215 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_4 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [2016]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T : Nat := 6292750599097440084
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s41_B s0_B s0_L (by decide +kernel)
def s41_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[],[2,4,8,9],[0,1,3,5])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [4,16,256,512]
def s41_QM : List Nat := [1,2,8,32]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 15 4 4 16 4369 65535 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 1 [0]) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 4 := lowSearch s41_B s41_l_3 (by decide +kernel)

def s42_T : Nat := 17872807838624577544
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (12297829382473034410,3,[2,3,1],false) := mkSlice (w := 1) s42_B s4_B s4_L (by decide +kernel)
def s42_Z : List SliceD := [(12297829382473034410,3,[2,3,1],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[],[3,11,13,14],[1,2,7,8])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [8,2048,8192,16384]
def s42_QM : List Nat := [2,4,128,256]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 15 4 4 16 4369 65535 s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_3 : LevelN true s42_T 3 s42_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 1 [0]) s42_cfg (LevelN_nil true s42_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 4 := lowSearch s42_B s42_l_3 (by decide +kernel)

def s43_T : Nat := 18325426507588107856
def s43_R : List Nat := [0,1,2,3]
def s43_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
def s43_Z : List SliceD := []
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := fun _ h => by cases h
def s43_C : List (Nat × List (Nat × Nat × Nat)) := []
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[],[4,6,9,10,13],[0,2,5,7,8])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide)) (by decide +kernel)
def s43_PM : List Nat := [16,64,512,1024,8192]
def s43_QM : List Nat := [1,4,32,128,256]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 0 0 31 5 5 32 1082401 33554431 s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := []
def s43_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_3 : LevelN true s43_T 3 s43_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 0 []) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 4 := lowSearch s43_B s43_l_3 (by decide +kernel)

def s44_T : Nat := 9182979761359585136
def s44_R : List Nat := [0,1,2,3]
def s44_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s44_B s0_B s0_L (by decide +kernel)
def s44_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[],[4,5,6,8,11,13,14],[0,7])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [16,32,64,256,2048,8192,16384]
def s44_QM : List Nat := [1,128]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 1 1 3 7 2 4 5461 16383 s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0]]
def s44_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_l_3 : LevelN true s44_T 3 s44_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 1 [0]) s44_cfg (LevelN_nil true s44_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 4 := lowSearch s44_B s44_l_3 (by decide +kernel)

def s45_T : Nat := 8592999207785232192
def s45_R : List Nat := [0,1,2,3]
def s45_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
def s45_Z : List SliceD := []
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := fun _ h => by cases h
def s45_C : List (Nat × List (Nat × Nat × Nat)) := []
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[],[6,9,10],[2,4,5,7,11])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide)) (by decide +kernel)
def s45_PM : List Nat := [64,512,1024]
def s45_QM : List Nat := [4,16,32,128,2048]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 0 0 31 3 5 32 1057 32767 s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := []
def s45_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_l_3 : LevelN true s45_T 3 s45_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 0 []) s45_cfg (LevelN_nil true s45_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 4 := lowSearch s45_B s45_l_3 (by decide +kernel)

def s46_T : Nat := 1972320794635605840
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (1080880403494997760,4,[0,4,1],true) := mkSlice (w := 8) s46_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_1 : SliceProp true s46_R s46_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s46_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_2 : SliceProp true s46_R s46_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s46_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_3 : SliceProp true s46_R s46_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s46_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_4 : SliceProp true s46_R s46_T (18374686483949813760,3,[0,2,1],true) := mkSlice (w := 24) s46_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_5 : SliceProp true s46_R s46_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s46_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_6 : SliceProp true s46_R s46_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s46_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_7 : SliceProp true s46_R s46_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s46_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_8 : SliceProp true s46_R s46_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s46_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_9 : SliceProp true s46_R s46_T (14757170082422194176,3,[0,2,3],true) := mkSlice (w := 18) s46_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_10 : SliceProp true s46_R s46_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s46_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_11 : SliceProp true s46_R s46_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s46_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_12 : SliceProp true s46_R s46_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s46_B s0_B s0_L (by decide +kernel)
def s46_Z : List SliceD := [(1080880403494997760,4,[0,4,1],true),(4919131752989213764,4,[3,2,4],false),(361700864190383365,4,[1,3,4],false),(868082074056920076,4,[0,3,4],false),(18374686483949813760,3,[0,2,1],true),(57421771435671756,3,[0,2,4],false),(93823560602965,4,[1,2,3],false),(1085102592571150095,6,[1,0,3,4],false),(281470681808895,7,[0,1,2,3],false),(14757170082422194176,3,[0,2,3],true),(225176545447116,4,[0,2,3],false),(56294136361779,3,[0,2,3],false),(14355442858917939,3,[0,2,4],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_12
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(1,[(1,1,2)]),(0,[]),(0,[(0,1,2)]),(2,[(0,0,1)]),(3,[]),(4,[]),(5,[]),(6,[(0,0,2)]),(7,[]),(2,[]),(8,[]),(8,[(3,0,1),(1,1,2)]),(1,[]),(8,[(0,1,3)]),(8,[(1,0,3),(2,4,2)]),(8,[(3,1,3),(3,0,3)]),(8,[(3,0,3),(1,2,3)]),(9,[]),(3,[(1,0,1)]),(3,[(3,0,1)]),(8,[(0,1,3),(3,1,3)]),(10,[(1,0,2)]),(8,[(0,1,3),(1,2,3)]),(8,[(1,0,2),(0,4,1)]),(8,[(0,0,1),(3,4,3)]),(11,[]),(12,[]),(8,[(3,0,1)]),(8,[(0,1,3),(1,0,2)]),(8,[(3,1,3)]),(8,[(1,0,3),(0,4,1)]),(8,[(3,0,3),(1,4,2)]),(8,[(0,1,3),(1,4,0)]),(8,[(0,1,3),(3,2,3)]),(8,[(1,2,3),(2,4,0)]),(8,[(2,0,2)]),(8,[(3,0,2)]),(2,[(0,0,2)]),(8,[(1,1,2)]),(8,[(1,2,3)]),(8,[(0,0,1)]),(8,[(1,0,1)]),(8,[(2,0,1)]),(8,[(1,0,2)]),(8,[(3,0,3)]),(8,[(0,0,3)]),(8,[(1,0,3)]),(8,[(2,0,3)]),(8,[(2,1,2)]),(8,[(1,1,3)]),(8,[(2,1,3)]),(8,[(3,2,3)])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[4,6,8,9,10,12,16,17,18,19,20,22,24,25,27,28],[0,1,2,3,7,11,13,14,15,21,23,26,30,31])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [16,64,256,512,1024,4096,65536,131072,262144,524288,1048576,4194304,16777216,33554432,134217728,268435456]
def s46_QM : List Nat := [1,2,4,8,128,2048,8192,16384,32768,2097152,8388608,67108864,1073741824,2147483648]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 53 53 16383 16 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,1073807364]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[5,10,2,9,13,6,1,4,7,11,14,26,18,0,30,16],[8,28,27,56,45,61,20,23,34,57,59,60,62,64,66,68],[53,63,65,67,70,71,72,100,101,36,54,55,58,21,69,73],[74,75,3,15,76,94,102,19,81,82,84,85,86,87,89,90],[33,92,104,111,112,117,35,12,22,24,77,78,79,80,88,93],[95,103,105,106,110,113,118,119,125,128,44,52,17,25,83,91],[96,97,98,99,107,108,109,114,115,116,120,121,122,123,124,126],[127,129,131,132,37,39,40,41,42,47,49,51,29,31,32,130],[133,134,135,136,137,138,139,38,140,141,43,46,48,50]]
def s46_d_4_0 : List (List Nat) := [[w0,w1,w150,w11,w56],[w9,w17,w41,w11,w56],[w9,w151,w17,w11,w56],[w152,w9,w0,w17,w56],[w151,w153,w1,w11,w56],[w9,w154,w1,w11,w56],[w23,w24,w0,w35,w56],[w151,w1,w35,w11,w56],[w23,w24,w151,w2,w56],[w155,w0,w2,w11,w56],[w156,w0,w1,w11,w56],[w14,w0,w41,w26,w12],[w90,w0,w41,w2,w157],[w158,w0,w41,w2,w60],[w156,w0,w17,w120,w12],[w156,w0,w17,w11,w56],[w0,w17,w150,w11,w56],[w0,w159,w17,w2,w12],[w14,w160,w17,w26,w12],[w14,w16,w17,w26,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_4_0 : LevelN true s46_T 4 s46_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 5 [6432299]) s46_cfg (LevelN_nil true s46_T 3) rfl rfl (by decide +kernel)
def s46_d_4_1 : List (List Nat) := [[w16,w161,w17,w2,w12],[w90,w16,w17,w2,w12],[w162,w0,w17,w2,w56],[w152,w163,w0,w17,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_4_1 : LevelN true s46_T 4 s46_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 1 [125]) s46_cfg (LevelN_nil true s46_T 3) rfl rfl (by decide +kernel)
def s46_d_4 : List (List Nat) := (s46_d_4_0 ++ s46_d_4_1)
theorem s46_l_4 : LevelN true s46_T 4 s46_d_4 := (LevelN_append s46_l_4_0 s46_l_4_1)
def s46_x_4 := toC16 s46_d_4
theorem s46_n_4 : 24 = s46_d_4.length := rfl
def s46_d_5_0 : List (List Nat) := [[w164,w0,w17,w2,w12],[w165,w164,w0,w2,w12],[w0,w1,w2,w150,w11,w12],[w165,w0,w1,w2,w120,w12],[w165,w0,w1,w2,w11,w56],[w5,w0,w2,w26,w11,w12],[w5,w0,w17,w2,w120,w12],[w5,w0,w17,w2,w11,w56],[w5,w166,w1,w2,w11,w12],[w167,w0,w1,w2,w11,w56],[w5,w151,w1,w2,w11,w56],[w168,w5,w0,w2,w11,w56],[w1,w41,w2,w8,w11,w12],[w0,w1,w2,w169,w11,w12],[w17,w41,w2,w8,w11,w12],[w0,w17,w2,w169,w11,w12],[w0,w17,w170,w2,w11,w12],[w9,w17,w41,w2,w11,w12],[w9,w0,w17,w11,w56],[w9,w151,w1,w11,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_5_0 : LevelN true s46_T 5 s46_d_5_0 := levelStep_fast (nl := 24) (nx := s46_x_4) (decHints s46_P 74 [9683838192217163271,6657941693486446455,1586269849310860899,13126590085984207089,3772410000112738,6653204961458]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_d_5_1 : List (List Nat) := [[w9,w0,w1,w171,w11,w56],[w152,w9,w0,w1,w11,w56],[w0,w172,w41,w2,w11,w12],[w173,w0,w1,w2,w120,w12],[w173,w0,w1,w2,w11,w56],[w23,w24,w0,w2,w35,w12],[w24,w0,w1,w35,w11,w56],[w0,w1,w35,w11,w56],[w23,w24,w0,w2,w56],[w174,w0,w1,w2,w11,w56],[w0,w175,w1,w2,w11,w56],[w24,w151,w1,w2,w11,w56],[w152,w24,w0,w1,w2,w56],[w52,w17,w2,w11,w12],[w176,w17,w2,w11,w12],[w0,w177,w1,w2,w11,w12],[w45,w0,w41,w2,w11,w12],[w0,w17,w41,w2,w11,w12],[w156,w0,w1,w2,w11,w12],[w0,w1,w41,w2,w120,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_5_1 : LevelN true s46_T 5 s46_d_5_1 := levelStep_fast (nl := 24) (nx := s46_x_4) (decHints s46_P 71 [12835928637409710477,11034395309286338879,3077689306445390822,12776925556314749259,1953223041288843034,7092163161103786086]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_d_5_2 : List (List Nat) := [[w14,w0,w1,w41,w2,w12],[w0,w1,w41,w2,w11,w56],[w16,w17,w1,w2,w11,w12],[w160,w1,w2,w26,w11,w12],[w16,w0,w1,w2,w11,w12],[w16,w1,w2,w26,w11,w12],[w16,w1,w2,w11,w12],[w0,w17,w2,w11,w103],[w0,w17,w2,w103],[w0,w178,w1,w2,w11,w56],[w163,w0,w1,w2,w11,w56],[w0,w17,w179,w2,w11,w56],[w0,w41,w2,w26,w11,w12],[w180,w0,w41,w2,w11,w12],[w0,w41,w2,w11,w12,w157],[w158,w0,w41,w2,w11,w12],[w156,w0,w17,w2,w11,w12],[w0,w17,w41,w2,w120,w12],[w14,w0,w17,w41,w2,w12],[w0,w17,w41,w2,w11,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_5_2 : LevelN true s46_T 5 s46_d_5_2 := levelStep_fast (nl := 24) (nx := s46_x_4) (decHints s46_P 74 [3104998552069613094,6043924159599625262,316766964647478814,12835298383746116894,1110078470688081873,14035059275484152781,311407]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_d_5_3 : List (List Nat) := [[w138,w0,w17,w41,w2,w11],[w0,w17,w41,w2,w12,w60],[w90,w0,w17,w41,w2,w12],[w0,w17,w2,w150,w11,w12],[w165,w0,w2,w26,w11,w12],[w165,w0,w17,w2,w120,w12],[w165,w0,w17,w2,w11,w56],[w160,w17,w2,w26,w11,w12],[w160,w17,w2,w11,w12],[w16,w0,w17,w2,w11,w12],[w16,w17,w2,w26,w11,w12],[w16,w17,w2,w11,w12],[w14,w0,w17,w26,w12],[w90,w0,w17,w2,w26,w12],[w0,w177,w17,w2,w11,w12],[w151,w0,w17,w2,w11,w56],[w0,w178,w17,w2,w11,w56],[w163,w0,w17,w2,w11,w56],[w152,w0,w17,w2,w56],[w23,w151,w0,w2,w11,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_5_3 : LevelN true s46_T 5 s46_d_5_3 := levelStep_fast (nl := 24) (nx := s46_x_4) (decHints s46_P 87 [15576680512327990477,3125566017387394563,12819327145356214966,5560743961438848437,14423905915738401723,15135091318111210442,12848780526513926358,12348981408600629804]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_d_5_4 : List (List Nat) := [[w181,w166,w1,w2,w11,w12],[w166,w182,w1,w2,w11,w12],[w0,w1,w183,w2,w11,w12],[w0,w184,w183,w2,w11,w12],[w0,w185,w2,w11,w56],[w186,w0,w1,w2,w11,w56],[w162,w0,w1,w2,w11,w56],[w0,w187,w1,w2,w11,w56],[w0,w154,w1,w2,w11,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_5_4 : LevelN true s46_T 5 s46_d_5_4 := levelStep_fast (nl := 24) (nx := s46_x_4) (decHints s46_P 16 [3921894269536068114,9253334]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_d_5 : List (List Nat) := ((s46_d_5_0 ++ s46_d_5_1) ++ (s46_d_5_2 ++ (s46_d_5_3 ++ s46_d_5_4)))
theorem s46_l_5 : LevelN true s46_T 5 s46_d_5 := (LevelN_append (LevelN_append s46_l_5_0 s46_l_5_1) (LevelN_append s46_l_5_2 (LevelN_append s46_l_5_3 s46_l_5_4)))
def s46_x_5 := toC16 s46_d_5
set_option maxHeartbeats 0 in
theorem s46_n_5 : 89 = s46_d_5.length := by decide +kernel
def s46_d_6_0 : List (List Nat) := [[w0,w1,w2,w54,w12],[w164,w0,w1,w2,w11,w12],[w164,w0,w1,w2,w12],[w4,w0,w17,w2,w11,w12],[w0,w17,w13,w2,w11,w12],[w0,w1,w142,w2,w11,w12],[w0,w1,w188,w2,w11,w12],[w53,w0,w17,w2,w11,w12],[w189,w0,w1,w2,w11,w12],[w165,w0,w1,w2,w11,w12],[w45,w5,w0,w2,w11,w12],[w5,w0,w17,w2,w11,w12],[w5,w0,w1,w2,w11,w120,w12],[w5,w0,w1,w2,w11,w56],[w0,w17,w1,w2,w8,w11,w12],[w0,w17,w2,w8,w11,w12],[w23,w0,w2,w8,w11,w12],[w33,w0,w1,w2,w11,w12],[w0,w1,w2,w190,w11,w12],[w9,w0,w17,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_6_0 : LevelN true s46_T 6 s46_d_6_0 := levelStep_fast (nl := 89) (nx := s46_x_5) (decHints s46_P 502 [2873689518452518881,3536240518415638814,7234408578903529745,4747176096926261572,6593885039300470524,8574921955902238689,14443650318917464610,2193781295404447141,1953205475358104411,12804543327456231904,72383067801784433,6413178660885235712,180247415183499413,10761651687050315806,157071863190761953,1160551282205394184,797582820689581585,6441897946366902544,4928768353510324117,3546596852378415284,1156017776864854321,1303792221309055331,11837186500673668882,3128111672269397,10019958369193495307,1153132313167667378,14277232373285348113,1639610439107175777,4328377516197675201,31568679641220888,8477430852856859760,1721844570869546,2573054785578098754,2385031559222132865,2451088568577367570,588095324270179366,11288090145305607536,2498472095407679239,1458]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_d_6_1 : List (List Nat) := [[w9,w0,w1,w11,w56],[w55,w0,w17,w2,w11,w12],[w23,w0,w2,w132,w12],[w0,w172,w1,w2,w11,w12],[w0,w172,w2,w11,w12],[w191,w0,w2,w11,w12],[w0,w192,w2,w11,w12],[w0,w193,w2,w11,w12],[w173,w0,w1,w2,w11,w12],[w24,w0,w1,w2,w35,w11,w12],[w0,w1,w2,w35,w11,w12],[w24,w0,w17,w2,w11,w12],[w23,w24,w0,w2,w11,w12],[w23,w24,w0,w2,w12],[w24,w0,w1,w2,w120,w12],[w14,w24,w0,w1,w2,w12],[w24,w0,w1,w2,w11,w56],[w52,w1,w2,w11,w12],[w176,w1,w2,w11,w12],[w0,w17,w2,w50,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_6_1 : LevelN true s46_T 6 s46_d_6_1 := levelStep_fast (nl := 89) (nx := s46_x_5) (decHints s46_P 518 [13595831886309888819,6711718457135729350,8476460740130664994,2442784856311998346,2644424714588922926,2626852112379823702,10761639454964916786,805621332367795682,16310759624616408791,2472438973987139655,16160699000350059232,16239419506707996199,6215018201548398119,13273375985096621590,4920558149473165616,795994709742217403,16218016420377802776,792835505825976627,1234535293807759904,2337517888721195825,2460973691666310914,4764316101622516516,4275388455688610379,7225503000352925218,4951186906431120964,16479374857640129718,5414653086891655713,1385376615729771229,1365172471592002142,2891634359227585299,66166539905677441,1382906485219999503,1301841632365469393,2643914097768463633,1576278492675182607,4802691246176382,72081900942046785,4504703456903695,4767981753184952,144157932180868868,7281641984]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_d_6_2 : List (List Nat) := [[w0,w1,w2,w194,w11,w12],[w180,w0,w1,w2,w11,w12],[w45,w0,w17,w2,w11,w12],[w0,w17,w1,w41,w2,w11,w12],[w0,w1,w41,w2,w11,w12],[w0,w17,w1,w2,w26,w11,w12],[w0,w1,w2,w26,w11,w12],[w23,w0,w17,w2,w11,w12],[w23,w0,w17,w2,w12],[w0,w17,w1,w2,w120,w12],[w14,w0,w17,w1,w2,w12],[w0,w17,w1,w2,w11,w56],[w195,w0,w17,w2,w11,w12],[w0,w17,w41,w2,w11,w12],[w196,w0,w17,w2,w11,w12],[w165,w0,w17,w2,w11,w12],[w0,w17,w2,w26,w11,w12],[w180,w0,w17,w2,w11,w12],[w0,w17,w2,w120,w12],[w14,w0,w17,w2,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_6_2 : LevelN true s46_T 6 s46_d_6_2 := levelStep_fast (nl := 89) (nx := s46_x_5) (decHints s46_P 601 [2319408921120424256,1957189610973966816,10761632818973389297,3603073696981319856,720578139939418672,2585119010730479365,8359246474173449227,2388828117948449908,1100081604550784113,10761633953685126197,2252051669179299343,2251937801189381,8283860326488928541,9223938298801424431,8088629140295516192,2757969517782782944,3260047257590947906,991591126137840050,5051739022874134046,1098318458777686496,16155258637571356854,144204020884570147,153931778263075616,9440243010869785010,12470468309016502320,3459611550292147889,631145969859840,9761300585055061775,16683487351158540144,14449931862738368097,4920217167245904328,2486183758582184239,2274590557579400608,8575996596296073978,8608762055562371584,8593141160277341800,8681345395714482928,17873454624878539448,1112943309262813361,4545248354803593082,17429636642091709426,4896157551374361297,6169931661304157175,8659894318523777530,6286497460443379999,3221583027492752567,26507798913359906,2452342004850052640,9368281012426496880,2337033533659]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_d_6_3 : List (List Nat) := [[w0,w17,w2,w11,w56],[w0,w197,w1,w2,w11,w12],[w0,w1,w2,w11,w103],[w23,w0,w2,w11,w103],[w23,w0,w2,w11,w56],[w198,w1,w2,w11,w12],[w166,w0,w1,w2,w11,w12],[w166,w1,w2,w11,w12],[w0,w184,w1,w2,w11,w12],[w0,w184,w2,w11,w12],[w106,w0,w2,w11,w12],[w0,w1,w2,w11,w56,w199],[w151,w0,w1,w2,w11,w56],[w0,w179,w1,w2,w11,w56],[w168,w0,w1,w2,w11,w56],[w0,w1,w2,w171,w11,w56],[w152,w0,w1,w2,w11,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_6_3 : LevelN true s46_T 6 s46_d_6_3 := levelStep_fast (nl := 89) (nx := s46_x_5) (decHints s46_P 476 [2354294229296451831,4548075013944071966,16330582222581331286,4689406253076739057,2747922932402565667,4928158579169298494,4268864669904553558,15910212547054033888,7306041759310560000,467814151514062340,4268858565171466978,1609548554856960482,3536182227229663870,16261121329080111921,5697373146958602530,1234569182490377141,17573628631865187087,16290119228336068016,3467965257372618515,152569700473307904,826497874082663170,153134986380313120,2314862668353110562,16320485183488918048,5972087737485252162,1175528103441290577,126471403676288277,17092033158204073200,2000127563788930850,10660446920428835325,10593979304442073521,31791142221823289,1573147691131273296,3170539782769935621,5858379737784976736,2491496793188851409,366450669062595922,17464148077294277040,2460463079355456256]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_d_6 : List (List Nat) := ((s46_d_6_0 ++ s46_d_6_1) ++ (s46_d_6_2 ++ s46_d_6_3))
theorem s46_l_6 : LevelN true s46_T 6 s46_d_6 := (LevelN_append (LevelN_append s46_l_6_0 s46_l_6_1) (LevelN_append s46_l_6_2 s46_l_6_3))
def s46_x_6 := toC16 s46_d_6
set_option maxHeartbeats 0 in
theorem s46_n_6 : 77 = s46_d_6.length := by decide +kernel
def s46_d_7_0 : List (List Nat) := [[w4,w0,w1,w2,w11,w12],[w0,w1,w13,w2,w11,w12],[w53,w0,w1,w2,w11,w12],[w5,w0,w1,w2,w11,w12],[w0,w1,w2,w8,w11,w12],[w9,w0,w1,w2,w11,w12],[w55,w0,w1,w2,w11,w12],[w0,w1,w2,w11,w132,w12],[w133,w0,w1,w2,w11,w12],[w24,w0,w1,w2,w11,w12],[w0,w1,w2,w50,w11,w12],[w45,w0,w1,w2,w11,w12],[w0,w17,w1,w2,w11,w12],[w0,w17,w2,w11,w12],[w0,w1,w2,w11,w100,w12],[w200,w0,w1,w2,w11,w12],[w23,w0,w1,w2,w11,w12],[w23,w0,w2,w11,w12],[w0,w1,w2,w11,w120,w12],[w14,w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_7_0 : LevelN true s46_T 7 s46_d_7_0 := levelStep_fast (nl := 77) (nx := s46_x_6) (decHints s46_P 1190 [13987638581269017313,1280132324410531349,290680109500731793,13239526666751983684,4819140429248266517,12687168045069742401,221204357998140942,15271706954890739741,12805985609164325264,1239300448098308337,1233791792247279905,16239418134703914521,7142163652770732935,12998024462215523140,76562402176841366,7716549905367503105,7728247519388107777,14317360032340043440,3328474799184702227,13914628616854844897,1089605093457790152,1855783355178430771,17434244467843342105,1374513852566287154,1233636179347313169,16383553604506820121,16361226617204292673,16226120826837327556,11173768093258289411,16224747145751032209,9791217446716333385,2459266929355133570,4891492080587969179,153688571169810130,2455061637779751410,1234569181369803313,16425228802210078241,2446613556452712850,1251746786820940081,6216060804370667793,15565570732634308118,1230355470841991965,1448271886578989387,12763502752191025684,4774657287526632217,2399146761463464180,12767979483037831695,1153248852437154228,76565656154268480,13902923297686040324,3701402605287834083,10376328726939991600,1304684962416685056,12466810268257288193,10444955846008905728,1707182147401420801,2234685928940183359,17384592892057837061,16935984433247694674,12115316628786004160,12504296536143962654,1081436956541321264,14699786704605486854,2359077654241520348,12295577538741798431,5488251404178911730,12894402423608955580,17447483974238349599,12295568028477629056,4577139634645666,13033456767769919504,16285700161689316867,3396040684174575873,3467247291698586156,20585195462270976,2161927194025140740,2315413502206009378,4616225142771556866,720631878870110208,290924045739995145,7040889989489361966,4251994042810228795,4621170661782695936,16353608932423491648,17468658130262143920,4251963205329424128,13907436371946703375,17442759055840976439,5905048976239960753,2452226677986442417,9570234872885792,2536157917397853170,1813612690899085027,2458414343945724449,1810498873968419619,1377856441211386640,1091594190101090351,3688451328308158985,31616562]) s46_cfg s46_l_6 s46_n_6 rfl (by decide +kernel)
def s46_d_7_1 : List (List Nat) := [[w0,w1,w2,w11,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_7_1 : LevelN true s46_T 7 s46_d_7_1 := levelStep_fast (nl := 77) (nx := s46_x_6) (decHints s46_P 35 [1085951682089828609,17802481099882053395,378025565051953313,42052798616547]) s46_cfg s46_l_6 s46_n_6 rfl (by decide +kernel)
def s46_d_7 : List (List Nat) := (s46_d_7_0 ++ s46_d_7_1)
theorem s46_l_7 : LevelN true s46_T 7 s46_d_7 := (LevelN_append s46_l_7_0 s46_l_7_1)
def s46_x_7 := toC16 s46_d_7
theorem s46_n_7 : 21 = s46_d_7.length := rfl
def s46_d_8 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_8 : LevelN true s46_T 8 s46_d_8 := levelStep_fast (nl := 21) (nx := s46_x_7) (decHints s46_P 36 [18100493240092195932,14063734697991383820,14059844153064866759,68802382642234]) s46_cfg s46_l_7 s46_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 9 := lowSearch s46_B s46_l_8 (by decide +kernel)

def s47_T : Nat := 2097885778471104512
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (3674993371882992384,3,[0,4,2],false) := mkSlice (w := 8) s47_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_1 : SliceProp true s47_R s47_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s47_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_2 : SliceProp true s47_R s47_T (18374686483949813760,3,[1,2,0],true) := mkSlice (w := 24) s47_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_3 : SliceProp true s47_R s47_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s47_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_4 : SliceProp true s47_R s47_T (3472328296227680304,3,[0,4,3],false) := mkSlice (w := 4) s47_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_5 : SliceProp true s47_R s47_T (71776119077928960,3,[1,2,0],true) := mkSlice (w := 16) s47_B s4_B s4_L (by decide +kernel)
def s47_Z : List SliceD := [(3674993371882992384,3,[0,4,2],false),(6124988953138320640,3,[1,2,4],false),(18374686483949813760,3,[1,2,0],true),(6148914691236517205,4,[1,2,3,4],false),(3472328296227680304,3,[0,4,3],false),(71776119077928960,3,[1,2,0],true)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_5
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[12,13,18,19,20,24,26,27,28],[3,4,5,8,9,10,15,17,21,22,23,25,29,30])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [4096,8192,262144,524288,1048576,16777216,67108864,134217728,268435456]
def s47_QM : List Nat := [8,16,32,256,512,1024,32768,131072,2097152,4194304,8388608,33554432,536870912,1073741824]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 6 6 16383 9 14 16384 (ofL [72061992352890881,4503874522055680]) (ofL [1152921504606846975,1152921504606846975,63]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0,2,3,4,5,1,7,6,8,10,9,11,12,13,14,15],[16,17,18,19,20]]
def s47_d_3 : List (List Nat) := [[w90,w1,w201,w2],[w0,w78,w1,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s47_l_3 : LevelN true s47_T 3 s47_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 0 []) s47_cfg (LevelN_nil true s47_T 2) rfl rfl (by decide +kernel)
def s47_x_3 := toC16 s47_d_3
theorem s47_n_3 : 2 = s47_d_3.length := rfl
def s47_d_4 : List (List Nat) := [[w1,w148,w2,w11,w12],[w202,w1,w2,w11,w12],[w90,w1,w13,w2,w12],[w1,w201,w2,w11,w12],[w90,w53,w1,w2,w12],[w1,w203,w2,w11,w12],[w1,w204,w2,w11,w12],[w0,w1,w96,w12],[w0,w127,w1,w11,w12],[w67,w0,w2,w12],[w0,w1,w84,w2,w12],[w0,w1,w84,w12],[w0,w1,w65,w2,w12],[w0,w1,w205,w2,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s47_l_4 : LevelN true s47_T 4 s47_d_4 := levelStep_fast (nl := 2) (nx := s47_x_3) (decHints s47_P 15 [438256628934180983]) s47_cfg s47_l_3 s47_n_3 rfl (by decide +kernel)
def s47_x_4 := toC16 s47_d_4
theorem s47_n_4 : 14 = s47_d_4.length := rfl
def s47_d_5 : List (List Nat) := [[w0,w1,w13,w2,w11,w12],[w1,w13,w2,w11,w12],[w53,w1,w2,w11,w12],[w10,w0,w1,w2,w11,w12],[w134,w1,w2,w11,w12],[w61,w0,w1,w2,w11,w12],[w61,w1,w2,w11,w12],[w0,w1,w2,w100,w12],[w23,w0,w1,w2,w12],[w107,w0,w1,w2,w11,w12],[w0,w1,w31,w2,w12],[w121,w0,w1,w2,w12],[w0,w1,w137,w2,w11,w12],[w0,w1,w2,w12,w60],[w90,w0,w1,w2,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s47_l_5 : LevelN true s47_T 5 s47_d_5 := levelStep_fast (nl := 14) (nx := s47_x_4) (decHints s47_P 131 [729627121012441634,4922748993584246787,4905022621523116373,756670180360465,3901247850150899713,1233426870946775099,306267864425300020,1154804260617978192,79235243274907920]) s47_cfg s47_l_4 s47_n_4 rfl (by decide +kernel)
def s47_x_5 := toC16 s47_d_5
theorem s47_n_5 : 15 = s47_d_5.length := rfl
def s47_d_6 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s47_l_6 : LevelN true s47_T 6 s47_d_6 := levelStep_fast (nl := 15) (nx := s47_x_5) (decHints s47_P 50 [10543492573275104882,12103630964067105,12928427547291553851,10658145972535]) s47_cfg s47_l_5 s47_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 7 := lowSearch s47_B s47_l_6 (by decide +kernel)

def s48_T : Nat := 8610732131322132288
def s48_R : List Nat := [0,1,2,3,4]
def s48_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s48_s_0 : SliceProp true s48_R s48_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s48_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_1 : SliceProp true s48_R s48_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s48_B s27_B s27_L (by decide +kernel)
def s48_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false),(71777214294589695,4,[0,1,2,4],false)]
theorem s48_Z_ok : ∀ s ∈ s48_Z, SliceProp true s48_R s48_T s := by
  intro s hs
  unfold s48_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_1
  exact absurd hs (by simp)
def s48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s48_t : Tabs := (s48_C.map (mkCut true s48_Z),[],[],[6,9,10,12,17,18,19,20,21,22],[1,2,4,7,11,23,27])
set_option maxHeartbeats 0 in
theorem s48_tp : TabsP true s48_R s48_T s48_t := mkTabsP (cutsGood s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM : List Nat := [64,512,1024,4096,131072,262144,524288,1048576,2097152,4194304]
def s48_QM : List Nat := [2,4,16,128,2048,8388608,134217728]
def s48_C16 := toC16 s48_t.cuts
def s48_K16 := toC16 (s48_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s48_cfg : DagCfg true s48_R s48_T s48_E s48_t 2 2 127 10 7 128 9295997013522923649 (ofL [1152921504606846975,1023]) s48_PM s48_QM s48_C16 s48_K16 := mkDagCfg s48_B s48_tp (by decide +kernel)
def s48_P : List (List Nat) := [[0,1]]
def s48_d_5 : List (List Nat) := [[w0,w1,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s48_l_5 : LevelN true s48_T 5 s48_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s48_P 4 [1970656]) s48_cfg (LevelN_nil true s48_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_L : LowN true s48_R s48_T 6 := lowSearch s48_B s48_l_5 (by decide +kernel)

def s49_T : Nat := 6138499958182008112
def s49_R : List Nat := [0,1,2,3]
def s49_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s49_s_0 : SliceProp true s49_R s49_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s49_B s0_B s0_L (by decide +kernel)
def s49_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s49_Z_ok : ∀ s ∈ s49_Z, SliceProp true s49_R s49_T s := by
  intro s hs
  unfold s49_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_0
  exact absurd hs (by simp)
def s49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s49_t : Tabs := (s49_C.map (mkCut true s49_Z),[],[],[4,5,8,12],[0,6,9,13])
set_option maxHeartbeats 0 in
theorem s49_tp : TabsP true s49_R s49_T s49_t := mkTabsP (cutsGood s49_Z_ok (by decide +kernel)) (by decide +kernel)
def s49_PM : List Nat := [16,32,256,4096]
def s49_QM : List Nat := [1,64,512,8192]
def s49_C16 := toC16 s49_t.cuts
def s49_K16 := toC16 (s49_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s49_cfg : DagCfg true s49_R s49_T s49_E s49_t 1 1 15 4 4 16 4369 65535 s49_PM s49_QM s49_C16 s49_K16 := mkDagCfg s49_B s49_tp (by decide +kernel)
def s49_P : List (List Nat) := [[0]]
def s49_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s49_l_3 : LevelN true s49_T 3 s49_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s49_P 1 [0]) s49_cfg (LevelN_nil true s49_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_L : LowN true s49_R s49_T 4 := lowSearch s49_B s49_l_3 (by decide +kernel)

def stop_T : Nat := 255073478046806778
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,5,21),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592318504960,3,[1,3,0],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14106333703424951235,7,[4,3,1,5,0],false) := mkEqSlice (src := 1) (dst := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (11574427654092267680,3,[1,3,4],true) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6124988953138320640,7,[1,4,5,2],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (67555025218437360,5,[0,1,5,4],true) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4042322160,6,[3,0,1,4],true) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (281470681743360,4,[1,3,0,2],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3689348813882916864,4,[4,2,0,3],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446462598732840960,5,[2,1,3,0],false) := mkSlice (w := 48) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4294901760,6,[3,1,2,0],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689292520605548544,6,[2,5,3,0],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1229782938247303441,5,[4,5,3,2],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14355442858917939,5,[4,5,2,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18374966859414961920,8,[1,4,0,5,2],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18446744069414584320,7,[4,1,3,2,0],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (93823560602965,4,[1,3,5,2],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,1,3,4],true) := mkSlice (w := 36) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4278255360,7,[1,4,0,2],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (6148914691236517205,8,[1,4,5,3,2],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,1,3,5],true) := mkSlice (w := 20) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18446462603027742720,9,[3,1,2,5,0],false) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (225176545447116,4,[3,5,0,2],false) := mkSlice (w := 2) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (71777214294589695,7,[4,5,1,2,0],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,5,1,3,4],true) := mkSlice (w := 4) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (3689348814741910323,7,[4,5,2,3,0],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (12297641735351828480,3,[1,3,2],true) := mkSlice (w := 17) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (71776119077928960,5,[5,2,1,0],false) := mkSlice (w := 16) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (3674993371882992384,5,[4,2,0,5],false) := mkSlice (w := 8) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (6148820867675914240,5,[1,5,3,2],false) := mkSlice (w := 16) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (280375465148160,4,[1,0,5,2],false) := mkSlice (w := 8) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,4,1,3],true) := mkSlice (w := 33) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,5,4,3],true) := mkSlice (w := 6) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (16711935,6,[4,1,2,0],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (65535,4,[1,3,0,2],false) := mkSlice (w := 0) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,3,5,0],false) := mkSlice (w := 16) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (5787213827046133840,5,[3,1,5,4],true) := mkSlice (w := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (18374966855153418495,9,[1,4,3,2,0],false) := mkEqSlice (src := 3) (dst := 5) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (11936128518282651045,7,[4,1,3,5,0],false) := mkEqSlice (src := 0) (dst := 2) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (281470681808895,6,[1,3,5,0,2],false) := mkSlice (w := 0) stop_B s48_B s48_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (3435973836,4,[3,4,2,0],false) := mkSlice (w := 2) stop_B s49_B s49_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (6148914689804861440,5,[1,4,3,2],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592318504960,3,[1,3,0],false),(14106333703424951235,7,[4,3,1,5,0],false),(11574427654092267680,3,[1,3,4],true),(6124988953138320640,7,[1,4,5,2],false),(67555025218437360,5,[0,1,5,4],true),(4042322160,6,[3,0,1,4],true),(281470681743360,4,[1,3,0,2],false),(3689348813882916864,4,[4,2,0,3],false),(18446462598732840960,5,[2,1,3,0],false),(4294901760,6,[3,1,2,0],false),(3689292520605548544,6,[2,5,3,0],false),(1229782938247303441,5,[4,5,3,2],false),(14355442858917939,5,[4,5,2,0],false),(18374966859414961920,8,[1,4,0,5,2],false),(18446744069414584320,7,[4,1,3,2,0],false),(93823560602965,4,[1,3,5,2],false),(17361641477096079360,4,[0,1,3,4],true),(4278255360,7,[1,4,0,2],false),(6148914691236517205,8,[1,4,5,3,2],false),(17361376567555522560,5,[0,1,3,5],true),(18446462603027742720,9,[3,1,2,5,0],false),(225176545447116,4,[3,5,0,2],false),(71777214294589695,7,[4,5,1,2,0],false),(17361641481138401520,8,[0,5,1,3,4],true),(3689348814741910323,7,[4,5,2,3,0],false),(12297641735351828480,3,[1,3,2],true),(71776119077928960,5,[5,2,1,0],false),(3674993371882992384,5,[4,2,0,5],false),(6148820867675914240,5,[1,5,3,2],false),(280375465148160,4,[1,0,5,2],false),(12297829379609722880,4,[2,4,1,3],true),(13889313184910721216,4,[0,5,4,3],true),(16711935,6,[4,1,2,0],false),(65535,4,[1,3,0,2],false),(1085086035472220160,4,[1,3,5,0],false),(5787213827046133840,5,[3,1,5,4],true),(18374966855153418495,9,[1,4,3,2,0],false),(11936128518282651045,7,[4,1,3,5,0],false),(281470681808895,6,[1,3,5,0,2],false),(3435973836,4,[3,4,2,0],false),(6148914689804861440,5,[1,4,3,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,3,4),(0,5,1)]),(2,[]),(3,[]),(4,[(1,0,2)]),(5,[(2,1,2)]),(6,[]),(7,[]),(8,[(2,0,1)]),(3,[(3,0,3),(1,4,2)]),(3,[(1,2,3),(2,4,0)]),(3,[(3,1,3),(3,0,3)]),(9,[(3,1,2),(3,1,3)]),(10,[(1,0,3),(1,1,3)]),(11,[(0,1,2)]),(12,[(1,1,3)]),(13,[(0,1,4),(1,2,3)]),(3,[(0,1,3),(1,2,3)]),(13,[(3,1,4),(1,2,3)]),(14,[(1,2,4),(0,1,2)]),(14,[(0,0,3)]),(8,[(1,2,3)]),(15,[(0,1,2)]),(16,[]),(17,[]),(17,[(0,0,1),(3,4,3)]),(12,[(1,1,3),(0,4,0)]),(5,[(0,0,1)]),(8,[]),(18,[(0,1,4)]),(19,[(1,0,3)]),(15,[]),(8,[(1,0,1)]),(20,[(1,1,2),(2,3,4)]),(19,[(3,0,3)]),(3,[(0,1,3)]),(10,[(1,2,3),(1,1,3)]),(10,[(1,1,3)]),(17,[(3,0,3)]),(1,[(1,3,4)]),(21,[]),(22,[(0,0,3),(1,1,4)]),(13,[]),(3,[(3,0,2),(3,0,3)]),(3,[(3,0,2),(0,4,3)]),(14,[(3,1,3),(3,5,2)]),(17,[(3,0,2),(0,4,3)]),(3,[(3,0,3),(3,4,2)]),(23,[]),(17,[(0,1,3)]),(18,[]),(14,[]),(23,[(1,0,1)]),(3,[(3,0,3)]),(24,[(1,2,4),(1,1,4)]),(3,[(3,0,3),(0,0,2)]),(25,[]),(14,[(3,1,3),(1,5,2)]),(22,[(1,1,4),(2,5,2)]),(22,[(1,1,4)]),(26,[(1,0,3)]),(17,[(3,0,3),(3,4,2)]),(22,[(1,1,4),(0,5,3)]),(20,[(1,3,4)]),(3,[(3,0,2),(0,1,3)]),(3,[(0,1,3),(0,2,3)]),(5,[(0,0,1),(0,4,2)]),(3,[(0,0,2),(3,4,3)]),(17,[(3,0,2)]),(14,[(3,1,3)]),(3,[(3,0,2),(3,4,3)]),(3,[(1,1,2)]),(11,[]),(24,[(1,1,4),(0,0,2)]),(27,[(1,2,3)]),(3,[(3,0,1),(3,0,2)]),(3,[(3,1,3),(3,0,2)]),(3,[(3,0,2)]),(27,[(0,0,1),(1,2,3)]),(28,[(1,0,3)]),(29,[(1,1,2)]),(19,[(1,0,3),(2,0,2)]),(14,[(0,0,3),(1,2,3)]),(3,[(0,2,3),(1,4,0)]),(3,[(2,0,2)]),(24,[(2,1,4),(3,2,3)]),(10,[(2,1,3),(3,0,2)]),(17,[(3,1,3),(3,0,3)]),(23,[(3,0,1),(0,2,3)]),(11,[(0,0,3)]),(5,[(0,2,3)]),(10,[(2,1,3)]),(30,[(0,0,1)]),(18,[(3,0,4)]),(23,[(3,0,2),(1,0,2)]),(1,[]),(10,[(3,0,2)]),(31,[]),(14,[(1,1,4)]),(3,[(1,0,2)]),(32,[(0,0,2)]),(32,[(1,1,3)]),(3,[(1,0,2),(0,4,1)]),(29,[]),(33,[]),(17,[(2,0,2),(3,4,3)]),(20,[(2,1,4),(0,2,3)]),(23,[(3,0,2),(1,0,1)]),(34,[]),(35,[]),(23,[(0,2,3),(1,0,1)]),(10,[(3,0,2),(1,1,3)]),(36,[(3,0,3),(2,3,4)]),(17,[(3,2,3),(0,1,3)]),(36,[(2,3,4),(0,1,3)]),(37,[(0,0,4)]),(19,[]),(5,[(1,1,3)]),(22,[(2,3,4),(0,0,3)]),(20,[(1,1,2),(2,2,4)]),(20,[(1,3,4),(2,1,2)]),(20,[(1,3,4),(3,1,2)]),(20,[]),(3,[(0,0,3),(3,4,2)]),(3,[(3,0,2),(0,0,3)]),(14,[(3,1,3),(1,5,4)]),(17,[(3,0,3),(1,4,2)]),(12,[]),(5,[(1,2,3)]),(5,[(2,2,3)]),(38,[]),(12,[(0,0,2)]),(27,[(0,0,1)]),(22,[(2,1,4)]),(18,[(0,2,3),(3,0,4)]),(36,[(3,0,3),(1,2,4)]),(5,[(0,1,2)]),(18,[(0,0,2),(3,5,4)]),(3,[(3,0,1),(0,4,2)]),(3,[(3,0,2),(3,4,1)]),(3,[(3,0,2),(0,0,1)]),(18,[(3,0,2),(0,2,4)]),(3,[(3,0,2),(0,2,3)]),(18,[(0,2,3),(3,0,2)]),(20,[(1,1,2),(1,3,4)]),(20,[(1,3,4),(0,1,2)]),(5,[(2,1,3)]),(36,[(0,1,3),(1,2,4)]),(3,[(0,1,2),(0,4,3)]),(3,[(0,2,3),(3,4,1)]),(18,[(0,2,4),(0,2,3)]),(14,[(1,1,2)]),(36,[(2,0,2),(1,2,4)]),(36,[(3,0,1),(1,2,4)]),(18,[(3,0,1),(0,2,3)]),(14,[(3,2,3)]),(36,[(3,1,3),(1,2,4)]),(18,[(0,2,3),(0,1,2)]),(1,[(2,3,4)]),(20,[(2,3,4),(3,1,2)]),(22,[(2,1,4),(0,0,3)]),(5,[(3,2,3)]),(20,[(2,3,4),(0,1,2)]),(23,[(3,0,2),(0,2,3)]),(39,[]),(39,[(3,1,2)]),(17,[(2,0,2),(0,1,3)]),(32,[(2,1,3)]),(24,[(0,0,2)]),(23,[(3,2,4),(0,2,3)]),(4,[(3,1,3)]),(23,[(3,2,3),(0,2,4)]),(20,[(3,1,2),(2,0,1)]),(20,[(2,0,1),(0,1,2)]),(3,[(1,0,2),(0,4,3)]),(30,[]),(5,[(1,1,3),(2,4,2)]),(23,[(3,0,4),(1,5,2)]),(20,[(2,2,4),(3,5,0)]),(20,[(1,1,2),(0,2,4)]),(23,[(0,2,4),(1,5,1)]),(20,[(1,1,2),(1,0,4)]),(20,[(2,0,4),(1,1,2)]),(20,[(3,1,2),(1,5,4)]),(23,[(3,2,4),(3,5,3)]),(20,[(2,0,4),(0,1,2)]),(20,[(3,1,2),(2,0,4)]),(23,[(0,3,4),(1,5,2)]),(5,[(3,1,3)]),(40,[(0,1,3)]),(17,[(1,0,2),(0,1,3)]),(23,[(1,0,2)]),(20,[(3,1,2),(1,1,4)]),(20,[(1,1,4),(1,1,3)]),(17,[(1,0,2)]),(36,[(1,0,4)]),(18,[(0,0,4)]),(3,[(0,0,3)]),(20,[(1,1,4),(0,5,2)]),(32,[]),(20,[(3,1,2),(2,5,4)]),(20,[(1,1,4)]),(18,[(3,2,4)]),(18,[(0,2,4)]),(20,[(2,1,4),(3,5,2)]),(24,[]),(23,[(3,0,2)]),(20,[(2,1,4),(2,2,3)]),(17,[(2,0,2)]),(20,[(2,2,4),(1,5,1)]),(13,[(3,2,4),(1,5,0)]),(3,[(1,0,3)]),(20,[(2,2,4),(3,1,2)]),(17,[(3,2,3),(3,0,3)]),(17,[(3,2,3)]),(14,[(2,3,4)]),(37,[]),(23,[(1,1,2)]),(20,[(2,2,4),(1,1,3)]),(36,[(2,3,4)]),(23,[(3,1,2)]),(20,[(2,2,4),(2,1,3)]),(13,[(0,0,4),(1,2,3)]),(17,[(0,0,3)]),(36,[(3,0,3)]),(20,[(1,3,4),(2,5,1)]),(36,[(0,1,3)]),(3,[(0,2,3)]),(20,[(1,3,4),(0,5,2)]),(17,[(0,2,3)]),(18,[(0,0,2)]),(3,[(0,0,2)]),(36,[(1,2,4)]),(23,[(3,0,1)]),(20,[(0,1,2),(1,5,4)]),(23,[(3,2,3)]),(23,[(0,2,3)]),(20,[(3,1,2),(1,5,0)]),(23,[(2,2,3)]),(20,[(3,1,2),(3,5,0)]),(32,[(3,1,2)]),(20,[(0,0,1),(3,1,2)]),(20,[(3,1,2),(1,1,3)]),(20,[(0,0,1),(3,5,2)]),(40,[]),(23,[(1,1,2),(2,5,0)]),(20,[(1,1,3),(2,5,4)]),(24,[(0,1,2)]),(20,[(1,1,3),(0,5,2)]),(20,[(2,1,3),(1,5,4)]),(20,[(2,1,3),(3,5,2)]),(23,[(1,2,3)]),(20,[(0,2,4)]),(23,[(0,2,4)]),(20,[(3,1,2)]),(20,[(0,1,2)]),(23,[(3,2,4)]),(20,[(3,0,2)]),(20,[(0,0,2)]),(20,[(0,2,3)]),(23,[(3,1,4)]),(20,[(2,1,4)]),(20,[(2,2,4)]),(36,[]),(20,[(2,3,4)]),(20,[(0,0,1)]),(20,[(2,0,1)]),(20,[(1,1,3)]),(20,[(2,1,3)]),(5,[]),(20,[(2,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,6,7,9,12,13,14,17,20,23,25,28,33,35,36,37,38,40,41,44,49,55,56,57],[2,8,10,11,15,16,21,22,24,27,29,30,31,32,34,42,43,46,48,52,53,54,58,60,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,64,128,512,4096,8192,16384,131072,1048576,8388608,33554432,268435456,8589934592,34359738368,68719476736,137438953472,274877906944,1099511627776,2199023255552,17592186044416,562949953421312,36028797018963968,72057594037927936,144115188075855872]
def stop_QM : List Nat := [4,256,1024,2048,32768,65536,2097152,4194304,16777216,134217728,536870912,1073741824,2147483648,4294967296,17179869184,4398046511104,8796093022208,70368744177664,281474976710656,4503599627370496,9007199254740992,18014398509481984,288230376151711744,1152921504606846976,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 271 271 33554431 25 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,33554431]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[6,0,51,49,37,27,24,3,48,29,20,43,28,50,53,52],[35,40,89,31,72,16,7,2,4,41,42,73,38,30,23,59],[93,15,116,109,122,69,223,130,63,100,64,121,39,60,199,197],[205,196,168,36,65,5,22,95,191,77,108,96,107,84,1,110],[44,236,33,128,99,145,183,217,32,58,115,206,45,97,222,235],[11,62,194,47,56,271,129,161,166,201,278,103,113,120,233,272],[275,276,279,21,88,159,220,273,274,282,284,90,143,172,173,8],[9,277,18,280,281,283,55,57,98,216,227,254,286,320,119,175],[189,203,17,54,285,288,295,296,298,311,312,314,318,353,211,287],[289,290,291,293,300,301,74,324,327,331,332,333,358,91,92,126],[131,14,292,299,303,304,305,68,308,309,70,310,313,315,316,317],[322,325,326,76,79,341,80,354,356,87,125,127,133,157,255,262],[297,306,319,75,328,330,334,335,336,78,339,344,346,83,355,357],[361,362,367,371,373,374,378,379,86,170,202,215,237,258,266,26],[61,294,302,67,321,323,329,337,340,342,347,350,359,360,363,368],[369,370,372,375,376,377,380,381,111,117,124,151,160,190,204,212],[230,239,241,261,267,307,338,343,345,348,351]]
def stop_d_4 : List (List Nat) := [[w206,w63,w207,w2,w12],[w208,w206,w2,w209,w12],[w85,w133,w47,w206,w209],[w85,w47,w206,w209,w210],[w206,w2,w211,w210,w12],[w212,w206,w213,w209,w12],[w206,w2,w214,w210,w12],[w215,w206,w137,w2,w210],[w85,w215,w206,w2,w210],[w0,w216,w217,w2,w209],[w218,w0,w1,w137,w209],[w219,w0,w1,w220,w209],[w221,w213,w1,w209,w12],[w212,w213,w1,w209,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [273]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 14 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w223,w10,w17,w224,w11,w225],[w223,w23,w10,w224,w11,w225],[w226,w63,w1,w2,w12,w225],[w63,w227,w228,w2,w12,w229],[w206,w63,w228,w2,w12,w229],[w63,w1,w207,w2,w12,w229],[w226,w63,w1,w2,w12,w229],[w206,w63,w230,w2,w11,w12],[w47,w206,w63,w2,w209,w12],[w63,w1,w2,w211,w12,w229],[w206,w63,w1,w2,w209,w12],[w206,w63,w2,w209,w12],[w208,w1,w2,w209,w12,w229],[w226,w0,w1,w230,w2,w12],[w85,w47,w1,w228,w231,w229],[w47,w206,w0,w207,w2,w12],[w232,w1,w2,w209,w210,w12],[w232,w0,w1,w209,w233,w12],[w219,w232,w0,w1,w209,w12],[w206,w0,w1,w2,w211,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 20 [11669286205130865183,17803084455075590385,511539403586]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w85,w47,w206,w0,w1,w209],[w85,w47,w206,w11,w132,w229],[w85,w133,w47,w206,w11,w229],[w85,w47,w206,w0,w209,w11],[w85,w47,w206,w0,w209],[w47,w206,w0,w2,w211,w12],[w206,w0,w2,w209,w211,w12],[w234,w206,w0,w2,w209,w12],[w47,w206,w2,w209,w210,w12],[w47,w206,w0,w209,w233,w12],[w219,w47,w206,w0,w209,w12],[w1,w2,w211,w210,w12,w229],[w1,w2,w211,w235,w12,w229],[w236,w0,w2,w211,w12,w229],[w0,w1,w237,w2,w211,w12],[w0,w1,w2,w211,w222,w12],[w85,w47,w1,w209,w210,w229],[w206,w0,w1,w2,w238,w209],[w239,w1,w2,w209,w210,w12],[w0,w240,w1,w2,w209,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 30 [16213454516202221019,18211630207120429813,8444042574832847698,3448378530731390271,20989]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w241,w1,w2,w209,w210,w12],[w242,w0,w1,w2,w209,w12],[w243,w1,w2,w209,w210,w12],[w206,w0,w1,w2,w244,w209],[w85,w206,w0,w1,w50,w209],[w212,w206,w0,w237,w11,w12],[w212,w206,w0,w2,w209,w12],[w212,w206,w213,w11,w12,w229],[w221,w212,w206,w0,w11,w12],[w212,w206,w0,w209,w12],[w206,w0,w127,w2,w209,w12],[w206,w0,w2,w209,w214,w12],[w107,w206,w2,w209,w210,w12],[w206,w1,w137,w2,w209,w210],[w206,w0,w137,w2,w209,w245],[w215,w206,w0,w137,w2,w209],[w206,w0,w1,w137,w209,w233],[w219,w206,w0,w1,w137,w209],[w85,w206,w1,w2,w209,w210],[w85,w206,w0,w2,w209,w245]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 32 [13838982284408065207,3394589180398794287,4541535852384249590,17820728328578622454,1929195379]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w85,w215,w206,w0,w2,w209],[w246,w0,w1,w2,w209,w12],[w206,w0,w247,w2,w209,w12],[w215,w206,w2,w210,w12],[w206,w0,w248,w2,w209,w12],[w236,w206,w0,w2,w209,w12],[w206,w0,w1,w2,w209,w249],[w212,w23,w0,w137,w11,w229],[w0,w1,w137,w2,w250,w209],[w0,w1,w137,w2,w251,w209],[w252,w0,w1,w217,w2,w209],[w0,w1,w137,w2,w253,w209],[w1,w217,w137,w2,w209,w210],[w0,w1,w217,w2,w209,w254],[w0,w1,w217,w137,w209,w233],[w215,w1,w137,w2,w210,w229],[w215,w0,w1,w137,w233,w229],[w0,w216,w137,w2,w209,w229],[w255,w0,w137,w2,w209,w229],[w0,w1,w2,w220,w209,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 21 [3454809642963333873,1747323550694055095,14664836734382684479,189]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w0,w1,w2,w220,w209],[w219,w0,w1,w256,w209,w12],[w221,w0,w1,w2,w209,w12],[w212,w0,w1,w237,w209,w12],[w0,w1,w2,w253,w209,w12],[w1,w217,w2,w209,w210,w12],[w0,w1,w217,w209,w233,w12],[w219,w0,w1,w217,w209,w12],[w0,w1,w257,w2,w209,w12],[w219,w258,w0,w1,w209,w12],[w215,w1,w237,w2,w210,w12],[w215,w0,w1,w237,w233,w12],[w85,w215,w1,w2,w210,w229],[w215,w1,w2,w210,w222,w12],[w212,w0,w1,w2,w209,w222],[w212,w213,w1,w209,w12,w229],[w221,w212,w0,w1,w209,w12],[w212,w0,w1,w209,w222],[w259,w0,w1,w2,w209,w12],[w1,w2,w214,w210,w12,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 41 [3403596564030799293,13199896507688870654,7131750037632127004,16082253047984422703,843492251094675723,30271]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w0,w260,w2,w209,w222,w12],[w261,w236,w0,w2,w209,w12],[w236,w0,w2,w209,w222,w12],[w0,w1,w137,w209,w233,w222],[w219,w0,w1,w137,w209,w222],[w0,w1,w2,w250,w209,w12],[w255,w0,w2,w209,w12,w229],[w0,w1,w2,w209,w254,w222],[w1,w137,w2,w209,w210,w222],[w23,w0,w262,w137,w2,w11],[w212,w23,w263,w0,w137,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 8 [18139321841475390965,130]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5)))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 111 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w264,w0,w1,w137,w2,w11,w225],[w223,w10,w1,w224,w11,w225],[w10,w0,w1,w137,w11,w265],[w23,w10,w0,w266,w137,w11,w225],[w10,w0,w1,w137,w146,w11,w229],[w10,w263,w0,w1,w137,w146,w11],[w10,w0,w1,w267,w137,w225],[w223,w10,w0,w17,w137,w11,w225],[w223,w23,w10,w0,w137,w11,w225],[w268,w10,w0,w1,w137,w11,w225],[w10,w0,w1,w269,w137,w11,w225],[w63,w1,w228,w2,w12,w225,w229],[w0,w1,w228,w230,w2,w12,w225],[w47,w226,w0,w1,w2,w12,w225],[w0,w1,w207,w230,w2,w12,w225],[w85,w47,w206,w0,w11,w225],[w0,w1,w137,w2,w250,w11,w225],[w0,w1,w137,w2,w146,w209,w225],[w270,w0,w1,w137,w2,w146,w225],[w271,w0,w1,w237,w2,w11,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 69 [4826204110889075097,8138792943255163841,15400255607564017887,7718356410275963384,14051143635596917807,2304468760860423439,15798091488967078136,4399895536083718619,2871546]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w271,w0,w1,w2,w209,w12],[w206,w0,w44,w237,w2,w11,w12],[w206,w0,w44,w2,w209,w12],[w0,w44,w1,w237,w2,w209,w12],[w0,w44,w1,w2,w209,w222,w12],[w63,w1,w228,w2,w12,w229],[w63,w1,w272,w2,w11,w12,w229],[w63,w1,w230,w2,w11,w12,w229],[w47,w63,w227,w2,w11,w12,w229],[w47,w206,w63,w2,w11,w12,w229],[w85,w47,w63,w1,w11,w229],[w47,w63,w1,w2,w209,w12,w229],[w63,w227,w2,w11,w12,w229],[w206,w63,w1,w2,w11,w12,w229],[w206,w63,w2,w11,w12,w229],[w63,w1,w2,w209,w12,w229],[w0,w1,w228,w272,w2,w12,w229],[w0,w1,w228,w230,w2,w12,w229],[w47,w1,w228,w231,w2,w12,w229],[w47,w0,w227,w228,w2,w12,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 138 [14321455042904662630,14325031995028320534,1090170227297139638,13966701146614641603,17372142306881164017,13127977506425940868,5976484177455562512,14633636984467169055,2256849961311400417,14641473072519388693,14684850575778083573,13596680327942895695,13420461683436728508,18210656712773121644,13339603872818860514,12735950492421633740,32090200322992]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w47,w206,w0,w228,w2,w12,w229],[w47,w0,w1,w207,w2,w12,w229],[w47,w226,w0,w1,w2,w12,w229],[w85,w47,w0,w1,w228,w229],[w206,w0,w1,w228,w2,w12,w229],[w226,w0,w1,w2,w12,w229],[w0,w1,w228,w2,w222,w12,w229],[w232,w0,w1,w2,w209,w12],[w47,w206,w0,w230,w2,w11,w12],[w206,w0,w1,w230,w2,w11,w12],[w0,w1,w207,w230,w2,w12,w229],[w0,w1,w230,w237,w2,w11,w12],[w0,w1,w230,w2,w11,w222,w12],[w47,w206,w0,w1,w2,w209,w12],[w85,w47,w206,w0,w11,w229],[w47,w206,w0,w237,w2,w11,w12],[w47,w206,w0,w2,w209,w12],[w47,w0,w1,w2,w211,w12,w229],[w0,w1,w2,w209,w211,w12,w229],[w0,w1,w2,w211,w12,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 180 [17879117833262411739,17801340983933341635,15816113228396957539,15786558505752678897,13700195587745505755,3527111329654570686,1133705598596085350,17658421655716722547,17433739133061500741,8480139551538090319,14039443158927998767,7349814389900264445,12961642808795184655,8570787541278397620,12761880927930079327,16356149359765929140,5717597146329058251,8001502063877952765,4545327306429034680,17514476221746885876,13060292628746882864,6050989789135887228,4594791403183404351,18176447767767901692,55158716429727571]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w234,w0,w1,w2,w209,w12,w229],[w47,w0,w1,w209,w233,w12,w229],[w219,w47,w0,w1,w209,w12,w229],[w85,w47,w0,w1,w209,w229],[w47,w0,w1,w237,w2,w209,w12],[w47,w0,w1,w2,w209,w222,w12],[w273,w0,w1,w274,w2,w12,w229],[w206,w0,w1,w275,w2,w12,w229],[w232,w206,w0,w1,w2,w209,w12],[w206,w0,w1,w2,w238,w11,w229],[w206,w0,w1,w2,w276,w11,w12],[w277,w206,w0,w1,w2,w209,w12],[w0,w239,w1,w2,w209,w12],[w241,w206,w0,w1,w2,w209,w12],[w0,w240,w1,w2,w11,w12,w229],[w241,w0,w1,w2,w209,w12],[w242,w0,w1,w2,w11,w12,w229],[w0,w243,w1,w2,w209,w12],[w206,w0,w1,w2,w244,w11,w229],[w206,w0,w1,w2,w50,w209,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 141 [11889148213971908555,11958569849614589883,6133811372369568001,2284716399842409905,7060359037209922325,1946353901826601276,12620227398483570715,18429802577087492472,1994022554136722400,18136610807037123951,12762000333869633328,1947349987540074929,124937845574404080,338540386561229232,5693161057729371983,17415421614475185663,428544600363219717,27]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w212,w206,w0,w2,w11,w12,w229],[w212,w206,w0,w11,w12,w229],[w206,w0,w278,w237,w2,w11,w12],[w206,w0,w278,w2,w209,w12],[w107,w206,w0,w237,w2,w11,w12],[w107,w206,w0,w2,w209,w12],[w279,w206,w0,w1,w2,w11,w12],[w206,w0,w1,w137,w2,w209,w12],[w279,w206,w0,w1,w137,w2,w11],[w206,w0,w1,w137,w237,w2,w11],[w206,w0,w1,w137,w2,w209],[w85,w206,w0,w1,w237,w2,w11],[w85,w206,w0,w1,w2,w209],[w246,w0,w1,w2,w11,w12,w229],[w206,w0,w247,w2,w11,w12,w229],[w206,w0,w1,w2,w280,w11,w12],[w138,w206,w0,w1,w2,w209,w12],[w206,w1,w2,w209,w210,w12],[w206,w0,w2,w209,w245,w12],[w215,w206,w0,w2,w209,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 191 [1581968466170151627,882911599622295707,166359135550158320,1945584842740843582,2662892917773222091,11164437435460477036,13299036172870223231,5404349849572323329,2232848266481936947,13222401316037315679,5628114946544234929,14684958515724686682,5699128478621236143,12713463792996952315,17883701419592514484,16210557247409119106,16210829368769793911,14752872705987890703,13545979659251854070,7839583743563997883,12685439185363402063,1133720714742643643,18307054411603963918,3858202592]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w107,w206,w0,w1,w2,w209,w12],[w206,w0,w1,w2,w209,w233,w12],[w219,w206,w0,w1,w2,w209,w12],[w281,w206,w0,w1,w2,w209,w12],[w282,w0,w1,w137,w2,w11],[w23,w0,w266,w137,w2,w11,w229],[w283,w0,w1,w2,w146,w11,w229],[w1,w137,w2,w146,w11,w132,w229],[w133,w1,w137,w2,w146,w11,w229],[w0,w1,w137,w2,w250,w11,w229],[w0,w1,w137,w2,w146,w209,w229],[w270,w0,w1,w137,w2,w146,w229],[w0,w1,w137,w2,w251,w11,w229],[w252,w0,w1,w217,w2,w11,w229],[w252,w0,w1,w137,w2,w209,w229],[w270,w252,w0,w1,w137,w2,w229],[w284,w1,w137,w2,w11,w229],[w0,w1,w267,w137,w2,w229],[w223,w0,w17,w137,w2,w11,w229],[w223,w23,w0,w137,w2,w11,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 76 [6898384833593933856,13194362722895592377,8759402273552268219,17368341484758315744,10951275144924463036,15779785916082618255,13452687115564329599,1783072165625594682,13320380697661268107,1098]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w0,w1,w137,w2,w253,w11,w229],[w0,w1,w217,w137,w2,w209,w11],[w0,w1,w217,w137,w2,w209],[w279,w1,w137,w2,w11,w132,w229],[w133,w279,w1,w137,w2,w11,w229],[w0,w1,w137,w2,w209,w245,w229],[w215,w0,w1,w137,w2,w209,w229],[w0,w1,w137,w2,w209,w254,w229],[w0,w1,w137,w209,w233,w229],[w219,w0,w1,w137,w209,w229],[w0,w1,w137,w237,w2,w209],[w0,w285,w1,w237,w2,w209,w12],[w0,w1,w2,w220,w11,w229],[w0,w1,w2,w256,w209,w12],[w0,w1,w275,w237,w2,w12,w229],[w232,w0,w1,w237,w2,w209,w12],[w221,w0,w1,w2,w11,w12,w229],[w212,w0,w1,w237,w11,w12,w229],[w286,w0,w1,w237,w2,w11,w12],[w0,w278,w1,w237,w2,w209,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 174 [14608183761729219322,12663503065866556210,12370010559899758606,9199705177093873424,18084062578286963622,719821537643942111,13067000112032166225,3302812330904386302,8430370244708523253,1251647414228358485,11335933210931370383,17391418221774151996,10055354391906266160,18226080817389543424,14024151838413765632,7052421659221881795,4394651477448123328,4351033437127533040,9155879558374093494,219855717647548]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w107,w0,w1,w237,w2,w209,w12],[w0,w1,w217,w237,w2,w209,w12],[w0,w1,w2,w253,w11,w12,w229],[w0,w1,w217,w2,w209,w12],[w0,w1,w257,w2,w11,w12,w229],[w258,w0,w1,w2,w209,w12],[w1,w237,w2,w209,w210,w12],[w0,w1,w237,w2,w209,w245,w12],[w215,w0,w1,w237,w2,w209,w12],[w0,w1,w237,w209,w233,w12],[w219,w0,w1,w237,w209,w12],[w0,w1,w137,w237,w2,w209,w12],[w85,w0,w1,w237,w2,w209],[w281,w0,w1,w237,w2,w209,w12],[w85,w0,w1,w50,w209,w229],[w0,w1,w2,w244,w209,w229],[w0,w1,w2,w276,w209,w12],[w0,w1,w2,w50,w209,w222,w12],[w0,w1,w2,w287,w209,w229],[w0,w1,w2,w288,w209,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 221 [18148334846777236224,12689736623887990231,122056164269623153,4674492329129398719,13780097642606206983,17698972762796399362,6205780780491109762,18001951198686303691,14750803861194280793,17671092951484179699,6134688973586381897,4347645318446315039,6502653202670753525,5859483630796755281,6705644688450191473,14822844454981948891,770219991457188691,7833182176452392193,15803732590740233046,121826975235995477,22988292766483739,6133380797134407360,119]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w45,w0,w1,w2,w209,w222,w12],[w85,w0,w1,w2,w209,w245,w229],[w0,w1,w2,w209,w245,w222,w12],[w0,w1,w248,w2,w209,w12,w229],[w215,w0,w1,w2,w233,w12,w229],[w85,w215,w0,w1,w2,w209,w229],[w215,w0,w1,w2,w209,w222,w12],[w0,w1,w289,w209,w12,w229],[w212,w0,w1,w2,w209,w12,w229],[w212,w0,w1,w209,w12,w229],[w286,w0,w1,w2,w209,w12],[w0,w278,w1,w2,w209,w222],[w0,w127,w1,w2,w209,w12,w229],[w0,w1,w2,w209,w214,w12,w229],[w0,w260,w2,w209,w12,w229],[w236,w0,w1,w2,w209,w12,w229],[w236,w0,w2,w209,w12,w229],[w0,w1,w137,w209,w233,w12,w229],[w0,w1,w2,w209,w249,w229],[w0,w1,w2,w209,w233,w222,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 195 [8194087430324858907,1341443753532764592,5913061382642007103,12682627341889257233,5817243716364410353,17448617849147911173,2160991006822961223,17782111808686288870,17346458440059039846,2478668971063143460,15109695960948081247,2157224337673072395,3243192066313076694,12635959337330678573,6252446916344725257,17565940589038189397,14822187242235837577,15827612822101809395,17567895521250756543,5827563298423258265,12705124911887543122,12246588770377203726,1769904]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w219,w0,w1,w137,w209,w12,w229],[w219,w0,w1,w2,w209,w222,w12],[w0,w1,w2,w146,w209,w12,w229],[w0,w1,w2,w209,w254,w12,w229],[w0,w1,w137,w2,w209,w222],[w0,w1,w247,w2,w209,w12,w229],[w0,w1,w2,w280,w209,w12],[w281,w0,w1,w2,w209,w222],[w1,w2,w209,w210,w222,w12],[w263,w0,w1,w228,w272,w2,w12],[w85,w47,w263,w0,w1,w228],[w0,w1,w262,w137,w2,w11],[w23,w263,w0,w266,w137,w2,w11],[w283,w263,w0,w1,w2,w146,w11],[w223,w263,w0,w17,w137,w2,w11],[w223,w23,w263,w0,w137,w2,w11],[w63,w1,w228,w231,w2,w12,w225],[w85,w47,w0,w1,w228,w231,w225],[w223,w0,w17,w2,w224,w11,w225],[w223,w23,w0,w2,w224,w11,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 151 [1946037830913815019,16080594007319376239,13671224709595509072,13524366571224161232,12246029147971891201,502919580731091135,17721905697940436466,14991305202274776354,124925214632979714,17883730477241598384,11494027923102674916,8275416506624213756,5827520445306077943,17955825319589894645,10589404258081513362,286185007416773546,2806629845814737855,17663000085206607603,1199536485657425]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w0,w1,w137,w2,w224,w290,w225],[w291,w0,w17,w137,w2,w11,w225],[w5,w0,w292,w137,w2,w11,w225],[w0,w1,w292,w137,w2,w11,w229],[w263,w0,w1,w292,w137,w2,w11],[w293,w0,w1,w137,w2,w11],[w294,w0,w1,w137,w146,w11,w225],[w295,w0,w1,w137,w2,w11,w225],[w0,w1,w137,w2,w146,w11,w296],[w0,w1,w137,w2,w297,w11,w225],[w0,w1,w298,w137,w146,w11,w225],[w0,w1,w137,w2,w299,w11,w225],[w0,w1,w137,w2,w146,w11,w300],[w0,w1,w137,w301,w146,w11,w225],[w0,w1,w137,w2,w302,w11,w225],[w10,w0,w1,w137,w303,w11,w225],[w0,w1,w137,w2,w303,w11,w229],[w10,w0,w1,w304,w137,w11,w225],[w0,w1,w304,w137,w2,w11,w229],[w0,w305,w1,w137,w2,w11,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 16 [1984833625925686209,687512293147]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w268,w0,w17,w137,w2,w11,w225],[w306,w0,w1,w137,w2,w11,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 1 [879]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 222 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w63,w1,w13,w2,w11,w12,w225],[w0,w1,w228,w13,w2,w12,w225],[w307,w1,w13,w2,w11,w12,w225],[w0,w1,w13,w308,w2,w12,w225],[w0,w1,w13,w2,w11,w309,w225],[w0,w1,w13,w137,w2,w11,w225,w310],[w0,w28,w1,w2,w11,w12,w225,w311],[w5,w0,w1,w137,w2,w11,w225,w310],[w312,w5,w0,w1,w137,w2,w11,w225],[w47,w10,w63,w1,w11,w12,w225],[w47,w10,w0,w1,w228,w12,w225],[w47,w10,w0,w1,w11,w12,w225,w313],[w47,w10,w0,w1,w11,w12,w225,w314],[w10,w0,w1,w137,w11,w225,w314],[w10,w0,w1,w315,w11,w12,w225],[w316,w10,w0,w1,w137,w11,w225],[w10,w1,w137,w224,w11,w225],[w10,w0,w266,w1,w137,w11,w225],[w10,w0,w1,w137,w146,w11,w225],[w252,w10,w0,w1,w137,w11,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 222) (nx := stop_x_6) (decHints stop_P 436 [6641449402460023563,11194958681450679083,13888627221370465131,12731873730924822710,12951716722041074622,13915861103716520662,3110750852214748849,8906883987644558114,4549183658973966862,13887165637853155581,12731883665184178358,12951716722275038142,6200883561196868310,12989660369585662956,7727117177265372348,12803851401087574239,2447344323820314369,8879490016363307231,881041044079078314,16072408223124086698,12758434896112110176,12890349730961354707,1099142963886339776,7798898647437979828,1025655223041719805,12713907544704922639,12929713107958109456,1238227317421314327,5842771096347242719,12804492588903088325,9924160902708507169,1709430625091041720,1229816242667132185,2238026760098360853,6595829648831651599,12983616899907772702,1291391687120306888,16551257626065346239,10487495835506514097,1087822795344122257,12759114565311107487,1279850301172348341,3229916222652617457,13938907786491678508,10614751758569470744,12788924372047296892,13093777071777976599,8904033779867277253,17705259510034143611,17451215649934501645,1709029727515978786]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w223,w10,w0,w1,w137,w11,w225],[w10,w0,w1,w137,w11,w225,w310],[w312,w10,w0,w1,w137,w11,w225],[w271,w0,w1,w2,w11,w12,w225],[w206,w0,w44,w2,w11,w12,w225],[w47,w63,w1,w2,w11,w12,w225,w229],[w63,w1,w2,w11,w12,w225,w229],[w47,w0,w1,w228,w2,w12,w225,w229],[w47,w0,w1,w230,w2,w11,w12,w225],[w0,w1,w230,w2,w11,w12,w225],[w47,w206,w0,w2,w11,w12,w225],[w0,w239,w1,w2,w11,w12,w225],[w206,w0,w1,w137,w2,w11,w225],[w0,w1,w137,w2,w146,w11,w225,w229],[w252,w0,w1,w137,w2,w11,w225,w229],[w0,w1,w2,w256,w11,w12,w225],[w271,w0,w1,w2,w11,w12,w229],[w206,w0,w44,w2,w11,w12,w229],[w0,w44,w1,w2,w209,w12,w229],[w47,w63,w1,w2,w11,w12,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 222) (nx := stop_x_6) (decHints stop_P 626 [2238160480409065745,16073599622240278929,945220128359052912,1707172882528006539,1806780047146811167,1747134400739489529,11065873540748226366,11029861913329602321,3412421271633368049,1365120149959807249,9822623614400619185,705306936437631931,14659462279033924422,15626284318220947648,13766461409384973256,873909436978820175,13319637476096790802,5112112789097477042,13134457429776735517,17734443940033853436,7779955641115705220,12758639542989193067,17344400875750101244,10520267519408684023,2122248958679673707,4547810929017999647,2446282046381814218,12722533347111467039,9365269933940478128,890299613933215660,13267599335045264520,3146996465374511039,14244793652987960590,811789275044676234,13513257034210607211,1509853842092854795,5959717253137804461,16956329365322297275,7072351026961710075,12192259862726556603,13456387934574619658,11668759618424291002,11651298950493831420,11804207369595563437,3845973969486503738,3228150706168972202,14029450870468244847,1097819252756968115,13816678360277328837,11284961410418986687,3127234528657547904,13525634270639104587,17348077819448440702,6850269757024679693,10212962695401360310,917446019740613773,813938701431982860,14679323629792136192,13226383518101535670,13460047510251555708,13524339484018849486,13068240365545005611,12615011305329707963,795936145152592822,12948888032102828843,2242164740439716784,15347349102149997049,14635944320783896412,1828328354986373903,13235980335925104911,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w63,w1,w2,w11,w12,w229],[w47,w0,w1,w228,w2,w12,w229],[w0,w1,w228,w2,w12,w229],[w232,w0,w1,w2,w11,w12,w229],[w47,w0,w1,w230,w2,w11,w12,w229],[w0,w1,w230,w2,w11,w12,w229],[w47,w0,w227,w2,w11,w12,w229],[w47,w206,w0,w1,w2,w11,w12,w229],[w47,w206,w0,w2,w11,w12,w229],[w47,w0,w1,w2,w209,w12,w229],[w273,w0,w1,w2,w11,w12,w229],[w0,w227,w1,w137,w2,w11,w229],[w232,w206,w0,w1,w2,w11,w12,w229],[w277,w206,w0,w1,w2,w11,w12,w229],[w0,w239,w1,w2,w11,w12,w229],[w241,w206,w0,w1,w2,w11,w12,w229],[w241,w0,w1,w2,w11,w12,w229],[w0,w243,w1,w2,w11,w12,w229],[w206,w0,w1,w2,w50,w11,w12,w229],[w206,w0,w278,w2,w11,w12,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 222) (nx := stop_x_6) (decHints stop_P 679 [13243744201379465995,14684991524595288944,13100052884767173814,10518473060585091251,18211634881803124959,1224047523253677990,12892874513686769935,13598213608651747507,13339604696482164924,4254559400874979792,15120491357129137115,15488390525075911378,13172393056288357999,18397174724408964813,13168630708691530007,12735812392529084595,17560575990562009277,15811271104731487256,17784080704312458092,13028549571880381457,14894746259664319198,1093580041516693492,5187497096181251508,1109681915764481837,18355471087036445365,15914600469013952336,1085838300100084176,18252896828206217925,5817175025505137281,2245907253032449204,3351230468277887672,12736830297570849452,8655765440056738996,1247762976142528183,13290030875579958655,13890160953456826108,3365299565837136880,1788222955408018348,17632238302285972621,13020556482276293798,17632238112260169291,17344559244253318037,13023204572861825252,1928350655252052916,18068647071009207316,10361510570113043413,13527499877072633014,5757283193887231979,12407680972613799615,7497924666360537439,6233227591004094687,18071482669459004341,4544255126325406917,12734715813998903060,13067336014814304496,2644934779658046972,13596217160286014476,5425519171525674190,17919708628118462380,4665952176460240909,12414402776781523700,10338992664438454558,1156347628648917246,11587404202496838475,13448225335177515264,2664952286781687540,12617868244893547451,3121767153692026877,13020509861227491275,994663210280505595,13524621648967977740,13676231113054091003,3127234312936732881,16967045305114231216,12684581982843695584,2162184163575143169,13874336699169606443,8579268553080685101,7670252401975531,5421787283814670107,2158362373695803323,3243067541781683157,17350962873093701677,7052633657261869069,13845738367672778752,18220875526]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w107,w206,w0,w2,w11,w12,w229],[w206,w0,w1,w137,w2,w11,w12,w229],[w206,w0,w1,w137,w2,w11,w229],[w85,w206,w0,w1,w2,w11,w229],[w138,w206,w0,w1,w2,w11,w12,w229],[w206,w0,w1,w237,w2,w11,w12],[w206,w0,w1,w2,w209,w12],[w0,w266,w1,w137,w2,w11,w229],[w0,w1,w137,w2,w146,w11,w229],[w252,w0,w1,w137,w2,w11,w229],[w223,w0,w1,w137,w2,w11,w229],[w0,w1,w217,w137,w2,w11,w229],[w279,w0,w1,w137,w2,w11,w229],[w0,w1,w137,w2,w209,w229],[w0,w285,w1,w237,w2,w11,w12,w229],[w0,w1,w2,w256,w11,w12,w229],[w232,w0,w1,w237,w2,w11,w12,w229],[w0,w278,w1,w237,w2,w11,w12,w229],[w107,w0,w1,w237,w2,w11,w12,w229],[w0,w1,w217,w237,w2,w11,w12,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 222) (nx := stop_x_6) (decHints stop_P 639 [1126775479190236,10164006165857620002,12684545588043155696,14042461066230774257,5328371945954083522,3173534926437969691,13455276505404477484,11583557353034522830,18204322770666068906,4475412666947099130,1267752074904449466,3275233204739814577,1274774330123426701,13159256090479161668,13020383383268329457,3048200136529147067,5422938457162801631,17735099789675793422,9286359744170937185,15568379316354420221,6879239012952587276,1953402245175458290,7007426472657416895,16932322249786139388,13510737016882253755,14902335417085456543,13924870562032587775,13768629691268994047,17415912070726287300,18185459480431409939,1111258491096185813,15562363451157773246,17397371248282697231,13695299079647206233,10311185516861190577,941252472176425150,13763188065662843568,72068310182658248,10577076402593410078,900991572659380171,10439111028759396544,16954887440538804976,14696031373071461291,13889111201371025887,13455276558981053890,10338906809430614222,1156312446239762686,16081237294143447793,9358351422143197569,724815657954807811,12251059685074987696,39278643910478000,29306337860976832,1779074930697047312,898501045120449407,12322324714663042816,9358210276238879659,56633209680682920,13744357918361952300,9358219167290886842,11727552172785147386,16553730411851743679,13763532262672502269,2161359850084769276,1558015324132073416,16118014627386759963,16077711990874614145,16911555469350949009,2158283903216668912,14684878547404405801,1025783810677846687,16967288765083755698,15914662099769225276,10511186206202668208,18004178316381373380,7574478170464672029,9880322226784240576,10511361958057942514,14668750901402942474,3538086712754621]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w1,w217,w2,w11,w12,w229],[w258,w0,w1,w2,w11,w12,w229],[w0,w1,w237,w2,w209,w12],[w0,w1,w2,w50,w209,w12,w229],[w45,w0,w1,w2,w209,w12,w229],[w0,w1,w2,w209,w245,w12,w229],[w215,w0,w1,w2,w209,w12,w229],[w0,w278,w1,w2,w209,w12,w229],[w107,w0,w1,w2,w209,w12,w229],[w0,w1,w2,w209,w233,w12,w229],[w219,w0,w1,w2,w209,w12,w229],[w0,w1,w137,w2,w209,w12,w229],[w85,w0,w1,w2,w209,w229],[w138,w0,w1,w2,w209,w12,w229],[w281,w0,w1,w2,w209,w12,w229],[w0,w1,w2,w209,w222,w12],[w47,w263,w0,w1,w228,w2,w12],[w263,w0,w266,w1,w137,w2,w11],[w263,w0,w1,w137,w2,w146,w11],[w252,w263,w0,w1,w137,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 222) (nx := stop_x_6) (decHints stop_P 950 [13311373360939316779,12682362577071278849,17413730972388563713,12876331096580180237,5413538928281004808,15914678337737785931,1945708471555669067,11321487208487424223,11341566054947855819,11342612515535785461,15377837769248333771,16085777177830863289,7706045342486348945,2157965152257609557,16076473707995209530,6313329547406355345,4331086154691285471,15801475182330159583,1809873800369906143,1953262570338906549,15806710379865219551,5818435604141423445,6458689429188238165,6172779157334482613,2678412383563553563,14660286207628204882,13046564647432074613,2460475721240629681,13483309742430221253,11664107994976334789,1800516035506652111,16627552314377683151,16095406944558189808,932986052155407489,8078080046910978892,14923554738908832364,17679934488509664112,13187016554677218077,1005646798862885419,14681378227500108937,14101297562986987188,4187772273326300660,14662512787402214587,5765082539696614407,12817098433030959583,17294423031546932232,842982487598406429,30410919114378367,1947539343990791664,12739308890716237904,10439064798294384142,15035564155860487673,9153741065007661778,9867416520074664717,6869498749136949248,15789046053130335439,17568456244320132949,2157437385810294139,5500384012407231992,6132809710665954549,2159232283931843355,16572608601858194476,15781089940196813755,15804622358543446647,13069087264331395183,13668716368294436638,14825205255221349885,13334583185233219060,13453255799578785207,12685432619693978085,13969886424937922993,3039527188169812742,73531068212436898,12748312901746290715,1950879407404616378,1950534843447226651,1950369873910673755,3248592640819378303,2186285911502806987,16081713191140319057,1274830050870292657,1702887415763681051,8127714984371884465,12743785118339702256,2157226566568598286,13076746900992734620,204632366861275149,121646689484287239,1797731022704637696,9952376492626280880,12402332832394817536,10357479780056546560,13555257152622885842,432827266332004285,14564073087393861147,17415946622025572831,116813084658326301,13969934050936926687,2011171625986956786,12682384730023198734,13969885538454346609,809305476978975274,6128826294731995439,16793357448786082095,16110204777300541919,15861112323060200784,10033670185682203392,16769067350640793779,8871232790980396016,286189415737003659,4039509030013683727,9291156787544586255,13238533125854434863,1040604986168279288,3589183151434333051,14684993169447394547,17678615840133003449,17451362733205453680,8902344858972093361,12228343233311]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w223,w263,w0,w1,w137,w2,w11],[w0,w63,w1,w228,w2,w12,w225],[w0,w1,w228,w2,w12,w225,w313],[w47,w0,w1,w228,w231,w2,w12,w225],[w85,w47,w0,w1,w11,w225,w313],[w47,w307,w0,w1,w2,w11,w12,w225],[w223,w0,w17,w137,w2,w11,w225],[w23,w0,w266,w137,w2,w11,w225],[w223,w23,w0,w137,w2,w11,w225],[w307,w0,w1,w137,w2,w11,w225],[w0,w1,w137,w2,w224,w11,w225,w314],[w0,w1,w2,w317,w11,w12,w225],[w0,w318,w1,w137,w2,w11,w225],[w0,w1,w2,w319,w11,w12,w225],[w316,w0,w1,w137,w2,w224,w11,w225],[w223,w0,w1,w2,w224,w11,w225],[w291,w0,w1,w137,w2,w11,w225],[w0,w1,w292,w137,w2,w11,w225],[w0,w320,w1,w137,w2,w225],[w283,w0,w1,w2,w146,w11,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 222) (nx := stop_x_6) (decHints stop_P 555 [17922509623689724403,10027842896797797232,10016265180447716235,3251020389732285246,4281548012720369547,13165077051708002783,13670328895655633651,13669478972973299395,1293033039375808192,17555276787925238047,5336185777024605201,1293033154868789535,2241685663567833884,7715213502499893697,4403941894125592365,12951911878548654907,16237412902235928243,9176662519813498870,2197617555302115326,1222032467445240305,6412512283805482271,4903307825359515564,6709783104752124660,11458000913177636911,12881070991372459518,11100793502194484918,877124867298885279,2159968409186524940,12370020324850166780,7722563590720613227,7758483259997986574,15122943974046444651,16098149815533827766,3718462837739664081,13456387934574619657,17777600721732812474,12806684602704031542,1520758699386019745,17705851216487680826,4340609070630313761,12849042675652836555,17004461805813902114,2885058879048958012,12736402551098892162,14033279745817225143,12244068766808834306,14105750910568876970,921896815672150451,4335597216778191816,705306936437631804,5875969129636987432,1290483365862488465,868784611368471435,10022956052925239775,1195990237164648717,13312282122555787403,16767933024363393258,13164216184432565749,8976458683952576456,2160269731027857631,10533687050447741117,4225479997959903361,14893527000033583052,16937575381014073022,2143063666231143424,16153019867730804972,14754004321989361681,8992787386672549367,76791952258470735,272]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w1,w321,w137,w2,w11,w225],[w0,w1,w137,w2,w11,w265],[w322,w0,w1,w137,w2,w11,w225],[w55,w0,w1,w137,w2,w146,w11,w225],[w0,w1,w137,w2,w146,w11,w132,w225],[w133,w0,w1,w137,w2,w146,w11,w225],[w24,w0,w1,w137,w2,w146,w11,w225],[w323,w0,w1,w137,w2,w146,w11,w225],[w0,w1,w137,w2,w146,w11,w225,w324],[w325,w0,w1,w137,w2,w146,w11,w225],[w0,w326,w1,w137,w2,w11,w225],[w0,w284,w1,w137,w2,w11,w225],[w0,w1,w267,w137,w2,w225],[w223,w24,w0,w1,w137,w2,w11,w225],[w0,w1,w137,w2,w303,w11,w225],[w0,w1,w304,w137,w2,w11,w225],[w327,w0,w1,w137,w2,w11,w225],[w268,w0,w1,w137,w2,w11,w225],[w0,w328,w1,w137,w2,w11,w225],[w0,w1,w269,w137,w2,w11,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 222) (nx := stop_x_6) (decHints stop_P 570 [17361811467906583691,628174136680165423,13767249766738759833,4087767126821747390,13308150692092528819,14047075005799579912,2158044830724272011,870254386722160845,13842687643414629483,6819506724511861772,1804866586524855340,12946229050547810696,17494165440765806262,3205836692171508534,2159806552643415244,13400882358242107373,12325822192939282655,10511928388756450475,9292018804863138092,16094716473365757087,2158012308461106864,15056314078162241870,17556054764020485391,8897754056794874832,1813873749478132683,12946229050547810696,10020518751629494199,12697932068348293515,9838976060397137048,12267447746229967032,12686511969347369139,15785270123297291982,16071295652385566943,17000223191453140097,66460795060145344,16942187416368627948,5031369449270272,13454979837518895873,16093321600146860542,17685519984867802032,16999681291470011933,18064723962811632640,11811723202588148002,10240613555063142714,14034006707479896543,9804525139960184510,11748403491130752705,894926653107239994,16981855846147396409,8033344405407177163,1953378124297871011,12208042658683669131,13455276506424029962,9510511058946861630,12014444779576017402,10020520899413914042,13166476584908026251,1781323783535669448,13450737761929576207,13379842149398460824,1128503004864044950,3616157656123706024,4225479997959903361,184784541850395]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 140 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w47,w0,w1,w13,w2,w11,w12,w225],[w0,w1,w13,w2,w11,w12,w225,w314],[w0,w1,w147,w2,w11,w12,w225],[w329,w0,w1,w13,w2,w11,w12,w225],[w329,w0,w1,w2,w11,w12,w225],[w0,w1,w13,w2,w11,w12,w225,w330],[w0,w1,w13,w137,w2,w11,w225],[w331,w0,w1,w13,w2,w11,w12,w225],[w0,w28,w1,w2,w11,w12,w225],[w5,w0,w1,w137,w2,w11,w225],[w331,w5,w0,w1,w2,w11,w12,w225],[w0,w1,w46,w2,w11,w12,w225],[w47,w10,w0,w1,w11,w12,w225],[w10,w0,w1,w2,w11,w12,w225,w314],[w316,w10,w0,w1,w2,w11,w12,w225],[w10,w0,w1,w137,w11,w225],[w0,w44,w1,w2,w11,w12,w225,w229],[w47,w0,w1,w2,w11,w12,w225,w229],[w206,w0,w1,w2,w11,w12,w225],[w0,w1,w137,w2,w11,w225,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 140) (nx := stop_x_7) (decHints stop_P 1659 [12877416181436017451,14455291132956489922,4268140840799142117,7729420795775465335,4662363801981370219,8902625850766023748,9779737682924747675,15049257201295406536,17644336661207471792,11212630780622343181,3416995353879878443,17107903517220914940,12748677462885768043,3126104738525544881,7416631589367034550,2449183530979221355,1006186073477114764,7730064029266655036,12877962697021646772,8893885216010894151,8893900549279021933,13238466814574030189,8906883641368086450,11203633689990503323,6633410256355171195,5498327230004939899,14743549859849804667,2183517609635985019,10150424019695623645,12819145454949076189,11208488172325565894,4281647209565894584,7769825046713253167,13381823628602028751,13315377971892108476,13381233190823901623,15471757764328864182,15688765290719270349,12736109049711739830,14320534030683788223,15189904719045312985,13886216912921611553,13096667564991692981,15621216643457598912,13166752557054539201,12732721480257353401,15622386605654193072,12732714857452656845,7749584411975463091,13597568608685834463,8897876582093732284,11199111129398602733,11203550360694922091,17777515246540454811,14319408457180454689,7742744250186363384,7729636473858979511,10940344636381722292,7744902160319420377,7744817362187816059,8969899885272460155,7748364599065037931,6583043690532330461,2296051559595160443,14946148600045223390,16553206761449973170,13166188561532842673,5938881676493662134,2267406240108574075,13315931237063607991,4579253685822157035,17034563076803621373,8210663364410585520,18291590625601903974,12733300961439063921,14249587181885965762,13097667149189988533,1093044050211489216,13025452752162544769,14716906803911770032,10812576198318377412,4929577778830009334,3333706109692428559,140650286354388061,1221547798256959519,4916542041704427551,14935008436432878347,8970550385216837955,9299789249467218956,6605389062506797068,15712117724876069803,9010583545488972087,16552928483023289612,2187417119254630593,2187572903610023199,2187360667517910303,5820106138489004226,14680521760764305195,10212875841493597104,16986963080464359309,12803993666582608000,13527518859655624193,142914244885330828,15050954161312739359,13315377976607095728,15688443420866171577,14535589592833772250,14616917238143830456,14617233901484361928,13166755894345185480,15184109180102039225,13313987137079127434,14469160450342762703,14018697219411658953,14468615118613032232,1006188288493013720,3246526706417196829,12496113536949998431,13014042875186056796,3124384733467099824,10661059028726298760,3458004686589972477,10108813734426050526,12731873734610869388,14976932628334694355,16192059922135437272,13886222457540490690,12948887626595939781,17994765197356154841,809252906262551821,6196193324002380603,17034562793644668596,12620888053033054640,2940356923180933664,6465129125293256946,3139275816921265563,6168622771082426639,2216037042558656277,1004495194000244984,790259650813360061,13884453258911994079,10127640265441878263,1093218019185469874,13297048991262515442,12830604846907241209,6633692149864576969,7406090082160586949,6320276923228030662,11194182523215213947,12894110288502003099,14526588263779596424,10155883128684343545,5741689711736966927,3395251731286676986,3395251306000020209,3107020929966765809,15543465397858872173,8594192224409205846,13989418544476831820,2360489029379965472,14682932036196350786,18137135086611729472,13527525223021038516,2286626883077849887,17931661967294712755,17489649682476928416,12876554145633361092,15345865351855031476,12422648567271800140,14820252798165363746,10807170635477557932,6179137749148982347,12412962570295858460,18070329207269638596,13271627671333129125,16117322087769258884,16200497621511483616,14334231604455583925,10004953063143645887,13821476633428078523,13959401536543312831,3108243171053456313,18225311016959329858,17085279499986009325,6875671561900053218,1954014633941335114,14903504365499053083,16076473630027866063,2012297784696951264,5430941401608289307,259295072405264686,12370035659790285423,8011525342749762019,11665356211632325817,14865111534975726499,12336392556089763000,3723257731243193259,41225005995]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w1,w237,w2,w11,w12,w225],[w0,w44,w1,w2,w11,w12,w229],[w47,w0,w1,w2,w11,w12,w229],[w0,w227,w1,w2,w11,w12,w229],[w206,w0,w1,w2,w11,w12,w229],[w0,w1,w137,w2,w11,w229],[w0,w1,w237,w2,w11,w12,w229],[w0,w1,w2,w209,w12,w229],[w263,w0,w44,w1,w2,w11,w12],[w47,w263,w0,w1,w2,w11,w12],[w263,w0,w1,w137,w2,w11],[w0,w1,w37,w2,w11,w12,w225],[w23,w0,w44,w2,w11,w12,w225],[w47,w0,w63,w1,w2,w11,w12,w225],[w0,w63,w1,w2,w11,w12,w225],[w47,w0,w1,w2,w122,w12,w225],[w47,w0,w1,w228,w2,w11,w12,w225],[w47,w0,w1,w228,w2,w12,w225],[w0,w1,w228,w2,w12,w225],[w47,w0,w1,w2,w11,w12,w225,w313]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 140) (nx := stop_x_7) (decHints stop_P 1661 [5416505873903538077,11341456825751090358,2471151448450865966,18249648433529869903,17580322173277326285,16306986632474845407,5545044612829023730,14771046177648278429,13279932486921198619,13279790574869853364,15110068503371787492,7888946504389312297,12738352040871996283,7813036383082623460,13530738362533383547,14155032723903431140,10222059395632656580,13461050431148968463,15043381804470649828,13650200207227932872,17783043179266767844,10205425943229217766,6631539192863709711,12876554123893657167,8591473136179560932,16199869303132239627,428353035069087168,13097655130955367084,809252701462219584,5412302402903411548,15254734323165881524,8714851528667513312,2165437895711489611,16200486600725122875,14270829128250994881,6699020936439199664,13249836067772026747,14926084869861432567,17603177085911440933,4667071102521183386,874864419318520859,882921083990445124,4570102361037582772,4907546283527156731,3169546931300680162,12317945503125788347,9204033577048322143,17639394660629925590,18139867894861619063,17100113766781174424,18225501430292999676,3374019771543387373,14157330820233156340,6863962721915690959,6912459166324761646,17494509344574342911,17091092080049119960,10584785037765561074,12680161618192608153,6605561686307612669,6578593895502488959,5462016076266843051,15400821689178610526,5432663539845815481,11357344829680306987,1953328162724765503,1870054723527439051,17578082266779415612,16076473999537708445,4560779444212346193,861528690842522831,2158294878436573135,2014222515297995526,8566451166617181467,9216324641795137406,14168280398962833916,12623063910243309300,11486981454201353420,6857963943989719472,9034747634997009954,13530732902934770295,13572661488049178196,14248364225917245365,15542687259939747771,15543848344178845622,11212649528743614390,18142605395343932252,8140176129158511384,13381695993395863451,13239399588295329721,3401050857960748985,14290462324819177299,12732210245904257505,12794510408330990930,1799081653800760240,8140871438550314813,5892198272669514287,2040628964723189020,6653440677089336331,11212656901129898844,4254506622008276309,13059210737945123643,3390703598159736656,12939039300946076410,17707955754275298868,2176135087923961707,4676905180001789711,15955544764761982075,13175197677106457979,8901284222379415255,13382929745922521899,5166991844214159799,15481046442855347323,15332423334297580214,5311913043166740404,3005725920030653340,4962365486649684603,4921744850964810973,5395557866283150925,14254050515945803116,4930390792661142966,5570191631321582431,2247849014428808404,14185155497568818883,5743994134004363499,14137912229012729083,17527847966284233803,13532678947468166209,17781090303343871693,2115578415993371697,1220773651587779932,14774967921943485339,15298671990902603579,2242331279600928508,575422110753391600,13296979451234770012,15048412776365274185,2094448385408652976,6637937446153304861,14249593864851279196,793185217426079925,13887710763929066542,12746806243949606341,6641503805144887984,13025453125820689166,14749557901210206128,18215670283488578319,13134451741208933958,12731873739785834745,4970209339491023283,12750729242991685531,17370296880127340575,12732715249521725185,2211532071593291955,6903291935593838347,4412226859883617491,17779316127473323293,7044124398827478298,809305477464406795,809252906846599995,7768090586561329979,4254506622003322317,795794759667837755,15109332653429451579,809273665447140095,809305477467540283,15842268463227411996,5542556117931592459,3300359021356845883,12732714849550126893,7822110748193801955,4278698578624081115,4289750048362425147,14611202269877320477,17730461673417215834,17561424797168439040,14775812419886004992,1027088668333037503,13605885610022342203,2120340760612897014,12808744016889761052,17562524772652529331,17730455545578470152,15344809238250601363,6985100038473236303,67570766057519979,2026174590727812111,17586339945147010923,16076842421577542496,4680945815404474608,17784434510323052559,1088776412653886528,13839345338675218096,1097542349648802772,17569587572466840502,5493051568160520983,16145229790490718223,15331296300806427073,14181488622003541187,6985099793732165873,4403425585069671439,6142854112812670013,4547602021540936629,2090147074131741909,3437080311948296645,5336185818391366350,9591730543127147963,13963620943193698692,2020898021528863178,48602870715345836]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w47,w0,w17,w2,w11,w12,w225],[w47,w23,w0,w1,w2,w11,w12,w225],[w47,w23,w0,w2,w11,w12,w225],[w47,w0,w1,w2,w11,w12,w225,w314],[w25,w0,w1,w2,w11,w12,w225],[w0,w17,w1,w137,w2,w11,w225],[w0,w332,w1,w2,w11,w12,w225],[w23,w0,w1,w137,w2,w11,w225],[w307,w0,w1,w2,w11,w12,w225],[w0,w1,w137,w2,w11,w225,w314],[w0,w1,w333,w2,w11,w12,w225],[w0,w318,w1,w2,w11,w12,w225],[w0,w1,w315,w2,w11,w12,w225],[w316,w0,w1,w137,w2,w11,w225],[w0,w1,w2,w334,w11,w12,w225],[w0,w1,w137,w2,w224,w11,w225],[w283,w0,w1,w137,w2,w11,w225],[w0,w266,w1,w137,w2,w11,w225],[w0,w1,w137,w2,w146,w11,w225],[w252,w0,w1,w137,w2,w11,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 140) (nx := stop_x_7) (decHints stop_P 1850 [16060081861916572427,863559984592143429,17602265804212001787,12973528305717727100,12731873730921479600,12732718761492132019,13279104585125901235,12809394225178598845,17730461716316401853,2079393042002101344,2079268043335867611,4269909547252701963,13329523549207547115,16952916632914868110,3272794128211966779,4268017586354416429,18113346358486961675,14225478199265250625,17595065713604385482,819051834044538177,4559527255938085044,12734204489631940418,15284948009340341695,13812750835630586821,17358757799194988029,15783950365686111267,1084802055664836571,15810972173100342747,4254560084951882524,4254559192405117755,15783722355269503803,2079306385076789099,15783950163029728475,12992774003609033483,7738980494532237750,2461997856889781532,7503749605753185820,13456951171117727992,6076512705229134832,18068937519780675925,13963600356736609472,841059385403425226,4903764742910524332,12982482506587253515,14178533372908506559,15331331512151027892,14757655808049991635,809318465021336417,13025452118796775604,12948046515451248816,4878609732974391475,14177828727253419019,1102327428748128436,4543556296338858230,4921549346469256411,4738943542746631179,4229968959885392219,1056994843281437611,14766437774398385387,3895573608732028139,17856992252258608108,13118841733729029291,3766168443297901370,12338370821125485483,13029946415527444723,13669802362753310130,16489018674459755741,18148241973039582145,10210819569300255519,11302852771684075739,14040934790626659167,2295500993108302635,13111318953931885780,14177872320927232543,12979165170634702260,13532678947482845693,3599716541365613773,3340428140022538060,14895601680177490617,13324899773157527246,12951890107421639165,13400094774442277562,15842328647019990635,4229740606596063083,12962392904250375966,11178544176247487162,5704824245975338795,17676492539526374388,2304529044652117773,13960248789803794365,3139275899690140089,11223807797323096619,13335048068634622223,17415905438500377081,13110224374520472208,11209734063199591417,10444378166774405915,13794259547022556447,2733930641882198459,17415904708599533791,7745389775952081617,1103669223964573035,12223670592610693468,6129517200354027946,4481558478753259057,11953534375880700730,18040919462918229923,11665355696336219661,9155239833041694943,15182705757267962877,2214857276803507199,16325282505961042143,6613070230246378434,1004843456978181135,5529380350961851263,14771046177650309948,16321832560233258011,13096744859287796866,13554457998812102897,8881353227527662530,17848345294731194895,1107360006654360352,13149151345048774578,8927253457120377271,5485665510797479756,14743549447524555643,13236838732624962226,12830609244927145913,2171009567088030135,16076474043002908895,1954828193912191472,11189678933503250203,18433993864174844971,14506009693122829283,16334289705216094689,6073135312397554114,4733762716798557253,18103428285837984482,11248809882565802780,2054453431434517531,17415901014341407173,12809330645387910066,17806664042603987377,14603621814026607274,12336268880177048236,899447843036805811,1563581471784443376,56242438804484431,1953175975925847377,3888513816333397987,17776471629415707167,15264039851669547829,16052715143317337283,12722506485557179891,14323349952843396806,14111684970732242116,7852988601736810182,13766930892181460168,14320304283928359455,7852989692911014878,14324198603919740155,17016501811039487673,14181488622003541190,16824461528304705230,14463285449680353220,3205481143972579266,8947663090205031468,13829413049632677771,10936924413317619196,14496114324027628441,13301882643785750681,12746790891378164197,13415159743119013306,14702419424593521832,11060221436512821196,6615521757654666265,17707245240616987422,14188925567447881757,8964448008196456087,1004836742610296000,16551660144323920075,2187359641008807425,13601038788584246160,4544285453146699704,3426013298886118896,283934517840246960,13964760878357202111,12379528961818824188,2160263284782844592,14395711967450931336,15042317441475282880,4539642417236723383,16175812485523836688,284008321278557969,14395710814169349888,3205551512701028290,8947693433644657788,18050954625908459820,1141695475886307357,17874760661596088056,3183618517106523227,9037455052201950252,1093390611491852139,17494165411321790695,14424075420099685504,1093385340053539266,12334493497527694024,14568080535674727292,2161589143102237863,13948175242746138377,8947751392837613504,14035481994570379132,14396513543556874441,881332927533428942,8898035533331856251,1006473562962033708,13668344569109904200,14394286989811626487,14393718572264703959,17349748981907239111,17494165440734310321,3205485946614852785,1007433218471938847,2985652040]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w223,w0,w1,w137,w2,w11,w225],[w0,w1,w335,w137,w2,w11,w225],[w336,w0,w1,w137,w2,w11,w225],[w0,w1,w137,w2,w11,w225,w310],[w312,w0,w1,w137,w2,w11,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 140) (nx := stop_x_7) (decHints stop_P 390 [14522925734795643792,10320276455414300903,14747885441165093891,723394004013542604,9358351416516065459,12682664049730390194,10511272900184989464,13873897337341806772,13978081530448242636,18203386405276350417,558461803263099073,7915504988708988,6598589000187953649,12912853308500457742,17030676446105842485,15842274241049182333,17010353846623120177,7944001266717360607,17019361049224871105,13453284795647439587,2161392258449824661,16937663805921225577,7944001868453686172,6565749880339545691,14035406403028894515,14034311190279894978,3331171749989201863,5740746698602032108,198933478992995061,3691331252391345233,14033349608551918234,9053136454927339778,6787401489491817194,9483639881377427002,12225640948842542307,10511307700995461599,3467202866995636906,3691460392463303135,10055138493818702650,4483437973921985808,16363073914978448186,4190946998295317]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 65 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w0,w1,w13,w2,w11,w12,w225],[w5,w0,w1,w2,w11,w12,w225],[w10,w0,w1,w2,w11,w12,w225],[w0,w1,w2,w11,w12,w225,w229],[w0,w1,w2,w11,w12,w229],[w263,w0,w1,w2,w11,w12],[w0,w44,w1,w2,w11,w12,w225],[w47,w0,w1,w2,w11,w12,w225],[w0,w17,w1,w2,w11,w12,w225],[w23,w0,w1,w2,w11,w12,w225],[w0,w1,w2,w11,w12,w225,w314],[w316,w0,w1,w2,w11,w12,w225],[w0,w1,w31,w2,w11,w12,w225],[w0,w1,w137,w2,w11,w225],[w331,w0,w1,w2,w11,w12,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 65) (nx := stop_x_8) (decHints stop_P 1025 [18314834749624761899,11177505601357716227,17993058757809651231,15202071575775910769,17993991264356758831,2297391929736699873,8534869517018294718,16284488338344124190,17719375290328096733,17713816405950537441,9202955699189467137,14936685814616455163,15051793415780292168,16671551898561536693,17928582133008117313,17352614563820815491,17621729814513270529,17925978254712419468,1021012597798748130,5259711199368427383,4560168168161516684,5632710945214205038,10312814608507658936,17784960432898782452,5256800745155022834,17532312095363596623,7403402631348178760,8813345782455741227,15160847141953264670,13141464261066698277,7360653544132562372,3163643163966141938,18122405151510036959,11245167653933663846,7413689895289097948,17132229020016228207,5754507938830117617,12847460170184115388,3107162816441691764,16008922706260943542,17431065754462255215,8647438435802382365,8139992057000353566,11181102961125753311,5105309965245405103,11598691909614621160,7887760488077523471,13564077217491218364,11597770986922947835,2726440907116777372,5460003620202658852,6720673539802361693,14560033088261229508,3124549209435468779,9418651004820716143,18115997454927682846,8015799284508867579,17996623533124289790,14036911345056632580,4552723426583731297,17352604400803362250,6853454463450962948,4268256816320241033,356013963661016911,5696348199528193820,12809276176066358912,13190204315995976131,10264530073867220850,9168630118125670139,11261748110825873330,5048356262107946484,4926168144952577885,17569368643682180596,1121429242156912669,2189294459630067302,4416921806467658423,12961276711181535293,17571291792015611087,15557437502745077306,1729187926620739317,3743528530030050811,2232411453782684479,17559310591969325999,3412917515778647617,18162947998145679604,7624342499371378418,10314001956454426150,15124782978724591063,17790944652333003189,7786614842629181340,16609876320036479518,8049734613922340649,3009140065950656251,2474712787338042402,12318051426246222514,3009005326737323622,1124569664204960412,16615171074517241666,2768589928670109937,1964104200877983334,18159040700285871131,16623626259546184645,2199853075297676925,7490563516087607035,17433348293593423165,15330790773459656234,16585336694380282835,2190420375542374021,15418486712824325113,17753072878876947176,12176519089096702404,17516173728229002847,17527833320123817764,2176901341710447366,2462099197988381362,7387739376321568242,11252738596974325686,18383687049792200178,2015908278882091001,2199557783257472795,134856320382530022,16586342424350434926,11]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 15 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w11,w12,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 15) (nx := stop_x_9) (decHints stop_P 60 [17489776719433441067,14031460206022175682,17739505987566629561,4610555114868934755,11814880232591190472,7538072015104413624,18117904127761093880,32100278]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 255073478046806778
def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [15, 6]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 21) (p2 := 23) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127114__k13

theorem PEqualNP.Outside.V_meta_127114__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (255073478046806778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (255073478046806778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127114__k13.upper, PEqualNP.Outside.V_meta_127114__k13.lower⟩
