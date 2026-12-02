import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127481__k13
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
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Unit
def mkKwM (_ : KwD) : KwM := ()
def kwOK (_ : Nat) (_ : KwD) : Bool := false
def kwFast (_ : List Nat) (_ : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (_nd : (l.map W).Nodup) (_size : l.length = k + 1) (_lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (_h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases hT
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

theorem tooSmall_zero_not {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


def y0:=0xf0f0f0f0f0f0f0f0
def y1:=0xaaaaaaaaaaaaaaaa
def y2:=0xcccccccccccccccc
def y3:=0xff00ff00ff00ff00
def y4:=0xffff0000ffff0000
def y5:=0xffffffff00000000
def y6:=0xffffffffff00ff00
def y7:=0xc0c0c0c0c0c0c0c0
def y8:=0xfff0fff0fff0fff0
def y9:=0xffccffccffccffcc
def ya:=0xfcfcfcfcfcfcfcfc
def yb:=0xffaaffaaffaaffaa
def yc:=0xeeeeeeeeeeeeeeee
def yd:=0xfafafafafafafafa
def ye:=0xf000f000f000f00
def yf:=0x8888888888888888
def yg:=0xeaea0000eaea0000
def yh:=0xaa00aa00aa00aa00
def yi:=0xaa00aa00aa00aa
def yj:=0x3333333333003300
def yk:=3435973836
def yl:=0xa0a0a0a0a0a0a0a
def ym:=0xffffffffcccccccc
def yn:=0x3300330033003300
def yo:=0xffffffffffccffcc
def yp:=4042322160
def yq:=0xa0a0a0a0a0a0a0a0
def yr:=0x5500550055005500
def yt:=4291624908
def yu:=0xffc0ffc0ffc0ffc0
def yv:=0xc0c0c0c0c0c0c0c
def yw:=0xf0f00000f0f0000
def yx:=0xf0a0f0a0f0a0f0a
def yy:=0xffffffff0f000f00
def yz:=0x3330333033303330
def yA:=4293984240
def yB:=0x2222222222222222
def yC:=0xf0f0f0f000000000
def yD:=0x3f003f003f003f00
def yE:=0xfaf0faf0faf0faf0
def yF:=0xcccccccc00000000
def yG:=0xf5f0f5f0f5f0f5f0
def yH:=0xfa00fa00fa00fa
def yI:=0x2a2a2a2a2a2a2a2a
def yJ:=0xffffffff3f003f00
def yK:=0xeaeaeaeaeaeaeaea
def yL:=0xf8f8f8f8f8f8f8f8
def yM:=0xa0a00000a0a0000
def yN:=0x5050505050505050
def yO:=0xf3f0f3f0f3f0f3f0
def yP:=0xfc00fc00fc00fc
def yQ:=0xf000f000f000f0
def yR:=0xf0f0f0f0f000f00
def yS:=0x4444444444444444
def yT:=0x3030303030303030
def yU:=0xf000f000f000f000
def yV:=0x7777000077770000
def yW:=0xffffaaaaffffaaaa
def yX:=0xf0c0f0c0f0c0f0c
def yY:=0xaaa0aaa0aaa0aaa0
def yZ:=4278255360
def y00:=0xee00ee00ee00ee
def y01:=0xf0faf0faf0faf0fa
def y02:=0x3f3f3f3f3f003f00
def y03:=0x3333333300000000
def y04:=0xf8f80000f8f80000
def y05:=0xffffff00ffffff00
def y06:=0x5454545454545454
def y07:=0xe0e0e0e0e0e0e0e
def y08:=0xaaaa0000aaaa
def y09:=0xffffccccffffcccc
def y0a:=0xcc00cc00cc00cc00
def y0b:=0xff33ff00ff33ff00
def y0c:=0x3333000033330000
def y0d:=0xa0aaa0aaa0aaa0aa
def y0e:=0xff77ff00ff77ff00
def y0f:=0xcccc0000cccc0000
def y0g:=0x7070707070707070
def y0h:=0xfa00fa00fa00fa00
def y0i:=0xffeeffeeffeeffee
def y0j:=0x5550555055505550
def y0k:=0xfffafffafffafffa
def y0l:=0xfffcfffcfffcfffc
def y0m:=0xeeeecccceeeecccc
def y0n:=0x3f303f303f303f30
def y0o:=0xffa0ffa0ffa0ffa0
def y0p:=0xffffffff0f0c0f0c
def y0q:=0xf0f0f0f030303030
def y0r:=0xfff0fff0ff00ff00
def y0s:=0xaaaaaaaaaa00aa00
def y0t:=0xff00ff00000000
def y0u:=0xcececececececece
def y0v:=0xff000000ff0000
def y0w:=0xee00ee00ee00ee00
def y0x:=0xafaaafaaafaaafaa
def y0y:=0xccc0ccc0ccc0ccc0
def y0z:=0xbbaabbaabbaabbaa
def y0A:=0xfffff0f0fffff0f0
def y0B:=0xcececccccececccc
def y0C:=0xffffffff0a0a0000
def y0D:=0xffffffff33303330
def y0E:=0xcfcfcfcfcfcccfcc
def y0F:=0xffffffffaa00aa00
def y0G:=0xeeeeeeeecccccccc
def y0H:=0x44444444cccccccc
def y0I:=0xff00ff00fff0fff0
def y0J:=0xcfcfcfcfcccccccc
def y0K:=0xff33ff33ff00ff00
def y0L:=0xf0f0f0f0f000f000
def y0M:=0xfffffffff0f0f0f0
def y0N:=0xf2f2f2f2f2f2f2f2
def y0O:=0x707000007070000
def y0P:=0xf0f0f000f0f0f00
def y0Q:=0x4c4c4c4c4c4c4c4c
def y0R:=0x3232323232323232
def y0S:=0xfefefefefefefefe
def y0T:=0xff0aff0aff0aff0a
def y0U:=0x3322332233223322
def y0V:=0xeeee0000eeee
def y0W:=0xffff0f00ffff0f00
def y0X:=0x3333330033333300
def y0Y:=0xeae00000eae00000
def y0Z:=0xffeeffccffeeffcc
def y10:=0xffeaff00ffeaff00
def y11:=0xea000000ea0000
def y12:=0xf000f00cfcccfcc
def y13:=0xffffffffcfcccfcc
def y14:=0x3333333303000300
def y15:=0x30303030f0f0f0f0
def y16:=0xc0c0c0ccccccccc
def y17:=0xcceecceecceeccee
def y18:=0xfffffffffff0fff0
def y19:=0xb0b0b0b0b0b0b0b0
def y1a:=0xc4c4c4c4c4c4c4c4
def y1b:=0xdcdcdcdcdcdcdcdc
def y1c:=0x8c8c8c8c8c8c8c8c
def y1d:=0xa2a2a2a2a2a2a2a2
def y1e:=0xff00aa00ff00aa
def y1f:=0xa0a0aaaaa0a0aaaa
def y1g:=0xff000000ff000000
def y1h:=0xff000000ff00
def y1i:=0xa8a8a8a8a8a8a8a8
def y1j:=0xfc00fc00fc00fc00
def y1k:=0xff0f0000ff0f0000
def y1l:=0xfaaafaaafaaafaaa
def y1m:=0xccc0ccc0ccc0ccc
def y1n:=0xaafaaafaaafaaafa
def y1o:=0xfff00000fff00000
def y1p:=0xf0f0f000f0f0f000
def y1q:=0xff00cc00ff00cc
def y1r:=0xf500f500f500f500
def y1s:=0xecececececececec
def y1t:=0xff22ff22ff22ff22
def y1u:=0x22aa22aa22aa22aa
def y1v:=0xfcfc0000fcfc0000
def y1w:=0xffbbffaaffbbffaa
def y1x:=0xf0a0f000f0a0f00
def y1y:=0xc0eac0c0c0eac0c0
def y1z:=0xffffffff2a2a0000
def y1A:=0xe0e0c0c0e0e0c0c
def y1B:=0x3f333f330f000f00
def y1C:=0xf000f00fff0fff0
def y1D:=0xf3f3f3f3f3f0f3f0
def y1E:=0x33333333f3f0f3f0
def y1F:=0x7777777777007700
def y1G:=0xffffffff22222222
def y1H:=0x5f5f5f5f5f005f00
def y1I:=0xffffffff0a0a0a0a
def y1J:=0xffeeffeeffccffcc
def y1K:=0xf0f0f0f0fff0fff0
def y1L:=4294770684
def y1M:=4244438268
def y1N:=0x3333333330303030
def y1O:=0xffcfffcfffccffcc
def y1P:=0xffccffcc00000000
def y1Q:=0x33303330fff0fff0
def y1R:=0xfff0fff033303330
def y1S:=0xfff0fff000000000
def y1T:=0xccccccccfffcfffc
def y1U:=0xcccccccc0c0c0c0c
def y1V:=0xaaaaaaaa00000000
def y1W:=2863311530
def y1X:=0xaa88aa88aa88aa88
def y1Y:=0xf0f0f0f00000000
def y1Z:=0xd0d0d0d0d0d0d0d0
def y20:=0xf4f4f4f4f4f4f4f4
def y21:=0xaeaeaeaeaeaeaeae
def y22:=0xbabababababababa
def y23:=0x8a8a8a8a8a8a8a8a
def y24:=0xe0e0e0e0e0e0e0e0
def y25:=0xa0f0a0f0a0f0a0f0
def y26:=0x8800ff008800ff00
def y27:=0x8f8f88888f8f8888
def y28:=0xaaa00aa0aaa00aa
def y29:=0xccc00cc0ccc00cc
def y2a:=0x8888000088880000
def y2b:=0x55ff000055ff0000
def y2c:=0xff550000ff550000
def y2d:=0xf0f0a0a0f0f0a0a
def y2e:=0x2222aaaa2222aaaa
def y2f:=0xff0fff00ff0fff00
def y2g:=0xf000ff00f000ff00
def y2h:=0xaaaaffaaaaaaffaa
def y2i:=0xf0f0fff0f0f0fff0
def y2j:=0xaaaa0000aaaa0000
def y2k:=0x54fc54fc54fc54fc
def y2l:=0xa8fca8fca8fca8fc
def y2m:=0xcfcccfcccfcccfcc
def y2n:=0xff0eff0eff0eff0e
def y2o:=0xf0fef0fef0fef0fe
def y2p:=0xf1f0f1f0f1f0f1f0
def y2q:=0x1100110011001100
def y2r:=0x88cc88cc88cc88cc
def y2s:=0xcc0ccc0ccc0ccc0c
def y2t:=0x7770777077707770
def y2u:=0xfaf00000faf00000
def y2v:=0xccfeccfeccfeccfe
def y2w:=0xcae0cae0cae0cae
def y2x:=0xafaeafaeafaeafae
def y2y:=0x5544554455445544
def y2z:=0x3300bbaa3300bbaa
def y2A:=0x5555050055550500
def y2B:=0xffffeeeeffffeeee
def y2C:=0x5f005f005f005f00
def y2D:=0xf0a0f0a0f0a0f0a0
def y2E:=0xffffffaaffffffaa
def y2F:=0xffaa0000ffaa
def y2G:=0xfcfc0000fcfc
def y2H:=0xffffffccffffffcc
def y2I:=0xffff3300ffff3300
def y2J:=0x5555444455554444
def y2K:=0xfff00000fff0
def y2L:=0x5555550055555500
def y2M:=0xf300f300f300f300
def y2N:=0x88aa88aa88aa88aa
def y2O:=0xc0f0c0f0c0f0c0f0
def y2P:=0xeeaaeeaaeeaaeeaa
def y2Q:=0x33bb00aa33bb00aa
def y2R:=0x8800aa008800aa
def y2S:=0x3333303033333030
def y2T:=0xc8c8c8c8c8c8c8c8
def y2U:=0xffffffffeeeecccc
def y2V:=0xffeaffc0ffeaffc0
def y2W:=0xee00cc00ee00cc
def y2X:=0xff0aff00ff0aff00
def y2Y:=0x2a2a00002a2a0000
def y2Z:=0xffffffffffc0ffc0
def y30:=0x3f3f3f3f0f000f00
def y31:=0x3030303033303330
def y32:=0xcfcfcfcf0f000f00
def y33:=0x33303330fffcfffc
def y34:=0xf0f0f0fcfcccfcc
def y35:=0x33333333fff0fff0
def y36:=0xffff00003f330000
def y37:=0xf3f3f3f333003300
def y38:=4092654576
def y39:=3486306252
def y3a:=0xff00ff00220022
def y3b:=0xffffffffffa0ffa0
def y3c:=0x5f4c5f4c5f4c5f4c
def y3d:=0xce00ce00ce00ce
def y3e:=0xff00ff000a000a
def y3f:=4210096880
def y3g:=0x3333333322002200
def y3h:=0xeac0eac0eac0eac0
def y3i:=0xaa00aa00eecceecc
def y3j:=0xaa00aa00faf0faf0
def y3k:=0xc0e0c0e0c0e0c0e
def y3l:=3438202094
def y3m:=0x3032303230323032
def y3n:=4042977530
def y3o:=0x3333333300220022
def y3p:=0xff44ff44ffccffcc
def y3q:=0x55445544ffccffcc
def y3r:=0xc0c0c0c0ffc0ffc0
def y3s:=0xff00ff00fffcfffc
def y3t:=0xffffffffaa88aa88
def y3u:=0xf0f3f0f300000000
def y3v:=0xf0c0f0cffccffcc
def y3w:=0xffccffcc0f0c0f0c
def y3x:=0xf0c0f0c0ffccffcc
def y3y:=0xf0f0f0f0fffcfffc
def y3z:=0xcfcccfcc0f000f00
def y3A:=0x33333333ff00ff00
def y3B:=858796848
def y3C:=0xccc0ccc0fff0fff0
def y3D:=0xffffffffaaa0aaa0
def y3E:=0x3333333333303330
def y3F:=0xcccccccc0c000c00
def y3G:=3234644172
def y3H:=0xfffcfffcffccffcc
def y3I:=0x3330333033003300
def y3J:=0xff33ff33ff30ff30
def y3K:=0xaaaaaaaaaa0aaa0a
def y3L:=0xffff0000ff0f0000
def y3M:=0x8080808080808080
def y3N:=0xffffffff88888888
def y3O:=0xffffffffa0a0a0a0
def y3P:=168430090
def y3Q:=0x44cc44cc44cc44cc
def y3R:=0x50f050f050f050f0
def y3S:=0xf050f050f050f050
def y3T:=0xffffffff00aa00aa
def y3U:=0xfafafafaf0f0f0f0
def y3V:=0x50505050f0f0f0f0
def y3W:=0xffaaffaaff00ff00
def y3X:=0xffffffffc0c0c0c0
def y3Y:=0xfffffffffcfcfcfc
def y3Z:=0x30f030f030f030f0
def y40:=0xffffffffcc00cc00
def y41:=9570295239278626
def y42:=0xf0c0f0c0f0c0f0c0
def y43:=0x33003300000000
def y44:=0xaaaaaaaa88888888
def y45:=0xf0f0f0f0c0c0c0c
def y46:=0xff00ff00cc00cc
def y47:=0xaaaaaaaa22222222
def y48:=0xf3f3f3f3f0f0f0f0
def y49:=0xaaa0aaa0aaa0aaa
def y4a:=0xfffffffff000f000
def y4b:=0xaa0aaa0aaa0aaa0a
def y4c:=0xffffffff00f000f0
def y4d:=0xf0fff0ff00000000
def y4e:=0xf000f00ff00ff00
def y4f:=0xaaaaaaaaa0a0a0a0
def y4g:=0xff00ff00f000f0
def y4h:=0xaaaaaaaa0a0a0a0a
def y4i:=0xff0fff0fff00ff00
def y4j:=0xcc00cccccccccc
def y4k:=0xfff0fff0f0f0f0f0
def y4l:=0xf000f0f0f0f0f0
def y4m:=11141290
def y4n:=0xcccccccccc00cc00
def y4o:=15728880
def y4p:=0xaaaaaaaa00aa00aa
def y4q:=0xcccccccc00cc00cc
def y4r:=0xf0f0f0f000f000f0
def y4s:=0xccffccffcccccccc
def y4t:=0xf0fff0fff0f0f0f0
def y4u:=0xf000f000f0f0f0f0
def y4v:=0xff00ff0000000000
def s0_T := 0x1a1a1a1a1a1a1a1a
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[y1,y19],[yK,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[y1,yc,y0],[yS,y1,y0],[y1,y7,y0],[yT,y1,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T := 0x7e7e7e7e7e7e7e7e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s1_d_2 : List (List Nat) := [[yf,yc,y0],[y1,y2,y0N],[y1,y2,y1Z],[y1,y2,y20],[y1,y19,y2],[yq,y2,yd],[y1,y0u,y0],[y1,y1a,y0],[y1,y1b,y0],[y1c,y1,y0],[y1,y7,ya],[y21,y2,y0],[y1d,y2,y0],[y22,y2,y0],[y23,y2,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 15 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[yf,y1,y2,y0],[y1,y2,yc,y0],[yB,y1,y2,y0],[yS,y1,y2,y0],[yq,y1,y2,y0],[y1,y2,y0,yd],[yl,y1,y2,y0],[yN,y1,y2,y0],[y1,y7,y2,y0],[y1,y2,y0,ya],[yv,y1,y2,y0],[yT,y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 15) (nx := s1_x_2) (decHints s1_P 18 [0xb22a98711654300,3877659]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 12 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 12) (nx := s1_x_3) (decHints s1_P 12 [0xb2a987165430]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T := 0x7efe7efe7efe7efe
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def s2_QM : List Nat := [1,256,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 13 3 8 78536544841 549755813887 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [53216]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T := 0x2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T := 0xacacacacacacacac
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T := 0x2c2c2c2c2c2c2c2c
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[y2,y24],[y1b,y0]]
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[y2,yc,y0],[yB,y2,y0],[yq,y2,y0],[yN,y2,y0]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T := 0x6e6e6e6e6e6e6e6e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64]
def s6_QM : List Nat := [1,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[y1,y1a],[y1d,y2]]
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[yq,y1,y2],[yl,y1,y2],[y1,y7,y2],[yv,y1,y2]]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T := 0x1bf01bf01bf01bf0
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (21845,3,[2,3,1],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (42405,4,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(52428,4,[0,2,3],false),(13107,4,[2,3,0],false),(21845,3,[2,3,1],false),(42405,4,[0,1,3],false),(65280,3,[2,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(1,[(3,2,1),(3,3,0)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(1,[(0,2,1)]),(2,[]),(0,[(3,0,2)]),(3,[]),(1,[(3,2,1)]),(0,[]),(1,[]),(4,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,64,128,256,512,2048,4096]
def s7_QM : List Nat := [1,2,4,8,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 12 12 255 8 8 256 72340172838076673 (ofL [0xfffffffffffffff,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[4,2,5,6,3,8,11,0,12,7,13,14,9,10,1,15],[16,17]]
def s7_d_3 : List (List Nat) := [[y1,y2,yG,y3],[yr,y2,yG,y3],[yr,y25,y2,y3]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 3 [15223]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 3 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[y1,y2,y0,yd,y3],[yh,y2,y0,y3],[yr,y1,y2,y0,y3],[yr,y2,y0,y3],[y1,y2,yU,y0,y3],[ye,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 22 [0x3525398104032041,55845050]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 6 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 6) (nx := s7_x_4) (decHints s7_P 30 [0x26a292822b011b10,0x1b1012b010104b0b,7038555]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T := 0x1bfa1bfa1bfa1bfa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(13107,5,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12],[0,2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096]
def s8_QM : List Nat := [1,4,1024,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [45024]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T := 0x78fffaa078fffaa
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (252645135,6,[0,3,4,1],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (286331153,3,[3,4,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (202116108,5,[0,3,4],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (2863289685,6,[1,2,3,0],false) := mkEqSlice (src := 0) (dst := 4) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (2576980377,6,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_7 : SliceProp true s9_R s9_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_8 : SliceProp true s9_R s9_T (3435934515,6,[0,2,3,1],false) := mkEqSlice (src := 1) (dst := 4) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(252645135,6,[0,3,4,1],false),(286331153,3,[3,4,2],false),(202116108,5,[0,3,4],false),(2863267840,3,[3,2,1],true),(3342387,3,[0,4,2],false),(2863289685,6,[1,2,3,0],false),(2576980377,6,[0,2,3,4],false),(3233857728,3,[0,3,4],false),(3435934515,6,[0,2,3,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_8
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3),(3,4,2),(3,5,1)]),(1,[]),(2,[(3,0,2)]),(2,[(3,0,2),(1,3,1)]),(2,[(3,0,2),(3,3,1)]),(3,[]),(4,[]),(0,[(0,0,3),(2,0,1)]),(0,[(0,0,3),(1,0,2)]),(2,[(2,0,1),(3,3,2)]),(0,[(0,3,2),(3,1,2)]),(2,[(0,1,2)]),(0,[(0,0,3)]),(5,[(0,3,0)]),(0,[(0,0,1)]),(2,[(0,0,1)]),(0,[(1,0,1)]),(6,[]),(0,[(2,0,1)]),(5,[(2,3,2)]),(2,[(2,0,1)]),(0,[(3,0,1)]),(2,[(1,0,2)]),(0,[(0,3,2)]),(7,[]),(2,[]),(0,[(3,1,2)]),(2,[(1,1,2)]),(8,[]),(5,[]),(2,[(3,1,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,23,24,25,26],[0,2,4,6,20,21,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,8388608,16777216,33554432,67108864]
def s9_QM : List Nat := [1,4,16,64,1048576,2097152,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 31 31 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[5,1,2,6,25,31,32,24,34,33,39,40,41,43,11,12],[17,35,36,37,38,23,42,18,26,29,0,3,4,9,44,45],[14,16,22,47,48,52,53,27,28,30,7,8,10,13,15,19],[20,21,46,49,50,51,54,55,56]]
def s9_d_2 : List (List Nat) := [[y1,y04,y0e]]
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 1 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[y1,yL,y0e,y4],[yV,y1,y04,y3],[yf,y04,y3,yW],[y0O,y1,y0e,y4]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 1) (nx := s9_x_2) (decHints s9_P 4 [392021]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 4 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[yV,y1,yL,y3,y4],[yf,yL,y3,y4,yW],[yf,y1,y04,y3,y4],[y0O,yf,y1,y3,y4],[yf,y1,y0,y0e,y4],[y0O,yV,y1,y3,y4],[yV,y1,y0,y0e,y4],[yV,y26,y1,y0,y4],[yi,yV,y0,y3,y4],[yi,yw,yf,y3,y4],[y1e,yf,y0,y3,y4],[yf,y27,y1,y3,y4],[yw,yf,y1f,y3,y4],[y28,yw,y2,y3,y4],[y29,yw,y1,y3,y4]]
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 4) (nx := s9_x_3) (decHints s9_P 17 [0xb1c80c8265969651,8207]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 15 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[yf,y1,yL,y3,y4],[y2a,y1,y0,y3,y4],[yV,yf,y1,y0,y3,y4],[yV,y1,y0,y3,y4],[yf,y0,y3,yb,y4],[yi,yf,y0,y3,y4],[yf,y0,y3,y4,yW],[yw,yf,y1,y3,y4],[y0v,yf,y1,y0,y3,y4],[y2b,y1,y2,y0,y3,y4],[yw,yh,y1,y2,y3,y4],[y1,y2,y0,y3,y2c,y4],[yi,yw,y1,y2,y3,y4],[y2d,y1,y2,y3,y4],[y1e,y1,y2,y0,y3,y4],[y2e,y1,y0,y3,y4],[yw,y1,y0f,y3,y4],[y0v,y1,y0f,y0,y3,y4],[yw,y1f,y1,y2,y3,y4],[yw,y1,y2,y3,y2f,y4],[yw,y1,y2,y2g,y3,y4],[yw,y1,y2,y1g,y3,y4],[y0v,yw,y1,y2,y3,y4],[y0P,y1,y2,y3,y4],[y2h,y2,y0,y3,y4],[y1,y2,y2i,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 15) (nx := s9_x_4) (decHints s9_P 135 [0xe1891613511320e1,0x536b8210e0101022,0x19b8b7b221200e12,0x3113303020101a01,0x3e1000e11e0112e0,0x3e02000d6000bfca,0xe01e22b08bb111b,0xb0c2c2c1c010e00b,0xe0122e11b1e0220,0x4c23c02b1d220022,9708701462045243]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 26 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[yf,y1,y0,y3,y4],[yh,y1,y2,y0,y3,y4],[y1,y2,y0,y3,yb,y4],[yi,y1,y2,y0,y3,y4],[yr,y1,y2,y0,y3,y4],[y2j,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,yW],[y1,y0f,y0,y3,y4],[yw,y1,y2,y3,y4],[y1,y2,y0,y1g,y3,y4],[y1,y2,y0,y3,y4,y05],[y1h,y1,y2,y0,y3,y4],[y0v,y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 26) (nx := s9_x_5) (decHints s9_P 415 [0x131314b2154b1221,0x7b16b01210189106,0xb2324b202d18b010,0x5c4e1a0039b4b204,0xe130e10b1010121,0xc0e06b30e01b5c3d,0x2125b00e12e01316,0x3e011006c2020020,0x11bb1010121cb4e1,0x5d14d131e1cb117b,0x5b100e2011e02bcb,0x1131013e011206d2,0x2101120e161e13e0,0xe1011011210101,0xe020101008b7c1e,0x2020200202125b01,0x1160e14c0033c07c,0x101010101210117d,0x232ab1e2313121ab,0x79c0038cab20ab,0x40e2ad79d772278d,0x242e02b01b04229b,0x3bc00ac42028c424,0x23b321210e01013b,0x3db300ac3b323b,72282770600173059,0x7202020020212dc,0xcd0010e0db0e03bd,0x2dc100e201eb100,0xe0333e0302200dd7,0x277212211001033,0xbcdbec9c00eca330,771]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 13 = s9_d_6.length := rfl
def s9_d_7 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 13) (nx := s9_x_6) (decHints s9_P 44 [0xb89624425b5b2254,0x24241e2ebeb8b7b6,0x42442424242429b4,11738919098]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T := 0x3e3e3e3e3e3e3e3e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32]
def s10_QM : List Nat := [1,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[y2,y0N],[y0u,y0]]
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[y2,yc,y0],[yB,y2,y0],[y2,y0,yd],[yl,y2,y0]]
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [12816]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T := 0xbcbcbcbcbcbcbcbc
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,128]
def s11_QM : List Nat := [1,2,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[y0g,y2],[y0Q,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[yf,y2,y0],[yS,y2,y0],[yq,y2,y0],[yN,y2,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T := 0x1bfc1bfc1bfc1bfc
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (52275,4,[0,2,1],false) := mkEqSlice (src := 1) (dst := 3) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(13107,4,[2,3,0],false),(65280,3,[2,1,0],true),(52275,4,[0,2,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,2,1)]),(2,[(0,0,2)]),(4,[]),(3,[(3,2,1)]),(2,[(3,0,2)]),(1,[(1,0,1)]),(0,[(1,1,0)]),(5,[]),(1,[(1,0,2)]),(0,[(1,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,64,128,256,512,2048,4096]
def s12_QM : List Nat := [1,2,1024,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 14 14 63 10 6 64 0x41041041041041 0xfffffffffffffff s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,6,14,15,4,5,16,7,17,18,19,11,8],[20,22,23,9,10,21,24,12,25,26,13,27,28]]
def s12_d_3 : List (List Nat) := [[y2k,y2,y0,y3],[y2l,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[yh,y2,y0,ya,y3],[yn,yh,y2,y0,y3],[ye,yh,y2,y0,y3],[yr,y2,y0,ya,y3],[yn,yr,y2,y0,y3],[ye,yr,y2,y0,y3],[y1i,y2,y0,ya,y3],[y06,y2,y0,ya,y3],[yn,y1,y0,ya,y3],[ye,y1,y2,ya,y3],[y1,y2,y0,y1j,y3],[yX,y1,y2,y0,y3],[y1,y2,y0,yO,y3],[yz,y1,y2,y0,y3],[y1,y2,y2m,y0,y3]]
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 10 [69558427984]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 15 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[yh,y2,y0,y3],[yr,y2,y0,y3],[y1,y2,y0,ya,y3],[y1,y2,y0,y3,y9],[yn,y1,y2,y0,y3],[y1,y2,y0,y3,y8],[ye,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 15) (nx := s12_x_4) (decHints s12_P 145 [0x98486747875719e0,0xb44a4ba0ba0e07e1,0x5b09b238b2b444b1,0xe23220b51ab1010,0xcb3b44bb7b2326b3,0x340e314101040443,0xb234011033db2424,0x334336b1b63323be,0x3431410104044fb2,0xc30110224240e20c,0x4227b2b90e2433b1,34]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 7 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 7) (nx := s12_x_5) (decHints s12_P 26 [0x9261015010101010,0x5b22b21b30b323]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T := 0x1bfcfffc1bfcfffc
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,26,27),(1,0,2),(2,0,4),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,18,19,20,21,22,23,24,25,27,28],[0,1,16,17,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,268435456]
def s13_QM : List Nat := [1,2,65536,131072,67108864,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 24 8 256 (ofL [72340172838076673,4521260802379792,72340172838076673,16]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_7 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [118752]) s13_cfg (LevelN_nil true s13_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T := 0x6a6a6a6a6a6a6a6a
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64]
def s14_QM : List Nat := [1,4,16,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4]]
def s14_d_1 : List (List Nat) := [[y1,y7]]
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[y1,y7,y2],[y1,y7,y0],[y1,y7],[yv,y1,y2],[yT,y1,y0]]
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 2 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 5 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 5) (nx := s14_x_2) (decHints s14_P 5 [274960]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T := 0xbebebebebebebebe
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,128]
def s15_QM : List Nat := [1,64]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 3 6 2 4 1365 4095 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3]]
def s15_d_1 : List (List Nat) := [[yN,yc],[yS,yd]]
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 2 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[y1,yc,y0],[yS,y1,y0],[y1,y2,yd],[yN,y1,y2]]
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 4 [272]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 4 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 4) (nx := s15_x_2) (decHints s15_P 4 [12816]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T := 0x7f607f607f607f6
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (255,4,[2,0,1],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (43690,3,[3,1,2],true) := mkSlice (w := 1) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (52428,3,[3,0,2],true) := mkSlice (w := 2) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
def s16_Z : List SliceD := [(21845,4,[1,2,3],false),(255,4,[2,0,1],false),(43690,3,[3,1,2],true),(52428,3,[3,0,2],true),(3855,4,[3,0,1],false),(13107,4,[0,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(0,[]),(0,[(2,0,1)]),(1,[]),(2,[]),(3,[]),(0,[(2,0,2)]),(4,[]),(4,[(1,2,0)]),(5,[]),(5,[(1,0,1)]),(1,[(1,1,0)]),(5,[(2,0,1)]),(1,[(2,1,0)]),(4,[(1,1,0)]),(0,[(1,0,1)]),(1,[(1,2,0)]),(1,[(2,2,0)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,4,5,6,7,8,9,10],[0,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,16,32,64,128,256,512,1024]
def s16_QM : List Nat := [1,8,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 18 18 127 9 7 128 72624976668147841 (ofL [0xfffffffffffffff,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[7,1,4,5,3,9,2,19,20,18,10,22,24,25,26,15],[8,21,11,23,12,27,16,0,6,13,14,28,29,30,17,31]]
def s16_d_3 : List (List Nat) := [[y1,y2,y0,y2n],[yX,y2,yd,y3],[yx,y1,ya,y3]]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [203]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 3 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[y07,y1,y2,y0,y3],[y00,y1,y2,y0,y3],[yH,y1,y2,y0,y3],[y0R,y2,y0,yd,y3],[y2,y0,yd,y3,y9],[yH,y2,y0,yd,y3],[yl,y2,y0,y3,y9],[y1,y0,ya,y3,yb],[yv,y1,y0,y3,yb],[yx,y1,y2,y0,y3],[yP,y1,y2,y0,y3],[y06,y1,y0,ya,y3],[yP,y1,y0,ya,y3],[yX,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 3) (nx := s16_x_3) (decHints s16_P 22 [0x1180702db3264961,928736130]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 14 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[y1,y2,yc,y0,y3],[y1,y2,y0,yd,y3],[y2,y0,yd,y3],[yl,y2,y0,y3],[y1,y2,y0,y3,yb],[y1,y2,y0,ya,y3],[y1,y0,ya,y3],[yv,y1,y0,y3],[y1,y2,y0,y3,y9],[y1,y2,y0,y3,y8]]
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 14) (nx := s16_x_4) (decHints s16_P 203 [0x2920530e122121e1,0x212122e121214724,0xe048241132250021,0xe17ba0ba6b22a3,0x3e103e128b27b1e,0x2211e0eb9b1b9b3e,0xb432253b2b4141e1,0x2100533511ab220f,0x3035350e35030321,0x4b1c334b3e040c34,0xc3bb1e0500bb4b2b,0x60063e5050655632,0xb0b351e03c63b600,0x5b1e43445321211,0x3500212100344c33,507528245]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 10 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 10) (nx := s16_x_5) (decHints s16_P 28 [0x410b106b18715191,0xb4453b402b51b8b0,1034]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T := 0x1bfe1bfe1bfe1bfe
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (43605,4,[1,0,2],false) := mkEqSlice (src := 0) (dst := 3) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(3855,4,[0,1,3],false),(43605,4,[1,0,2],false),(21845,4,[2,1,3],false),(13107,5,[0,2,3],false),(65280,3,[2,1,0],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(3,0,2)]),(1,[(1,1,0)]),(2,[(1,0,2)]),(0,[(1,0,1)]),(3,[]),(2,[(1,1,0)]),(3,[(3,0,1)]),(3,[(3,0,2)]),(3,[(1,0,2)]),(0,[(3,0,2)]),(3,[(3,0,2),(1,3,1)]),(3,[(3,1,2),(1,3,0)]),(2,[]),(3,[(1,0,1)]),(0,[]),(4,[]),(1,[]),(0,[(1,0,2)]),(3,[(1,1,2)]),(3,[(3,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11,12],[0,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,256,512,2048,4096]
def s17_QM : List Nat := [1,1024,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 20 20 31 11 5 32 0x4210842108421 0x7fffffffffffff s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[2,4,3,12,1,15,14,0,20,7,21,8,9,16,22,23],[24,25,29,19,26,28,13,27,30,31,18,5,6,10,11,32],[17,33,34,35,36,37]]
def s17_d_2 : List (List Nat) := [[y00,yc,yG]]
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [7]) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[y07,yc,yd,y3],[ye,yc,yd,y3],[yc,y0,y0h,y3],[yc,y0,yG,y3],[yc,yG,y3],[y00,yr,yc,y0],[y1,y0w,y0,y0i],[y1,yc,y2o,y3],[y1,yc,y2p,y3],[y0j,yc,y0,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 1) (nx := s17_x_2) (decHints s17_P 9 [19452167287]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 10 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[yc,y0,yd,y3],[yr,yc,y0,y3],[y1,yc,y0,y0S,y3],[y07,y1,yc,y0,y3],[y1,y0w,yc,y0,y3],[y1,yc,y0,y3,y0i],[y00,y1,yc,y0,y3],[y2q,y1,yc,y0,y3],[y1,yc,y0,y3,y8],[ye,y1,yc,y0,y3],[yr,y2,y0,yd,y3],[ye,y1,y2,yd,y3],[y1,y2,y0,y0h,y3],[yx,y1,y2,y0,y3],[y1,y2,y0,yG,y3],[y1,y2,yG,y3],[y0j,y1,y2,y0,y3],[y1,y0x,y2,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 10) (nx := s17_x_3) (decHints s17_P 65 [0x4b41443ba2001282,0x1c0c776b400e45b,0xb2cb019b99b44081,0x1b2a407b002ab0b6,0x5b2c001b4b03ba0,16235109134]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 18 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[y1,yc,y0,y3],[y1,y2,y0,yd,y3],[y1,y2,y0,y3,yb],[yr,y1,y2,y0,y3],[y1,y2,y0,y3,y8],[ye,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 18) (nx := s17_x_4) (decHints s17_P 140 [0x2a303302308300e1,0xab2cb9b6b5b24b3b,0x30e2020338bb37b2,0x54ceb600bb1bb1db,0x10b15950300b32b5,0x10b5006c25255c0b,0x622b2b8c7c2b2199,0x1b44503db99a9300,0x1519c050e0fbab1b,0x2bac022565262fb,0xeb8b7b226518b8b1,1649567926]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 6 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 6) (nx := s17_x_5) (decHints s17_P 19 [0x4b33b363a30e1811,28829246945]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T := 0x7f6fffa07f6fffa
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (983055,4,[0,1,4],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (1145324612,5,[2,3,4],false) := mkSlice (w := 2) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (2863267840,3,[3,1,2],true) := mkSlice (w := 17) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (252641280,4,[3,0,1],false) := mkSlice (w := 16) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (202116108,4,[3,0,4],false) := mkSlice (w := 2) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (3435973836,7,[2,0,3,4],false) := mkSlice (w := 2) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (286331153,4,[2,3,4],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(983055,4,[0,1,4],false),(1145324612,5,[2,3,4],false),(4294901760,7,[0,1,2,3],false),(2863267840,3,[3,1,2],true),(252641280,4,[3,0,1],false),(202116108,4,[3,0,4],false),(3435973836,7,[2,0,3,4],false),(286331153,4,[2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(2,[(1,0,2),(1,0,3),(3,2,5)]),(3,[]),(1,[(2,0,1),(3,3,2)]),(4,[(1,1,0)]),(1,[]),(5,[]),(2,[(1,0,2),(2,1,2)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(2,[(1,0,2),(2,4,3)]),(6,[(1,1,0),(1,4,2)]),(6,[(1,1,0),(2,4,2)]),(2,[(2,0,2),(2,1,2)]),(2,[(3,0,2),(3,4,1)]),(7,[]),(2,[(1,0,3),(2,1,2)]),(5,[(1,1,0)]),(2,[(1,0,3),(3,2,4)]),(2,[(3,0,3),(3,4,1)]),(2,[(0,2,3),(1,0,4)]),(2,[(2,2,3),(1,4,0)]),(4,[]),(2,[(1,0,2)]),(6,[(1,1,0)]),(2,[(2,0,2)]),(2,[(1,0,3)]),(2,[(3,0,3)]),(2,[(2,1,2)]),(2,[(1,2,3)]),(2,[(3,2,3)]),(2,[]),(6,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,20,21,22,23,24,25,26],[0,2,16,19,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864]
def s18_QM : List Nat := [1,4,65536,524288,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 34 34 511 23 9 512 (ofL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,3,6,7,5,8,24,2,23,16,4,10,11,27,32],[30,34,9,36,31,17,35,19,33,13,25,29,14,39,42,44],[28,12,18,22,37,38,40,41,26,43,45,46,15,20,21,47],[48,49,50,51,52,53,54,55,56,57]]
def s18_d_5 : List (List Nat) := [[yx,y2,yd,y3,y4],[y1,y2,y0,y1k,yb],[yQ,yx,y1,y2,yb,y4]]
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 23 [0xb0b802010e80100,777892727552]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 3 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[y2,y0,yd,y3,yb,y4],[yv,y1,y0,yd,y3,y4],[y1,y2,y0,y3,y0k,y4],[yH,y1,y2,y0,yd,y3,y4],[yH,y1,y2,y0,y3,y4],[yv,y0,yd,y3,y4],[y2,y0,yd,y3,y0k,y4],[yH,y2,y0,yd,y3,y4],[yl,yv,y0,y3,y4],[y1c,y1,y0,y3,y4],[yv,y1,y0,y3,yb,y4],[y1,y2,yU,y0,yb,y4],[yQ,y1,y2,y0,yb,y4],[yx,y1,y2,y0,y3,yb,y4],[yx,y1,y2,y0,y3,y4],[y2r,y1,y0,y3,y4],[y1,y2,y0,y1l,y3,y4],[y2,y0,y1l,y3,y4],[y1m,y1,y0,y3,y4],[y1,y1n,y2,y0,y3,y4],[y1n,y2,y0,y3,y4],[y1,y2s,y0,y3,y4],[y1,y2,y0,y3,y1k],[y1,y0x,y2,y0,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 3) (nx := s18_x_5) (decHints s18_P 565 [0x24e0102212132300,0x2010225e0200206b,0x4633110134432882,0xe01065534e030100,0x23e027b65561e060,0x2020e0221217b002,0x2021b2e028822020,0x2b021e01b111b5e0,0x1b0020e01b1b2b88,0x302b0e01b2b002b,0x3004455641e04433,0x6c3e065561e068e0,0x6b20e020221216c2,0x822020220e020020,0x82b023e0eb11eb28,0x1b02b2bebeb002b8,0x1312b2b00202b0e0,0x1031510e030e0303,0x2219e044551c42e0,0x217e044221d47e01,0xa4a4a0a01a39e021,0x14e0ab30e011e0ab,0x1007c7cab55abab0,0x10e0551e0551e010,0xb50e0114e012e050,0xe05500551e01b1bb,0x28b0200100508b0,0xcb0e01010021e15e,0xcb11e06b00e1cb88,0xe01221cb2e01cb00,0x21219e02da22aa7,0x14001e27e024249e,0x243e028825e02212,0xfe044223d41e042,0x5a47e01e41e01e20,0x424be0a55a7e0445,0x825e021141e25e02,0x27e0242420220028,0xc6e044228c47e01e,0xa551b7e01e41e08,0x1e0b9e04455a47e,0x7e090b50b0e0bb5e,0x1e011de040b50b94,0x120028825e01e121,8416]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 24 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[y1,y2,y0,yd,y3,y4],[y2,y0,yd,y3,y4],[yl,y2,y0,y3,y4],[yN,y1,y2,y0,y3,y4],[y1,y2,y0,y3,yb,y4],[yr,y1,y2,y0,y3,y4],[yv,y1,y0,y3,y4],[y1,y2,yU,y0,y3,y4],[y1,y2,y0,y3,y8,y4],[yQ,y1,y2,y0,y3,y4],[ye,y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 24) (nx := s18_x_6) (decHints s18_P 532 [0x331101031313131,0x231623100316b24e,0x113211330bb33107,0x2e00e13121730310,0xac9c8b20079027,0xfb30702072626272,0x70fb303fb3fb02c4,0x790672e00e373637,0xe1706076670ccbc0,0x1031313013307331,0x3131dc3031003c33,0x300dc01c0901c2e0,0x6be0ec31e0311e07,0x212e012e01e190e0,0x96e03121937e021,0x316b2030e1311e,0x103b212312e01101,0x1321133031004c33,0xd00fc031213b31,0x3b0205d4d008b20e,0x23b23b3b023b00e1,0xe0311e03003b2626,0x1e15c0e06be06d31,0x15c37e02121018e0,0x401e3a435cce0312,0x32cbb00c4640ca0a,0x2e00c363034c003c,0x7d0e01e40c060906,0x90e0fc7e030108d0,0xe09d0403010e0955,0x90e066e04455949,74514867155139534,0xa01ae05b7b97b0,0xe05bce05b4945b5b,0xd1e05b0e060e05b5,0x1e0311e0311e0bda,0xe4dd91e0767e0cd4,0xe09551b0e00d5e01,0xed4e099e04455947,0x66e0a0e010e010e0,0x9b1917e01e19b0e0,0xbde09b1919b9b7e0,9]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 11 = s18_d_7.length := rfl
def s18_d_8 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 11) (nx := s18_x_7) (decHints s18_P 43 [0x3ac39c8b3bb6b2e3,0xbcdbdb3db4b3732c,0x4b3734b4b3db3db3,0x4b4b774b4cec3ccc,19319]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T := 0x2efe2efe2efe2efe
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (43605,5,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s19_B s1_B s1_L (by decide +kernel)
def s19_Z : List SliceD := [(43605,5,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s19_QM : List Nat := [1,256,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [480]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T := 0x1afe1afe1afe1afe
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (21845,3,[2,1,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(13107,4,[0,2,3],false),(21845,3,[2,1,3],false),(65280,4,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(2,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,9,11,12],[0,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,64,128,512,2048,4096]
def s20_QM : List Nat := [1,256,1024,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,4,3,5,6]]
def s20_d_3 : List (List Nat) := [[yc,y0,yd,y3],[y1,y0w,yc,y0]]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[y1,yc,y0,y3],[y1,y2,y0,yd,y3],[yN,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 9 [13507826432]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 3 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 3) (nx := s20_x_4) (decHints s20_P 19 [0xe0412161510e0300,270917]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T := 0x78a078a078a078a
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43690,3,[3,2,1],true)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(2,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,128,256,512,1024]
def s21_QM : List Nat := [1,4,16,32,64,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s21_d_3 : List (List Nat) := [[yf,y1,yL,y3],[yi,yf,y0,y3]]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[yf,y1,y0,y3],[yh,y1,y2,y0,y3],[yi,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 8 [13724685568]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 18 [0x5e0262314211e050,16705]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T := 0x1e1e1e1e1e1e1e1e
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16]
def s22_QM : List Nat := [1,32,64,128]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 15 4 4 16 4369 65535 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4]]
def s22_d_1 : List (List Nat) := [[yc,y0]]
set_option maxHeartbeats 0 in
theorem s22_l_1 : LevelN true s22_T 1 s22_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 0) rfl rfl (by decide +kernel)
def s22_x_1 := toC16 s22_d_1
theorem s22_n_1 : 1 = s22_d_1.length := rfl
def s22_d_2 : List (List Nat) := [[y1,yc,y0],[y2,yc,y0],[yc,y0],[yB,y2,y0],[yS,y1,y0]]
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 1) (nx := s22_x_1) (decHints s22_P 2 [0]) s22_cfg s22_l_1 s22_n_1 rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 5 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 5) (nx := s22_x_2) (decHints s22_P 5 [274960]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T := 0x7fa07fa07fa07fa
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (43605,4,[2,1,0],false) := mkEqSlice (src := 0) (dst := 3) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[2,1,0],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(3,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s23_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 5 5 127 9 7 128 72624976668147841 (ofL [0xfffffffffffffff,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s23_d_4 : List (List Nat) := [[yh,y1,y2,y0,y3],[y1,y2,y0,y3,yb]]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 5 [132128]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 18 [0x20033653e1021e0,1970782]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T := 0x606060606060606
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4]
def s24_QM : List Nat := [1,8,16,32,64,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 63 2 6 64 65 4095 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3]]
def s24_d_1 : List (List Nat) := [[yd,ya],[yl,yv]]
set_option maxHeartbeats 0 in
theorem s24_l_1 : LevelN true s24_T 1 s24_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 0) rfl rfl (by decide +kernel)
def s24_x_1 := toC16 s24_d_1
theorem s24_n_1 : 2 = s24_d_1.length := rfl
def s24_d_2 : List (List Nat) := [[y2,y0,yd],[yl,y2,y0],[y1,y0,ya],[yv,y1,y0]]
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 2) (nx := s24_x_1) (decHints s24_P 4 [4112]) s24_cfg s24_l_1 s24_n_1 rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 4 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 4) (nx := s24_x_2) (decHints s24_P 4 [12816]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T := 0x6fe06fe06fe06fe
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s25_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 4 4 127 9 7 128 72624976668147841 (ofL [0xfffffffffffffff,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[2,0,1,3,4]]
def s25_d_4 : List (List Nat) := [[y1,y2,yc,y0,y3]]
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [1]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 1 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 1) (nx := s25_x_4) (decHints s25_P 26 [0x231310010012141,2062426439712]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T := 0x78afffa078afffa
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s26_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (286331153,3,[3,2,4],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (4278190335,6,[0,1,2,3],false) := mkEqSlice (src := 3) (dst := 4) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (2863289685,7,[1,2,3,0],false) := mkEqSlice (src := 0) (dst := 4) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (2576980377,6,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s26_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (3425946675,6,[0,1,2,4],false) := mkEqSlice (src := 1) (dst := 3) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(202116108,4,[0,3,4],false),(3435973836,6,[0,2,3,4],false),(286331153,3,[3,2,4],false),(3435921408,4,[0,2,3],false),(3342387,3,[0,2,4],false),(4294901760,6,[0,1,2,3],false),(2863267840,3,[3,2,1],true),(4278190335,6,[0,1,2,3],false),(2863289685,7,[1,2,3,0],false),(2576980377,6,[0,2,3,4],false),(3425946675,6,[0,1,2,4],false)]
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
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[(1,0,1),(0,4,3)]),(0,[]),(1,[(1,0,1)]),(2,[]),(3,[]),(4,[]),(5,[(0,0,1),(1,4,2)]),(5,[(0,0,1),(3,4,2)]),(5,[(0,0,1),(1,0,2)]),(6,[]),(5,[(0,0,1),(2,0,2)]),(5,[(0,0,1),(2,0,3)]),(7,[(0,0,1)]),(8,[(3,2,3)]),(5,[(1,2,3),(0,1,4)]),(1,[(1,1,2),(0,4,3)]),(8,[(0,3,0)]),(5,[(0,0,1)]),(9,[]),(8,[(0,1,3)]),(8,[(2,3,1)]),(1,[(0,0,2)]),(8,[(0,2,3)]),(1,[(2,0,2)]),(10,[]),(5,[(1,2,3)]),(7,[]),(5,[(3,2,3)]),(1,[]),(8,[]),(5,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,23,24,25,26],[0,2,16,18,20,21,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,8388608,16777216,33554432,67108864]
def s26_QM : List Nat := [1,4,65536,262144,1048576,2097152,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 32 32 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[4,2,0,6,10,5,1,38,26,35,36,37,14,19,3,9],[34,39,40,32,33,13,41,18,29,31,7,43,45,48,49,25],[27,28,8,11,12,15,16,17,42,20,21,44,22,46,47,23],[24,50,51,52,30]]
def s26_d_4 : List (List Nat) := [[yf,y1,y0,y04,y3],[yf,y1,y04,yL,y3],[yH,yf,y0,y3,y4],[yf,y0,y3,y0T,y4],[yx,yf,y0,y3,y4],[yf,y0,y01,y3,y4],[yi,yf,y0,y8,y4],[y2t,y1,y0,y3,y4],[y1,y2,y0,y2u,y3],[y1,y0y,y0,y3,y1o]]
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 5 [156258]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 10 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[yf,y1,y0,yL,y3,y4],[yf,y1,yL,y3,y4],[y0g,yf,y1,y3,y4],[yf,y0,yd,y3,y4],[yl,yf,y0,y3,y4],[yf,y0,y3,yb,y4],[yi,yf,y0,y3,y4],[yf,y1,y0,y3,y8,y4],[yi,y2,y0,yd,y3,y4],[yH,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y0T,y4],[yl,y2,y0,y3,yb,y4],[y1,y2,y0,yE,y3,y4],[yh,y1,y2,y0,y8,y4],[yx,y1,y2,y0,y3,y4],[y1,y2,y0,y01,y3,y4],[yi,y1,y2,y0,y8,y4],[yi,ye,y1,y2,y0,y4],[y1,y2,y0,yG,y3,y4],[y1,y0y,y0,y3,y8,y4],[y1,y2,y0,y3,y1o,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 10) (nx := s26_x_4) (decHints s26_P 109 [0x3116658b2103b1,0xe13b1fb9b0363bfb,0xb2213b037c030221,0x214b45b44b1014b4,0x34300338c0100910,0xe03000b214300a44,0xb05ab0476b0379c2,0x3720ba57b20095b1,394260040626]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 21 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[yf,y1,y0,y3,y4],[y1,y2,y0,yd,y3,y4],[yl,y1,y2,y0,y3,y4],[yh,y1,y2,y0,y3,y4],[y1,y2,y0,y3,yb,y4],[yi,y1,y2,y0,y3,y4],[yr,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y8,y4],[ye,y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 21) (nx := s26_x_5) (decHints s26_P 307 [0x30305b109b8b1e1,0x401a0941cbcb05cc,0x51316b140503700b,0x20e1914ab553cb1,0x122b4166447b40e2,0x443bb43410114112,72376530328962331,0x211a10ec05030dc,0x220e010fc000c21,0x30e01b05030200d2,0xc4340b3431c1d0e0,0x22b40e0440e30300,0xe4002d242441420,0x40203d20220e0455,0x31e07b007004d050,0x1230433c2c5d01b0,0x455300236d22b032,0xc16b434300303043,0x124c7d0e140402c1,0x8228131321218112,0x340ab55855c88d8,0x3136c55322131221,0x6c3123213113c]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 9 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 9) (nx := s26_x_6) (decHints s26_P 42 [0x15b9b12b2b118bdb,0xdb1e11b559d70ba9,0x16b1db151eb514c1,0x5c55ebeb1517b]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T := 0xeac8eac8eac8eac8
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s27_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 255 8 8 256 72340172838076673 (ofL [0xfffffffffffffff,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T := 0x8bfa8bfa8bfa8bfa
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceD := [(21845,4,[2,1,3],false),(13107,4,[0,2,3],false),(65280,3,[2,1,0],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[]),(2,[]),(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,5,6,7,8,9,11,15],[0,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,16,32,64,128,256,512,2048,32768]
def s28_QM : List Nat := [1,4,1024,4096,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[1,0,2,5,3,4,6]]
def s28_d_3 : List (List Nat) := [[yn,y0z,y0,y3],[yn,y1,yU,y0]]
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 2 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[yn,y1,y0,y3],[y1,y2,yU,y0,y3],[ye,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 2) (nx := s28_x_3) (decHints s28_P 9 [13473218581]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 3 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 3) (nx := s28_x_4) (decHints s28_P 19 [0x56e0412141410101,25123]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T := 0x35e035e035e035e
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s29_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s29_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (255,4,[1,0,2],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
def s29_Z : List SliceD := [(13107,4,[0,3,2],false),(21845,4,[1,2,3],false),(255,4,[1,0,2],false),(3855,4,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[]),(3,[]),(1,[(2,0,1)]),(3,[(1,0,2)]),(2,[(1,0,2)]),(0,[(2,0,1)]),(1,[]),(3,[(1,0,1)]),(0,[]),(2,[(1,1,0)]),(3,[(2,0,2)]),(2,[(2,0,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,16,64,256,512]
def s29_QM : List Nat := [1,32,128,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 14 14 511 7 9 512 0x40201008040201 (ofL [0xfffffffffffffff,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3,5,8,10,6,4,16,18,22,7,14,15,20],[27,19,21,23,24,25,17,28,29,43,26,30,31,34,37,38],[39,41,42,47,9,11,32,33,35,36,12,40,44,45,46,48],[49,13,50,51,52,53]]
def s29_d_3 : List (List Nat) := [[y00,y2,y0,yb],[y07,y1,ya,y3],[yH,y2,y0,yb],[y1,y2v,y0,y3],[y1,ya,yb,y8],[yx,y1,ya,y3],[y2,ya,yb,y8],[yP,y2,y0,yb],[ya,yb,y8],[yx,ya,y3,yb],[yP,y0,ya,yb],[yx,y2,yb,y8],[y2w,y0,y3],[yX,y1,ya,y3],[yP,y1,ya,y8],[y2x,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 9 [1103288467728]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 16 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[y2,yc,y0,y3,yb],[y1,yc,y0,ya,y3],[y1,y2,y0,y0S,y3],[y07,y1,y2,y0,y3],[y1,y2,y0,y3,y0i],[y00,y1,y2,y0,y3],[y2,y0,yd,y3,yb],[y0R,y1,y2,y0,y3],[y1,y2,y0,y3,y0k],[yH,y1,y2,y0,y3],[y1,y0,ya,y3,yb],[yv,y1,y0,y3,yb],[y0U,y1,y2,y0,y3],[y1,y2,y0,yb,y8],[yx,y1,y2,y0,y3],[y2,y0,ya,y3,yb],[y0,ya,y3,yb],[yv,y0,y3,yb],[y2,y0,y3,yb,y0i],[y0U,y2,y0,y3,yb],[y2,y0,yb,y8],[y2,y0,y3,yb,y0k],[yx,y2,y0,y3,yb],[yi,y2,y0,ya,y3],[yi,y0,ya,y3],[yi,yv,y0,y3],[y06,y1,y2,y0,y3],[y1,y0,ya,y3,y9],[y1,y2,ya,y3,y8],[y1,y2,y0,y3,y0l],[yP,y1,y2,y0,y3],[y1,y0,ya,y0S,y3],[y06,y1,y0,ya,y3],[y1,ya,y3,y8],[y1,y0,ya,y3,y0l],[yP,y1,y0,ya,y3],[y2y,y1,y2,y0,y3],[yX,y1,y2,y0,y3],[y0j,y1,y2,y0,y3],[yz,y1,y2,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 16) (nx := s29_x_3) (decHints s29_P 135 [0x113b0013b3102b20,0xb3a0e190bb12932b,0x24b0e06b21a10086,0x9b78b0e40b74007b,0xe02b088441e04011,0x422ab400440b44b0,0x842e11bab8b12941,0x11b00e8fb1b8771b,0x3b17b3004b225b01,0x7cb711770b7a0e1,0xb01dbcb9b0375b33,5]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 40 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[y1,y2,yc,y0,y3],[y1,y2,y0,yd,y3],[y1,y2,y0,y3,yb],[y2,y0,y3,yb],[yi,y2,y0,y3],[y1,y2,y0,ya,y3],[y1,y0,ya,y3],[yv,y1,y0,y3],[y1,y2,y0,y3,y9],[y1,y2,y0,y3,y8]]
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 40) (nx := s29_x_4) (decHints s29_P 245 [0x3b1152b9c50e0101,0x3126ba23bb93ac66,0x117b0903354b0e31,0x454b4052b028b0b2,0xa0e0ab9b0e252121,0xb011cb30b325bfb0,0xbc020020041c00cd,0xec4dc40e22c22cc0,0x52515151b1551522,0x5e2fc5c1b4c3c1b2,0x3cdb0d190e1613b1,0xc00766c70e363030,0xd131131121deb237,0x63374c10c9b13d12,0x66075d4d70e38c33,0xab81e36060363680,0xd1a1221e36d5c81c,0x8d3eb30e202066c7,0xc9d10b1222c25b00,0x2322ad0eb0338c37,798]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 10 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 10) (nx := s29_x_5) (decHints s29_P 28 [0xa5bb92353b3652b5,0x2260b237b64b6b32,9099]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T := 0x9a9a9a9a9a9a9a9a
def s30_R : List Nat := [0,1,2]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,16,128]
def s30_QM : List Nat := [1,4,32,64]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 15 4 4 16 4369 65535 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3,4]]
def s30_d_1 : List (List Nat) := [[yT,y1]]
set_option maxHeartbeats 0 in
theorem s30_l_1 : LevelN true s30_T 1 s30_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 0) rfl rfl (by decide +kernel)
def s30_x_1 := toC16 s30_d_1
theorem s30_n_1 : 1 = s30_d_1.length := rfl
def s30_d_2 : List (List Nat) := [[y1,y7,y0],[y1,y2,ya],[yT,y1,y2],[yT,y1,y0],[yT,y1]]
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 1) (nx := s30_x_1) (decHints s30_P 2 [0]) s30_cfg s30_l_1 s30_n_1 rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 5 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 5) (nx := s30_x_2) (decHints s30_P 5 [274960]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T := 0xe8e8e8e8e8e8e8e8
def s31_R : List Nat := [0,1,2]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,32,64,128]
def s31_QM : List Nat := [1,2,4,16]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 15 4 4 16 4369 65535 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T := 0x179a179a179a179a
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (13107,4,[3,0,2],false) := mkSlice (w := 0) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s32_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (255,4,[0,1,2],false) := mkSlice (w := 0) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (65280,4,[0,1,2],true) := mkSlice (w := 8) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(13107,4,[3,0,2],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(61680,4,[3,0,1],true),(255,4,[0,1,2],false),(65280,4,[0,1,2],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,4,7,8,9,10,12],[0,2,5,6,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,16,128,256,512,1024,4096]
def s32_QM : List Nat := [1,4,32,64,2048,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 6 6 255 8 8 256 72340172838076673 (ofL [0xfffffffffffffff,15]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2,3,4,5]]
def s32_d_6 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 24 [0x1010455423320110,842141712]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T := 0x35fa3ee035fa3ee
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (286331153,3,[4,3,2],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (84215045,4,[4,1,3],false) := mkSlice (w := 0) s33_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (858993459,6,[0,3,4,2],false) := mkSlice (w := 0) s33_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (2779096485,7,[1,3,0,4],false) := mkEqSlice (src := 0) (dst := 2) s33_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (15728880,4,[1,0,4],false) := mkSlice (w := 4) s33_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (3233857728,3,[4,3,0],true) := mkSlice (w := 6) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (65280,3,[1,2,0],true) := mkSlice (w := 8) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (2852170240,3,[4,1,2],true) := mkSlice (w := 9) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (3342387,4,[0,4,2],false) := mkSlice (w := 0) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (2857740885,7,[2,1,4,0],false) := mkEqSlice (src := 0) (dst := 3) s33_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (2290649224,3,[4,3,2],true) := mkSlice (w := 3) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_12 : SliceProp true s33_R s33_T (4294901760,4,[2,3,1,0],true) := mkSlice (w := 16) s33_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_13 : SliceProp true s33_R s33_T (65535,6,[0,2,1,3],false) := mkSlice (w := 0) s33_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_14 : SliceProp true s33_R s33_T (4042264335,7,[0,1,2,3],false) := mkEqSlice (src := 2) (dst := 4) s33_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_15 : SliceProp true s33_R s33_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s33_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_16 : SliceProp true s33_R s33_T (3284386755,7,[0,3,4,1],false) := mkEqSlice (src := 1) (dst := 2) s33_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_17 : SliceProp true s33_R s33_T (2576980377,7,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_18 : SliceProp true s33_R s33_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s33_B s0_B s0_L (by decide +kernel)
def s33_Z : List SliceD := [(286331153,3,[4,3,2],false),(21845,4,[1,2,3],false),(84215045,4,[4,1,3],false),(858993459,6,[0,3,4,2],false),(2779096485,7,[1,3,0,4],false),(15728880,4,[1,0,4],false),(3233857728,3,[4,3,0],true),(65280,3,[1,2,0],true),(2852170240,3,[4,1,2],true),(3342387,4,[0,4,2],false),(2857740885,7,[2,1,4,0],false),(2290649224,3,[4,3,2],true),(4294901760,4,[2,3,1,0],true),(65535,6,[0,2,1,3],false),(4042264335,7,[0,1,2,3],false),(3855,4,[0,1,3],false),(3284386755,7,[0,3,4,1],false),(2576980377,7,[0,2,3,4],false),(808464432,4,[0,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_18
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,2,0)]),(5,[(1,1,0)]),(6,[]),(3,[(3,0,1)]),(5,[]),(7,[]),(4,[(1,2,0),(2,4,1)]),(3,[(1,0,2)]),(4,[(1,2,0),(2,4,3)]),(8,[]),(1,[(1,0,1)]),(9,[]),(4,[(1,2,1)]),(9,[(0,0,2)]),(10,[(3,0,3)]),(1,[(3,1,2)]),(3,[(1,0,1),(1,0,2)]),(4,[(1,2,3)]),(11,[]),(12,[]),(3,[(1,0,1),(3,3,4)]),(4,[(1,2,1),(2,4,3)]),(10,[(2,3,2)]),(2,[(1,1,0)]),(2,[(1,2,0)]),(5,[(1,0,2)]),(13,[(3,2,3)]),(3,[(3,0,2)]),(14,[(1,1,2),(3,3,4)]),(13,[(3,1,3)]),(15,[]),(3,[(1,1,2),(0,3,4)]),(3,[(1,1,2),(3,3,4)]),(16,[]),(10,[]),(3,[(1,0,3)]),(3,[(1,0,1)]),(4,[]),(17,[]),(14,[(1,1,3)]),(13,[]),(14,[(1,1,2)]),(18,[]),(14,[(1,3,2)]),(14,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,6,7,8,9,13,15,16,17,18,19,20,22,24,25],[0,4,10,11,12,14,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,32,64,128,256,512,8192,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s33_QM : List Nat := [1,16,1024,2048,4096,16384,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 49 49 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[1,2,0,8,5,6,3,9,13,15,22,23,44,34,38,4],[51,54,49,50,52,33,11,19,28,37,41,14,53,57,58,59],[60,61,62,64,65,69,79,16,17,21,27,29,30,55,56,40],[63,66,71,42,72,73,74,75,77,81,46,48,7,10,12,18],[20,24,25,26,31,32,35,36,39,67,68,70,76,78,43,80],[82,45,83,84,85,86,87,88,89,90,91,47,92,93,94]]
def s33_d_5 : List (List Nat) := [[y0V,y1,y0,ya,y3,y4],[y0V,yn,y1,y0,y3,y4],[ye,y2,y0,yb,y4,yW],[y2z,y1,y2,y0,y3,y4],[y2A,y1,y2,y0,y3,y0W],[y0X,y1,y2,y1p,y3,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 4 [4354]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 6 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[yq,y2,yc,y0,y3,y4],[y1,yc,y0,ya,y3,y4],[yn,y1,yc,y0,y3,y4],[y1,y2,y0,y3,y0i,y4],[y00,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,y2B],[y0V,y1,y2,y0,y3,y4],[y2C,y1,y2,y0,y4],[yq,y2,y0,y3,yb,y4],[yq,y1,y2,ya,y3,y4],[yq,y1,y2,y0,y3,y9,y4],[ye,yq,y1,y2,y3,y4],[y2,y0,y3,yb,y4,yW],[y08,y2,y0,y3,yb,y4],[y0U,y1,y2,y0,y3,y4],[y1,y2,y0,yb,y8,y4],[ye,y1,y2,y0,yb,y4],[y1,y2,y2D,y3,yb,y4],[yx,y1,y2,y3,yb,y4],[yx,y1,y2,y3,y4],[y1,y2,y0,y3,y4,y2E],[y2F,y1,y2,y0,y3,y4],[ye,y1,y2,y0,y3,y4,yW],[y08,y1,y2,y0,y3,y9,y4],[y08,yn,y1,y2,y0,y3,y4],[y08,y1,y2,y0,y3,y09],[y08,y1,y2,y0,y3,y05],[y06,y1,y2,y0,y3,y4],[y1,y0,ya,y3,y4,y09],[y2G,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,y2H],[y1,y2,y0,y3,y4,y2I],[yn,y1,y0,y3,y4,y09],[y2J,y1,y2,y0,y3,y4],[y1q,y1,y2,y0,y3,y4,y09],[y1q,y1,y2,y0,y3,y4],[y0j,y1,y2,y0,y3,y4],[y2K,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,y0W],[y1,y2,y0,y3,y0W],[y2L,y1,y2,y0,y3,y4],[y0X,y1,y2,y0,y3,y4,y05],[y0X,y1,y2,y0,y3,y4],[y1,y2,y1p,y3,y4,y05],[y0P,y1,y2,y3,y4,y05],[y0P,y1,y2,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 6) (nx := s33_x_5) (decHints s33_P 1119 [0xe24b12e210e261e2,0x1261512025221240,0x201212124212124b,0x42244244227b5441,0x5424244662244024,0x55424244510f558b,0xe207502235414151,0xf20272521241e204,0xe50225041e242220,0x7454414150e05bb0,0x30f20242721248e2,0x30208228b227b22,0x20e03001e1243202,0x202121202020202e,0x2130040340e015e0,9626284750411090,0x4b0e24b1e23263e2,0x3320c231220c2322,0x3133132592523765,0x32e133113dc11cc1,0x1cb11311570e140f,74061759286572303,0x1e041e071e041e01,0x273e10a220070401,0x4415524320070072,0x585050b00e200561,0x7321240e19572525,0x32120103130e1221,0xb42e1330e1322021,0xe173132e13132e15,0x711330e1a77dc7a0,0xe4141331e10e31e,0x3311e711575a7377,0x3433411445454314,0x3547181413181513,0xe0803434560f574,0x374141710b052527,0x14412552200270e0,0x70a0070f0070200,0x4115bcb048000b08,0x80f65429b2089252,0x2660e2fc4e2a00b2,0xe08802a22aa1e2aa,0x780330e040e0db0,0x2112140088a881e,0x5080b043340e2613,0xa5aa50c181312121,73470850095994214,0x21122882660d5010,0x4455aa0e43340260,0x512e575582528733,0x820b1d5757354141,0xe41413352525582,0x5005506655440206,0x566571e585aa005,0x6080477414412002,0x8890fa0202050e2,0xe07227820e5460fc,0x7870260551441270,0x77a0f755755790d8,0xb021102110255214,0x2287218130e15080,0x5784401100440255,0x282ab0b0bdb33445,0x434ab73525259598,72396467817432835,0xdb43343443955944,0x59435454451c0b0b,0x34343434ab31e459,0x8020e01441255207,0x752db3e070820030,0x6144155258256b,0x7559575aa8524302,0x6b77b0f2b2b81718,0x87174e30e7372e37,0x737434575c0f8778,0x32e45454334330e4,0xb874334855cb3343,0x343450b5743547c]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 46 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[y1,y2,yc,y0,y3,y4],[yq,y1,y2,y0,y3,y4],[y1,y2,y0,yd,y3,y4],[yh,y1,y2,y0,y3,y4],[y1,y2,y0,y3,yb,y4],[y1,y2,y0,y3,y4,yW],[y08,y1,y2,y0,y3,y4],[y1,y2,y0,ya,y3,y4],[y1,y2,y0,y3,y9,y4],[yn,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,y09],[y1,y2,yU,y0,y3,y4],[y1,y2,y0,y3,y8,y4],[yQ,y1,y2,y0,y3,y4],[ye,y1,y2,y0,y3,y4],[y1,y2,y0,y3,y4,y0A],[y1,y2,y0,y3,y4,y05],[y1h,y1,y2,y0,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 46) (nx := s33_x_6) (decHints s33_P 1164 [0x1217b26626202602,0xb62002020282824b,0x202625b626621628,0x51c29b5321132351,0x5151002d26b5023,0xeb02020020980015,0xb0e02100660202eb,0x20e023d30e023b3,0xe021002027b220e,0xc120020020022c02,0x2e10202324c21123,0x2e1001001016e05c,0x4116134e11e01010,0x101e11e0d0f50435,0x11310030e130e101,0x20292020020430e0,0xe02300100210026,0xe0230e0202e20e02,0x2024232121202020,0x1012c08086e01e10,0xc06c002e300300cc,0x6934d774d3133107,0x8c3109a05da679b7,0x331133fb6d119c31,0xe0372e0130f0fe0f,0xc00ec8e001f7ac70,0xabb8bb1bba1ae06,0x1e07d18100606b4e,0xe030ac6e01031e01,0x262028d2020022,0xe030023b00210021,0x27c02102002e20,0x2ad29d212123e02,0xe0cd3e01e1002bd,0x114b113c16618b61,0x1a1413111f301340,0xd2e63662e166161a,0x3434414141413e6d,0x340421f334033434,0x837738554c1e634,0x636679d8798059b5,0x51553531e636636e,0x730e6531f5735153,0x3b3040597bc50773,0x6143434146360334,0x5b66033441f3040e,0xada1d433434430e6,0x1e40e6ed2e634e6a,0xa050606034344343,0xb50e0bd001b090a0,0xed5e6dd6651fa006,0x1b052b592e066060,0x35153515061f0b5,0x1f71f35bc539090b,0x1fe100e102e10e68,0x43343e16161eb190,0xe12b10132e11e9,0x18151343436e1311,0xf30134013418c32e,0x6543541441718191,0x113115957fd56434,0x34340e1414133434,0x2e10104a1f33403,0x310132e160e130e1,0x2b7433402fe100e1,0x30134341e133e179,0x9564fb031343b3b3,0x1f33040e13346534,0x191511b00e34c1fb,0x7d13419c3113115c,0x1595943541441ab1,0x4343414ab1311341,0xe040301010fd0503,0x435414412b300343,0x412b564346500b50,0x4340433e01101041,0x803080800e134343,0xc70e0cd001b03070,0x37732b339d1f800a,0xfe1f67bc769090b0,0xb002f0b31b01e3f1,0x2f33173300f12f12,0xe32e03303032f2,0x6334936400343b30,0x1b330e014343414,0x431e040303040909,0x3401e40990433434,50540768]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 18 = s33_d_7.length := rfl
def s33_d_8 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 18) (nx := s33_x_7) (decHints s33_P 40 [0x9bfbfb5b8b68d7b6,0xd61b2d6b1b3b3b1c,0x1b64c63c62c6eb63,0xb00f8c1b5d7c6c5c,7362691505]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T := 0x19fa19fa19fa19fa
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s34_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (39321,5,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (42405,4,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (61455,4,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (21845,3,[2,3,1],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (43605,4,[1,2,0],false) := mkEqSlice (src := 0) (dst := 3) s34_B s5_B s5_L (by decide +kernel)
def s34_Z : List SliceD := [(3855,4,[0,1,3],false),(13107,4,[2,0,3],false),(52428,3,[0,2,3],false),(65280,4,[2,0,1],true),(39321,5,[0,2,3],false),(42405,4,[0,1,3],false),(61455,4,[0,1,2],false),(21845,3,[2,3,1],false),(43605,4,[1,2,0],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[(1,1,0)]),(2,[]),(3,[]),(3,[(2,1,0)]),(1,[(1,2,0)]),(0,[(0,1,2)]),(1,[]),(4,[(1,0,1)]),(0,[]),(5,[]),(6,[]),(4,[(2,0,1)]),(7,[]),(8,[]),(4,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,4,5,6,7,8,11,12],[0,2,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,16,32,64,128,256,2048,4096]
def s34_QM : List Nat := [1,4,512,1024,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 16 16 127 9 7 128 72624976668147841 (ofL [0xfffffffffffffff,7]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,3,2,1,7,9,13,10,16,17,4,5,18,6,19,20],[21,22,23,24,11,25,27,28,29,14,8,26,12,30,31,32],[33,34,35,36,37,38,39,40,41,42,43,15]]
def s34_d_3 : List (List Nat) := [[yn,y1,y0,y0h],[yn,y1,y0,y1r],[y1,y0z,yO,y3],[yn,y1,y2M,yO]]
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 4 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[y2,yc,y0,yd,y3],[yl,y2,yc,y0,y3],[y07,y1,y2,y0,y3],[y1,y2,y0w,y0,y3],[yh,y2,y0,yd,y3],[yr,y2,y0,yd,y3],[y1,y0a,y0,yd,y3],[yn,y1,y0,yd,y3],[ye,y1,y2,yd,y3],[y1,y2,y0,y0h,y3],[y1,y2,y0,y1r,y3],[yl,yr,y2,y0,y3],[yl,y1,y0a,y0,y3],[yl,yn,y1,y0,y3],[y1,y2,y0,yE,y3],[y1,y2,y0,yG,y3],[y1,y2,yG,y3],[y06,y1,y2,y0,y3],[y1,y2,y0,y1j,y3],[y1,y0z,y2,y0,y3],[y1,y2,y0,yO,y3],[y1,y2,yO,y3],[yn,y1,y0z,y0,y3],[yn,y2N,y1,y0,y3],[yn,y1,y0,yO,y3],[yn,y1,yO,y3],[yn,y1,y2O,y3],[y1,y0x,y2,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 4) (nx := s34_x_3) (decHints s34_P 49 [0x910a98118002303,0x20b200b21e0223aa,0xb20021b2e021b00b,32996925244336]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 28 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[y1,y2,yc,y0,y3],[y1,y2,y0,yd,y3],[yl,y1,y2,y0,y3],[yh,y1,y2,y0,y3],[yr,y1,y2,y0,y3],[y1,y2,y0,ya,y3],[y1,y0a,y0,y3],[yn,y1,y2,y0,y3],[yn,y1,y0,y3],[ye,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 28) (nx := s34_x_4) (decHints s34_P 220 [0x202440e2980e3234,0xe0705fb82123b01b,0x57b6b2320e35b4b0,0x3223009b11ab8b57,0xb605701c90c11757,0x2c0322311aadbcbb,0x231e160e164b1607,0x650eb9b4c3ceb032,0x5c226422e16bb5b1,0x32126c33240e0303,0x431e12bcb6b2b344,0x22627c22e1412b3,0x42243350229c8c2,0xc2ac200132413042,0x7b0141ec02dccc0b,0xbfc71001001e10db,78121400953611113,257]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 10 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 10) (nx := s34_x_5) (decHints s34_P 26 [0x4b113b51b9540d84,0x158b7b116b4545b4,2737]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T := 0x3efc3efc3efc3efc
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s35_B s1_B s1_L (by decide +kernel)
def s35_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192]
def s35_QM : List Nat := [1,2,256,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [53216]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T := 0x6aa06aa06aa06aa
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s36_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s36_B s24_B s24_L (by decide +kernel)
def s36_Z : List SliceD := [(52428,4,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,8,32,128,512,1024]
def s36_QM : List Nat := [1,4,16,64,256,2048,4096,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,1,2]]
def s36_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 17 [0x20011e01e21e11e0,36573664]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T := 0x1616161616161616
def s37_R : List Nat := [0,1,2]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_Z : List SliceD := []
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := fun _ h => by cases h
def s37_C : List (Nat × List (Nat × Nat × Nat)) := []
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [2,4,16]
def s37_QM : List Nat := [1,8,32,64,128]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 0 0 31 3 5 32 1057 32767 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[2,0,1,5,8,3,4,6,7,9,10,11]]
def s37_d_1 : List (List Nat) := [[yc,yL],[y1s,yd],[yK,ya]]
set_option maxHeartbeats 0 in
theorem s37_l_1 : LevelN true s37_T 1 s37_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 0) rfl rfl (by decide +kernel)
def s37_x_1 := toC16 s37_d_1
theorem s37_n_1 : 3 = s37_d_1.length := rfl
def s37_d_2 : List (List Nat) := [[y1,y2,yL],[y0g,y1,y2],[yf,yc,y0],[y1,y1s,y0],[y0Q,y1,y0],[yq,y2,yd],[y2,yK,y0],[yI,y2,y0],[y1,y7,ya]]
set_option maxHeartbeats 0 in
theorem s37_l_2 : LevelN true s37_T 2 s37_d_2 := levelStep_fast (nl := 3) (nx := s37_x_1) (decHints s37_P 6 [8721]) s37_cfg s37_l_1 s37_n_1 rfl (by decide +kernel)
def s37_x_2 := toC16 s37_d_2
theorem s37_n_2 : 9 = s37_d_2.length := rfl
def s37_d_3 : List (List Nat) := [[yf,y1,y2,y0],[y1,y2,yc,y0],[yB,y1,y2,y0],[yS,y1,y2,y0],[yq,y1,y2,y0],[y1,y2,y0,yd],[yl,y1,y2,y0],[yN,y1,y2,y0],[y1,y7,y2,y0],[y1,y2,y0,ya],[yv,y1,y2,y0],[yT,y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 9) (nx := s37_x_2) (decHints s37_P 12 [75347473530913]) s37_cfg s37_l_2 s37_n_2 rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 12 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[y1,y2,y0]]
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 12) (nx := s37_x_3) (decHints s37_P 12 [0xba9487365021]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T := 0x16ee16ee16ee16ee
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s38_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s38_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s38_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s38_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s38_B s6_B s6_L (by decide +kernel)
def s38_Z : List SliceD := [(21845,4,[1,2,3],false),(13107,4,[0,2,3],false),(61680,4,[0,1,3],false),(65280,5,[0,1,2],false),(3855,4,[0,1,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_4
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(3,[(1,0,1)]),(4,[]),(2,[]),(3,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,2,3,5,6,7,9,10,12],[0,4,8,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [2,4,8,32,64,128,512,1024,4096]
def s38_QM : List Nat := [1,16,256,2048,8192,16384,32768]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 7 7 127 9 7 128 72624976668147841 (ofL [0xfffffffffffffff,7]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,3,1,4,2,6,5,7]]
def s38_d_5 : List (List Nat) := [[y1,y2,yc,y0,y3]]
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 21 [0x12240010042021e0,65090627]) s38_cfg (LevelN_nil true s38_T 4) rfl rfl (by decide +kernel)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 1 = s38_d_5.length := rfl
def s38_d_6 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 1) (nx := s38_x_5) (decHints s38_P 26 [0x3262501030602070,369657860626]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 7 := lowSearch s38_B s38_l_6 (by decide +kernel)

def s39_T := 0x179affaa179affaa
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,16,20),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s39_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) s39_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s39_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (2576980377,6,[2,0,3,4],false) := mkEqSlice (src := 0) (dst := 1) s39_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_5 : SliceProp true s39_R s39_T (4278190080,4,[0,1,2],true) := mkSlice (w := 24) s39_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_6 : SliceProp true s39_R s39_T (2857740885,6,[0,2,1,4],false) := mkEqSlice (src := 0) (dst := 3) s39_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_7 : SliceProp true s39_R s39_T (1431633920,3,[3,2,1],false) := mkSlice (w := 16) s39_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_8 : SliceProp true s39_R s39_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s39_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_9 : SliceProp true s39_R s39_T (3425946675,7,[0,1,2,4],false) := mkEqSlice (src := 1) (dst := 3) s39_B s38_B s38_L (by decide +kernel)
def s39_Z : List SliceD := [(3435921408,4,[0,2,3],false),(4042322160,7,[0,1,3,4],false),(3342387,4,[0,2,4],false),(4294901760,7,[0,1,2,3],false),(2576980377,6,[2,0,3,4],false),(4278190080,4,[0,1,2],true),(2857740885,6,[0,2,1,4],false),(1431633920,3,[3,2,1],false),(2863267840,3,[3,2,1],true),(3425946675,7,[0,1,2,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_9
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[(0,0,1)]),(2,[]),(3,[(0,0,1),(3,4,2)]),(0,[]),(4,[]),(1,[(0,0,1),(1,0,1)]),(1,[(2,0,1),(1,4,2)]),(5,[]),(6,[]),(1,[(0,0,2),(1,0,2)]),(7,[]),(1,[(1,0,2),(0,1,2)]),(1,[(0,1,2),(1,0,4)]),(3,[(0,1,3),(1,0,4)]),(1,[(0,1,2),(2,0,4)]),(3,[(0,0,1)]),(1,[(1,0,1)]),(8,[]),(1,[(2,0,1)]),(9,[]),(1,[(3,0,1)]),(3,[(3,0,1)]),(1,[(0,0,2)]),(3,[(0,0,3)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(3,[(3,0,3)]),(1,[(0,1,2)]),(3,[(0,1,3)]),(1,[(1,1,2)]),(1,[]),(3,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,19,20,23,24,25,26,28],[0,2,4,6,16,18,21,22,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,8388608,16777216,33554432,67108864,268435456]
def s39_QM : List Nat := [1,4,16,64,65536,262144,2097152,4194304,134217728,536870912,1073741824,2147483648]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 34 34 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[2,0,8,4,1,3,11,7,18,16,33,10,32,14,21,27],[29,13,26,30,6,12,17,19,23,28,31,5,9,15,35,36],[20,38,22,24,39,25,40,34,37,41,42,43]]
def s39_d_6 : List (List Nat) := [[y0g,y1,y2,y3,y4],[yf,y1,yc,y0,y3,y4],[yi,y1,y2,yc,y0,y3,y4],[y1,y2,y0,y1t,y4],[yB,y1,y2,y0,y3,yb,y4],[yh,y1,y2,y0,yb,y4],[y1,y0a,y2,y0,yb,y4],[y1,y2,y2P,y0,y3,y4],[y1u,y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 185 [0x511551e041100e41,0x1101051152e01145,0xc3011011050e10,0x110e02e39b1e030e,0x1010311300221e70,0x1331e730e1311010,0x20e020e023110e31,0xe2022000b0b201c,0x1ab02020e0220060,0x2b006b6b1e00e201,0x6b446b2b010102b,0xe06b2b2b112b10e,0x1162e0612c446011,0x2c066006062c006,230]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
def s39_x_6 := toC16 s39_d_6
theorem s39_n_6 : 9 = s39_d_6.length := rfl
def s39_d_7 : List (List Nat) := [[yf,y1,y2,y0,y3,y4],[y1,y2,yc,y0,y3,y4],[yB,y1,y2,y0,y3,y4],[yS,y1,y2,y0,y3,y4],[yh,y1,y2,y0,y3,y4],[y1,y2,y0,y3,yb,y4],[yi,y1,y2,y0,y3,y4],[yr,y1,y2,y0,y3,y4],[y1,y0a,y2,y0,y3,y4],[y1,y2,y0,y3,y9,y4]]
set_option maxHeartbeats 0 in
theorem s39_l_7 : LevelN true s39_T 7 s39_d_7 := levelStep_fast (nl := 9) (nx := s39_x_6) (decHints s39_P 557 [0x8e0cc406e40e0300,0xe01e42e03c090e05,0x92e496e03e465561,0xbb2e03103c2e01e4,0x1311304c80bb9b9b,0x30e1311010101033,0x1233100314341bb3,0x30bb9b0315151310,0x1331400311033113,0x1dc23301cb341433,0x315151315c0303,0x66c0cb77600c031,0x110103101cb03113,0x3311330cb7030e13,0x4040e04003003110,0xc2e07c0e058e03b0,0x83381e083b83b00,0xb3b337c3b1e07cae,0xe0db04048e023e03,0xb0b0b61e08c0e053,0x8cae062262e09c0d,0x2e0db0b228cdb1e0,0x209c080b0bac06c8,0xbc0ac00b03e22e02,0x2203200320e0200,0x240e242ac2022022,0xe0225252e202206e,0x7b24240e20032322,0x7b6064c0225253e2,0xb03e201c022007b6,0x220220222e07b07,0x4048e020020203e2,0xb1e0eb0e053e04b0,0x822801c2e084b84,0xb4b22eb4b1e0ebce,0xe0fc0ec0e0eb2e04,0xe0bc005babab5b3,0x5b04043e08b338b,0x9e05b2e08b0e053e,0x5bab338b5b1e08b,0x31313e01efb0112e,0x1012e01010311300,0x31413e030e10100,0x1010111e03311334,200725]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
def s39_x_7 := toC16 s39_d_7
theorem s39_n_7 : 10 = s39_d_7.length := rfl
def s39_d_8 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s39_l_8 : LevelN true s39_T 8 s39_d_8 := levelStep_fast (nl := 10) (nx := s39_x_7) (decHints s39_P 44 [0x6c1b441bdc4c3ccc,0x1b441ba99aecbc9c,0x1baa99aa5c5c0dfc,0xa99a1b494a1b41b4]) s39_cfg s39_l_7 s39_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 9 := lowSearch s39_B s39_l_8 (by decide +kernel)

def s40_T := 0x1efa1efa1efa1efa
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s40_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s40_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s40_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_3 : SliceProp true s40_R s40_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s40_B s22_B s22_L (by decide +kernel)
def s40_Z : List SliceD := [(21845,4,[2,1,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(65280,4,[0,1,2],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_3
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096]
def s40_QM : List Nat := [1,4,256,8192,16384,32768]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0,1,3,2]]
def s40_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 7 [129443437536]) s40_cfg (LevelN_nil true s40_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T := 0x25e025e025e025e
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s41_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (255,4,[1,0,2],false) := mkSlice (w := 0) s41_B s10_B s10_L (by decide +kernel)
def s41_Z : List SliceD := [(3855,3,[0,1,3],false),(13107,4,[0,3,2],false),(255,4,[1,0,2],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [2,4,8,16,64,512]
def s41_QM : List Nat := [1,32,128,256,1024,2048,4096,8192,16384,32768]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[1,0,2,4,3,5,6]]
def s41_d_3 : List (List Nat) := [[yl,y1,ya,y3],[yP,y1,y0,ya]]
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 0 []) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
def s41_x_3 := toC16 s41_d_3
theorem s41_n_3 : 2 = s41_d_3.length := rfl
def s41_d_4 : List (List Nat) := [[y1,y2,y0,yd,y3],[yl,y1,y2,y0,y3],[y1,y0,ya,y3]]
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 2) (nx := s41_x_3) (decHints s41_P 9 [22030586643]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 3 = s41_d_4.length := rfl
def s41_d_5 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 3) (nx := s41_x_4) (decHints s41_P 22 [0x601244215311e0,557915649]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T := 0x25eeeee025eeeee
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,18,26),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (2576980377,6,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s42_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s42_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) s42_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (858980352,4,[0,3,2],false) := mkSlice (w := 16) s42_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) s42_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (15728880,4,[1,0,4],false) := mkSlice (w := 4) s42_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (2857740885,6,[1,2,0,4],false) := mkEqSlice (src := 0) (dst := 3) s42_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (16711680,4,[1,0,2],false) := mkSlice (w := 16) s42_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s42_B s41_B s41_L (by decide +kernel)
def s42_Z : List SliceD := [(2576980377,6,[0,2,3,4],false),(808464432,4,[0,3,4],false),(3342387,4,[0,2,4],false),(858980352,4,[0,3,2],false),(252641280,3,[0,1,3],false),(15728880,4,[1,0,4],false),(2857740885,6,[1,2,0,4],false),(16711680,4,[1,0,2],false),(4294901760,6,[0,1,2,3],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,20,22,25],[0,4,8,12,16,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,1048576,4194304,33554432]
def s42_QM : List Nat := [1,16,256,4096,65536,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 9 9 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[1,2,4,3,0,8,5,7,6,9,10,11,12]]
def s42_d_6 : List (List Nat) := [[y1,y2,yc,y0,y3,y4],[yq,y1,y2,y0,y3,y4],[yN,y1,y2,y0,y3,y4],[y1,y2,y0,y3,yb,y4]]
set_option maxHeartbeats 0 in
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 105 [76002930344330212,0xe03102e31e11e03,0x1228621020e00e42,0x20220e022e023321,0x3321261024004002,0x181e122020e02002,0x816702021614142e,7550833]) s42_cfg (LevelN_nil true s42_T 5) rfl rfl (by decide +kernel)
def s42_x_6 := toC16 s42_d_6
theorem s42_n_6 : 4 = s42_d_6.length := rfl
def s42_d_7 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 4) (nx := s42_x_6) (decHints s42_P 41 [0x35181b10b00a4490,0x60130301012e053,95740480204885]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 8 := lowSearch s42_B s42_l_7 (by decide +kernel)

def s43_T := 0x35efefe035efefe
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (2576980377,7,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s43_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_1 : SliceProp true s43_R s43_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s43_B s29_B s29_L (by decide +kernel)
def s43_Z : List SliceD := [(2576980377,7,[0,2,3,4],false),(4294901760,7,[0,1,2,3],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_1
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,22,24,25],[0,8,16,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,4194304,16777216,33554432]
def s43_QM : List Nat := [1,256,65536,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 2 2 2047 21 11 2048 (ofL [0x80100200400801,0x4008010020040,72092795598278658,1100048760960]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[1,0]]
def s43_d_7 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s43_l_7 : LevelN true s43_T 7 s43_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 4 [385745377]) s43_cfg (LevelN_nil true s43_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 8 := lowSearch s43_B s43_l_7 (by decide +kernel)

def s44_T := 0x38bfffa038bfffa
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (5570645,4,[2,1,4],false) := mkSlice (w := 0) s44_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_1 : SliceProp true s44_R s44_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s44_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_2 : SliceProp true s44_R s44_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_3 : SliceProp true s44_R s44_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s44_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_4 : SliceProp true s44_R s44_T (16711680,3,[2,1,0],true) := mkSlice (w := 16) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_5 : SliceProp true s44_R s44_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) s44_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_6 : SliceProp true s44_R s44_T (2576980377,7,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s44_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_7 : SliceProp true s44_R s44_T (252645135,5,[0,3,4,1],false) := mkSlice (w := 0) s44_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_8 : SliceProp true s44_R s44_T (2863289685,7,[1,2,3,0],false) := mkEqSlice (src := 0) (dst := 4) s44_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_9 : SliceProp true s44_R s44_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s44_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_10 : SliceProp true s44_R s44_T (2779096485,7,[0,1,3,4],false) := mkEqSlice (src := 0) (dst := 2) s44_B s34_B s34_L (by decide +kernel)
def s44_Z : List SliceD := [(5570645,4,[2,1,4],false),(286331153,4,[3,2,4],false),(202116108,3,[0,3,4],false),(2863267840,3,[3,2,1],true),(16711680,3,[2,1,0],true),(3342387,4,[0,2,4],false),(2576980377,7,[0,2,3,4],false),(252645135,5,[0,3,4,1],false),(2863289685,7,[1,2,3,0],false),(16711935,6,[0,1,2,4],false),(2779096485,7,[0,1,3,4],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_10
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[(1,2,0)]),(2,[]),(3,[]),(4,[]),(0,[(1,1,0)]),(1,[]),(5,[]),(6,[(3,0,3)]),(7,[(0,3,2)]),(6,[(1,0,3)]),(8,[(3,0,3)]),(9,[(3,1,3)]),(7,[]),(9,[(3,2,3)]),(10,[]),(9,[]),(8,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,23,24,25],[0,2,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,8388608,16777216,33554432]
def s44_QM : List Nat := [1,4,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 18 18 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[2,0,3,1,6,7,4,13,18,16,12,14,20,19,21,8],[23,11,22,24,5,9,10,15,17]]
def s44_d_3 : List (List Nat) := [[y2Q,y0,y0b,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_3 : LevelN true s44_T 3 s44_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 0 []) s44_cfg (LevelN_nil true s44_T 2) rfl rfl (by decide +kernel)
def s44_x_3 := toC16 s44_d_3
theorem s44_n_3 : 1 = s44_d_3.length := rfl
def s44_d_4 : List (List Nat) := [[y1,y2,y1v,y3,y0A],[y2,y0,y0b,y1w,y4],[y0c,y0,y0b,y1w,y4],[y2R,y0c,y0,y0b,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := levelStep_fast (nl := 1) (nx := s44_x_3) (decHints s44_P 2 [129]) s44_cfg s44_l_3 s44_n_3 rfl (by decide +kernel)
def s44_x_4 := toC16 s44_d_4
theorem s44_n_4 : 4 = s44_d_4.length := rfl
def s44_d_5 : List (List Nat) := [[y1,y2,ya,y3,y4,y0A],[y1,y2,y0,y1v,y3,y4],[yw,y1,y0f,y0,y3,y4],[y1,y2,y0,y0b,y4],[y0c,y1,y0,y0b,y4],[yw,y0c,y1,y0,y3,y4],[y2S,y1,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_5 : LevelN true s44_T 5 s44_d_5 := levelStep_fast (nl := 4) (nx := s44_x_4) (decHints s44_P 27 [0xe03013032b830338,0x62311e03b1b33112]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_x_5 := toC16 s44_d_5
theorem s44_n_5 : 7 = s44_d_5.length := rfl
def s44_d_6 : List (List Nat) := [[y1,y2,y0,ya,y3,y4],[y1,y0f,y0,y3,y4],[y1,y2,y0,y3,y4,y09],[y0c,y1,y2,y0,y3,y4],[y0c,y1,y0,y3,y4],[y1,y2,y0,y3,y4,y0A],[yw,y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := levelStep_fast (nl := 7) (nx := s44_x_5) (decHints s44_P 230 [0xe03034521010409b,0x2b15010805330441,0x32435232322e3020,0xb446343443443232,0x262261b22ab65564,0x1e04b0e032321016,0x4100bb201336101,0x1013351003b5013e,0x23044314011e0452,0x7ba11e04b106b21,0x11a1a1101210e4a1,0x61215b02010a1212,0x304232278212162,0x10061212720208b2,75165991306277154,0x2070b5b1b0b0b220,32]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_x_6 := toC16 s44_d_6
theorem s44_n_6 : 7 = s44_d_6.length := rfl
def s44_d_7 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_7 : LevelN true s44_T 7 s44_d_7 := levelStep_fast (nl := 7) (nx := s44_x_6) (decHints s44_P 41 [0xdb459499474cb2e4,0x1b2b4545474846b4,0x58b75b757957b3b4,2393]) s44_cfg s44_l_6 s44_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 8 := lowSearch s44_B s44_l_7 (by decide +kernel)

def s45_T := 0x7ba07ba07ba07ba
def s45_R : List Nat := [0,1,2,3]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s45_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_1 : SliceProp true s45_R s45_T (43605,4,[0,2,1],false) := mkEqSlice (src := 0) (dst := 3) s45_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_2 : SliceProp true s45_R s45_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s45_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_3 : SliceProp true s45_R s45_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s45_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_4 : SliceProp true s45_R s45_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s45_B s6_B s6_L (by decide +kernel)
def s45_Z : List SliceD := [(13107,4,[0,2,3],false),(43605,4,[0,2,1],false),(52428,4,[0,2,3],false),(21845,4,[3,1,2],false),(3855,4,[0,3,1],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_4
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(2,[(3,1,2)]),(0,[(1,0,1)]),(3,[]),(4,[]),(2,[(1,0,1)]),(0,[])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[1,3,4,5,7,8,9,10],[0,2,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [2,8,16,32,128,256,512,1024]
def s45_QM : List Nat := [1,4,64,2048,4096,8192,16384,32768]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 9 9 255 8 8 256 72340172838076673 (ofL [0xfffffffffffffff,15]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[1,6,2,5,0,8,3,9,21,12,14,4,10,11,13,7],[15,16,17,18,19,20,22]]
def s45_d_3 : List (List Nat) := [[yH,ye,y1,y2]]
set_option maxHeartbeats 0 in
theorem s45_l_3 : LevelN true s45_T 3 s45_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 0 []) s45_cfg (LevelN_nil true s45_T 2) rfl rfl (by decide +kernel)
def s45_x_3 := toC16 s45_d_3
theorem s45_n_3 : 1 = s45_d_3.length := rfl
def s45_d_4 : List (List Nat) := [[y2,y0,yd,y3,yb],[y1,y2T,y0,yd,y3],[y0R,y1,y0,yd,y3],[ye,y1,y2,yd,y3],[y1,y2,y0,y0h,y3],[y1,y2,y0,y3,y0k],[yH,y1,y2,y0,y3],[yx,y1,y2,y0,y3],[y1,y2,y0,yG,y3],[y0j,y1,y2,y0,y3],[y1,y0y,y0,y3,y8],[yz,y1,y0,y3,y8],[ye,y1,y2,y3,y8],[y1,y0x,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s45_l_4 : LevelN true s45_T 4 s45_d_4 := levelStep_fast (nl := 1) (nx := s45_x_3) (decHints s45_P 19 [0x4270240076042004,1606]) s45_cfg s45_l_3 s45_n_3 rfl (by decide +kernel)
def s45_x_4 := toC16 s45_d_4
theorem s45_n_4 : 14 = s45_d_4.length := rfl
def s45_d_5 : List (List Nat) := [[y1,y2,y0,yd,y3],[y1,y2,y0,y3,yb],[yr,y1,y2,y0,y3],[y1,y2,y0,y3,y8],[ye,y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s45_l_5 : LevelN true s45_T 5 s45_d_5 := levelStep_fast (nl := 14) (nx := s45_x_4) (decHints s45_P 99 [0x414b371310e30b0b,0xa3b913322b24251b,0x24241e00e374405b,0x400220430e06b1a1,0x8b0a31e030107b05,0x8180e12ab24259b4,0x90e18422430bb311,18355809]) s45_cfg s45_l_4 s45_n_4 rfl (by decide +kernel)
def s45_x_5 := toC16 s45_d_5
theorem s45_n_5 : 5 = s45_d_5.length := rfl
def s45_d_6 : List (List Nat) := [[y1,y2,y0,y3]]
set_option maxHeartbeats 0 in
theorem s45_l_6 : LevelN true s45_T 6 s45_d_6 := levelStep_fast (nl := 5) (nx := s45_x_5) (decHints s45_P 24 [0x212b31b313735223,4061179225381]) s45_cfg s45_l_5 s45_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 7 := lowSearch s45_B s45_l_6 (by decide +kernel)

def s46_T := 0x7baffaa07baffaa
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,16,20),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s46_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_1 : SliceProp true s46_R s46_T (1347440720,4,[3,1,4],false) := mkSlice (w := 4) s46_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_2 : SliceProp true s46_R s46_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s46_B s45_B s45_L (by decide +kernel)
def s46_Z : List SliceD := [(286331153,4,[3,2,4],false),(1347440720,4,[3,1,4],false),(4294901760,7,[0,1,2,3],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_2
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,19,20,21,23,24,25,26],[0,2,4,6,16,18,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,8388608,16777216,33554432,67108864]
def s46_QM : List Nat := [1,4,16,64,65536,262144,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 3 3 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[2,0,1]]
def s46_d_7 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s46_l_7 : LevelN true s46_T 7 s46_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 37 [0x21010101012122e1,0x2020e01001010101,771883520]) s46_cfg (LevelN_nil true s46_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 8 := lowSearch s46_B s46_l_7 (by decide +kernel)

def s47_T := 0x1bfefffa1bfefffa
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s47_B s17_B s17_L (by decide +kernel)
def s47_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,27,28],[0,2,16,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,268435456]
def s47_QM : List Nat := [1,4,65536,67108864,536870912,1073741824,2147483648]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 1 1 127 25 7 128 (ofL [72624976668147841,0x810204081020408,283691315109952]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0]]
def s47_d_7 : List (List Nat) := [[y1,y2,y0,y3,y4]]
set_option maxHeartbeats 0 in
theorem s47_l_7 : LevelN true s47_T 7 s47_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 2 [110560]) s47_cfg (LevelN_nil true s47_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 8 := lowSearch s47_B s47_l_7 (by decide +kernel)

def stop_T := 0x151fffffd5ceffcc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,17,21),(3,0,8),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (572662306,4,[3,2,4],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xff0000ffff0000ff,8,[1,2,0,5,3],false) := mkEqSlice (src := 3) (dst := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0x202020202020202,4,[5,3,4],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0x9999999999999999,8,[2,3,5,0,4],false) := mkEqSlice (src := 0) (dst := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0x50005000500050,4,[1,5,4],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xc3c3c3c3c3c3c3c3,9,[3,0,1,5,4],false) := mkEqSlice (src := 1) (dst := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[1,5,4,2],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (252641280,4,[1,0,3],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xff000000ff0000,6,[1,0,5,2],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (9570295239278626,3,[5,4,2],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0x8888000088880000,3,[5,3,2],true) := mkSlice (w := 19) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xaa55aa55aa55aa55,8,[1,2,0,5,4],false) := mkEqSlice (src := 0) (dst := 3) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xf0000000f0000000,3,[5,0,1],true) := mkSlice (w := 28) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xcc000000cc000000,3,[5,0,2],true) := mkSlice (w := 26) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0x303000003030000,4,[5,0,3],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (50529027,4,[3,0,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xffff000000000000,4,[0,2,1,3],true) := mkSlice (w := 48) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[1,3,2,0,5],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xcc33cc33cc33cc33,9,[1,2,0,5,4],false) := mkEqSlice (src := 1) (dst := 3) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xcccccccc33333333,8,[3,1,0,2,4],false) := mkEqSlice (src := 1) (dst := 5) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xf0f0f0f00f0f0f0f,8,[1,3,2,0,4],false) := mkEqSlice (src := 2) (dst := 5) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[1,2,3,5,4],false) := mkSlice (w := 1) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xff00ff0000ff00ff,8,[1,2,0,3,4],false) := mkEqSlice (src := 3) (dst := 5) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xf00ff00ff00ff00f,8,[1,0,5,2,4],false) := mkEqSlice (src := 2) (dst := 3) stop_B s47_B s47_L (by decide +kernel)
def stop_Z : List SliceD := [(572662306,4,[3,2,4],false),(0xff0000ffff0000ff,8,[1,2,0,5,3],false),(0x202020202020202,4,[5,3,4],false),(0x9999999999999999,8,[2,3,5,0,4],false),(0x50005000500050,4,[1,5,4],false),(0xc3c3c3c3c3c3c3c3,9,[3,0,1,5,4],false),(0xaa00aa00aa00aa,5,[1,5,4,2],false),(252641280,4,[1,0,3],false),(0xff000000ff0000,6,[1,0,5,2],false),(9570295239278626,3,[5,4,2],false),(0x8888000088880000,3,[5,3,2],true),(0xaa55aa55aa55aa55,8,[1,2,0,5,4],false),(0xf0000000f0000000,3,[5,0,1],true),(0xcc000000cc000000,3,[5,0,2],true),(0x303000003030000,4,[5,0,3],false),(50529027,4,[3,0,4],false),(168430090,4,[1,3,4],false),(0xffff000000000000,4,[0,2,1,3],true),(2863311530,6,[1,2,3,4],false),(0xffff0000ffff0000,9,[1,3,2,0,5],false),(0xcc33cc33cc33cc33,9,[1,2,0,5,4],false),(0xcccccccc33333333,8,[3,1,0,2,4],false),(0xf0f0f0f00f0f0f0f,8,[1,3,2,0,4],false),(0xaaaaaaaaaaaaaaaa,8,[1,2,3,5,4],false),(0xff00ff0000ff00ff,8,[1,2,0,3,4],false),(0xf00ff00ff00ff00f,8,[1,0,5,2,4],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1),(1,2,5),(1,0,4),(0,6,4)]),(2,[]),(3,[(0,3,0),(1,5,1),(0,3,4)]),(0,[(2,2,1)]),(4,[(0,0,2)]),(3,[(0,3,0),(1,3,1),(0,3,4)]),(5,[(1,1,2),(1,2,0),(0,5,4),(1,7,6)]),(2,[(1,2,0)]),(1,[(0,0,1),(1,2,5),(0,6,4)]),(5,[(1,1,2),(0,5,4),(1,2,0),(3,2,7)]),(6,[(0,2,3)]),(5,[(1,1,2),(0,5,4),(1,2,0),(0,6,7)]),(6,[(1,0,1)]),(4,[]),(7,[(1,0,2)]),(8,[(0,0,3)]),(0,[(1,0,1)]),(2,[(1,1,0)]),(8,[(2,3,2)]),(9,[]),(10,[]),(11,[(0,0,1),(1,2,5),(0,6,4)]),(6,[]),(5,[(1,1,2),(1,2,0),(0,5,4)]),(5,[(1,1,2),(0,5,4),(3,2,6)]),(3,[(0,3,0),(0,3,4)]),(5,[(1,1,2),(1,2,0),(3,2,6)]),(5,[(1,2,0),(1,5,3)]),(12,[]),(13,[]),(7,[]),(8,[(2,0,2)]),(14,[(1,2,0)]),(15,[]),(14,[]),(16,[(1,0,1)]),(16,[]),(11,[(0,0,1),(1,0,2)]),(11,[(1,0,2),(2,5,3)]),(8,[(3,0,2)]),(17,[]),(18,[]),(19,[(2,3,1),(1,5,0),(2,0,4)]),(19,[(2,3,1),(1,5,0),(2,6,2)]),(19,[(2,3,1),(1,0,1),(2,6,4)]),(19,[(0,3,4),(1,0,1),(3,5,6)]),(5,[(1,1,2),(1,2,0)]),(19,[(0,0,2),(1,3,5)]),(5,[(2,1,2),(1,2,0)]),(20,[(3,1,0),(1,5,3)]),(5,[(1,2,0),(2,5,3)]),(20,[(0,0,1),(1,1,0)]),(19,[(0,0,2),(1,2,1),(0,3,6)]),(5,[(1,2,0),(0,1,5)]),(5,[(1,2,0),(3,2,0)]),(21,[(2,0,1)]),(19,[(1,0,1),(1,2,1),(0,3,6)]),(19,[(1,0,1),(1,2,1),(2,5,4)]),(19,[(1,0,1),(3,2,1),(3,6,3)]),(19,[(1,0,1),(3,2,5),(1,6,4)]),(22,[(1,1,2)]),(20,[(1,0,3)]),(19,[(1,2,1),(0,3,5),(1,1,4)]),(5,[(1,2,0),(1,0,3)]),(19,[(3,2,1),(3,5,3),(1,1,4)]),(5,[(3,2,0),(1,5,3),(1,2,6)]),(20,[(0,1,3),(1,5,0)]),(22,[(2,1,2)]),(19,[(1,1,4),(3,2,5),(1,6,0)]),(5,[(2,1,2)]),(8,[]),(19,[(0,3,0),(1,5,4)]),(19,[(0,3,0),(1,1,4)]),(19,[(2,3,0),(1,5,2)]),(19,[(2,3,0),(1,5,4)]),(19,[(2,3,0),(2,3,2)]),(19,[(2,3,0),(0,3,1)]),(19,[(0,3,2),(1,5,1)]),(5,[(1,2,0)]),(19,[(2,3,2),(1,5,0)]),(19,[(2,3,2),(1,5,4)]),(19,[(2,3,2),(2,5,4)]),(11,[(0,0,1)]),(19,[(2,3,2),(0,0,2)]),(11,[(1,0,2)]),(8,[(1,0,2)]),(19,[(2,3,2),(1,0,4)]),(11,[(1,2,3)]),(23,[(1,1,2)]),(20,[(3,0,1)]),(20,[(3,0,3)]),(20,[(0,0,1)]),(20,[(0,2,0)]),(23,[(1,0,2)]),(5,[(0,1,0),(1,2,0)]),(20,[(2,0,3)]),(19,[(2,3,1),(1,5,0)]),(19,[(2,3,1),(1,5,2)]),(19,[(2,3,1),(1,5,4)]),(20,[(2,2,0)]),(19,[(2,3,1),(0,0,2)]),(19,[(2,3,1),(1,0,1)]),(5,[(2,1,0),(1,2,0)]),(19,[(2,3,1),(2,0,4)]),(19,[(2,3,1),(2,2,4)]),(19,[(2,3,1),(1,1,4)]),(19,[(0,3,4),(1,5,0)]),(19,[(0,3,4),(3,5,0)]),(19,[(0,3,4),(1,5,1)]),(19,[(0,3,4),(1,0,1)]),(19,[(2,3,4),(1,0,1)]),(19,[(0,0,2),(2,3,5)]),(20,[(2,0,1)]),(19,[(0,0,2),(1,0,1)]),(5,[(3,2,0)]),(19,[(0,0,2),(1,2,1)]),(19,[(1,0,2),(1,5,1)]),(19,[(1,0,2),(1,5,4)]),(19,[(1,0,1),(0,3,5)]),(20,[(0,0,3)]),(21,[(1,1,0)]),(19,[(1,0,1),(1,2,1)]),(19,[(1,0,1),(3,2,5)]),(24,[(2,0,3)]),(19,[(1,0,1),(0,5,4)]),(19,[(1,0,1),(1,5,4)]),(19,[(1,0,1),(2,5,4)]),(20,[(1,1,0)]),(19,[(0,0,4),(1,1,4)]),(19,[(1,0,4),(0,3,5)]),(19,[(1,0,4),(3,2,5)]),(19,[(1,0,4),(3,1,5)]),(19,[(2,0,4),(1,1,4)]),(5,[(2,2,3),(1,0,3)]),(19,[(2,0,4),(3,1,4)]),(19,[(3,0,4),(1,5,1)]),(25,[]),(3,[]),(19,[(1,2,1),(0,3,5)]),(19,[(1,2,1),(3,0,5)]),(24,[]),(19,[(1,2,1),(1,1,4)]),(24,[(2,1,3)]),(19,[(1,2,1),(2,5,4)]),(19,[(1,2,1),(1,5,4)]),(5,[(3,2,0),(1,5,3)]),(20,[(0,1,3)]),(20,[(2,1,3)]),(19,[(0,2,4),(1,5,1)]),(19,[(0,2,4),(1,1,4)]),(19,[(2,2,4),(1,5,1)]),(20,[(2,1,3),(1,5,0)]),(24,[(1,1,3)]),(19,[(2,2,4),(1,1,4)]),(19,[(3,2,4),(1,5,0)]),(19,[(3,2,4),(1,5,1)]),(19,[(1,1,4),(0,3,5)]),(19,[(1,1,4),(3,0,5)]),(5,[(1,0,3)]),(19,[(1,1,4),(3,2,5)]),(5,[(1,0,3),(3,2,5)]),(19,[(3,1,4),(1,5,0)]),(5,[]),(20,[]),(19,[(0,3,0)]),(21,[]),(23,[]),(19,[(2,3,0)]),(19,[(0,3,2)]),(22,[]),(5,[(0,1,2)]),(11,[]),(19,[(2,3,2)]),(5,[(0,1,0)]),(19,[(2,3,1)]),(5,[(2,1,0)]),(19,[(0,3,4)]),(19,[(2,3,4)]),(19,[(0,0,2)]),(19,[(1,0,2)]),(19,[(1,0,1)]),(19,[(0,0,4)]),(19,[(1,0,4)]),(5,[(1,2,3)]),(19,[(2,0,4)]),(5,[(2,2,3)]),(19,[(3,0,4)]),(19,[(1,2,1)]),(19,[(2,2,1)]),(5,[(2,2,0)]),(19,[(0,2,4)]),(19,[(1,2,4)]),(19,[(2,2,4)]),(19,[(3,2,4)]),(19,[(1,1,4)]),(5,[(2,0,3)]),(19,[(3,1,4)]),(19,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,17,18,19,22,23,24,26,28,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,56,58,60],[0,1,4,5,16,20,21,25,27,29,53,54,55,57,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,4194304,8388608,16777216,67108864,268435456,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,281474976710656,562949953421312,0x4000000000000,0x8000000000000,4503599627370496,72057594037927936,0x400000000000000,0x1000000000000000]
def stop_QM : List Nat := [1,2,16,32,65536,1048576,2097152,33554432,134217728,536870912,9007199254740992,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 199 199 262143 46 18 262144 (ofL [0x40001000040001,281476050456576,4398063288384,0x40001000040001,281476050456576,4398063288384,0x40001000040001,281476050456576,4398063288384,0x40001000040001,281476050456576,4398063288384,0x40001000040001,1073745920]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,14,5,29,31,18,21,30,15,42,20,16,71,34,17],[35,23,41,62,37,11,19,32,79,48,40,70,28,137,61,33],[86,163,167,127,195,13,94,165,181,183,138,164,144,199,56,166],[121,188,87,91,198,4,204,126,142,149,157,158,170,202,96,185],[200,201,203,206,207,209,222,89,133,192,208,220,223,85,90,107],[122,155,179,205,215,217,221,226,231,232,251,114,115,136,173,175],[180,187,193,213,216,218,211,225,55,230,234,235,240,245,102,111],[113,128,140,154,168,172,210,219,224,50,51,58,241,254,256,257],[68,88,280,116,308,324,125,334,335,129,150,151,169,177,178,182],[191,194,197,9,212,214,36,228,233,236,238,239,244,246,248,250],[252,253,72,73,75,81,92,97,99,100,104,106,110,112,276,277],[279,281,282,284,301,311,313,328,332,340,353,132,358,363,162,189],[1,7,39,45,52,227,53,237,242,243,247,249,255,259,74,76],[77,80,84,98,108,268,269,270,271,272,273,274,283,285,289,290],[291,292,296,117,302,303,304,305,306,307,123,322,326,330,333,337],[342,343,345,346,350,351,352,354,355,360,135,368,369,139,375,381],[382,384,385,386,387,397,402,403,413,160,43]]
def stop_d_3 : List (List Nat) := [[y0B,yg,yu,y0C],[y7,y0Y,y0Z,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[y1x,y2,yg,yu,y5],[yM,y0B,yg,yu,y5],[yM,y2,yg,yu,y0C],[y1y,yg,y0,y9,y5],[yg,y0,y3,y1z,y2U],[y7,y0Y,y0m,y3,y5],[y7,yg,y0Z,y8,y5],[y7,y0B,yg,y3,y0C]]
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 6 [797761602596141]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 8 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[yM,y2,yg,y3,yu,y5],[y2,yg,y0,yu,y10,y5],[y11,y2,yg,y0,yu,y5],[yM,y2,yg,yu,y5],[y2,yg,y0,yu,y2V,y5],[yM,yD,y2,yg,y5],[yM,y7,yg,y3,y9,y5],[y11,y7,yg,y0,y9,y5],[y7,yg,y0,y3,y0Z,y5],[y2,yg,y0,y3,y1z],[yM,y7,yg,y0m,y3,y5],[y1A,y7,yg,y0m,y3,y5],[y1A,y7,yg,y3,y5],[y2W,y7,yg,y0,y3,y5],[y7,yg,y0m,y3,y8,y5],[yM,y7,y0B,yg,y3,y5],[y7,y2,yg,y3,y2X,y5],[yM,y7,y2,yg,y3,y0C],[y7,y2,yg,y10,y8,y5],[y1x,y7,y2,yg,y3,y5],[y1y,y2,yg,y0,y3,y5],[y0n,y2,yg,y3,y8,y5],[y7,y2,y0Y,yg,y3,y5],[y02,y1,y2,y8,y4,yJ],[y1,y7,y8,y4,yJ,yo],[y12,yj,y1,y0,y4,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 92 [0xe150f0300df02d1,0xe10e32d11adad60f,0xf58f1adad313ad30,0x368f058f20f3600d,0x3800df070f0303,0xad0e31313800df33,0xd80f368fbd31ad11,0xf80f600df3350fa,0x32d68f185f68f336,0xdab3a00df1120f01,0xac385f1c00dfb]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 26 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[y1,y7,y0o,y9,y4,y5],[y1,y7,yE,y9,y4,y5],[yt,y1,y2,y0,yE,y4,y5],[yp,y1,y2,yE,y4,y6],[yj,y1,y2,y0,yE,y4,y5],[yk,yj,yh,y1,y0,y4,y6],[yj,y1,y2,y0,y01,y4,y5],[y2,yg,y0,y3,yu,y5],[y2,yg,y0,yu,y5],[yD,y2,yg,y0,y5],[y7,yg,y0,y3,y9,y5],[y2Y,y2,yg,y0,y3,y5],[y7,yg,y0m,y0,y3,y5],[yM,y7,y2,yg,y3,y5],[y7,y2,yg,y0,y3,y10,y5],[y11,y7,y2,yg,y0,y3,y5],[y7,y2,yg,y3,y8,y5],[y0n,y2,yK,y3,y8,y4,y5],[y1,y2,y0,yu,y4,yJ],[y02,y1,y2,y0,y3,y4,yJ],[y1,y7,y0,y3,y4,yJ,yo],[y1,y7,y2,y8,y4,yJ],[yD,y1,y2,y0,y4,yJ,y2Z],[yD,y02,y1,y2,y0,y4,yJ],[yD,y1,y7,y0,y4,yJ,yo],[y1,y7,y8,y4,y5,yo],[yk,y0n,y1,y3,y8,y4,y5],[yk,y1,y7,y8,y4,y6],[yk,y02,y1,y0,y3,y4,y6],[y02,y1,y2,y8,y4,y5],[y30,y1,y2,y0,y3,y4,yy],[y1,y7,y0,y3,y4,yy,y13],[yt,yz,y1,y0,y3,y4,y5],[yY,y1,y2,y0,y4,y5,yo],[yt,yY,y1,y2,y0,y4,y5],[yt,yz,y1,y0,y8,y4,y5],[y0d,y1,y2,y0,y4,y5,yo],[y14,y1,y2,y0,y3,y4,y0p],[yt,y31,y1,y0,y3,y4,y5],[y1,y2,y32,y0,y3,y4,y6],[yR,y15,y1,y2,y3,y4,y6],[ye,y1,y2,y0q,y4,y6],[yR,y1,y2,y0q,y3,y4,y6],[yz,y33,y1,y0,y3,y4,y5],[yk,yz,y1,yO,y3,y4,y5],[y12,y1,y2,y0,y4,y6],[yk,ye,yj,y1,y0,y4,y6],[y34,y1,y2,y0,y3,y4,y6],[yA,y35,y1,y2,y0,y3,y4],[y1B,y1,y0,y3,y4,y5,y13],[yj,yY,y1,y2,y0,y4,y5],[y1,y2,yO,y3,y4,y5,y0D],[y1C,y1,y2,y0,y4,y6],[yj,y0d,y1,y2,y0,y4,y5],[y1,y2,y0,y3,y36,yy],[y16,yj,y1,y0,y3,y4,y6],[yj,y1,y2,y0,y37,y3,y4],[yj,y1,y2,yC,y1D,y3,y4],[y1E,y1,y2,y0,y3,y4,y6],[yj,y1E,y1,y2,y0,y3,y4],[y38,yj,y1,y2,y0,y3,y4],[y39,y1,y0E,y0,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 26) (nx := stop_x_5) (decHints stop_P 420 [0xe10e929131e121e1,0xe4b21b1b13121121,0xbb0e622623bb6262,0xf0b2d17e0363002,0x5e10b370b0b60f5,0x70f0b120f1e10afe,0x7e01e11e00b610df,0x16b116b36b30e06b,0x1bd1e1ee06b000e,0x100306b30e01036e,0xb10b90f80f0b81f,0x32e0110b0e1810df,0xe31910df130e14e0,0x31e032e0f0f0301,0x30301300130e10e,0xdf1b3f11a0f13e01,0x7182f0095f90f910,0x91f1e1a10df1a5f1,0x113170e1ad92f85f,0xad1ad1bd31120f2d,0x6b50f1ad181f1a0f,0xa2f1a1f090f3070,0xf85f10a10df03c3f,0xb30e130e180f6b60,0xf0b1182f14b01f16,0xa1f14b1130e1810d,0x114b4b1185fb1f0b,0x1b33020001fb10df,0x11facb0f2e01b1b2,0x31b0e2ab26b4bab0,0xf33b0f4b1b1b24b3,0xf00b0f0e021b4b11,0x1c0e94b4b99ac011,0x40b0e91c0e91c2e9,0xb84b84b4b85e4b83,0x4bb0f114b41e80e4,0x384b84b882e4b80e,0x60b60b66094b4bac,0xb90b6051e659950b,0x6cb6996cb6623cb0,0xbbbb303d3fcb6d3f,0xc1e64c32621e6200,4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 62 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[y1F,y1,y2,y0,y3,y4,y5,y6],[y1F,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y1G,y6],[y3a,y1,y2,y0,y3,y4,y5],[yB,yh,y2,y0,y9,y4,y5],[yB,yh,y2,y0,y4,y5,y6],[y1,y7,y2,y3,y0o,y4,y5],[y1,y2,y0,y0o,y9,y4,y5],[y1,y2,y0,y0o,y4,y5,y6],[y1,y2,y0,y3,y4,y5,y3b],[yq,y1,y7,y3,y9,y4,y5],[y3c,y1,y2,y0,y3,y4,y5],[y1H,y1,y2,y0,y3,y4,y5,y6],[y1H,y1,y2,y0,y3,y4,y5],[y1,y0u,y0,y3,y9,y4,y5],[y3d,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y1I,y6],[y3e,y1,y2,y0,y3,y4,y5],[yl,y1,y7,y3,y9,y4,y5],[yt,yl,y1,y2,y0,y3,y4,y5],[yl,yj,y1,y2,y0,y3,y4,y5],[y1,y7,y2,yE,y3,y4,y5],[y1,y2,y0,yE,y9,y4,y5],[y1,y2,y0,yE,y3,y4,y5,ym],[yp,y1,y2,yE,y3,y4,y5],[y3f,y1,y2,y0,y3,y4,y5],[y1,y2,y0,yE,y4,y5,y6],[yk,y1,y2,y0,y3,y4,y0F],[y3g,y1,y2,y0,y3,y4,y5,y0F],[yp,y1,y2,y0,y3,y4,y0F],[y1,y2,y3h,y0,y3,y4,y5],[yh,y1,y7,y0,y9,y4,y5],[yh,y1,y2,y0,y4,y5,yo],[yt,yh,y1,y2,y0,y4,y5],[y3i,y1,y2,y0,y3,y4,y5],[yk,yh,y1,y2,y0,y4,y6],[y3j,y1,y2,y0,y3,y4,y5],[yp,yh,y1,y2,y0,y4,y6],[yh,y1,y2,y0,y4,y5,y6,yo],[yj,yh,y1,y2,y0,y4,y5,y6],[yj,yh,y1,y2,y0,y4,y5],[y1,y17,y0,y3,y4,y5,ym],[yk,y1,y17,y0,y3,y4,y5],[y3k,y1,y2,y3,y4,y5],[y3l,y1,y2,y0,y3,y4,y5],[y3m,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y01,y9,y4,y5],[y1,y2,y0,y01,y3,y4,y5,ym],[y3n,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y01,y4,y5,y6],[y3o,y1,y2,y0,y3,y4,y5],[yi,y1,y7,y0,y9,y4,y5],[yi,y1,y2,y0,y4,y5,yo],[yt,yi,y1,y2,y0,y4,y5],[yk,yi,y1,y2,y0,y4,y6],[yp,yi,y1,y2,y0,y4,y6],[yi,yj,y1,y2,y0,y4,y5],[y1,y0G,y0,y3,y9,y4,y5],[y1,y2,y0,y3,y1J,y4,y5],[y1,y0G,y0,y3,y1J,y4,y5],[y0H,y1,y0,y3,y9,y4,y5],[y0H,y1,y0,y3,y3p,y4,y5],[y3q,y1,y2,y0,y3,y4,y5],[y2,yK,y0,y3,yu,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 62) (nx := stop_x_6) (decHints stop_P 1610 [0xe079971e013316e0,0x70722027220e025,0x20226223e020021e,0x17e022077082e038,0x21021e00b994001e,0x1002002022e022e0,0x210070301072001,0x80e2022e020020e,0xe123e1308020283e,0xe14b1120e12d2185,0xd0e121e18224b290,0x122e141313010112,0xe23b49942010012,0xe2422846624b334,0x4010010303422141,0x70030340e233994,0x949223030400e247,0xb0e12d210e013394,0x9031e021e090e10,0x1100110100100920,0xb3b05b990b10010,0x300310221e12110,0x599510010330077,0x121e10e2552e2032,0xe1711220e130e100,79762002775384355,0x941101100110120e,0x1e2423e12049b049,0x2002622660063236,0x4640063234223362,0x1001101001330e24,0x1e12032049941101,0x620df20e10101242,0x4031e021e01221,0xb0b5f1331130042,0x303068fb1313078f,0x121e121e121e1031,0x20e13114b1b1230e,0x24b21b0e14b1150f,0x20101150f0e123e1,0x2400122121214131,0x7b0311704b9b60f4,0x1bb13122e1340730,0xb203302bb2e12113,0x30077030032220f9,0xb233bb99bb011003,0xe29b22332bb9b7bb,0xe242270f46624b43,0xe0202242420f9b1,0xcb030e064e03344,0xe0cb0600cb00220e,0x3077b00200cb67b0,0x1e233bb6331e0326,0x2e025e02233621e6,0x991b4e01e16e0202,0xf120e0200211e01b,9620734024356176,0x44040021121b0301,0x70e07071e071e077,0xb2e00b070600e,0xbcb0b0b60f00b00b,0xcb0b5f00cb0e00,0x90b1e01e15e0cbcb,0xb1cb0100cb1e0cb9,0xb220e0cb066e0c,0xb00a1e0cb0b6600b,0x1cb6bd0e0cb0600c,0xb011001100110100,0x21e12110230bb99b,0xe23bb61e0262629b,0xe622600bb0e220f2,0xe07bd020b7002621,0xb70f070800207071,0x7060772e070077f,0x71ac51ac0e070ac0,0xc1077031e0ac00ac,0xb2e00b0b2e0700a,0xbfcf10b0e10fcf0,0x321311300bfcf100,0x3c20df23220e30e1,0xb1312313131e1232,0x4b17171312113136,0xdf74b232323234b1,0xb1e013315e04bc20,0xb7b2e07b0ab7b997,72356743073564343,0x1211070b00b99710,0xe121e12117120e,0x2411212141312001,0x33407307b0700b4,0x7b10010330077030,0xb7babab6b2337b99,0x666b26b4e23329b9,0x2002240e242281f4,0x3310ab1e03344290,0xe071e00b9971e01,0xf1211006b0ab0277,0x2021e00b200620d,0xac04002112403010,0x71e07072e077440,0xe00b070600e70e07,0xf78f0b00b00b00b3,0x88f0b5f0088f0b78,0x62e0ab088f88f00,0xb86600b00b220e08,0x80e0806008081e00,0xe23461e02abab686,0x8002621e62626043,9130825718727152,0x23e07060772e07,0x131227033e030e01,0x27e079977200273,0x2731312270303020,0x20027e079977200,0x27313122703030e,0x303012e07997720,0x5b20024e1023e05b,0x3030e012e05b990b,0xb20024e1023e05b0,0x10039e05b990b005,0xe20df990b1e0133,0x22e20df03020023e,0xf503fe0e20df223b,0x5990b0056e10080,128942934814]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[y2,yK,y0,yu,y4,y5],[yD,y2,yK,y0,y4,y5],[y7,yK,y0,y3,y9,y4,y5],[y7,y2,yg,y0,y3,y5],[y7,y2,yK,y3,y8,y4,y5],[yI,y2,y0,y3,yu,y4,y5],[yI,y2,y0,yu,y4,y5],[yI,yD,y2,y0,y4,y5],[yI,y7,y0,y3,y9,y4,y5],[yI,y7,y2,y3,y8,y4,y5],[yI,y2,y0,y3,y9,y4,y5],[yI,y2,y0,y3,y4,y5,y6],[y1,y7,y2,y0,y3,y4,yJ],[yD,y1,y7,y0,y9,y4,y5],[yD,y1,y7,y2,y8,y4,y5],[yD,y1,y7,y2,y0,y4,yJ],[yQ,y1,y7,y3,y9,y4,y5],[ye,y1,y7,y0,y9,y4,y5],[y1,y7,y0,y3,y4,y5,yo],[yt,y1,y7,y0,y3,y4,y5],[y1,y7,y3,y8,y4,y5,ym],[yk,y1,y7,y3,y8,y4,y5],[yk,y1,y7,y0,y3,y4,y6],[yY,y1,y7,y2,y3,y4,y5],[y0n,y1,y7,y2,y3,y8,y4,y5],[y0n,y1,y2,y3,y8,y4,y5],[y1,y7,y2,y8,y4,y5,y6],[yZ,y1,y7,y2,y8,y4,y5],[yA,y1,y7,y2,y3,y8,y4,y5],[y1,y7,y2,y0,y3,y4,yy],[y02,y1,y2,y0,y3,y4,y5,y6],[y02,y1,y2,y0,y3,y4,y5],[y1,y3r,y2,y0,y3,y4,y5],[y1,y7,y2,y1K,y3,y4,y5],[y1L,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y3s,y4,y5],[y1M,y1,y2,y0,y3,y4,y6],[y1,y2,y0,y3,y4,y5,y3t],[y1,yF,y2,y0,y3,y4,yo],[yt,y1,y2,y0,y3,y4,ym],[yt,y1,y2,y0,y3,y8,y4,y5],[yA,y1,y2,y0,y3,y9,y4,y5],[yY,y1,y2,y0,y9,y4,y5],[yz,y1,y0,y9,y8,y4,y5],[yX,y1,y2,y9,y8,y4,y5],[y1,y2,y0,y8,y4,y5,yo],[yt,y1,y2,y0,y9,y8,y4,y5],[yt,y1,y2,y0,y8,y4,y5],[yA,y1,y2,y0,y9,y8,y4,y5],[y0d,y1,y2,y0,y9,y4,y5],[ye,y1,y2,y0,y4,y5,yo],[yt,ye,y1,y2,y0,y4,y5],[yt,y1,y2,y0,y3,y0l,y4,y5],[y1L,y1,y2,y0,y3,y9,y4,y5],[y1,y2,y0,y3,y9,y4,y5,y0p],[y1,y2,y0,y3,y9,y4,y0p],[y1,y2,y0,y3u,y3,y9,y4],[y1,y2,y0,y3,y4,y5,y0p],[y1,y2,y0,y3,y4,y0p],[y1,y2,y0,y9,y0r,y4,y5],[y3v,y1,y2,y0,y3,y4,y5],[y1,y2,yC,y0,y3,y4,yo],[y1N,y1,y0,y3,y9,y4,y5],[y1,y2,y0,y0I,y9,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 62) (nx := stop_x_6) (decHints stop_P 1682 [0x56e16e090f510fe0,0x4e06b7e05990b1e0,0x6bab9ab0e16b11,0xe16e0f0f50bfe06b,0x206bab0e018e052,0xdf0b100a0f94e09,0x990090e10b0e1f2,0x1e0100b3f0e0eb5e,0xe0f0f6b1e090f80f,0xe0a0f3e012e0b2f7,0xa5f82f0b195f1e16,0x5e00e191f111e00b,0x14b5192f16bab4e1,0x4b1120e1f20df0b1,0x554b4b1e191f51e1,0x2920026e16e025e0,0xfe05ee05990b1e05,0xe05990b1e056e106,0xe12110e027e0203f,0x22e1ce020023230,0x9030230e01002be,0x20e120e1130df210,0x1233e121e1009200,0xe1130df214b1512,0x5e02524b0e14b113,0x1005b03030e01002,0xe05b990b5b20024e,0x23131202522ae023,0xe030959551e03005,9535114625156784,0xb01b01b02300e3f2,0x20c3f020030a2f07,0x21e01b221b2201f2,0xb1e029200111c120,0x903010020e02006,0x12120020e1211e09,0xe12201f4b21e11c,0x1b121e120e12116b,0x14b11314b14b11b1,0x1f2202e3f020021b,0xe02006b2e01b0e20,0xb1f01b01b021e020,0x121b011f0030b0f0,0x120e1211c20e121e,0xe9211913131e121e,0x292111c121c12110,0x99219131e121e12,0xc940e090e090093e,0x90e09933901e91c1,0xe00b009330b000b0,0x3f0b90090e090094,0x1e4b81e4b00b3e9f,0x4b4b114b4b1184b8,0x384b884b4b1c4b1c,0x30e198f0b2e184b3,0x1c2f1e151e14b0e1,0x54b4bc1f4b0b1e15,0x50e060053e0a7e05,0x50e6c1f0b6a8f0e0,0x8f22e120e120050b,0x1b8f2e1211222e1b,0x1324b14b11630df2,0xe12d2f283292f0e,0x2882881e12322123,0x811c2f8313122d2f,0xb224b81e4b24b282,0xb22c5f82e4b84b84,0x84b4b1c44bc1f1e4,0xb224b2284b1184b8,0x1b1e24b4b2e298f4,0xb4b4b331b1b24b33,0x6ab388f3f2121821,0x26331b0e2ab2236b,0xb61e1b2322e3f263,0xe2f2263325e0df67,0x4a8f0020e021b226,0x4e013312e043e080,0xe054e020a2f05995,0x600e58c5f852e040,0x3312e025e050e055,0xb223e01b991b4e01,0x1b2e234b3001b221,0xb1b1b2324b324b33,0x114b4b224b3324b4,0x3300770300321b,0x227b2337b997b011,0xe120101223323b77,0x4241121101010100,0x63263020e0230499,0x62622662263e2334,0x12027ae020042233,0x1e030979772e0313,0x70903d707061e07,0x1000b0e070b70e67,0x7070074e00b070b1,0x3000b070b770b800,90279933401170177,0xdf20011001244011,0xdf11211222e1930,0x2121930df130e163,0xe131c1821d5fe1f,0xf414240e2440e244,0x4212111c122124f2,0xb41240b22330b2e2,0x4b1c94b0e4e1f240,0xc1662e48660e41c9,0xb43b44010012e411,0x5f1c4951132400e0,0xf3f94b04f04f78fd,0xb8804f3bf2f3b94b,0x5f3f150e04f3b0b0,0x212110b21e100124,0xb03f21b30df131e1,0x4995e41c0e403f40,0xb4411660e43b664,0xb40b10b0b132110b,0xbcb0b0bcb0b3b2e0,0x9cbcb0b0bcb0b990,0xb40b01770110d1f,0xe20b223232201014,0x43230e240b0e3630,0x40b40b40b4242622,0x3030e020025e046,0xb425e0243230e24,0x22030323237b2499,0x23223b70703b63b6,0x43b0101232330303,0x32320e397b97b47b,0xe2323c30df23226e,0xb64c646322322330,0x23c30df21e3e5f67,0x7b23232323323223,0xe02010043e047b4,0xe049944e044e1404,0x990b4e01e15e0441,0xe01005b6e00b05b,0xb5b0b5b0e1005b,0xe060404091e042e,0x30100443340e6404,0x2290e2990e20e329,0x14110e9200112933,90882612347801614,990789648]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[y1,y2,y0,y3,y3w,y4,y5],[yp,y1,y2,y0,y3,y4,yo],[y1,y0J,y0,y3,y9,y4,y5],[y1,y2,y0,y3,y1O,y4,y5],[y1,y2,y3x,y0,y3,y4,y5],[yt,y1,y2,y0,y3,y4,y6],[y1,y2,y0,y3,y1P,y4,yo],[yt,y1,y2,y0,y3,y4,yo],[yj,y1,y0,y3,y4,y5,yo],[yt,y1,y2,y0,y3y,y3,y4,y5],[y15,y1,y2,y0,y3,y4,y6],[y1Q,y1,y2,y0,y3,y8,y4,y5],[y1Q,y1,y2,y0,y3,y4,y5],[y1,yF,y2,y0,y8,y4,y6],[y1,y2,y3z,y0,y3,y4,y5],[y1,yF,y2,y0,y3,y4,yy],[ye,y1,yF,y2,y0,y4,y6],[y3A,y1,y2,y0,y3,y4,y6],[yj,y1,yF,y2,y0,y3,y4],[yR,y1,yF,y2,y0,y3,y4,y6],[yY,y1,y2,y0,y3,y4,y5,ym],[yz,y1,y0,y3,y4,y5,ym],[yA,y1,y2,y0,y3,y4,ym],[y3B,y1,y2,y0,y3,y4,y5],[y0d,y1,y2,y0,y3,y4,y5,ym],[y1,y2,y0,y3,y4,yy,ym],[yj,y1,y0,y3,y4,y5,ym],[ye,y1,y2,y0q,y3,y4,y5],[y1,y2,y0q,y0,y3,y4,y6],[y1,y2,y0,y3,y1R,y8,y4,y5],[y1,y2,y0,y3,y1R,y4,y5],[yk,yz,y1,y0,y3,y8,y4,y5],[yk,yz,y1,y0,y3,y4,y5],[yk,y1,y2,y0,y8,y4,y6],[y12,y1,y2,y0,y3,y4,y5],[yk,y1,y2,y0,y3,y4,yy],[yk,ye,y1,y2,y0,y4,y6],[yk,y0s,y1,y2,y0,y3,y4,y6],[yk,yj,y1,y0,y3,y4,y6],[yk,yR,y1,y2,y0,y3,y4,y6],[y1,y2,y0,y0K,y8,y4,y5],[ye,y1,y2,y0,y0K,y4,y5],[yp,y1,y2,y0,y3,y0K,y4],[y1,y3C,y2,y0,y3,y4,y5],[yA,y03,y1,y2,y0,y3,y4],[y1B,y1,y2,y0,y3,y4,y5],[y03,y1,y2,y0,y3,y4,yy],[y1,y2,y0,y3,y4,y5,y3D],[yY,y1,y2,y0,y4,y5,y6],[y1,y2,y0,y3,y8,y4,y5,y0D],[yA,yz,y1,y2,y0,y3,y4,y5],[yz,y1,y2,y0,y3,y4,y5,y0D],[y1,y2,y0,y3,y4,y5,y0D],[y1C,y1,y2,y0,y3,y4,y5],[y1,y2,yC,y0,y8,y4,y6],[yA,y1,y2,y0,y3,y4,y6],[yj,y1,y2,y0,y8,y4,y5],[y1,y2,y0L,y8,y4,y5,y6],[yR,y1,y2,y8,y4,y5,y6],[y1,y2,y0,y1S,y8,y4,y6],[yA,y1,y2,y0,y8,y4,y5,y6],[yA,y1,y2,y0,y8,y4,y6],[y1,y2,y0,y8,y4,y5,y6],[yA,y1,y2,y0,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 62) (nx := stop_x_6) (decHints stop_P 1588 [0xe10100e15b0101,0x990e0b01015b1101,0xe62e00b3220b05b,0x4646996466242364,0x25e00e433640e6,0x131227033e030e01,0x7e07997720010273,0x3131227030302002,0x29e0799772002027,0xe0133140302034e0,0x4224221e04990b1,0xe00b340b000b3660,0xb40b40b0b40b0b0,0x71e040b440b440e,0xb77600b47070e090,0xb66003d7070e070,0xb70b0b70b0b0e07,0x990070b770b470b7,0x74477441e70e01e7,0xf00b130b77b77007,0x5f65636631e00bc8,0x506f652e6006566f,4786174518431749,0x5023059950110011,0x3e68668850e151e1,0x860b0e64b4b86868,0xb10150101000e86,0x100101101150e102,0x5100b3220b05990b,0x331e65ab3ab30b0b,0x6fb651b1b6360b36,0x60b60b660050e67b,0xfb653e659950b60b,0xfb008803660050e6,0x886688fb8000e8,0x7061e072e0720788,0x80f5f70b70e600b,0xb318037007806f06,0x7704b70e03e1f314,0x4b111e7002300770,0xe03b801177474b33,0xe85883b800230880,0x773003444b334b4,0x77997011004b3237,0x3f03ab00ac1e73b,0x5ab3ab37b7bacac3,0xb3b557b03b07b3b5,0xb7b7b43433636007,0xe0637b0021b7b1b3,0x72e070e07077110,0x70e070773b0773b8,0xb0e10b0010b01100,0xb3e150b0b3c50b50,0x60b0b13f50b50e10,0x2366300661e0651e,0xf65613f0b0e63256,72347938306675988,72253173980520795,0x5b83b3b810105b11,0x1801134073b05b99,0x1e8f0e0711411d8f,0x6885b115b005b5b0,0xb681e6226638684e,0x80e6868664bc1f64,72075190123126966,0xb10010110011210b,0x1000b0b70b0cb990,0xbcb190e1cb1e1cb1,0x3abab30b0b16f3b0,0xe3f0b633c66331e6,0x667b63cb1b1b6366,0x7b0e6cb1e6cb6622,0x3f5e616f0b600cb6,0xb60b6622663cb61,0xb1e6cb6650bcb0b6,0x80e083cb623f0e6c,0x8866007b77b887b8,0xf001e823f1e8bd00,0x49b880608314f026,0x141667781c4b4b0e,0xe43210010662e4,0x90e478b749b0e404,0x1663b0e400440449,0x42e61e0443266441,0x3440046334e6466,76564698483427331,0x8f8850e802308998,0x31e844331e81e08f,0x330e03b7736f0300,0x6322fb0599510010,0x6558856563b3b550,0x63363b53abab3556,0x550b0b51b1b53443,0x39b25500553b07b0,0xb00e29b70700300e,0x97b97b2020230309,0xe281e0f30df2e233,0xe1f6624b2429b9b1,0xdf9b29b0e29b09f,0x700317b3b91833f3,0x7746f857b217001,0x307703037b7b137,0x40883030667b3b2,0x11010017797b97b9,0x99bb00e100101100,0x1125e120022330bb,0xe624b0e64e2f1f52,0x626223346f1f2620,0xbbbb0243021e0242,0xbb2284bb0e200233,0x8811c442bb223342,0x4b0e809f632281e1,0xe8660e83b3b6864b,0x61e4664b4b0e49b3,0xf4b2e244111e40e2,0x40e240e240e2040d,0x40e233442e248488,0x2524241e2846624b,0x66525130e0243344,0x2842841e23442522,0x624b41e242424242,0x2421410e242281c6,0xe344010010202,0x9bb0110033007703,0x2332bb88bb233bb9,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[y3E,y1,y2,y0,y3,y4,y5],[yA,y1,y2,y1T,y0,y3,y4,y5],[y1,y2,y1T,y0,y3,y4,y5],[yA,y1,y2,y0,y3,y0I,y4,y5],[y0d,y1,y2,y0,y4,y5,y6],[y14,y1,y2,y0,y3,y4,y5,yy],[y1,y2,yC,y0,y3,y4,yy],[y1,y3F,y2,y0,y3,y4,yy],[y1,y2,y0,y3,y4,yy,y13],[y3G,y1,y2,y0,y3,y4,yy],[y14,y1,y2,y0,y3,y4,yy],[ye,y1,y2,yC,y0,y4,y6],[yp,ye,y1,y2,y0,y4,y6],[ye,yj,y1,y2,y0,y4,y5,y6],[ye,yj,y1,y2,y0,y4,y5],[y16,y1,y2,y0,y3,y4,y6],[y1,y2,y0,y0r,y3H,y4,y5],[y3I,y1,y2,y0,y0r,y4,y5],[yj,y1,y2,yC,y0,y3,y4,y6],[yj,y1,y2,yC,y0,y3,y4],[y1,y2,y0,y3,y3J,y4,y5],[y1,y1U,y2,y0,y3,y4,y6],[y1,y2,y0,y0I,y4,y5,y6],[yp,yj,y1,y2,y0,y3,y4,y6],[yp,yj,y1,y2,y0,y3,y4],[yp,yR,y1,y2,y3,y4,y6],[y1,y0J,y0,y3,y1O,y4,y5],[y0s,y1,y2,y0,y3,y4,y5,yo],[yj,y0s,y1,y2,y0,y3,y4,y5],[yR,yj,y1,y2,y0,y3,y4,y5],[yj,y1,y2,y0,y1D,y3,y4,y5],[y1,y2,y0L,y3,y4,y5,y18],[y3K,y2,y0,y3,y4,y5,y6],[y1,y2,y0,y3,y3L,y5,y6],[y1,y0E,y0,y3,y4,y5,y6],[y1,y2,y0E,y0,y3,y4,y5],[y1,y0E,y0,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 62) (nx := stop_x_6) (decHints stop_P 903 [0x97022003300e3003,0x3b7223372073b079,0x70303838073b0e27,0x7011003303b7991e,0xe234012770230799,0x6b26b0e26b2006b3,0xf9b0e29b56f03f66,0x77b7b0632533140d,0x622e60e2ab3ab33b,0xb1b623223c26321e,0xb300362326223351,0x60b36331e64cab3a,0xe67b6fb64c1b1b63,0xab37b7bacac004c0,0x67b7b240dfe2fab3,0x630e60e7bfb7b67b,0x61b7b1b0e7b43433,0x31e6236ab6bab636,0x366e3f0b633c6632,0x7b666fcb60e1b662,0xb67b0e6cb1e6cb66,0x3367b7b3abab300c,0xb66fb1b1bfb34436,0xb66fbfb7b67b6fbf,0x29240e23c62e2fbf,0x26334621e620e60e,0x5e23bb620e6f1f26,0x3f6202621e6292bb,0xb883bfb56ffb9542,0xb6322fb11443b0ef,0xb66fb3b3b63b6fbf,0x20e04c03060e0fb3,0xf0e04c06004c3e02,0x45e04c0b4c0e624,0x44e1404040e010,0xdf181045e04990e4,0xf0808998001e1340,0xe11e040083e0340d,0x4fb424f62020e80,0x3e063334f002019f,0xe64c0e060042e04c,0x30274203030e4c0,0x40499491e2430302,0x4c03061e04c0e05,0xc0b4c0e60060fb0e,0x6442284664422004,72075461653697558,0x1df664fb244f2244,0x33644c0e61e06620,0xb0e4c1e6464c6606,0xe26243e23442427,0x30e020023e042424,9050291485962288,0x32e03043e0799772,0xfb3b07100380073,0x29f034f831378353,0x254f20e42480e242,0x4166131341e25242,0xe23131410e242281,0x339490e492932340,0x8141661419b0e49b,0x454f4414141661e4,0xb9490e40e9bb9bb4,0xe842232340e2bbb,0x23423231e2422947,0x2320e39490e49293,0x3223233233720303,4559714372909463,0x230e2700b7079971,0x23540df23226e323,0x7979973223233223,0x3540df21e39401df,0x323232332230e232,7826]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 229 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[y3M,y1,y2,y0,y3,y4,y5],[y0g,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y3N],[yf,y1,y2,y0,y3,y9,y4,y5],[yf,y1,y2,y0,y3,y4,y5,y6],[y1,y2,y0,y0N,y3,y4,y5],[y1,y2,y0,y3,y1t,y4,y5],[y1,y2,y0,y3,y4,y5,y1G],[yl,yB,y2,y0,y3,y4,y5],[yB,yh,y2,y0,y3,y4,y5],[yB,y1,y2,y0,y3,y9,y4,y5],[yB,y1,y2,y0,y3,y4,y5,y6],[yl,yq,y2,y0,y3,y4,y5],[y0Q,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y0o,y4,y5],[y1,y2,y0,y3,y4,y5,y3O],[yq,y1,y7,y2,y3,y4,y5],[yq,y1,y2,y0,y3,y9,y4,y5],[yq,y1,y2,y0,y3,y4,y5,y6],[y1,y2,y0u,y0,y3,y4,y5],[y1,y2,y0,y3,y0T,y4,y5],[y1,y2,y0,y3,y4,y5,y1I],[y3P,y1,y2,y0,y3,y4,y5],[yl,y1,y7,y2,y3,y4,y5],[yl,y1,y2,y0,y3,y9,y4,y5],[yl,y1,y2,y0,y3,y4,y5,ym],[yl,y1,y2,y0,y3,y4,y5,y6],[y3Q,y1,y2,y0,y3,y4,y5],[y1,y2,y0,yE,y3,y4,y5],[y3R,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y0F],[yh,y1,y7,y2,y0,y3,y4,y5],[yh,y1,y2,y0,y9,y4,y5],[yh,y1,y2,y0,y3,y4,y5,ym],[yk,yh,y1,y2,y0,y3,y4,y5],[yp,yh,y1,y2,y0,y3,y4,y5],[yh,y1,y2,y0,y4,y5,y6],[y1,y2,y17,y0,y3,y4,y5],[y1,y2,y0,y01,y3,y4,y5],[y1,y2,y3S,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y3T],[yi,y1,y7,y2,y0,y3,y4,y5],[yi,y1,y2,y0,y3,y9,y4,y5],[yi,y1,y2,y0,y9,y4,y5],[yi,y1,y2,y0,y3,y4,y5,ym],[yk,yi,y1,y2,y0,y3,y4,y5],[yp,yi,y1,y2,y0,y3,y4,y5],[yi,y1,y2,y0,y3,y4,y5,y6],[yi,y1,y2,y0,y4,y5,y6],[yZ,yi,y1,y2,y0,y4,y5],[y1,y2,y0G,y0,y3,y4,y5],[y1,y0G,y0,y3,y4,y5],[y0H,y1,y2,y0,y3,y4,y5],[y0H,y1,y0,y3,y4,y5],[y1,y2,y0,y3U,y3,y4,y5],[y3V,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y3W,y4,y5],[y1V,y1,y2,y0,y3,y9,y4,y5],[y1W,y1,y2,y0,y3,y9,y4,y5],[y7,y2,yK,y0,y3,y4,y5],[yI,y1,y2,y0,y3,y4,y5],[yI,y7,y2,y0,y3,y4,y5],[yI,y2,y0,y3,y4,y5],[y1,y7,y2,y0,y3,yu,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 229) (nx := stop_x_7) (decHints stop_P 4468 [0x8b21e012e00c0e0,0xe050e01b0e02b21e,0x1e026e106fe0203f,4818064614892323,0xe120e120e12e01e1,0x13e011210020e120,72341337026859265,0xe01010101010013e,0x3202323011026e11,0x11afe076fde09900,0x11e076f2123b1212,0xe076f272001021e0,0x1b1e076f3e0208b4,0xe020e01017e076f0,0x2be0701b06b0b020,0x4e100703030e0100,0x26e070b70b72002,0x45e086f01b020202,0xe023e050f2d1e08b,0x86f231312023b228,0x86f786f86f1e0300,77121953285931783,0x20e022e025e1211,0x3237e01b0e039f0e,0x25e08b5e0200fe02,0x3e12e0101e110fe0,0xe022e02323022e02,0x11afe096f0bfe020,0x7b212e012e096f6e,0x2e021e060f0096f2,0xe096f1e096f0020f,0x11000c01010e01b2,0x22e1211e0100e100,4505665507754465,89510146435190801,0x6e11e01010101010,0x32023230011002,0xe0238b2003049f5b,9886821458733856,0x203223e059f03023,0xf232230e01232310,0x70f201010032059,0x9f131311e0808023,0xd202323013023135,72389670700319291,0x221e0221e020e02,0xe070f2017e02020e,0x3030e010022e0220,0xb70b720024e10070,0x202020202025e070,0x1e0220a0e060f1e0,0x200200bd2025e022,0x8231312028228e02,0xe130787881e0300,0xdfe1508fe129e1a,0x1e92323232322e12,0xe08b0e010e01be0,0x5fe05b0e01b0e02,0xe05b6e1be01ae05b,0x31235e15e05b2521,0xf131230123012312,0x121181f11313e40d,0x301db20123180f21,0x1311311818181412,0x313e40df12301231,0x232235230e131312,0xdf2231b22322390f,0x5450223f0f203e40,0x2052020201011e04,0xe022002202002050,0x3e05090203b01010,0x21251212159003b5,0x22a511001120105,0xf0f522025052922e,0x9591b95909905922,0x3e0a010e0100e11b,0xfe055e181f112e01,0xa0f5e0504fe0503,0xe0110115e05292ae,0x71e12b21180f2110,0x5b11b1b3f0b1e1db,0x20100e10110013b0,0xb131301010a0f101,0x5b5b21e021225e15,0x2802203b3b05b99,0x1b22b0e290f0e20e,0x21f0f42121025052,0x50e2022095fb2f21,0x223b03b0660e0303,0xe231315102a0225,0x339590e50e03035,0x1010011001101001,0x1e0101069f101010,0x82f10110011000e1,0x9b0011069f10110,0xf0e120e1a0e13e01,77037150833533349,0x1069f6e1009b0e10,0x109b700280827201,0x1001fe12100e10ee,0x2e126e1001fe100e,0x20e1212323232312,0x9b4b5f0120e100e1,0xa6f1010101011e04,0x1100110100101010,4521260802380000,0xa6f8e10011001001,0x52a2e13e0100e100,0x219b0291f9b0a6f2,0x19b05a6f5092f2e1,9624167467850351,0x232323232e0239b2,0x1e00e19b2231b223,0x9b0302303030101,0x50df04030201012e,0x23139b131311e02,0x5400320232300130,0x50df1e14e0100100,0xce0a5e01e179f113,0x1f5e079f04fe079f,78215382910021130,0x2b2100db01182f11,0x1221e1221121f211,0x1000e1021012120e,0x1010a1f10120101e,0x1e021225e1413130,0xb010010a2f402e42,0x101717d1815c3e09,0x9b2e02011014e010,0x7d016e07d0e0100,0xe0111e010e07d13e,0x220e07d407d00341,0x64f0e22b220e0280,0x2291f9b20421b22,0x29b141223141223a,90124916008820738,0xa022422c3f040660,0x30340e231314102,0x13e08b7e0333e40e,0xe0a21e08b1e010e0,0x5b07fe05b0e01b0,0x13e05b2e024e01ae,0x5e01b21b21e05b6e,0x23121121121c0f11,0xb131231313012301,0x301121101f113132,0x1231b1f2131f2012,0x12239b1b0f12b11b,0x123123132b123132,0x32b200e12323311f,0x3d3f22302231b22,0x1b9b223c2f232323,0xe100e10100e11b2b,0x20e120e12101e102,0x2ce100e1210120e1,0xe121122e120dfe1,0x21e01e923232323,0x20a0202b2020202,0x9b020e0220022020,0xf00a02b01b0202b0,0x8da8f008b7b0e0c1,0x2a02b21b22b9b1e2,0xe219b2219b0c5f9b,0xb220227b201b21b0,0xb7b02b7b1ba2e0a7,0x1e21b1b2b7b1b1b2,0x1e02035e0df021e0,0xe101f1211e0b6f02,0x2006b4e01b292001,0xdf20011e02024e0,0x12e01b01b02300d5,9308594527740128,0xf210020b0021f2b2,0xb21b2b20e012b2b1,0x70f0bc0e022b02b1,9555563501326352,0x1e2f2e02b0202b2,0x701b2b00e2f50df1,0xb2122b121211e02b,0x1f7071b1b0b01202,0x802b1b00e1f0bd,98147841532801116,0x38b05c4e05c775c0,0x3e05c081e0a2e020,0x105c5c3e05c0e09b,0x203d1f05c1e0130,0xd5f0b4e05c1b05c0,0xe020e06b0e0231e0,0x300d50df0b001010,0xb000b00cb01b02,0xb50b001e11e030f,0x1e0a3e0c1f00b0cb,0x1e0cb0e0100cb00b,0xf21e100f2f00bcb1,0x21106b011231e103,0xbb11b131210e0110,0xe111f12101101231,0x2c5f9b20bb292001,0x1023e12021011502,0xb0a2b0e2e5f9b201,0xb2b222b2c2f22022,0xd0a4e02a002b1b21,0x1e0a0202b202020b,0xb01b09b020e02002,0xd1fc8f00f2f00a02,0xb21b22b9b06ff5f0,0x29b29b0e5f9b2a02,0x1b2b1b2b02ba1ba0,0xab002ab0200200e2,0xb0ab06bab0101002,0xe21e06b020c6f26,0x70ab6b06b0b01010,0x16b1014f013f0070,0xe011d8f26b22ab0c,0x1babc6f72ab6bab1,0xf6b6bab006bab1b7,0x212c6f1ab12100e8,0xb06bab7ab0120c6f,0x1122e10c6f700ab6,0x2313130123012312,81913483950993713,0xf14123123f2116f2,0x12312239b126f189,0xe13131231389f132,0x31b22389f2232300,0x3232303f8f223022,0xe1489f49b22336f2,0xe106e128e100e104,0x20e12101206fe100,0x121100e1210120e1,0xe9232323231e125e,0xf20ab0ab02021e01,0x2ab0200206b020d6,0xb09b020e02ab00,0x6bab3e0d6f07b0ab,0xf9bab22ab09f0b00,0x6b09b20d6f29b2d6,0xbab6bab221ab2ab1,0xab1e06b0ab6b6b06,0xd6f6b07b7b06bab2,0x1e21b6b6bab1bab,0x1e14e02036b0ab1e,0xb292001350df12,0x20e020e02006b4e,0x1b02300e6f20011e,0x6f20e012e0560df0,0xbab0220021121e04,0x5e012216b0ab26b0,0xb21b26b0bab223,0x302232002b22020b,0x232030220b26b0b0,0x243131212140b33,0x41b1b0b024042720,0x6b0b002b2b200b40,81612504468318978,0xb21f2a8b6b0b21e,0x1012e020b033f0b2,0x33f2bc0020021f20,0xdf10146f2e0bc020,0x33f70733f00e2760,0x3f21233f121211e0,0xf1f7070b70b01203,0xc008033f70056f0b,6798216473427722,0x2036b0ab4e08778,0x80e083e080e082e,0x1f041e013010883e,0xab4e081b0800203f,0xb001014e0231e06b,0xf6f01b02300e6f0,0xe11e014f00b000b0,0xb3e00b50bf6f001,0xf6f0e0100f6f0e0,0xe10066f00bf6f11e,0x101001231e16bab1,0x60df11b131210e01,0x92001e1011012319,0x21002029b0960df2,0xe224f9b2011023e1,0xb21b2001e2026b01,0xe06b0ab26b6bab06,0x2b226b6bab2233,0x406b6b0302236b22,0xe241e280400b0b20,0xe022303424231310,0xa2b2331b41b0e40,0xf2264f236f22026b,0x6b6b0007f6b26b64,0xe0aa6b6b22e06b02,0x1e0a02007f202021,0x408020a0020064f2,0xf1f40066f00a080,0xa007f24207f419f8,0xfa4a02424024f9b2,0x1e030e00e21e4007,0xe2322e3023e6f203,0x32323303ab0223a0,0xe03ab006bab3ab23,0x32e06b0302303033,0x232b21e02b01b020,0xf08fe0a1b0023023,0x34f0e050e02be041,0xe041f0e050e020e0,0x20e044f0e010e028,0x215e041f0e01b0e0,0x721e041f2123b121,0x1f2020202029e082,0x1df05022e0a0204,0x51e21e041f050202,0x252052041f25241f,0xe01ce055002a041f,0x1b0e020e08b0e010,0x18e05b07fe05b0e0,0xe020e029f0e010e0,0x5b6e15e05b0e050,0xdf0101ae05b2521e,0x1011e05b05020401,0x1e0a02099f202020,0x2099f21299f12121,0x55002a099f25201,9851774543339822,0x1012e05030230303,0x5090302052002300,0x2313513212314e0,0x3522323232300130,0x2300112300231b22,0x11e0110990032023,0xe120e12e01e1001,77141744630763026,0x102101010110113e,0x101010101012e010,4785237294911968,0x32e099003202323,9851774545437443,0x30202032e0a03023,0xe08040230044f200,0x2231323132332331,0x31e02302323d60df,0x3003200d60df2322,0xa200d60df2231b22,0xe034f3e0540e023,0xf71e02020102029f,0x1b0501df0b1e044,0x30e023e025e017f,0x23b31312217f03,0x17e017f9917f17f2,0x221e02200202020,0xe023e026e02020e,0x43f31312243f0303,0x43f5543f43f2002,0xf601df1e01000c7e,0xe0801df6b1e0701d,0x1df3e01be050e050,0x6e0a01df507fe090,0xb1e055e1b01df11,0xe010e0102fe0599,0xfe020e020e020e02,0x20e020e010e0101,0x26e108fe020e020e,0x5ce0a8e023231e0,0x21e0b9fa9f1e01ae,0x17e050e050e0c9f,0x5e1e9f11ae0d9f3e,0x201019e052921e05,0x2e027f02027f2020,0xe05b05020f9f0101,0x27f21227f121211,9199624512675858,0xa9f00601df1e055,0x2053f24e011e058e,0xb0b1e012e0501b02,0xb0b113e0db0b3e0d,0xb0052e1db0b3e1d,8450404175971737]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[y1,y7,y2,y0,yu,y4,y5],[yD,y1,y7,y2,y0,y3,y4,y5],[yD,y1,y7,y2,y0,y4,y5],[yD,y1,y2,y0,y4,y5],[y1,y2,y0,y3,y4,y5,y3X],[y1,y7,y2,y0,y3,y9,y4,y5],[y1,y7,y0,y3,y9,y4,y5],[y1,y7,y0,y3,y4,y5,ym],[yk,y1,y7,y0,y3,y4,y5],[y1,y7,y2,y0,y3,y8,y4,y5],[y1,y7,y2,y3,y8,y4,y5],[yQ,y1,y7,y2,y3,y4,y5],[ye,y1,y7,y2,y0,y3,y4,y5],[y1,y7,y2,y0,y3,y4,y5,y6],[yZ,y1,y7,y2,y0,y3,y4,y5],[y1i,y1,y2,y0,y3,y4,y5],[y1,y2,y0,ya,y3,y9,y4,y5],[y1,y2,y0,y3,y0l,y4,y5],[yP,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y3Y],[y1M,y1,y2,y0,y3,y4,y5],[y1,y2,y0,ya,y3,y4,y5,y6],[y1u,y1,y2,y0,y3,y4,y5],[y3Z,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y40],[y1X,y1,y2,y0,y3,y9,y4,y5],[y1X,y1,y2,y0,y3,y4,y5],[y41,y1,y2,y0,y3,y9,y4,y5],[y1,yF,y2,y0,y3,y9,y4,y5],[y1,y2,y0,y3,y9,y4,y5,ym],[yk,y1,y2,y0,y3,y9,y4,y5],[y03,y1,y2,y0,y3,y9,y4,y5],[y1,y2,y0,y3,y9,y8,y4,y5],[y1,y2,y0,y9,y8,y4,y5],[yQ,y1,y2,y0,y3,y9,y4,y5],[ye,y1,y2,y0,y9,y4,y5],[y1,y2,y42,y0,y3,y9,y4,y5],[y1,y2,y0,y3,y9,y0l,y4,y5],[yX,y1,y2,y0,y3,y9,y4,y5],[yX,y1,y2,y0,y3,y4,y5],[y1,y2,yC,y0,y3,y9,y4,y5],[y1,y2,y0,y3,y9,y4,y5,y0M],[yp,y1,y2,y0,y3,y9,y4,y5],[y1Y,y1,y2,y0,y3,y9,y4,y5],[y1,y2,y0,y3,y9,y4,y5,y6],[y0t,y1,y2,y0,y3,y9,y4,y5],[y1,y2,y0,y3,y1P,y9,y4,y5],[y1,y2,y0,y3,y9,y4,y5,yo],[y1,y2,y0,y3,y4,y5,yo],[yt,y1,y2,y0,y3,y9,y4,y5],[yt,y1,y2,y0,y3,y4,y5],[y43,y1,y2,y0,y3,y9,y4,y5],[y15,y1,y2,y0,y3,y4,y5],[y1,yF,y2,y0,y3,y4,ym],[y1,yF,y2,y0,y3,y8,y4,y5],[ye,y1,yF,y2,y0,y3,y4,y5],[y1,yF,y2,y0,y3,y4,y6],[y44,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y8,y4,y5,ym],[ye,y1,y2,y0,y3,y4,y5,ym],[y1,y2,yC,y0,y3,y4,ym],[yp,y1,y2,y0,y3,y4,ym],[y45,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,ym,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 229) (nx := stop_x_7) (decHints stop_P 4449 [0xe0b9f0e0701df2e0,0xe02b53f001ae05e,0xe0db3e017e050e05,0x990b1e055e1db11a,0x1e0db0208b029e05,0x1b292001e1db121,0x2006b4e0311df02,0xe053f21e011e024e,0x7f21e012e01b01b1,0x9222e147f2113e03,0x7f008b053f6e01b2,0xb2920e147f110e03,0x801df5e0611df001,0xe01ae05ae0c9f0e0,0xe1be017e050e01b0,0x22b2b020025e052,0x1b21b22b122b212b,72372065908470448,0xb01012e02b0202b2,0x2b2122b11e05b01,0x18fe05be051b0012,0xe011e05919515151,0x8b4e05995001021,0xc5e0501b1e053e02,80508143535779851,0x1b02202b2008b0b0,0xe01c100db12e05b0,0xb0b11e05b0902022,0xb005b2e1db0b1e1d,0x1df3e05b990b5b0,0xa1f10a0f10d9f09,0xf20202046f20e2f2,0x1c1c11e002f02002,0xe22b237f20db0b20,0x211e002f90902f00,0xb22174f257f10edb,0x2f21202f1221c1d,0x2f1b2902f21e0120,0xb67f404990b02400,0x5ce0a2e0990077f0,0x1af518e058e05be0,0xe011e0591951551,0xe067f3e059950e02,0xb6f3e014e0ade054,0x58e017e05ce0abe0,0xb1e055e187f115e0,0xf0e14e02af005990,0x24e120103e1211c0,0x511b112f212311db,0x1db2112112115151,0x2123e15101023101,0x2925251121212121,0x1e9f1b01df110520,0xdf21e11df212122e,0x1284f12184f21350,0x47f21db0b2122112,0x21df12ff11df2b2,0xb14b184f511b84f1,0x98f298f10edb0b14,0x811b112f8212db21,0x20e14b87f11af4b1,0x4b4af23af821b21b,0xaf24b84f21b284f8,0xe18b7e11b51b4b25,0xfe1501fe152e1dbb,0x6e157f3e152e1200,0x12e92821b2920e15,5025945105801472,0xaf5201b29211db12,0xe12116b0e100226,0x11b1231153f24e12,0x51174f22e151511b,0xf00a0e02520e1211,0x8b40085e052e00a,0xc0e0a00501b02b20,0xf521df1e08b42e03,0x2af2e040020621d,0xe583af851e067f40,0x51e0200552121600,0x721df024e0209595,0x211e0b6f021e0203,0x21b2920011227af2,0x21e022e02006b1e0,0x1b01b0230030f200,0x24af220e020032e0,0xe100201b221b2,0x120e11e01e1001e1,0x1005b0e11b0e120e,0xe10101011e0113b,89510146435190800,0x6e11e01010101010,0xb700320232301102,0x10120100e1010103,0x713130101c0e10db,0xe120e121225e100,0x2121221e1221e12,0xe103b702e720e012,0x1230123012313135,0x2112db113138af13,0x17171231f2312121,0x138af12233131717,0x32323230e1313123,0x2302231b2238af22,0x178af73b03921df2,0x2e102e100e10100e,0x10120e120e121e10,0x1217fe12ae100e12,0x43b43b232323231e,0x3023030301011e0,0xe02300231e0670df,0xe070703020210120,0x23133b131312521,0x3032023231e01131,0x233b205702323232,0x100111e02e11b223,0x1df0e11e01e1001e,0x5b0e11b0e120e1a2,0xb1010101011e0211,72356734986944773,0x5b7e10010010101,0x1df3b05b252100e1,0xe2020205503b02b2,0x7066282020030340,0x3131410e24220070,0xf3b22a0221b243e2,0x231412231410b21d,0x37470e40e030340e,0xe020e010e019e03,72899828769754626,0x26e108fe022e020,0x111e0115e023231e,0x20e120e12e01e100,0xe011210020e120e1,72341337026859027,0x101011021010013e,0x3011022e122e11e0,0x2bbe09900320232,0x2b2123b1212118fe,0x21b2001021e011e0,0xb3e020a1e021e01b,0xb0222e02b01b1e02,0x24e022b221221020,0x21f2e20b0270721b,0x30220b20223bc0b0,0x2731312270b0e30,0x2300b7070b70b720,0x23231100238b2002,0x231b2231e0232311,0x23c21df200770df2,0x32030101020bc1e0,72389697018536706,0xf131311e07070302,0x232301302313770d,0xb0e20770df700320,0xb21b23e012216b0,0x2232221f22020b0,0xe3030220b2bc0b0,0xb72002731312270b,0xe05bae00b7070b70,0x30f0b0200b01011,0xb00b0e010e05b01b,0xb005b4e11e05b00,0xf00b05b990b00b5b,0x7070e073e079e097,0x773b1713b83e070,0xe0270e0770e01201,0x1e09af00b1e01e70,0x71b071e02028b07,0xdf0b0200b01017e,0x1005b7e05b01b087,0xe11e05b00b00b0e0,0xb50b00b5b0b005b4,72776699607713200,0x8b71e08b2008b40,0x77e0701b08b0b1e,0x3b81e0707070e090,0x990e70010773b171,0x12127003d00b1e07,0x2db20b4202021313,0x7028b20332321312,0xb12b221214431f2,0x2421e1241e2313db,72676117121868836,0x44aaf4541b1b40e1,0x2125e10baf2021b2,0x151f2121f21caf21,0x110edb1121251f12,0x8012db010e21c11c,0x18151f81451f1daf,0xb2b2eaf2112db118,0x4212151f21251f12,0x3b1e4110128bdb8b,0x44631df531df94f4,0x2a7f23b51f24251f,0x121101001451f43b,0x1221001db20e1201,0x23e101202121221e,0xe1413132e157f0e1,0x994421121223e120,0x31df2112b293b494,0xb2db02b122b0b018,0x2b1b21b2b20e1db2,0x2125e12b3b22b2b2,0x4f112122b1212b21,0x11b2b10e2d2f0e17,0x2112113b13b12b5b,0x1b0b21212b2122b1,0xa31df0bb7f40b41b,0x5e101011b2b1b3b4,0x1c1e121101db1014,0x8b0b1e1412120e1,90143577071495969,0x42e1db0b0e1db0b1,0x290b494990b40b11,0xdb20b72020213132,0x27731f270e313122,0x2e1271e231db0b12,0xb31df73b1e70e172,0x20c31df2021b277,0x1e2db0228b0b2020,0x20421b21e100122b,0x1df022e31dfd31df,0xb220b213131e2f3,0xf2240b0e3131d2f2,0x24d2f0b1223122ea,0x40b40b40b40b4211,0x8b8b220123010123,0x1101232322302123,0xf2203faf2231b223,0x1a00e23141df041d,0x131231313121122e,0xd2f1121211313faf,0x3b13b15b14131212,0x312313faf1321231,0xfaf43b2323232331,0x2020e013e05b9e04,0x2000bf40010e05b0,0x1df0b1e0db71e02b,0x15b4e1005b01b034,0x5b995b045b5b2e0,0x420303221e0a4f04,0x20440e3030220202,0x13122541df2702db,0x941e2422e0101243,0x32232520b03b4049,72073063203885682,0x2b2111bf4110e011,0x741df0b1e1db71e1,0x5b0100e1215b11b1,0xb6e15b12120100e1,0x95b445b5b0e01105,0x5043bc7f3b405b9,0x2020db0e0941df4e,0xdf0b1e02bf71e020,0x20027e0401b0b41,0x24313122403030e,0x2b1e04994420e010,0x204402024402024,0x7078b400b0b440e2,0x21211e42420e48d4,0x41b1b40e02024400,0x40b0d7f7b0b4a00b,0x1b41b0e43e08b47a,0x10208b0e08b4e022,0x8b0b1e08b71e040,0x20e090045e0401b,0x404429294400402,0xb1e049940200440,0xb4f7e0400c70df0,0xb4f00b2e00b0e090,0xb93b901200b3b00,0x4f0b0e020b0b4f3b,0x4f01b030f0b000bb,0x3bf00bb4f990b00b,0x40202770700e71e0,0x48d770b0b2e70407,0x700212144774770e,0xb0b3bf00b1e70e07,0xb1b71b0e71e0c4f7,0xd1f5c0403b1e00b0,0xe0cd070cd70f1f40,0x70767f0e02700271,0xf0cd707cd070701c,0xf44d4f8d705d0097,0xcd477cd4b7f4494,0x1727140c7f3b4a4f,0xe07b40cd477cd424,0x71b7cd70cd7b7cd2,0x2c4f30f7b1b7cd,0x2e00b21221020b02,0xe0b70b8c1b1b0b,0xb0f3f0b0b8c00b,0xb531df0b0b8c1e0b,0x8c8c0b3bb31df0b0,0x8c0bcb0e0b8c0b00,0x20b3d00bc4f7b0b0,0x20b8b0b0020b1e0,0x13b20b2051df10b0,0xcb8c0b1e08b0b20b,0xbc4f7b8c7b1b0b1b,0xe1f0b0a2f03b1e08,0xc0cb08c8c056f0b0,0xf3f3b03b77f2e08,0x8c8c0cb8c00b00b,0x1dfaaf0b3d009af0,0xb8c3ba31df0b3b63,0xc0b03b3b08c8ccbc,0xbd7f7b08ccb0bcb8,0xb4e07bcb0c70df00,0x1b08b708b4010208,0x7070e090075e070,0x7004077497944007,0x1703d00b1e07990e,0xe12e01e100111e01,0xe11b0e120e163f0,72340434832199685,72079447101034753,0xe101051001010101,0xbf50599500110057,0xe05b02fe09905054,0x12e03d0e05b6e01d,0x1e05b6e10e05b6e0,0xe14e097f0080b70b,0x231163f46e150102,0xf251df1010231010,0x101e181511b1351d,0x11510b10b2e15110,0x10550599585e7f58,0x13551df10b001100,78937096839028754,0xf50b05990b0e10b0,0xb6e151e1000b0b5b,0x151511b1231153f0,0xf50b50e10b0e150e,0xa0b06065e00b0b6b,0x80aa080e4fa0a0b0,0xb204bf606a05da00,0xfaae4f508a020b00,0x800b00b06060851d,0x7f867bf8097f8080,0x4f568e4f66bf0b6e,0x80b8e4f0b8bf686e,0x5e0a5e01e80e0e4f,0xe020e020e010e02,0x207fe0280df0e01b,0x23133b1313108fe0,0x1df3b85e023231e0,0xaf54b131388080b5,0x1df87070800e84b1,0x3b81810e815188c5,0x24b313db4b0e10e8,0x8428394f8433b811,0xd51df3b88008877,0xe80039bf78273008,0xabf005c111b81b0,0x5c1188003b78b75c,0x3b3bbbf3b5c05c77,0x3b2738b75c00300,0xb5513135c5cacac0,0xb81810e51515c0e3,0xb433b3b3130e15c3,0xb3b5c3b423b3b7f3,0xe05b03fe0111b5c1,0x8e012e05b6e0103f,0xe01005b6e10e05b,94023976646038875,0xb6e11e0100e10010,4504424530448389,0x10105b1010101011,76578854856102624,0xe1005b6e15105b1,0xbc7f3b05b555b010,0x24e0abe03b503b03,0xe01b0e020e020e0,0x202fe00c2e0380df,0x3b13212319e02ce0,0xe023230012e02313,0x8f7f89e08087e089,0x3b18108203b0883b,0xb083e0241e080088,0x1e0805d007878081,572393652]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[yZ,y1,y2,y0,y3,y4,y5,ym],[y1,y2,y0,y3,y4,y5,ym,yo],[y46,y1,y2,y0,y3,y4,y5],[y47,y1,y2,y0,y3,y4,y5],[y1,y2,y0q,y0,y3,y4,y5],[yk,y1,y2,y0,y3,y8,y4,y5],[yk,ye,y1,y2,y0,y3,y4,y5],[yk,y1,y2,y0,y3,y4,y5,y6],[yk,y1,y2,y0,y3,y4,y6],[yk,yZ,y1,y2,y0,y3,y4,y5],[yk,y0t,y1,y2,y0,y3,y4],[y1,y2,y0,y48,y3,y4,y5],[y1,y2,y0,y3,y0K,y4,y5],[y03,y1,y2,y0,y3,y8,y4,y5],[ye,y03,y1,y2,y0,y3,y4,y5],[yp,y03,y1,y2,y0,y3,y4],[y49,y1,y2,y0,y3,y4,y5],[y1m,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y4a],[y1,y2,yU,y0,y8,y4,y5],[yY,y1,y2,y0,y3,y4,y5],[y1,y0y,y2,y0,y3,y8,y4,y5],[yz,y1,y2,y0,y3,y8,y4,y5],[yz,y1,y2,y0,y3,y4,y5],[y1,y2,yC,y0,y3,y8,y4,y5],[yp,y1,y2,y0,y3,y8,y4,y5],[y1,y2,y0,y3,y8,y4,y5,y6],[y1,y2,y0,y8,y4,y5,y6],[yZ,y1,y2,y0,y8,y4,y5],[y0t,y1,y2,y0,y3,y8,y4,y5],[y1,y2,y0,y3,y1S,y8,y4,y5],[y1,y2,y0,y3,y4,y5,y18],[yA,y1,y2,y0,y3,y8,y4,y5],[yA,y1,y2,y0,y3,y4,y5],[y4b,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y4c],[yQ,y1,y2,y0,y3,y4,y5,y6],[y0d,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,yy],[y1,y2,y0,y3,y4,yy],[y1,y2,y0,y4d,y3,y4],[ye,y1,y2,yC,y0,y3,y4,y5],[yp,ye,y1,y2,y0,y3,y4,y5],[ye,y1,y2,y0,y4,y5,y6],[y16,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y0r,y4,y5],[y1,y2,y0,y0r,y4,y5],[y4e,y1,y2,y0,y4,y5],[y1,y2,yC,y0,y3,y4,y0M],[y1,y2,yC,y0,y3,y4,y6],[y4f,y1,y2,y0,y3,y4,y5],[y1N,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y0M,y6],[y4g,y1,y2,y0,y3,y4,y5],[y4h,y1,y2,y0,y3,y4,y5],[y1,y1U,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y0I,y4,y5],[yp,y1,y2,y0,y3,y4,y5,y6],[yp,y1,y2,y0,y3,y4,y6],[yp,yZ,y1,y2,y0,y3,y4,y5],[yp,y0t,y1,y2,y0,y3,y4],[y1,y2,y0J,y0,y3,y4,y5],[y1,y0J,y0,y3,y4,y5],[y1,y2,y0,y3,y4i,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 229) (nx := stop_x_7) (decHints stop_P 4958 [0x3b3b11e08b07b2e0,0x7b1e087b777b001,0xb053e07b4e02038b,0x5303b07b0e3b3e07,0x1e037b2e0807b7b0,0x77e074e07b1b07b,0x3b0773b8f7f74e07,0x70e0773b1710770,0x705d001e7077073e,0x10e0201fe02709af,0x8f0e01b0e08b00,0xf8e03bae008f03fe,0x8f0e43b2e43e008,0x8f7e01e403b1e0,0xe020e010e010abe,73462778723175938,0x26e108fe022e020,76562404311507742,73482630096552208,0x1001001100113e01,0xe010010010101010,0x1b0e120e163f0e10,0xf2e10011510050e1,0x599501151052e1cb,0x49e10990505dbf50,72674424392848959,0xb11b1561df461df1,0x7f0e15b0100e1815,0x1df18f1010101e18,0xb10b0e150e15b176,0xb83bebf3b8115b10,0xb101003b3b05b555,0x26e1231010961df0,0x31153f0b11cbf0e1,0xb010013b1cb11b12,0xb0e10b001130f10,0xba61df3b0b0cb0b5,0xe1cb3e1cb11000b0,0x8f3b0bcb0e10b150,0x8b4005024e00b0b2,0xb43e07b01b02b200,0x7e07b1e08b7b1e08,0x3b3d7b6e0a007b05,0xb3b13b1063b07b0e,0x7b07b83e00b007b7,0x63c0aa2e00b057b5,0x5d0b05d0b20dbf60,0x5d820d0f4c085d02,0xa00a008b8b30f7b0,0x66f0b0f2f0b0606,0x61dfd0f080d0fd0f,0x680df6062af0080c,0xd0f808d0f00b00b0,0x6d61df3d805d85d0,0x68d0f628f0b6ebf8,0xf0be61df686d0f4c,0x1e80e0d0f80b8d0,0x34e0231e030f0b1e,0x1b0230030f0b0050,0x11e030f00b4e0cb0,0xbcb0b50b0010b3b,0xe0cb0500cb1e05d0,0xb0cb0bcbcb0b3b1,0xe0fbf2e022e05ee0,0x56e0fbf01fe05dd,0x883b50b880bfbf6e,0x211e080b80bfbf5,0x3030300230023021,0x300510212e050302,0x4e05090302052002,0x3010231351321231,0x2352232323230011,0xe123a020231b2,0x52e099003202323,0x24002a0a40afb04,0x8042e0a04022fa0,0xd8008b4008b808b4,0xdf4403d00a080408,0x241424140cf44f61,0xcf54a022f0e422f4,9835011837795841,0x41b41b422f400fb4,0x54a0e02fba40022f,0x832381883113022f,0x2384f61df483db1,0x8271df8803023808,0x4b880809b1181b1b,0x818151817070884b,0x88998581e10e85,0xfb003880371df588,0x9b005253471df5,0x188003b78d7fb09b,0x55571df5fb059951,0x45313313b5311300,0x51151b1b523540cf,0x155818151513b3b5,76562293530369617,0x10110152e056e12e,0x1e090905501cf501,0x1010105101010101,0x99557e1010101010,0x2e100e102e101e15,0xe120e120e121012,0x122e12ae10120e10,0x232323231e120ffe,0xe010e01be01b51b5,0xb0e01b0e020e08b0,0x22e01ae05b03fe05,0xb5e12b111e05b2e0,0x5e15e01b21b21e05,0x2212125121521212,0x51912142e1012201,0x159013b401911511,0x1121152125152152,0x221b292021122112,0x99590922a4229224,0x2fe11b9591b95995,0xe153e12c211fe120,0x1e9323232325e122,0x23110123fc201223,0xb22300e123230123,0x3671df2032cf2231,0x2120e121c0f11022,0x3c0f131231232131,0x211e11df1123c0f1,0xcf1b8f1231caf211,0xf131319b1b51df12,0x232323313123132c,0x9b2cfb8f9b2233cf,0x20e1db2e120102e1,0x131f212311db20e1,0xdb2121e18181811b,0x2121e181010230e1,0x3b2021b28281121,0x2db18323210e3113,0xdf881b1b803e1223,0x2323882121258871,0xf8231232122daf28,0x282811280e212118,0x1010e2971df23b27,0x1228b231f2112e20,0x3f700e10c822012f,0x1df0773f71b71b77,0xe103b9bf7b71dfa7,0x273f12173f212125,0x112d2f12112f1121,0xf717171231f131f7,0x121217761df1c51d,0x272212173f21273f,0x4e1773f73b82828,0x12c24e10106e1201,0x1511b1c71df21231,0x521e121212120e13,0x3522302925224cf,0xd80df2130e12ae10,0xe120100e131511b1,0x20e1212123e10102,0x22302925223c5211,0x81313420203e2035,0x281410e802024422,0x132c410e24222b2e,0x4424223234242e23,0x205cf7b22a0221b2,0x1b0e4003141223a4,0x3cf2e23b282331b4,0x2dd9b24dd2264f22,0xf223af59b242529b,0x7f5844882288040d,0xf8494f488ebf3b8e,0xd242dd42b2b2f71d,0x26cf1423c524cf5d,0xf5dd242dd47cf214,0xc402481df9cf208c,0x4dd54dd502142aa2,0x322363f22e30e22e,0xdd0e232322310e31,0x3223323322e32323,0xe2334af223232b2,0x3b3b52b1b1b3b233,0x2323223232b0e235,0x51b503230223232b,0x432321148131131b,0x30232010dd242c1,0x2023341b1b42c24,0x3e20e80202424b42,0x2002292423432e24,0x21313440f80df52,0x20818123b24b5202,0x252231311e2883b0,0xf50e212232c520e3,0x3351b1b51d25228c,0x3232300352232925,0x32323190df23226e,0x8322323320323032,0xf203230283b85844,0x323190df21e3781d,0x23232322332230e2,0x3190df2454522323,0x81311321d21b2232,0x2531152232133118,0x1d2e2331d1b1b1d0,0x71df223b2a7f25af,0xcf0e23321d3e2889,0x352bb21d22481df9,0x3b2209b09b1e2322,0x9bf7b981df881df0,0x81df22051e21503b,0xb1bbb1d7b02152ca,0x23b29b1e21d7b1bb,0x529b21d9b2bb1d6e,0xbbb3b23bbaf25225,0xdf53bd51df3b51db,0x51d2bb21d51e2371,0xcf7b2bb2bb0e2522,0xe1bb5bb5f80df525,0xe122e100e102e101,0xe100e120e1210120,0x122e12112de10120,0x232323231e120dfe,0x51312313135e11e5,0x22e1012301231313,81910941868986673,0x1123135123123152,0x2323031123113113,0xe923232303223223,9254705908823329,0x21b24dd1e204202,0x1412230012034223,0x1416628131342e23,0xe23131410e241e28,0xe39490e492932340,0x31101236bab01220,0xb23232300e101232,0x36bab036bab231ba,0x1312312123e10ab2,0xf23e13136b131232,0xbf12b11b1231831d,0x123132b131319b1a,0x23b81df232323313,0x26b26b21b2b1b9b2,0xb6b222b6b21b2b6e,0x6b2206b226b6b226,0xb1b3b23b2b252250,0xdf3bbbf3b5bf52b1,0x8b7b03b571df5a61,0x2b51e28dc81df03b,0x23c522acf52b21b2,0x21b21b0e21522052,0x2a7b222b5222b7b2,0xb1b2b51b1b2b5051,0xb1b2b7b1b1b2b7b1,0x1b2b6e26b26b1e21,0x226af6b26b22b6b2,0x1b2b2e3f2b2290df,0xdff81dfe81df2b1b,0x22b2b1e2191df091,0x21b223c2acf2b21b,0x1b2b1b2b2b22b21b,0x2b202022e02021e0,0x202b2e05020a020,0x22b51e205202b01b,0x501b0a20aa02b21b,0xdf12010011b21b2,0xe12d80df12001139,0x10022acf52052920,0x1b123112c2ce123e,0x52112120e1213151,0x2ae1c71df2122bcf,0x100131bb11b130e1,0xe121011490df120,0x1250223c520bb292,0xccf5220e120e123e,0x2b2b81df0e22b0e2,0xb2b2dd2b22b3b22b,0x2b522b2b022b1b21,0x2b2e26b26b2554a0,0x6b26b26b22b6b21b,0x52b1b1b3b52256b2,0x7f43b528f3b3b6bf,0x22b4591df491df4b,0x42ccf52bcf52b21b,0x41b2b51b2b521421,0x10e01be00e21b41b,0xe01b0e020e08b0e0,0x1ae05bee0a7e05b0,0x1e05b6e15e05b6e0,0xe0691df005b0b50b,0x2200a200a201018,0x12e0a020ed200220,0x340df2000bf40010,0x804012f800db400,0x22112c2112c2111e,81325520067830289,0xa400ed45254ed21e,0xed41b41b4ed400a2,85011219163030528,0x2e0a050eda0a0a01,0x891df0791df0101,0xed12c12c11e05b05,0xed55ed0150ed515,0x22b0200205500aa,0x22ba01b21b21221,0xa0202b201011e0a,0xb11e05b01b01012e,0xe051b001202b2122,0x1101021010101016,0x101010101013e010,72356734263427344,0x23230e05e13c20e1,0xa25e02332233233,0x20f4f20a20a20a2,0x691df00a00202a,0x4f404c0402040602,0x3ca6a91df991df0a,0xf504a02b2a20a420,0x4f6bcf224cf2e2f4,0x4f0e26226f4f262f,0x2231e40e0f4f424f,0x1e0231100233b200,0x2231b22323232323,0x212013e01152005,0x205005030230303,0x11e0509030201010,0x3001300231351313,0x1e02209900320232,0x1df8221e022112e2,0x591b91b9592259b9,0x20201013e0115900,81101274828899616,0x709023b0541df7,0x1052125121210505,0x990028082920112,0x3b50303020240e2,0x20224223b040802,0x30340e23135410e,0x1b220e40051e2522,0x223542333c259494,0x223030323223141,0x2313032313035223,0x122302231b22350e,0x23523226e3232303,0x8989983223233223,0xe23235223323395,0xe922352323233223,0x22e13e01e1000e11,4821225895436513,72356730220060897,0x1001010211010211,72340172838076448,0x232300110026e11e,0xe05b04fe05500320,0x20e08b0e010e01b,0xe00c2e05b0e01b0e,0x50b1e05b6e1de017,0xe14e0c91df005b0b,0x5f20122012212125,0xbf43e121205f1210,0x801db401890df211,0x1211818181bb112f,0x1205f12201221121,0xb2bb20e1212105f2,0x5f44990df2dcf42b,0x20205f41bbb1bbb0,0xbb5bb5041da81df2,0xdcf4520e08802002,0x1212251b1b52b254,0x59b9b2b7b51410e2,0xb0563b6020262625,0x151022a061e53b03,0x5042025554f7b212,0x60e29595bb5bb500,0xaa6c91df0e63c626,0x6bb3c623c263c422,0x2b2b3c7b61e283f5,0x224f22e5f2e26262,0x26626283f62683f2,0x7f464c6bb6264262,0x3c22f91dfe91df6c,0x683f26283f6ccf22,0x83f20a1df226223c,0xb4bb455483fbb2bb,0x32321211d25131b,0x90df2530e053b030,0x233bb1b1bbb23229,0x1223c221023b0200,0xb0e23c52bb292001,0xbb203302bb2253bb,0xe095002001e20220,0x3e050e9592294222,0x3c549202200503b,0x52020202021e0909,0x5090204090205020,0xe0bb2925292591e2,0xe050e02be061f07f,0xe050e020e0941df0,0xf0e010e028e061f0,0x1f0e01b0e020e02b,0x1f2123b121215e06,0x2029e08272011e06,0x2e0a02061f202020,0x1f050201a1df0502,0x1f25261f51e21e06,0xa061f25203c52a06,0x302303032e055002,0xa030230023002302,0x2bf20030202032e0,0x332331e080402300,0x3c90df2231323132,0x232231e022320232,0x1b223003200c90df,0xe023a200c90df223,1344]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[y4j,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4k,y4,y5],[y4l,y1,y2,y0,y3,y4,y5],[y0s,y1,y2,y0,y3,y4,y5,y6],[y0s,y1,y2,y0,y3,y4,y5],[y4m,y1,y2,y0,y3,y4,y5,y6],[y1,y4n,y2,y0,y3,y4,y5,y6],[y1,y2,y0,y3,y4,y5,y6,yo],[yj,y1,y2,y0,y3,y4,y5,y6],[yj,y1,y2,y0,y3,y4,y5],[y1,y2,y0L,y0,y3,y4,y5,y6],[y1,y2,y0L,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y6,y18],[y4o,y1,y2,y0,y3,y4,y5,y6],[yR,y1,y2,y0,y3,y4,y5,y6],[yR,y1,y2,y0,y3,y4,y5],[y4p,y1,y2,y0,y3,y4,y5],[y1,y4q,y2,y0,y3,y4,y5],[y1,y2,y0,y1K,y3,y4,y5],[y1,y2,y4r,y0,y3,y4,y5],[y1,y2,y4s,y0,y3,y4,y5],[y1,y2,y0,y4t,y3,y4,y5],[y1,y2,y4u,y0,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 229) (nx := stop_x_7) (decHints stop_P 1768 [0xe08b0e010e01be0,0x5fe05b0e01b0e02,0x5b2e022e01ae05b,0x1b21b21e05b6e13e,0x3030030038e02b00,0x503023002300230,9851830882272062,0x20e3231e0509052,0x230023002323520e,0x235202323132323,81680529227916114,0xe100111e0110990e,0x20e120e120e12e01,5594388730224865,0x3e01010210101001,0x11e0101010101001,0x32300110022e122e,0x2802209902032202,0xfd21b21e02a3e20,0xba264f4e281e027b,0xc61dfa0223a4027,0x2fd223a1df02a1df,0xda0e0303fd23231e,0x23fc200220e32ef,0x1e02323132323130,0x23a200fd2231b223,0x203023203020a1e0,9183164115333155,0x1e0fd0fd03020203,0x2302302323fd21e3,0x280220aa0032023,0x6b6b2421b20e01e2,0x88a40022340e20e0,0x3423231e24228040,0xe083e0333e40e030,0xa00801b020408025,0x5d2e048d80020e0,0x18160883b81e08b4,0xb02e81e00b00883b,0x20402a1df0e4c8f0,0xf4708b40881e4020,0xe0400e42429e48d4,0x47b1b41b47470e43,0x84420020e0d7f47b,0xb8081b1b80042522,0xe8f5f0e0a0828b7,0xf7b0e8440803a1df,0xf83d40d4f470d61d,0xe91df991df88491d,0xe0800e84a1df883b,0x71e0278fb7870e80,0x725a1df178bd4f72,0x700f71e0a82713b2,0xb8d8d0000f71b71b,0xf03b2e07bf0278b8,0xf7019f8006ffb0c3,0x707072e000f07000,0xf07bf0707078d08d,0xf71df83b03d3d0f7,0xf7700f3b591dffb8,0xf3b3ba91df000f00,0xf87700f80f91d,0xf00f700f00fb8,81382434499002882,0x42443b1416684804,0xa0641b1b42b240a4,0x1e46cf440e200e24,0x1416a1df423c5646,0x29490e40e9292442,0x6e158e100e104e12,0x1101aa09fe100e10,0xe1510150e11b0e12,0xe151156e12c0e100,0x340e22e924242920,0x208440e80202232,0x2326a1df41e24228,0x24e452242432342e,0x421245cf27b331b2,0xe404807a1df240a0,0xdf441b2b1b44dcf1,0x612120e49b3e28a1,0x422141661e481416,0x490e40e92924454f,0x29a1df8202000e29,9617557855198978,0xa0222b7b20421b22,0x8bf82232342e2142,0x224a1df443be61df,0xa1df7b1e24227cf,0x243234254f40e232,0x20323030320e34e4,0xe23ba1dfaa1df2,0x223130323232230c,0x2b2b2203ecf2231b,0xe323323232300e23,0x32322323ecf23223,0xcf443b32231a0df2,0xcf232323353b3b5e,0x3354f0e230e2323e,9627685969080882,0x1323231300236bab,0xb231bab2323231e0,0x33e0236bab006ba,0x6b0302320302303,0xb0302020300206b0,0x3232b21e31e02b01,0x1b00320232302302,0x10e01be05b06fe0a,0xe01b0e020e08b0e0,0x5b2e022e01ae05b0,0xb21b21e05b6e13e0,0x332323234e02b001,0x3222e30323032332,0xe2337af223232b2,0xb3b322331f203230,0x2322353b3b52b1b1,0xc223223232b220e3,0x2232b20313232333,0x323031d22302231b,0x104e11b51b523232,0x100e106e128e100e,0xe1a21e1211006fe,0x4e100e1210120e12,0x323230e121122e12,0x38f05fe01e922322,0xe038f5e08b005de0,0x20e08b0e010e028,0xe0a0e038f0e01b0e,0x38f5773b53b8854,0x38f5e0877803b1e,0x30023002303032e,9063138254136067,0xe050903020520023,0x202323523232334,0x3522323231300223,76037414352788258,0xe099002352023230,0x1010101001100112,0x1100113e01010510,0x14e0101010101010,0xe11b0e120e12c0e,0x5e12c11001121005,0x240bb2920011005,2448]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 215 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[yf,y1,y2,y0,y3,y4,y5],[yB,y1,y2,y0,y3,y4,y5],[yq,y1,y2,y0,y3,y4,y5],[yl,y1,y2,y0,y3,y4,y5],[yh,y1,y2,y0,y3,y4,y5],[yi,y1,y2,y0,y3,y4,y5],[y1V,y1,y2,y0,y3,y4,y5],[y1W,y1,y2,y0,y3,y4,y5],[y1,y7,y2,y0,y3,y4,y5],[y1,y2,y0,ya,y3,y4,y5],[y1,y0a,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y9,y4,y5],[y1,yF,y2,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,ym],[yk,y1,y2,y0,y3,y4,y5],[y03,y1,y2,y0,y3,y4,y5],[y1,y2,yU,y0,y3,y4,y5],[y1,y2,y0,y3,y8,y4,y5],[yQ,y1,y2,y0,y3,y4,y5],[ye,y1,y2,y0,y3,y4,y5],[y1,y2,yC,y0,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y0M],[yp,y1,y2,y0,y3,y4,y5],[y1Y,y1,y2,y0,y3,y4,y5],[y1,y2,y0,y4v,y3,y4,y5],[y1,y2,y0,y3,y4,y5,y6],[yZ,y1,y2,y0,y3,y4,y5],[y0t,y1,y2,y0,y3,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 215) (nx := stop_x_8) (decHints stop_P 2892 [0xc06c12d0aa0fcfc0,0xb28b00d22b050f10,0xcc5beb0eb5bcc02,0xc07ca0a04d060f0a,0x20cc202020101a0f,0x2020f01012e0cc0,0x2cc121211e05b05b,0xf0cc25b20120cc21,0xccfc00cc5b00270,0xb26c0fc1bd00c1aa,0xb0fc22b0fc281f08,0xc080f0a093f0eb2e,0x7c01fca0a0fc0a0f,0xf27c020f0f2090f1,0xf01012e07c02093,0x211e093f039f020a,81227461195723041,0xf002b3f093f239f2,0x12d17cb2f1093f39,0x22b1aa195f10c16c,0xeb515f12b22c182f,0xf1a5f5a115f5eb1,0x2a1b2f17ca2e1a51,0x12127c12115f2121,0x92f11ba0df1191f1,0x2121513b15b15121,0xa212a115f21215f1,0xf12e52a1f215f252,0xc1fc1a2f10c17cb2,0x1a3f2c3f12b2aa16,0x32f1eb2eb132f22b,0x7c11a1b1f201f1a2,0x27ca1a1b2f1190f1,0x12127c12132f2121,0x12111f110c11b0f1,0x219b1d3f132f149f,0x12a132f21232f121,0xb2c2f232f249f2a2,0x7c2b29b32f49f9b9,0x2c1f2b8b20d2b2b2,0xaa2c5f22b2a8f22b,0xa22b1beb2eb1b2b2,0xc6b2aa2b25e0df2b,0x2b22ba2e26bf0f27,0x26b22b6b21b2b2a2,0xf2b2ea0df22e2f6b,0xa2b1b1b2b2b22bd1,0xb22b2b1e2ad5fe1f,0x1b21b22f2f2a2b21,0xb2b1baa2b203f2b2,0xc2e5f6b8b22b2b21,0xa3f2c8f22c20d6bf,0x2eb6ba3f2aa2f5f2,0xf206f6ba242f6beb,0x2b2e26b26b2a6ba3,0xc6b26b42f22ba2a2,0xb0df2213f6b26b27,0xfe6f2e6fd8f14f20,0x16fe8fa42f2b2b42,0x2f22b242f42f1e2a,0x6f22b22b2223f2a4,0xa42f2baa36f2f8f2,0xa046f09fa0a0aa0,0x2a066f2a056ff1fa,0xa02b2a019f2a024f,0x21e0aa025f5a0eb5,0xa02025f20202020,0x2034f05020a0a0aa,0x25f51e21e025f050,0x25f252052025f252,0xa04d0aa0055002a0,0xb1f2a010f2a0fc0,0x35f2a0a3f2a02b2a,0x2021e0aa0a0eb2a0,0xa0a02035f202020,0x2044f09b020aa0a,0xf9b1e21e035f043f,0xf209b2035f29b235,0xd00aa002a035f243,0xdf29f07c201dfa02,0x1f11e0a0501df401,0xf013f0e2f0b0f109,0xc2e071f05071f71,0xf601df2b00c0c10c,0x801df8b00d0d701d,0x71f0a01df2b901df,0x1df0a071f5eb0eb5,0x10c06c6c1a04d0b0,0xb6fb6f0b9fa9f00c,0x10d9f0c9f005b050,0x1311df0af1f9fe9f,0x71f015071f51571f,0x550047f37f071f55,0xa1fc1a1611df6e10,0x1252f12152f21212,0xc10c10c16c6c112,0xb15b15b12157f10c,0x2f121210c0c13b13,0xf22b1212152f2125,0xeb252f18b267f174,0xaf177f2a152f2eb1,0xb287f252f25b2a21,0xa02b03b52f5b3b3,0x20201011e0a02af,0x8b8b2e02b0202b2,0xb2e11df10c06c12b,0xb1beb0eb1b2b08b8,0x10a02b0f11df0a02,0xb08b28b02b0d2b10,0x122b121211e05b01,0x2b01b21b201202b2,0xa0fbc20f02b1b002,0x1f2bbc11fbc92fbc,0x21df2bd8f14fbcd,0xdcabcfc4afabc3af,0xfbc34fdcbc2b2bdc,0xedb57fb9fa9fbc44,0xbdcdc4e8b2b0d2b0,0x1df6af5afdcdc2b2,0xaf721df2b621df52,0x1dfa21df2b921df7,0xcdb74fc21df6cb2,0xdc2b2bdcdc9af97f,0x8bdafcafbafaafdc,0xaf2bdc0e2bdc2b0e,0x2beb2bdcdc94f2be,0x31dfa531dfdcdceb,0x31dfb7f831dfa7f6,0xa0a0a02bdc2bdcaa,0x5fa0a0a01011e0a0,0x6c1a04da2e0a0504,0xaa00daa0b31df1a0,0xaa045f5a0eb5a02b,0x50870df05af01010,0xf1a0a0ac31df05b0,0x1545f1e31df1d31d,0x45f5545f015045f5,0xe0550a0af31dfa0,0xf0e1f0d3f03ba00a,0x2e0ec07d0ecec0e8,0xc9f0a0fc0a0041df,0xb06af08b0df3b03b,0x31df0ecec07dec08,0x41df3baa0a04d0ac,0xec3b7dec3b0bf3b1,0xa4f3b3b341df0ec,0x1df00c3b77f3b6c0,0xdf1bf0ec7d7dec54,0xb8ba7fc7f2b00741,0xecec7dec0941df08,0xeb0ececeb7dec00,0x2bf0a0a04d04d4d,0x41df10c06c14d0aa,0x2b4d8b00d4d2b0b,0xd040f5beb0eb5b4d,0xd5f0101a00a00ec4,0xf05b040f40f016f0,0xab0df101d9f2e040,0x5b40f030f0521df0,0x1a3d04d0a040f5b0,0x5b15b40f13bf1d7f,0xf5b5b40f013b040f,0xf0051dfd4fc4f040,0xa0a0a0040f5b04b,0x5a0251df5a0eca0a,0x2baa0351dfaa06c,0x1e0aa062f5a0eb5a,0x5062fa0a0a09b05,0xd0621df0503b2e0a,0x5a3d0a0a062f0508,0xe562f5551df5e7f,0x5562f05bf55a062f,0x1062f55a00aa062f,0x21e1a16bf1a12b2e,0x112122b1212b2121,0xe18b1851df16c12b,0x513b15b11b1212b2,0xb1b2b12b2b22c2b1,0xb17bf5a12b1beb1e,0x12b22b12b8bf2a52,0xb21b221212b2122b,0xc0f21b51b5522b21,0xf2a2b51df6e2c0f2,0x26dc0f22b6d2a2a3,0xb22f9fe9fc0f2c0f,0x263f7af721df2dbd,0xb274f26cc51df63f,0xd2b2b6d9bfd51df8,0x7fd7f141dfd31df6,0x2b22b22c22b8bf2e,0x2abf6d22b26d6d2b,0x22b22b22c2c22bbf,0xd461dfdbf2cbff7f,0x1df6d2eb2beb26d6,0x2ebf761df18f2a56,0xa1a12c12b6d2b6da,0x10c16c18b1961df1,0x22c16d2c22b2b10d,0x61df2a148f2eb1eb,0x8f212125e1a22c1a,0x10af1121248f1214,0x121921df11eb0df1,0x22c22b1513b15b15,0x2148f21248f12b2c,0x22e5228f22b25221,0xb0c2c61df2a2a22b,0x6c2b2b8b20d0d2b2,0xb2b22b2b26d2b26c,0x2b2ba22b1beb2eb1,0xa0e2b2e61dfd61df,0x2b6e26b26b2f61df,0x1df6b26b22b6b21b,0xba21df2b212f2231,0x31df2b1b1b2b2b22,0x22b2551df3bf0bfe,0xf2b21b20e2b2c22b,0x2b21b21b221cf20c,0x1b2b1b0e2b2271df,0xa10a1a0a0a0a2e0,0xa2e0a05055fa0a0a,72350078926259904,0x5b050390df0aaf,0xea010fa1a00341df,0xb0ea0571df471df0,0x5f5a0eb5a0671df2,0x55f10cf1abf1aa05,0xfa0a1a3cf555f515,0xa871dfa055f5555,0xf6e23b29b20550a,0xdf2529b2e0f9b25e,0x25225a2b1f2a2971,0x3b5e0f553b23bbaf,0xdf50c277f26c553b,0xe0f252e0f51e2a71,0x52aa2a210f5a3cf5,0x22b252b71df2e0f2,0xf2e5c71df22b218f,0x10f5eb5e0f2eb2e0,0x14cf1a1a110f110f,0x1aa15cf10c16c14d,0x10f2c1f71df10f2b,0x72f5eb1eb510f12b,0x3f1f2f5e1e0f10f5,0x1572f15172f72f12,0x51490df1caf3e19b,0xf15bf51a4f3b15b1,0x72f51572f11cf1bb,0xf5572fa3c510f5a1,0x9cf58cf7cf6cf572,0xfa0a0a0a0a0a01e5,0xc6ca0a0581df481d,0xa0681df2a0e0fa26,0xa065f5a0eb5a02b2,0xf202020a20a21e0a,0xdaf05022e0a02065,0xf51e21e065f05020,0xa3c5a2a065f25265,0x2e055002a065f252,0x202a0a0a0a00202,0xa05022e0a0202b2,0x202b0a0781df00d,0x2881df2a2e02b01b,0x1b22b51e2a0981df,0xb1ba02ba205202b2,0x1b21b2aa02b1ba0e,0x70f051b0a0a2a2ba,0xf2bac2faa1fab3fa,0xba9c9caf8f26fa03,0x81dfa81df1ea9ca2,0x37faaa3fc81dfaab,0xf2bf90dff90df87f,0xfa9c2b2b9c8b8bea,0xcfad4fc4f1bff31d,0xf8b8ba7fe81df0da,0xbff7f2b091dff81d,0xb9c9c271df2b28fc,0x1df871dfa9c9c2b2,0xcf191dfa7cf6cfb7,0xdf2c491df18fccfb,0xe2b9c2b691df591,0xb9c3ea2b2ba2ba9c,0x9ceb2b9c9ca9c9c2,0x2a22b20e2beb2b9c,0xb20d2b2b2791df2a,0x91df22b2891df2b8,0x2b2aa2a91df22b29,0x29c0e2b1beb2eb1b,0x236f222b2e26b26b,0x6b26b22b6b21b2b2,0x22b2b24c0df2247f,0xdf741dfa2b1b1b2b,0x20e2b22dbf22a051,0x1b2b228cf2a2b21b,0xaa2ba2b2ba22b1b2,0xa0a0a0a0a01b2b1b,0xdf5a00d0a0b91df0,0x5a09caadcf5a0c91,0x51e0aa075f5a0eb,0xa05075fa0a0a09b,0x502b094f0503b2e,0x61df504bf00a075f,0xa075f0e575f52b54,0x1ea02b552b09cf55,506627492395]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 28 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[y1,y2,y0,y3,y4,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 28) (nx := stop_x_9) (decHints stop_P 64 [0xf7c60f7c50f7c2d,0x9d9d7cbd7c70f7c2,0x80f7c81f9d7ccccc,0xfa0f6c6cf0f90f7c,0x2f9dcccc9d0d0db3,0x92f91fa5f82f95fb,0x9dcccc9d9da2fa1f,0x9db0fb1f01fc3f9d,0xfc2fd3f11f9dcccc,878820761025]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 16924527400366178355
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [13, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 17) (p2 := 21) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127481__k13

theorem PEqualNP.Outside.V_meta_127481__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16924527400366178355 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16924527400366178355 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127481__k13.upper, PEqualNP.Outside.V_meta_127481__k13.lower⟩
