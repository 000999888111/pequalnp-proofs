import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128718__k13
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
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)
def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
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
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)


def wBank : List (List Nat) := [[0xc0c0c0c0c0c0c0c0,0xffff0000,0xff000000ff00,0xffc0ffc0ffc0ffc0,0xff000000ff000000,0xff00ff000000ff00,0xf0f00000f0f0000,0xf0f00000f0f00000,0xff00ff00,0xffffffffffff0000,0xffff000000000000,0x3030303030303030,0xffffc0c0ffffc0c0,0xffffaaaaaaaaaaaa,0x2222222222222222,0xffff00000000],[0x3f003f003f003f00,0xffffffffc0c0c0c0,0xff00ff0000000000,0x5555555540404040,0xaa00aa00aa00aa,0xffff0000ffffff00,0xd0d0d0d0d0d0d0d0,0xeeeeeeeeeeeeeeee,0x5050505050505050,0xafafaaaaafafaaaa,0xffc0ffc0c0c0c0c0,0xa0a0a0a0a0a0a0a0,0x3333000033330000,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xffc0ffc0],[0xf000f000f000f000,0xffffff00,0x5555555550505050,0xf000f000f000f0,0xffffccccffffcccc,0xff00ff00ffffff00,0xffc0ffc000000000,0xccccffccccccffcc,0xf0f00000f0f0,0x8888888888888888,0xaa00aa00aa00aa00,0xffffffffaaaaaaaa,0xffaaffaaffaaffaa,0xffff000000ff0000,0xffccccccffcccccc,0xffccffccffccffcc],[0x3f3f00003f3f0000,0xfffffffff0f0f0f0,0xcc00cc00cc00cc,0xffc00000ffc0,0xf00ff000f00ff00,0xff00,0xb0b0b0b0b0b0b0b0,0xf0f0c0c0f0f0c0c0,0xcceecceecceeccee,0xffc0ffc00000ffc0,0xffc0ffc0c0c0ffc0,0xf0f0f0f0,0xc0c0ffc0c0c0ffc0,0x5540554040404040,0xff000000ff00ff00,0xcccc0000cccc],[0xcccc0000cccc0000,0xffffc0c0c0c0c0c0,0xbfbfaaaabfbfaaaa,0x3322332233223322,0x4444444444444444,0xcc00cc00cc00cc00,0x4040555540404040,0xffffc0c0,0xf00ff000000ff00,0xffffffff0000,0xf0f00000ffff0000,0xfffff000fffff000,0xff000000ff0000,0xffff00ccffff00cc,0xf000f000f000f00,0xc0c0ffffc0c0c0c0],[0xff0000ffff0000,0xffc0c0c0ffc0c0c0,0xffff0000f0f00000,0xffffffff0000ff00,0xcccccccc,0xaa88aa88aa88aa88,0x5540554055405540,0x3300330033003300,0xcfcfc0c0cfcfc0c0,0xf0f0f000f0f0f000,0xfff00000fff00000,0xff00ff00ff000000,0xff00ff00ff00,0xffffffffff00ff00,0xff22ff22ff22ff22,0xffff0000003f0000],[0xff000000,0xf000f0f0f0f0f0,0xfff0ff00fff0ff00,0x5544554455445544,0xffffaaaaffffaaaa,0xf000f0f0f000f0,0xfff0fff0,0xf0f000f0f0f000f0,0xffff000033330000,0xfff00000fff0,0xc0c0c0c0c0c0c0c,0xfff0fff0fff0fff0,0x1010101010101010,0xecececececececec,0x2020202020202020,0x3f003f00],[0xfff0fff0f0f0f0f0,0xf0f0f0f00000f0f0,0xfff00000fff0000,0xffff0000ffffcccc,0xffffffff0000cccc,0xfffffffff0f00000,0xc0c0ccccc0c0cccc,0xc0ccc0ccc0ccc0cc,0xccccc0c0ccccc0c0,0xffff00000f0f0000,0xf0f0f0f00000000,0xffc00000ffc00000,0xe0e0e0e0e0e0e0e0,0xdcdcdcdcdcdcdcdc,0xf0f0fff0f0f0fff0,0xffff0000f0f0],[0xffffff00ffff0000,0xffffffff0000f0f0,0xffa0ffa0ffa0ffa0,0xaa80aa80aa80aa80,0x6666666666666666,0xff00cc00ff00cc00,0xcc00ff00cc00ff00,0xffff0000ffffffc0,0x4040554040405540,0xfff0fff0f0f0fff0,0xffffffffffffc0c0,0xffffffffff000000,0xee00ee00ee00ee,0xf2f2f2f2f2f2f2f2,0xff44ff44ff44ff44,0xf030f030f030f030],[0xaaaaaaaabfaabfaa,0xaa80aa80bf80bf80,0xffffc0c000000000,0xfff0ff00ffffff00,0xffffaaaaafafaaaa,0xff00ff00f000f000,0xff00ff00000000,0xbabababababababa,0x3f0000ffff0000,0xfff00000f0f00000,0xff00ff0000003f00,0xffff0000ffff00,0xccccccccc0c0c0c0,0xf0f0f0f0f0f00000,0x22002200220022,0x8a8a8a8a8a8a8a8a],[0xff50ff50ff50ff50,0xaa22aa22aa22aa22,0xffffaaaabbbbaaaa,0x5555555555554040,0xf0ff0f00f0ff0f0,0xfffff0f0,0x3f0000003f00,0xcccccccccccc,0xccc0ccc0ccc0ccc0,0xf0f0f0f0fffff0f0,0xffffffff0f0f0000,0xf0f0f0f000f000f0,0xf000ff00f000ff00,0xcccccccc00000000,0xfafafafafafafafa,0xcc44cc44cc44cc44],[0x50f050f050f050f0,0x5555000055550000,0xffc0ffc0ffc0,0xffff0000c0c0,0xc0c0c0c0ffc0ffc0,0xfffff000,0xff00ffffff00,0xf0f0ff00f0f0ff00,0xcc00cccccccccc,0xffffff0000000000,0x3f0000003f000000,0x5550555055505550,0xc000ff00c000ff00,0xffffffff00cc00cc,0xf0f0000ffff0000,0xfffffffff000f000],[0xffff0000fffff0f0,0xf0f0f0f000000000,0xff444444ff444444,0x50d050d050d050d0,0xdd00dd00dd00dd00,0x2a2a2a2a2a2a2a2a,0x7070707070707070,0x5500550055005500,0xaaaa0000aaaa0000,0xffffc0c0c0ffc0c0,0x3f3f00000000,0xaaaaaaaaffffaaaa,0x3300ff003300ff00,0xffff0000fffff000,0xffff00000fff0000,0xffffffff00f000f0],[0xffffffff00ff0000,0xf000f000,0xf0f00000,0xffff0000ff00,0xff00f000ff00f000,0xffff0f0fffff0000,0xf0f0f000f0f0f0,0xfcfcfcfcfcfcfcfc,0xf050f050f050f050,0x30b030b030b030b0,0x3333002233330022,0xaaa0aaa0aaa0aaa,0xffff00aaffff00aa,0xf0d0f0d0f0d0f0d0,0x33bb00aa33bb00aa,0xffeeffeeffeeffee],[0xeaeaeaeaeaeaeaea,0xaaeeaaeeaaeeaaee,0xffcc0000ffcc,0xa000a000a000a0,0x88aa88aa88aa88aa,0xe0e0e0e0e0e0e0e,0xfafaf0f0fafaf0f0,0x5f4f55404f4f4040,0xffcfffc00f0f0000,0x5550555050505550,0x3f3f00003f3f3f00,0xfff0ff00f0f00000,0xff30ff3030303030,0xf0fffff0f0f0000,0xf0f0fffff0f00000,0x5540554040405540],[0xf0f00000f0f0ff00,0xff0000000000ff00,0xffff0000ffff3f00,0xffffffffafafaaaa,0xffff303030303030,0x3f003f0000000000,0xff00ff00c000c000,0xff0f00000f0f0000,0xc0c0c0c0ffffc0c0,0xbfaaaaaabfaaaaaa,0xaaaaaaaaafafaaaa,0xff00ff000f00ff00,0xf000f0000000f000,0xff330000ff330000,0xf0f0000,0xf0f0f0f0fff0fff0],[0x33330000ffff0000,0xf0000000f000,0x3f3f3f3f00000000,0xf0f0f0f0f000f000,0xffff0000ff000000,0xf0fffff00000000,0xff00c000ff00c000,0xcccccccc0000cccc,0xa0a0a0a0a0a0a0a,0xff888888ff888888,0xffaacc88ffaacc88,0x8888ff888888ff88,0xccccffeeccccffee,0xffaa00aaffaa00aa,0xcc88cc88cc88cc88,0xffaa0000ffaa],[0x4c4c4c4c4c4c4c4c,0x2200220022002200,0xeecceecceecceecc,0xf0c0f0c0f0c0f0c0,0xffcc0000ffcc0000,0xffffaaaaaabfaaaa,0xaa80aa8080808080,0xffffffc0ffff0000,0xfafaaaaaffffaaaa,0x3f003f0000003f00,0xffffffc0ffffc0c0,0xaa00aa00bf00bf00,0xaaaa0000bfbf0000,0xffff5555ffff4040,0xff0fff000f0f0000,0xff000000ffffff00],[0xffff00000000ff00,0xaaaaaaaaaaaaffaa,0xb0b0a0a0b0b0a0a0,0xf00ff00,0xffff5555ffff5050,0x505050505050,0xaf00aa00af00aa,0xcccc00cccccc00cc,0xff000f00ff00,0xc000c0c0c0c0c0,0xff00ff00f000ff00,0xf000f000f0f0f000,0xf000f000fffff000,0xff00ff0000000f00,0xff00ff00ffff0000,0xf0f0],[0xf0f0f0f0f0f0000,0xfff0,0xf000f00,0xcccc0000,0xff00ff000f000f00,0xff00ff0033003300,0xfff00000,0xf300f300f300f300,0xffff00f0ffff00f0,0xffffffffcccc0000,0xc0c0c0c0cccccccc,0xff000000ffff0000,0xfffff0f0ffff0000,0xf0f00000f0f0f0f0,0xf0000000f0000000,0xfff0f0f0fff0f0f0],[0x3322002233220022,0xffeecceeffeeccee,0x9090909090909090,0x2f002f002f002f00,0xc0c0f0c0c0c0f0c0,0x3310331033103310,0xffeeccccffeecccc,0x4444554444445544,0x44ee44ee44ee44ee,0x5070507050705070,0x8888aa888888aa88,0xc0eac0eac0eac0ea,0xffd0ffd0ffd0ffd0,0xee44ee44ee44ee44,0xffddccccffddcccc,0xe2e2e2e2e2e2e2e2],[0x55aa55aa55aa55aa,0xddccddccddccddcc,0xff55cc44ff55cc44,0xbbaabbaabbaabbaa,0xf0a0f0a0f0a0f0a0,0xffaa0000ffaa0000,0x8080808080808080,0xfaaafaaafaaafaaa,0xff88ff88ff88ff88,0xcc88ffaacc88ffaa,0xff550000ff550000,0xee00ee00ee00ee00,0x30003000300030,0xaaaa0000aaaa,0xf3f3f0f0f3f3f0f0,0x5555505055555050],[0xbf80aa80bf80bf80,0x4f4f55554f4f4040,0x3f303f3030303f30,0xff00aa00bb00aa00,0xffffffffc0c0,0xf0fffff0f0fc0c0,0xaaaaffffffffaaaa,0xfff0ff00f0f0ff00,0xffccffccccccffcc,0xffaaffaaffffaaaa,0xaaffaaaaffffaaaa,0x50505050,0x55550000,0x444444444444,0xfffff0f00000f0f0,0xffffaaaaaaafaaaa],[0xccffff00cc00cc,0xf0ffff00f000f0,0xf0f0000ff0fff00,0xf0f00000fff0ff00,0xccccc0c0cccc,0xf000fffff000,0x5050555050505550,0xffff000000f0,0xffafaaaaafafaaaa,0xff00c0ffffc0c0,0xf000f0000000f00,0xf0f00000f0f0f00,0xc0ff0000ffff0000,0xffff0000c0ff0000,0xffff3f00ffff0000,0x4444444440404040],[0xc0ffc0c0ffffc0c0,0xf0f00000f0f0f000,0xff00ff00c000ff00,0xffc00000ffc0ffc0,0xffc0ffc0ffc0c0c0,0xc0c0c0c0ccccc0c0,0xccccccccc0c0cccc,0xccccccccc0ccc0cc,0xff00ff0000ffff00,0xff00ff00f0f0ff00,0xffff000000ffff00,0xffff0000f0000000,0xfff0f0f0f0f0f0f0,0xaaaaaaaaafaaafaa,0xaaaaaaaabfbfaaaa,0xffffffff00af00aa],[0xbf00aa00bf00aa00,0xffffcccccfcfcccc,0xff00ff00ff0000,0xffff00ff00000000,0xff0000,0x3f3f0000,0xffffff00000000,0xffff0000000f0000,0xffff0000fffffff0,0xf000f0ffff00f0,0xff00ff003300ff00,0xffffff000000ff00,0xffff00cc,0xf0000000f00,0xf0f0f0f0f0f0,0xff0000000000],[0xff00ccccffcc,0xf000f00ff00ff00,0xf0ff0000f0ff0000,0xff000f00ff000f00,0xff003300ff003300,0xfff0fff000000000,0xffffffff0000fff0,0xcc00cccccc00cc,0xffff00f0fffff0f0,0xf0000000f000000,0x3030f0f03030f0f0,0xf000f0f0f000f0f0,0xf000ff000000ff00,0xcc00ff000000ff00,0x3f3f3f3f3f3f0000,0xff0f0000ff0f0000],[0xffff0000c0c00000,0xffff00ffffff0000,0xffffffff3f3f0000,0xffffffff0fff0000,0xf0f03030f0f03030,0xf0f0f0f030303030,0xfffffffffffff0f0,0xff00000000000000,0xff00f0f0ff00f0f0,0xff00ff000000f000,0xffffffffffffff00,0xfffffffffff00000,0xfc00fc00fc00fc,0x22332200223322,0xff44cc44ff44cc44,0xffaaccaaffaaccaa],[0xbababa00bababa,0xf2f2f200f2f2f2,0x10b010b010b010b0,0xb2b2b2b2b2b2b2b2,0x33aa00aa33aa00aa,0xf6f6f6f6f6f6f6f6,0x6c6c6c6c6c6c6c6c,0xbaba00bababa00ba,0xd0d0f0d0d0d0f0d0,0xcceeffeecceeffee,0xdd22dd22dd22dd22,0xf0d0d0d0f0d0d0d0,0x332200003322,0xff440000ff44,0x22222200222222,0x30303000303030],[0x33aa33aa33aa33aa,0xaaffaa00aaffaa,0xb000b000b000b0,0xba00ba00ba00ba,0xccffcc00ccffcc,0xd000d000d000d0,0x10f010f010f010f0,0x2222002222220022,0xd0f0d0f0d0f0d0f0,0x3010301030103010,0x3020302030203020,0x3030003030300030,0x3222322232223222,0x3311000033110000,0x3320332033203320,0x3322000033220000],[0x3f2a3f2a3f2a3f2a,0x4444ff444444ff44,0x50dc50dc50dc50dc,0x55cc55cc55cc55cc,0x5f4c5f4c5f4c5f4c,0x7722772277227722,0xa020a020a020a020,0xa080a080a080a080,0xff80ff80ff80ff80,0xa0b0a0b0a0b0a0b0,0xa0e0a0e0a0e0a0e0,0xa0eca0eca0eca0ec,0xa888a888a888a888,0xaa20aa20aa20aa20,0xfaf2faf2faf2faf2,0xaa8aaa8aaa8aaa8a],[0xaf8caf8caf8caf8c,0xb000b000b000b000,0xc0d0c0d0c0d0c0d0,0xc0e0c0e0c0e0c0e0,0xeeeeffeeeeeeffee,0xccdcccdcccdcccdc,0xccecccecccecccec,0xffffcceeffffccee,0xceeeceeeceeeceee,0xd000d000d000d000,0xdd88dd88dd88dd88,0xffcc00ccffcc00cc,0xffeeeeeeffeeeeee,0xff440000ff440000,0x50005000500050,0x22aa22aa22aa22aa],[0x30f030f030f030f0,0x8c8c8c8c8c8c8c8c,0xbb00bb00bb00bb00,0xeeaaeeaaeeaaeeaa,0xfcccfcccfcccfccc,0xff30ff30ff30ff30,0xc0c0e0e0c0c0e0e,0x2200330022003300,0xaa00bb00aa00bb00,0xeeccffcceeccffcc,0x5555444455554444,0xaa00ff00aa00ff00,0xcccceeeecccceeee,0xddddccccddddcccc,0xeeeecccceeeecccc,0x3333330033333300],[0xffff3300ffff3300,0xcfcfcccccfcfcccc,0xbfbfaaaabfbfbfaa,0xfff0ff00f0f03f00,0xaf8faa808f8f8080,0x50505550,0xaaaaffffaaaaaaaa,0x3f3fffffc0c0,0x30003030300030,0x300030f0f00030,0x3f00003f3f3f00,0xcf00c0cfcfc0c0,0xaaaa8080bfbf8080,0xeac0eac0ffc0ffc0,0xeaeac0c0ffffc0c0,0xffffd5d5ffffc0c0],[0xff00ff0030003f00,0xf0f03f3ff0f00000,0xffcfffc0cfcfc0c0,0xffc0eac0ffc0eac0,0xffff00,0xcfcfc0c0,0xf0f0fff0,0xaaffffffaaaaaaaa,0xf0f0f0f00000fff0,0xff50ff50,0xfff0ff00,0xffff5050,0x5555555500000000,0xaaaaaaaaafafafaa,0x555055505550,0xc0c0c0c0c0c0],[0xffff00ffffff00,0xffc000c0ffc000c0,0xf0ffff00f0ffff00,0xff550000ff50,0xffffaaafaaaaaaaa,0xff00ffffffffff00,0x50005050500050,0xc0ffc000c0ffc0,0xff0000fffff000,0xff00ff00ffff00,0xffffffff00ffff00,0xffffffff000000,0xf00f0000f00f000,0xafaaffaaaaaaffaa,0xc0cc00cccccc00cc,0xf0f0a0a0f0f0a0a],[0xf0f0f0f0f0ff0f0,0xfcf00cccfcfcccc,0xff0f0f00ff0f0f0,0x3f00ff000000ff00,0x3f3f0000ff3fff00,0x40cc44cc40cc44cc,0x4444cccc4040cccc,0x44cc44cc40cc40cc,0x5050505000005050,0x5050505055555050,0xffff0000ffff5050,0xffff0055ffff0050,0xffff4444ffff4040,0xffff8888ffff8c8c,0xffffaa00ffffaf00,0x8c8c8888cccccccc],[0xaaaaaaaafafaaaaa,0xaaaaaaaaffaaaaaa,0xafaaafaaaaaaafaa,0xc0c0ffc0ffc0ffc0,0xcf00c000cf00c000,0xcfcfc0c000000000,0xffc0c0c0ffc0ffc0,0xffffc000ffffff00,0xffffc0c000ff00c0,0xffffc0c0ffffffc0,0xffffff00ffffc000,0xffc0ffc0ffc00000,0xc0c0ccccc0c0c0cc,0xc0ccc0ccccccc0cc,0xccc0ccc0c0c0ccc0,0xf030f0303030f030],[0xf0f000c0ffff00cc,0xf0f00ff0f0f00ff0,0xf0f0f0f00f0ff0f0,0xf0f0f0f00ff00ff0,0xf0fc00ccffff00cc,0xfaaafaaaaaaafaaa,0xffffff0000ffff00,0xffff0000f0f0c0c0,0xffff0000f0f0f000,0xffff0000f0fff000,0xffff00ccf0f000c0,0xffff00ccf0fc00cc,0xffff00ff0000ff00,0xf0f0c0c0c0c0c0c0,0xff33f03033333030,0xffc0ffccc0c0cccc],[0xffccffc0ccccc0c0,0xffccffccc0ccc0cc,0xffff30303f3f3030,0xffffffc0ffc0ffc0,0xffffc0ccc0ccc0cc,0xffffccccc0c0cccc,0xaf00aa00ff00ff00,0xaf00ff00af00ff00,0xff50ff5500000000,0xff50ff00ff50ff00,0xff50ff55ff00ff00,0xafafaaaaafafaeae,0xafafaaaaafafafaa,0xafafaaaeafafaaae,0xafffaaaaafafaaaa,0xccccc8c8c8c8c8c8],[0xefefaaaaafafaaaa,0xf0f0b0b0b0b0b0b0,0xf0f0f0a0f0a0f0a0,0xff00ff00aa00ff00,0xffaaaaaaafaaaaaa,0xffaaaaaabbaaaaaa,0xfffaaaaaaaaaaaaa,0xffffaaaaaeaeaaaa,0xffffaaaaafaaaaaa,0xff00ff00ff55ff00,0xf0f0f00,0xfff0000,0x3300ff00,0xafafaaaa,0xf000ff00,0xff000f00],[0xff003300,0xff00f000,0xf0f00000fff0,0x33330000ff330000,0xc0c0c0c0ccc0ccc0,0xf0f00000fff00000,0xf0f0f0f0ff00ff00,0xffff0000f0ff0000,0xffff0000ff00ff00,0xffff0000ffff0f00,0xffffccccffff00cc,0xff0f0000,0xff330000,0xf000f000ff00f000,0xff00ff00ff0fff00,0xff00ff00ffccff00],[0xff00ff00fff0ff00,0xffff00f0,0xffff0c0c,0xffff0f00,0xf0f0f0f0fffffff0,0xf000000ff00,0x33000000ff00,0x550055005500,0x555500005050,0xccccff00ffcc,0xf0000000ff00,0xf0f0ff00fff0,0xf0f0fffff0f0,0xff0000000f00,0xff0000003300,0xff000000f000],[0xffffff0000ff00,0xc0c0ccc0c0c0ccc0,0xcccc00cccccccccc,0xccccc0ccccccc0cc,0xf0f000f0f0f0f0f0,0xfff000f0fff000f0,0xf0f0fff0f0f0f0f0,0xff00cc00ff00,0xff00f000ff00,0xff00f0f0fff0,0xfff000000000,0xffff000f00000000,0xfff0fff0fff0,0xffff000000cc,0xffff00000c0c,0xffff00000f00],[0xffff0000f000,0xfffff00000000,0x30003030303030,0x55005500500050,0xcc00ccffff00cc,0xcccccccccccccc,0xf0f0f0f0f0f0f0,0xff00000fff0000,0xff00f0fffff0f0,0xffffff00f0f0f0,0xffffff00ff0000,0xf000000ff000000,0xf000f000f00ff00,0xf00ff0000000000,0xf0f00000f0f0c0c,0xf0f00000fff0000],[0xf0f0000cfcf0000,0xf0f0000cfcfcccc,0xf0f0000ff0f0000,0xf0f000c0f0f000c,0xf0fcfcf0000cccc,0xf0fff0f0000ff00,0xfcf00000fcf0000,0xfcf00cc0fcf00cc,0xfcf0fcf00cc00cc,0xfff000000ff0000,0xfff00000f0f0000,0xfff00ff0f0f0000,0xfff0f0f00ff0000,0xfff0fff0fff0000,0x33000000ff000000,0x33333030fffff0f0],[0x3333ffff3030f0f0,0x4040444440404444,0x5000550050005500,0x5050000050500000,0x5050555500000000,0x5500550050005000,0x5555000050500000,0x888888888c8c8c8c,0xaa00aa00af00af00,0xaaaa0000afaf0000,0xff55ff55ff50ff50,0x5555555555555050,0x8c8c88888c8c8888,0xc000c000ff00ff00,0xc0c00000ffff0000,0xffff3f3fffff0000],[0xc0c0c0c0c0c0cccc,0xc0ccccccc0cccccc,0xcc00cc000000cc00,0xccc0c0c0ccc0c0c0,0xcccc0000ffccff00,0xccccccccccccc0c0,0xccccffcc0000ff00,0xcfcf00000f0f0000,0xcfcf0f0fcccc0000,0xcfcfcccc0f0f0000,0xf0000000ff000000,0xf0000000ffff0000,0xffff0fffffff0000,0xf000f000f000ff00,0xf000fffff000f000,0xf0f0f000ffffff00],[0xf0f0f0f0f0f000f0,0xf0f0f0f0f0f0f000,0xf0f0fff00000ff00,0xf0f0fffff000ff00,0xff0000000f000000,0xff00000033000000,0xff000000f0000000,0xff000000ff000f00,0xff000000ff00cc00,0xff000000ff00f000,0xff000000ffcccccc,0xff000000fff0f0f0,0xff000f00ff000000,0xff00cc00ff000000,0xff00f000ff000000,0xff00f000fffff0f0],[0xff00ff000000cc00,0xff00ff000f000000,0xff00ff00cc000000,0xff00ff00f0000000,0xff00ff00ff00f000,0xff00ffcc0000cccc,0xff00fff00000f0f0,0xff00fffff000f0f0,0xff00ffffff000000,0xff0f0f0fff000000,0xff0fff0fff0f0000,0xff33f030ff33f030,0xff33ff33f030f030,0xff33ff33ff330000,0xffccccccff000000,0xffccff00cccc0000],[0xfff0000000000000,0xfff00000fff0fff0,0xfff0f0f0ff000000,0xfff0fff00000fff0,0xfff0fff0fff00000,0xffff000000cc0000,0xffff000000f00000,0xffff00000c0c0000,0xffff00000f000000,0xffffff00fff0ff00,0xffff00cc00000000,0xffff00cc00cc00cc,0xffff00f000f000f0,0xffff00fff0f000f0,0xffff3030fffff0f0,0xffff3333f0f03030],[0xfffff00000000000,0xfffff000f000f000,0xfffff000fffff0f0,0xfffff000ffffff00,0xfffff030fffff030,0xfffff0f000ff00f0,0xfffff0f033333030,0xfffff0f0ff00f000,0xfffff0f0ffff00f0,0xfffff0f0ffff3030,0xfffff0f0fffff000,0xffffff00f0f0f000,0xffffff00fffff000,0xffffffff0000f000,0xffffffff00f0f0f0,0xffffffff3030f0f0],[0xfffffffff0000000,0xfffffffff000f0f0,0xfffffffff000ff00,0xfffffffff030f030,0xfffffffff0f000f0,0xfffffffff0f03030,0xfffffffff0f0f000,0xfffffffff0ff0000,0xfffffffff3f30000,0xffffffffff00f000,0xffffffffff0f0000,0xffffffffff330000,0xffffffffffff00cc,0xffffffffffff00f0,0xfffffffffffff000,0xf030f03030303030],[0xf0f0303030303030,0xaf00aa00af00aa00,0xafaaaaaaafaaaaaa,0xafafaaaa00000000,0xffafffaaffafffaa,0xffaaaaaaaaaaaaaa,0xfffffafafafafafa,0xffffffaaffaaffaa,0xcccc,0xcc00cc00,0xcccccccc00cc00cc,0xcc000000cc00,0xffff0f0f00000000,0xcccccc00cccccc,0xfff0fff00000000,0x30303030f0f0f0f0],[0x33003300ff00ff00,0xcc000000cc000000,0xcccccccccccc0000,0xf000f000f0f0f0f0,0xf000f000ff00ff00,0xf3f30000f3f30000,0xffff0c0cffff0c0c,0xffff0f00ffff0f00,0xffffccccffff0000,0xffffffff0c0c0c0c,0xffffffff0f000f00]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1a1a1a1a1a1a1a1a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,0x10]
def n1_QM : List Nat := [1,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 31 3 5 32 0x421 0x7fff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x2e2e2e2e2e2e2e2e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x20]
def n2_QM : List Nat := [1,0x10,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d2_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_0 : LevelN true n2_T 2 n2_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 1) rfl rfl (by decide +kernel)
def n2_d2 : List (List Nat) := n2_d2_0
theorem n2_l2 : LevelN true n2_T 2 n2_d2 := n2_l2_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 3 := lowSearch n2_B n2_l2 (by decide +kernel)

def n3_T : Nat := 0x3e3e3e3e3e3e3e3e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,0x10,0x20]
def n3_QM : List Nat := [1,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 7 5 3 8 0x1249 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x8282828282828282
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,0x80]
def n4_QM : List Nat := [1,4,8,0x10,0x20,0x40]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 63 2 6 64 0x41 0xfff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := decStates n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x1e0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0xacacacacacacacac
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [4,8,0x20,0x80]
def n5_QM : List Nat := [1,2,0x10,0x40]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d2_0 := decStates n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 3 := lowSearch n5_B n5_l2 (by decide +kernel)

def n6_T : Nat := 0x2e002e002e002e
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x20]
def n6_QM : List Nat := [1,0x10,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n6_d3_0 := decStates n6_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n8_T : Nat := 0x25e025e025e025e
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xff00ff00ff00ff,4,[1,0,2],false),(0x33003300330033,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n8_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n8_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n8_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n8_B n0_B n0_L (by decide +kernel)
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,0x10,0x40,0x200]
def n8_QM : List Nat := [1,0x20,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n8_d3_0 := decStates n8_I wBank 10 2 [0x35d082935dbc25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxHeartbeats 0 in
theorem n8_len3 : 2 = n8_d3.length := by decide +kernel
def n8_d4_0 := decStates n8_I wBank 10 3 [0xd71d2b87d081f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4_0 : LevelN true n8_T 4 n8_d4_0 := levelStep_fast (nl := 2) (nx := n8_x3) (decHints n8_P 9 [0x541400313]) n8_cfg n8_l3 n8_len3 rfl (by decide +kernel)
def n8_d4 : List (List Nat) := n8_d4_0
theorem n8_l4 : LevelN true n8_T 4 n8_d4 := n8_l4_0
def n8_x4 := toC16 n8_d4
set_option maxHeartbeats 0 in
theorem n8_len4 : 3 = n8_d4.length := by decide +kernel
def n8_d5_0 := decStates n8_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l5_0 : LevelN true n8_T 5 n8_d5_0 := levelStep_fast (nl := 3) (nx := n8_x4) (decHints n8_P 17 [0x4e06001e215311e0,0x2121]) n8_cfg n8_l4 n8_len4 rfl (by decide +kernel)
def n8_d5 : List (List Nat) := n8_d5_0
theorem n8_l5 : LevelN true n8_T 5 n8_d5 := n8_l5_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 6 := lowSearch n8_B n8_l5 (by decide +kernel)

def n9_T : Nat := 0x2ca02ca02ca02ca
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n9_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n9_B n5_B n5_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,0x40,0x80,0x200]
def n9_QM : List Nat := [1,4,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0,3,1,2]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d3_0 := decStates n9_I wBank 10 2 [0x420783217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxHeartbeats 0 in
theorem n9_len3 : 2 = n9_d3.length := by decide +kernel
def n9_d4_0 := decStates n9_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 := levelStep_fast (nl := 2) (nx := n9_x3) (decHints n9_P 4 [0x3210]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 := lowSearch n9_B n9_l4 (by decide +kernel)

def n10_T : Nat := 0xaca0aca0aca0aca
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0xff00ff00ff00ff,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n10_B n5_B n5_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,0x40,0x80,0x200,0x800]
def n10_QM : List Nat := [1,4,0x10,0x20,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d3_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 1 [0]) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 := lowSearch n10_B n10_l3 (by decide +kernel)

def n11_T : Nat := 0xbf80bf80bf80bf8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0x5555555555555555,4,[2,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0xcccccccccccccccc,3,[0,2,3],false),(0x1111111111111111,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n11_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n11_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n11_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n11_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n11_B n0_B n0_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x100,0x200,0x800]
def n11_QM : List Nat := [1,2,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0,2,3,4,1,7,6,5]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d4_0 := decStates n11_I wBank 10 3 [0xd71d1ac7c4e1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 6 [0x212211]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_d4 : List (List Nat) := n11_d4_0
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := n11_l4_0
def n11_x4 := toC16 n11_d4
set_option maxHeartbeats 0 in
theorem n11_len4 : 3 = n11_d4.length := by decide +kernel
def n11_d5_0 := decStates n11_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l5_0 : LevelN true n11_T 5 n11_d5_0 := levelStep_fast (nl := 3) (nx := n11_x4) (decHints n11_P 22 [0x1335214e040042e0,0x71612323]) n11_cfg n11_l4 n11_len4 rfl (by decide +kernel)
def n11_d5 : List (List Nat) := n11_d5_0
theorem n11_l5 : LevelN true n11_T 5 n11_d5 := n11_l5_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 6 := lowSearch n11_B n11_l5 (by decide +kernel)

def n12_T : Nat := 0x8890889088908890
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true),(0xff00ff00ff00ff,4,[2,0,1],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 4) n12_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n12_B n4_B n4_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[0]],[4,7,11,15],[0,1,2,3,5,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [0x10,0x80,0x800,0x8000]
def n12_QM : List Nat := [1,2,4,8,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0,1,2,4,6,3,5]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d3_0 := decStates n12_I wBank 10 3 [0x1785c361b05c292c,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 0 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxHeartbeats 0 in
theorem n12_len3 : 3 = n12_d3.length := by decide +kernel
def n12_d4_0 := decStates n12_I wBank 10 3 [0x171f0a47c0e1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 := levelStep_fast (nl := 3) (nx := n12_x3) (decHints n12_P 6 [0x221340]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
def n12_x4 := toC16 n12_d4
set_option maxHeartbeats 0 in
theorem n12_len4 : 3 = n12_d4.length := by decide +kernel
def n12_d5_0 := decStates n12_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5_0 : LevelN true n12_T 5 n12_d5_0 := levelStep_fast (nl := 3) (nx := n12_x4) (decHints n12_P 16 [0x1e11e01e11e06235,0x11e0]) n12_cfg n12_l4 n12_len4 rfl (by decide +kernel)
def n12_d5 : List (List Nat) := n12_d5_0
theorem n12_l5 : LevelN true n12_T 5 n12_d5 := n12_l5_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 6 := lowSearch n12_B n12_l5 (by decide +kernel)

def n13_T : Nat := 0x88a088a088a088a0
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [0x20,0x80,0x800,0x8000]
def n13_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d3_0 := decStates n13_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 := lowSearch n13_B n13_l3 (by decide +kernel)

def n14_T : Nat := 0x88a288a288a288a2
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n14_B n4_B n4_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,5,7,11,15],[0,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,0x20,0x80,0x800,0x8000]
def n14_QM : List Nat := [1,4,8,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d4_0 := decStates n14_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 2 [0x7e0]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 := lowSearch n14_B n14_l4 (by decide +kernel)

def n15_T : Nat := 0x88b888b888b888b8
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n15_B n5_B n5_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,0x10,0x20,0x80,0x800,0x8000]
def n15_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d3_0 := decStates n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 1 [0]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 := lowSearch n15_B n15_l3 (by decide +kernel)

def n16_T : Nat := 0x88ba88ba88ba88ba
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,0x10,0x20,0x80,0x800,0x8000]
def n16_QM : List Nat := [1,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d3_0 := decStates n16_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 0 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 := lowSearch n16_B n16_l3 (by decide +kernel)

def n17_T : Nat := 0xa8aca8aca8aca8ac
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,0x20,0x80,0x800,0x2000,0x8000]
def n17_QM : List Nat := [1,2,0x10,0x40,0x100,0x200,0x400,0x1000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 := lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0xa8d8a8d8a8d8a8d8
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0x3333333333333333,4,[2,0,3],false),(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true),(0xff00ff00ff00ff,3,[1,2,0],false),(0x3030303030303030,3,[0,3],true)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n18_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n18_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n18_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n18_B n0_B n0_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[3,4,6,7,11,13,15],[0,1,2,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [8,0x10,0x40,0x80,0x800,0x2000,0x8000]
def n18_QM : List Nat := [1,2,4,0x20,0x100,0x200,0x400,0x1000,0x4000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0,1,5,3,4,2,6]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d3_0 := decStates n18_I wBank 10 2 [0x3606c431d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 0 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxHeartbeats 0 in
theorem n18_len3 : 2 = n18_d3.length := by decide +kernel
def n18_d4_0 := decStates n18_I wBank 10 3 [0x2c1f03874141f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 := levelStep_fast (nl := 2) (nx := n18_x3) (decHints n18_P 8 [0x40330021]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxHeartbeats 0 in
theorem n18_len4 : 3 = n18_d4.length := by decide +kernel
def n18_d5_0 := decStates n18_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 := levelStep_fast (nl := 3) (nx := n18_x4) (decHints n18_P 14 [0x15e054651e1021e0,0x3e]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 := lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0xa8eca8eca8eca8ec
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n19_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d3_0 := decStates n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 0 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 := lowSearch n19_B n19_l3 (by decide +kernel)

def n21_T : Nat := 0xaafcaafcaafcaafc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n21_B n5_B n5_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[1]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d3_0 := decStates n21_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 1 [0]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 := lowSearch n21_B n21_l3 (by decide +kernel)

def n22_T : Nat := 0xacccacccacccaccc
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n22_B n5_B n5_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[2]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,2,0x10,0x20,0x100,0x200,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d3_0 := decStates n22_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 1 [0]) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 := lowSearch n22_B n22_l3 (by decide +kernel)

def n23_T : Nat := 0xeac8eac8eac8eac8
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n23_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d3_0 := decStates n23_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 0 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 := lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0xeacaeacaeacaeaca
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n24_QM : List Nat := [1,4,0x10,0x20,0x100,0x400,0x1000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d3_0 := decStates n24_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 0 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 := lowSearch n24_B n24_l3 (by decide +kernel)

def n26_T : Nat := 0x8890ba908890ba90
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,9,25)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[4,3,1,0],true),(0xffff0000ffff,6,[0,3,2,1],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f00000f0f00000,4,[3,0,1],true),(0xff000000ff0000,4,[2,0,1],false),(0xf0000000f00000,3,[0,1],true),(0x3333333333333333,5,[2,3,0,4],false),(0xf000f000f000f000,3,[4,1,0],true),(0x333300003333,3,[3,2,0],false),(0xf0000000f0,3,[0,1],true),(0x3030303030303030,3,[4,0,3],true),(0xf0f00000f0f0,4,[1,3,0],true),(0xaaaaaaaaaaaaaaaa,4,[1,3,2,4],false),(0xff000000ff,4,[2,0,1],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 4) n26_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 16) n26_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 20) n26_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 16) n26_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 20) n26_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 12) n26_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n26_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n4_B n4_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(2,1,3)]),(7,[]),(2,[(2,0,1),(1,3,4)]),(2,[(2,0,1),(2,2,4)]),(8,[]),(1,[(2,0,1)]),(2,[(3,0,1)]),(2,[(1,0,1)]),(2,[(3,0,1),(2,2,4)]),(2,[(0,0,1)]),(2,[(2,0,1)]),(1,[(2,0,3)]),(1,[(2,0,3),(2,2,4)]),(1,[(1,0,3)]),(1,[(1,0,3),(3,1,4)]),(6,[]),(9,[]),(10,[]),(11,[]),(6,[(2,0,2)]),(12,[]),(13,[]),(0,[(1,1,2)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(2,[(3,0,1),(1,3,4)]),(2,[(0,0,1),(1,0,1)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[4,7,9,11,12,13,15,20,23,27,31],[0,1,2,3,5,6,8,10,14,16,17,18,19,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [0x10,0x80,0x200,0x800,0x1000,0x2000,0x8000,0x100000,0x800000,0x8000000,0x80000000]
def n26_QM : List Nat := [1,2,4,8,0x20,0x40,0x100,0x400,0x4000,0x10000,0x20000,0x40000,0x80000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 33 33 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[4,21,5,0,7,1,3,2,10,26,23,6,24,25,27,22],[29,11,17,18,19,9,13,16,30,35,34,39,38,20,85,48],[33,36,37,43,8,40,14,146,15,92,154,165,151,42,50,153],[97,116,12,68,84,109,149,148,44,52,45,49,104,53,143,51],[162,170,70,75,78,131,130,110,118,126,89,166,152,41,138,168],[161,61,87,46,101,102,98,54,59,159,56,64,83,82,74,145],[81,86,94,90,69,125,28,91,108,128,139,142,164,158,99,55],[129,58,60,63,66,67,119,72,121,76,71,73,171,79,77,156],[93,132,103,111,163,105,127,134,135,137,100,346,380,397,242,199],[198,140,167,96,57,169,47,124,120,122,117,144,80,95,115,172],[106,107,114,123,133,113,62,155,136,88,374,176,208,184,174,272],[175,179,217,318,218,209,244,266,265,427,141,160,147,150,157,65],[112,228,192,225,223,196,222,197,232,177,178,180,193,190,189,202],[200,194,206,214,212,213,216,227,219,255,234,429,31,182,221,323],[229,314,320,231,203,181,173,388,185,183,201,191,188,205,204,220],[215,226,211,224,245,256,336,260,321,276,269,296,301,300,306,315],[334,210,207,233,261,271,319,358,371,432,373]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n26_d3_0 := decStates n26_I wBank 10 8 [0x38c80206c1501c80,0x2082702cc2610540,0x21060c188da36492,0x210c83d9060c1880,0x101620cc402054]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 0 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxHeartbeats 0 in
theorem n26_len3 : 8 = n26_d3.length := by decide +kernel
def n26_d4_0 := decStates n26_I wBank 10 140 [0x2c023186c0700469,0x18c8206002319040,0x69860112c0306002,0x31016008c6420044,0x40666317816008c6,0x6f45e4293c4700c1,0x70286525c23050e4,0x238086c828630b80,0x60b829050caa0028,0x1b028630109f050c,0x43185c5782865010,0x4730814238080b02,0x423a120a11dbe050,0xa11dbf0508e8502,0x50caa082847144,0x2f01097050cc1707,0x62308e4291847700,0x1b1b65a039c12585,0x71b09a0b038361a4,0x1508807211c21d84,0x62c8483181c6c010,0x780b82a038caa101,0x1b01c690d82a038,0x16038d2e181c5901,0x207134c20389a170,0x433185c4681c6914,0x4160700b348080b2,0x16059347c0700b34,0xb3484e0d816694,0xa59370d92584ea2,0x48610c8ea00bc165,0x1a860864d09c4326,0x6c518432685c219,0x526e8384b05c5507,0x4af3689a0b82c0e1,0xe16388470e0da26,0x66c0bcde238586f1,0x64022904705c2751,0x83060b4018ac0c1,0xc1a40320c1839,0x18318780c12c270,0x3063144182580602,0x49601a925300c7b0,0x4647238b02980861,0x842c82c31968861,0x2c421642a210b8a1,0x48d210b2021084d0,0x2932b8c3d714842c,0x170a8294205c150,0x164d05c27528d802,0x2a318704f970174,0x1c040582a318081b,0x48e84854473082a2,0x65a1ec832380841,0x552d10a2a91c162,0x4e1b124270d89a0b,0x64709c9726b8e2f0,0x62382c4312c0452,0x25791cdf2188e2f1,0x1609c968621c4d43,0x62f04e4772027258,0x2f21438239041391,0x625a980202c63724,0x650dc2e058964282,0x30b9cb25808a691d,0x2808ea08bc243749,0x604e4d0e0272685c,0x1b427269c0139347,0x685c1c134160e0b2,0x1354f058b2a70704,0xb87d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 := levelStep_fast (nl := 8) (nx := n26_x3) (decHints n26_P 37 [0x5c5cfb5c0ca09ceb,0x7c06c6c0beb0bafb,0xcfb45c0e0c1c7c1c,0xaceb022c00bac1c7,0]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxHeartbeats 0 in
theorem n26_len4 : 140 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n26_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 140) (nx := n26_x4) hs n26_cfg n26_l4 n26_len4 rfl
def n26_d5_0 := decStates n26_I wBank 10 192 [0x3c6c0089e21b984f,0x16070046d1b8022,0x380236888070046d,0x19c1603802358000,0x701c0119cc403802,0x8da4681c011ac5,0x11b4c50089e0b81c,0xd816011ac2902c0,0x306002358860113c,0x113c00060023583,0x1008da630044f18c,0x119c9f0089e0b85,0x2279420113c8206c,0x113ce10089e2a80,0x70089e1b0044b0d8,0xb0044f0e0022792,0x71f4022782c0112c,0x279c00113c7c0089,0x111c5e0088e36804,0x88e41004472380,0x1a1e4f239cd23806,0xc3323a1c8793c4,0x78aa7113c633889e,0x15c16278b60e13c4,0x389e1213c4f3109e,0x1c65b0b9cf2785ce,0xc14398307196c0b,0x19c1808c14398161,0x20160a19c0403814,0x10c142b9b20a16c0,0x6028670b01c050ce,0x50ae6d0284f0bc1,0x2028673781427ba0,0x2b8080c028670104,0x601029050cea8028,0x20360a19c9f050b,0x4000143386c0a16c,0xa13c042bc143380,0x42d8081c0286709c,0xa19d51050ae0b02,0x42790a0a11c0405c,0xa13c2e0509ea902,0x4050ce8682847538,0xa19c2e0508e1205,0x11792e0a178240bc,0x17ba6370d9d22dba,0x391857059d52dba8,0x5c8c338384613c5,0x21184f0108c23808,0x38233c8d81196c2,0x19cc2902c233c816,0x2d98c1196ca00602,0x196c9708cb61b046,0x36cbc3e8465b0582,0x70d8790a4db2f088,0x27838058d86d0580,0x613c161b0b60e0d8,0x758b6120d84f0106,0x713c1c02c6e3682e,0x1b8b6880dc5d0706,0x20dc4f0106e2782c,0x59112d8da371742,0x684eeb93c5e444ae,0x2c0e3c8380581c6,0x71b41602c0e3c836,0x12016071b40402c0,0x4038d60b038071ac,0x7c05c1c038da4683,0x42201c790a844038,0xe3c8082201c6d05,0x4000600e3c91a220,0x3a3181c5e2c00e2d,0x4673900e2f108071,0x3a2a81c5e0102a03,0x4790d80e2c86c071,0x80001c6d0580003,0x4270389e4301c4f0,0x2c0716c040580e35,0xe2d8480b01c6b0,0xa0713cdd038b6ec,0x8d038d61701c4f2,0x1c5d0908d038d602,0xba0b82c071e4380,0x1c5d53c0e2e8f807,0x40e36a24071746d0,0x642405c0e368080b,0x5c071348d05c0e3,0x4c0e2f0481781c6d,0x2c6296c18314b6a,0x7c1650cb60218a4f,0x42776c9eed0fdd91,0x360e0166b10c0b2e,0xb368360e016690,0x641b4400b3c82e0e,0x52059b41b0a40b3,0x2cd602036059ac04,0x1b41b02cf2120360,0x582c0596c2702c9e,0x15402cb63e0165]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 := n26_g5 (decHints n26_P 510 [0x65c1c2604ab8dec5,0xb0ac40c29c0cac62,0xf7fb0b3c9dab524a,0xbd2fadeb59cc2ff0,0x7c60eb1ce2f0b6ca,0xb0b65f0bbcf2f9c,0xb603ff7f75c0b88,0x8b8babbd7fc13f40,0xd75f601f040d40ab,0x211f880b0b49c9c1,0x28220bfb222eb242,0xc57880b0b220b26c,0x221f28220bcd73be,0xf31f85f6570b220b,0x751f6023f8bab241,0x4b122808f29b2d5,0xf61ffded2224bdd,0xb591f6b81f871f20,0xb1f33f56b01a1f6,0xf3d210f091f56b0,0x3f04c043f3b02202,0x3f430f3d8bc200f5,0xf0c1f81f218f206,0xf73f000bfc0b13f4,0xf0ed8bab2b41f0d1,0x6b095f2d4d00e1,0xf1e0850f8a5f070,0x1f002218f41e0786,0x40f73f00f1f5b5fd,0x6b8100fd4cc1fd1f,0xbc00558cfc61fdd0,0xc8bab005577aa448,0x2c02f2c40002c502,0xbc1121b3083f870e,0x93f8bab0603dd8,0xf04a3fa2b2b12f5b,0x32b8b32bc5f2ba22,0x2f601d28f6bb23f4,0x5d52b65d665b13a2,0xfc3fd5f70f32fb3f,0x3fe5f70f90f80fd3,0x5fe5ff3ff5f2b2ae,0x4f70fa0f223c3fd,0x932fc3fe3f1131f3,0x6f224f6314f5c80f,0x4f601dbd6bb042f0,0x2d044f62b32b3633,0xb48f16f8b838f27b,0x35153314f2b41f32,0xd04f550034f16f88,0xf408ba27bf3f088f,0x1baa1e11b9360052,0x12f6224b4b66221e,0x60b1b122821b11b6,0x4b112f322f3a]) (by decide +kernel)
def n26_d5_1 := decStates n26_I wBank 10 192 [0x6c2e02c9e898165b,0x4ba138164d2080b2,0x2c2b96ddc1f87005,0x24f5147e2f0ae570,0x4377c9eef0fc3877,0x2150865707043278,0x4f01043278002197,0x410c9e218fd5510c,0xe1a41b0601c3584,0x4278c60e13c00060,0xe13c380709e2a83,0x50709e0b0384b058,0x368384f1f01c278f,0x537c1c278bc0e13c,0x1f9bc2f0bc17070d,0x5088672c0442dbc0,0x51c9e138884d0102,0x60d6a40fde11784e,0x901b060d6020360,0x58aa0c178a1060bc,0x183c808000306,0x30305b09c18278fa,0x101833a260c16c1,0x10305b0b81827940,0xc18298060c16c8,0xc7e509865b5247e,0x4b02dbc43f30c766,0x2c6396c172c0b614,0x41b18cbc018ac570,0x1e8a0c64f0106327,0x6f195d501b848319,0x6316c841ebc83f0b,0x57947e0218c4f06c,0x20541499c6d558b,0xa4ba0b854149f0,0x368525d1f0292e87,0x405c2936a2414974,0x2b8525e0b8292680,0x21790b1784ea513d,0x27cbc0213e4f05ce,0x6cbcf38fde61f858,0x365b1541b2f1420,0x581b2d84e0d93c36,0x11e0d96c7d06cb60,0x5c2e06c9e6c0365b,0x4bcf4036572381b2,0x7ef50fde91f9c20d,0x61b0545b7b07ef58,0x405c2a3382c1516,0x647054571782a2b8,0x3f0b82a23ab01515,0x6284b6021424f7b4,0x278064195c831fbd,0x28fd141549e020aa,0x5c552f0482a93c5,0x407e021c24f7bc7e,0x401b16c367c4b6f,0x3c040d8960206c4f,0x9a6c0005b010972,0x84f0e0002e84e00,0x63f7c87e1e0bc275,0x4705c8627a963f7c,0x72785e4311c2c218,0x162b24f5645e6e15,0x77d0272782e1393c,0x2785e1393c2c09c9,0x7bec3f7d47e16218,0xfd5a0e09e020704,0x1038279b81c13c38,0x4b6fc0fdf70e09e1,0x2c5b1f4162d82cfc,0x162d82e0b16cc40,0x480b13c040589e10,0x45e058b60202c4b0,0x361782c5b0b0162d,0xb12c161da980b1,0x241f49e020fa4f09,0x4278083e13dfa1f8,0x3693c043809e120f,0x756cce120da4f010,0x4282e4f5347e0202,0x211cdd1d85c0b93c,0x108e50008472380,0x20bc4f0bc8523806,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_1 : LevelN true n26_T 5 n26_d5_1 := n26_g5 (decHints n26_P 559 [0xd03ffb4b123214b3,0x2662f63c0060b778,0xb8b75301b353f262,0xf72f775760f759ca,0x4f8c5483b82f7582,0x61b1b5757572f755,0xd2b2b221e2b66226,0x8b22f2b15726f016,0xf2b2b5d06f8b2b0e,0x5cc0542f12f12ba3,0xf56b56b77026fbb7,0xb3b3ba1f4b4b3b91,0xf3b0036f92f27514,0xb0b70f064fb0f2e1,0x65ff2f0e0bdc0bb,0x774f00b70b000b0b,0x352510f571580b57,0x2f8d0b2c0f84f28b,0x2094f846f202b24d,0x226cc0f3256f2eb3,0xb2b22ba4f66f2b2b,0xc76f2b2b321f58f2,0xf100808a4f3b02b7,0x9b3fd0f86f03b0f3,0xf096fc5f7531cd3f,0xd3f3be0fb3fa2fe0,0x84ca2f88007b8e0f,0xbe2f5577b4f0b78,0xb75f3312b00f9d0b,0x23132b32b3c011f0,0xf2b4b0f32f92fa2b,0x3b36fa3be0f10fa0,0x204fa2f1e06b03ba,0x132b4076f62b3002,0xd4f66fa6f2c4f56f,0x3f92c026fe4f4040,0xe83db0f80f8193f9,0x4440b6f58661f0b2,0x60b66d2f60b01f4b,0xf00b7684220020b0,0x20b6520b577ad662,0xcbb30f5715715712,0x82fcc226bf4f3e0c,0xf6220022806dcc22,0xb4b5577b1f6b7471,0xf0b0c2f0bcb0b504,0x75753b0eccd500f0,0x75760f2c550fa5f5,0x4d533f4d575733f5,0x38feda0f0445d0c0,0xacab8b52fc6f0e8b,0x8bf5f31fab8bab8b,0xbc6fe6f2b5bd6fab,0xf8b2bab8b2b2bab8,0x2c4062b8b46fab44,0x7b883f08e1f192f3,0xe8004485f51f02f0,0xf241e294f20200b2,0x4f0b3e28824c4fc0,0x789c0b2e02de]) (by decide +kernel)
def n26_d5_2 := decStates n26_I wBank 10 16 [0x5e848bd52179842f,0x6162144f4285e868,0x2f5182c2785c1613,0x70bc2e27bf62f144,0x238486f93dfc0b89,0x3934031ec8e473fa,0x5c2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_2 : LevelN true n26_T 5 n26_d5_2 := n26_g5 (decHints n26_P 120 [0x87885520f64f90f8,0x5543f96f77550887,0x2f0f50f4006b0077,0x1f7755f1f06b5050,0xb72f88c86b54f87f,0x263f284f224f8706,0x402787822552228,0x7502f07b87001e50,0x4f58f4b0b2e86b3b,0xfb4f22882828884d,0x8d0d770b0b74]) (by decide +kernel)
def n26_d5 : List (List Nat) := (n26_d5_0 ++ (n26_d5_1 ++ n26_d5_2))
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := (LevelN_append n26_l5_0 (LevelN_append n26_l5_1 n26_l5_2))
def n26_x5 := toC16 n26_d5
set_option maxHeartbeats 0 in
theorem n26_len5 : 400 = n26_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n26_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 400) (nx := n26_x5) hs n26_cfg n26_l5 n26_len5 rfl
def n26_d6_0 := decStates n26_I wBank 10 192 [0x3c320089e0a0044f,0x9e058044f038022,0x44f060022788801,0x2278360113c290,0x580113c170089e00,0x42c43c9e178044f0,0x7e0713c5f0bce227,0x6ae0fc0b570be4f0,0x718fc1b38cbeff0f,0x7038142f8460a15c,0x278ae0a15c0b050b,0x217c44050be0e028,0x50be63828570601,0x285f06c142f852,0xe0142f95e0a17c0,0x38400a15c17050be,0x13c040509e020284,0x7014278283f56814,0x580a15c240509e6,0x7c180c8be1782857,0xbe020644f06c322,0x1c1197c8c1f82e46,0x44408cbe058465b0,0x3e148465f060232d,0x63617cdb1f82e119,0x5f0386e2f8d83f02,0x61f8363717c0b1b8,0x581c5f039112f8d,0x715c0e2f81607174,0x2f888071741c0389,0x717cc7038be0c01c,0x38ba1501c5f06c0,0x301c5b0580e2f800,0x5c0e2f9880717c1,0x78080713c20038be,0x17c2c038be2f01c5,0x100e2781c3f0bc0e,0x2e071748d038b61,0x380593cc51fbfe3f,0x42902cba0e0164d0,0x1e0b8165f06c0b2d,0x65f0b00b2f808059,0x1d8480593c2f02,0x6160865f05c572fc,0xe13c180709e218f,0x70709e000384d06c,0x178384f0b01c2782,0x217c1b110be080dc,0x1109e100885f0a84,0x48305f06d102f808,0x6c182dc020c17c2,0x78fa0c17c00060b6,0x17ca0060be020304,0x4076120304f0bc18,0x5e3197c2931cbe5,0x36ab17cc61f8c63f,0x42a0a4be0d8525f0,0x3e020524f080292f,0x3f05c292e858149,0x5f1b41b2f93e3f39,0x32f8080d93c1706c,0xd97c2c06cbe4103,0x70a8be120364f0bc,0x16054570102a2382,0x297ca11f85e1515c,0xfce11f8aa3f0bc5,0x43725c7e1b0ec36,0x5f0100027aa63f8,0x2c438be430bc2c00,0x30587e1c0fc27178,0x17d511f8fa3f0587,0x7ce01f8f83f05c7c,0x6031f82ead97c6d1,0x17278400b97d121f,0x60b8fc2f05cbe020,0x6c0fc8f1f8480b93,0x7aae3f44c7eaa0fc,0x84f0b00427c083,0xa3f1787e428bc2f,0xac0fca01f91c3f8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_0 : LevelN true n26_T 6 n26_d6_0 := n26_g6 (decHints n26_P 4193 [0xb006b00056fd5f40,0x400426620b461f0,0xb86f0b020040,0x26620043f0b95f0b,0x7cb720000b00400b,0xc0b0b7b7bcb2afcb,0xfb6f0c6662debbb8,0xb00ac48d421f083,0xf667676c1c0b7c8c,0xfb73feb22e668f3a,0x6cfd022060b6620f,0x7d726226660b681f,0xb7d0b70b7701df0b,0xbbb0b880b0b9cf0,0xb0d1f63f0b6661e,0x7c0b0b000b0b92f4,0xb6621e6acf67670b,0xc022064c0bfb02f0,0xbdc726600f226664,0x880e0b70b7631df0,0xb4040f660e0bcb0b,0xcf6767fd1e0bed00,0xc0beba3f0b66266b,0x66002270f2c1f064,0x1df0b6781f6224c6,0x2666ccf0b6676796,0xf61c0b0bdd93f0b,0x22f3f20b060b660,0xecfdcfbb220b6660,0xed9b9bbb7bb7bbbb,0x648f8ccb0e0b8c0b,0xdf41e0fcf0440fb6,0xf0b40b41e04004a1,0x1e0f6f40626202b5,0x3d44f1f40aa1df4,0xf0b06262020000b0,0x40053b1e0771d,0x6f40626204f4432f,0x3f4434f4053b1e0f,0xb06262020000b00e,0xbbb0df5b78f07f00,0x405f416f424f47bc,0x4b91df443334415f,0x490f52f554777454,0x94a4b2a1b688f204,0x77252a2422d51df4,0x13e24b22242554b7,0x77725242414871df,0xf20224b22422554b,0x71df122243c1b64a,0x554b777252424149,0x332224b29d2223c2,0x224224b243320043,0x62f271f26b1e2004,0xbcb178f0114004b2,0x17faa4e6f04d2f27,0x91fb3f1b639d15af,0x26ff0f62f4b240,0x2040093b022110,0xf6b85f53b022006b,0xdf100556b6b101d,0x3bec4b664b190f8f,0xc006b6b06b006b6b,0xb3b3b54f4b4b03be,0x474f287d801df4,0x1f401b633c225d6b,0x421df033fb1f7,0x13b000200ad403b,0x6b0048dc1e21df14,0x41b64af320332f4f,0x61df14c61df1a1f0,0x26b00486561df317,0x8071df4115f10f4b,0x144a4f46b00482f2,0x6b0044b71dfd71df,0xf049bbb891df66f,0xb004043b0330400c,0x24a4f466f42e0203,0xfc0ff4f6b36f6b42,0xb6b0b1f22a1f5de6,0xf5f6b0f0f2210f06,0x80006b26b206b06b,0x1df04266284a71df,0x4400a6f0041e044a,0x84b71df82e0221e0,0x3b407003b44b224b,0x6b04b3b6b76f3b40,0x3321415f1006b06b,0x40556b77705042,0xf41e06b00206b004,0x42662071df4d71d,0x2072f0040040506b,0x52fe71df11e06b00,0x58f7770006d26621,0xb0d0f006d02a1df0,0x4433e084f002006,0x6b6b444ec6dc2f40,0x11441221441006b4,0x44454fd0f00491e4,0x991b11df16b46b6b,0x41df11b632bb01df,0x3c31df741df6af1a,0xf8e51df81b6241df,0xa1df08266200451d,0x9bbb4e080084008a,0x41415f10110b4f94,0x4945547774544433,0x2f2c444e0f53fa2f,0xe4f37bcb24242c4e,0x3122129d01110a0f,0x602a033b0fd6f223,0x4b1e262f2a0f64f6,0xd4f387d1421224b2,0x2223c03c0201b604,0xb0f31f33223322b,0xb2271f222660296f,0xb6c4f38dc1421224,0xb0f39bbb242464f1,0x233214081df10040,0x22f2f65f57753003,0xaa98f5b5b003b000,0x440db95b9aa03f2b,0xfcc2b2b1e957750,0xa8fa3fb42fb0fdb3,0xdaab8fdb91d5b27f,0xbfcaa28ffc7afa1c,0x5775044025f5b1dd,0xc8f37f4eb11fbd4d,0xb044fc6f2ab0df5b,0x50f111aab8f39335,0xf335b1193335b23f,0x1f11a99a1b1b2208,0x5f06c51fa0f5b5be,0x7f9af0d8f8af2043,0xd10d1157751cb7b3,0x9f0df94f61b613fb,0xb090fef0df0af0df,0xf1110d1aaf7b10e7,0xa5f11721df1baf23,0xe1f8fe8f1119175f,0x147f3a7c41f901f1,0x9e11df2a21df60f9,0xe1f1a8f7af31335b,0xf41dfd41df21410,0x157f01f14f5b1c8f,0x267f3335b13c0df1,0x1e15b160f5b19882,0x7f915b5b1d31c09f,0x5bcaf19f2b2b08f6,0xdf24f981dfc6f35b,0x19f2b8babab8b381,0x4fdaff7f67f2b75f,0x6f0381df240ceaf9,0xd45f111cafdb1ac1,0x55f88581df304400,0xdfeaf62629f11f9b,0x4057b7b5881df681,0xe6f57f841f55f804,0x7bfaf7b39f51f09f,0xf0444f981df4cb2e,0x91dfa81df2cb7b21,0x44004b81df2cb7b1,0x11cb7b49f46f07f0,0x5f5b27f3335b5b19,0x5b11191577504402,0xbf4d145f11cb7b11,0x81df781dfdaf6660,0x15775052f0a1df0e,0x1149f50f1881145f,0x7fdb59faacb1bf7b,0x1b661b244225f5b2,0xf0bf5b5baa5f59fa,0xf31e12d29f5b5b13,0x8c55f969f1119f59,0x1157751e023323e1,0xb311311001e12100,0x44025f5b2bf335b5,0x5b3bf5b5b1157750,0xfabd5775dd79f1e1,0x1b1604ba01116a30,0xb99f123f89f1221b,0x4b1b214b11161111,0x1a03facd67671b1b,0xb61b62e1b24ba211,0xa9f1b221b1b221b1,0x1b6224b4b21b1b66,0x1315b1119a1a64b2,0xfaab9f1b1b111213,0x9a19187f1fd77f64,0xc9f15bf4bf11e3a9,0xd9f1b1e2e1fb9f9d,0xaa81f97fa9f1b99f,0x1f398f89f5b3935b,0x66831df42f461df1,0x51f77f0220522528,0x6bf26268f0f2297f,0x4aa7f931df9666e2,0xa61b38bf4b7bf1a,0xd61b388fa4b23230,0x77502201116acca4,0x12111616d9f50f15,0x1e11e26266261b6,0xf93e07e15e01e15e,0x1bb9b15f040731d,0xf0dfc2f4403b1a2f,0xf33a7f44100104f1,0x755ce0df1441a61d,0xfc2fee0df995775c,0xdf3f0df447bffe0d,0xb51b5b5f0f0dfde0,0xdf166221b1b660e1,0xb4b01bb7f130fbf0,0xf1b2b2261b6b7f04,0x1b51b54b1b1b2b9b,0xbddf0df16622660e,0x661b04b4b01bb7f1,0x9f1b99f1b1b22b7f,0x21b6681611b81b8a,0xb61b61b1e12281b2,0xe11b1124b4b29bf1,0x9b757510e9b62623,0xf10d1e10d11d61df,0x30f66cf0df1abf89,0xb0003b3b0e0fe9f0,0x53b53b5e61df03b3,0xc03b171df271df3b,0xdf1e9f14b4b000e,0xb010ec6b64b64bde,0xf757505f61df03b3,0xf0df54f3b1abf7f6,0x14b16f0df90fe9f7,0x1164b64b3ba01011,0x1e21e17e01e11e0,0xdf87f3db1e07e11e,0x1df2891df1b62541,0xf301dfa3b00bbfc4,0x4161df30141cbf01,0x261e89b8f2f91b60,0xf885361df261df86,0xc91df48055881a1d,0xdcbf88841f880088,0x11b687f3db0b2e85,0x632b915b5bf2b28f,0x2b1b632b915b2b1b,0xebf2b2b339dbf2e3,0x34cd7fb7fc7f223c,0x1df2b2b25f2b47f3,0x60f2b2b3bf2e2be0,0x611df511df2b3322,0xf9bf1b0e2b221e2b,0xe01dfdbf19900ffb,0x842ff81df866347f,0xf2211df052252d7f,0x22626d7f0022d91d,0xe2311df2fbf2b1f2,0xf3c396f322042662,0x51df4490461b211d,0x111dfb2f9c01df2f,0xf1cc091df16661b3,0x66c7f677602206c7,0x262662661b62b226,0xfd11dfc11df5e05e,0xf3e03bee0301df14,0x44405f0193b0191d,0x39100144e3f221df,0x7750911190841df3,0xf49499021df46f95,0x3d121df6f0df321d,0x504a0111331a335b,0xdfc4fa1e1a0cf577,0x1df0cf5b5b40f921,0x312b1b21df1b6264,0x1031df1b60cf35b3,0x151df0105f1b9f,0xcfc11dfa1131df3b,0x431df1b601412cf1,0x921df668887b865f,0x84055883a1df885,0x77f8f4f2cf2e83cf,0x21df0b2e8331df88,0x721df9191dc83b0a,0x1df020df991cf1e1,0x1415f100ed3cf9f2,0x53b7770510012332,0x221e02237f731df5,0x133113315ba003b0,0x931df1ea57750a40,0x1df20f831dfaa91f,0x86693a934bf1fcb2,0x2252d7f811f591df,0x1f222d7f66202205,0x66222441df97f22a,0x261bc1f232042ebf,0x21df444cf0461b22,0x661b021dfd31df26,0x206c7f14d691df16,0x9f622c7f1e677602,0x1dfdb801df6261bd,0xe06b005cf091cfd1,0xbf57f5cf2cf07079,0x51df001e23e03e2c,0x22421df900047e02,0x3b223b0ee0df900,0xb2f201140003b,0x223b0009922521df,0x1df6af3e1003b03b,0xf911df811df33355,0xdf1157750440a11d,0x1df1e144b01dfc31,0x951df44491043f45,0xdf334cf10014434f,0xc51df57750110711,0xf44c01dfd31df07f,0x1f851df7f0dfb51d,0xf1e1449741df1e1f,0x157750440933941d,0x8f193a395fe51df1,0x4a01113319aa87fe,0x4fa161df3e157750,0xf63f261df8bca8ad,0x41df1f8f1e19aa87,0xf1e18bcbc8974f9c,0xe18bca8ad3fa061d,0x98d1fbcbc361df87,0x31ab3f9aaa9a9aaa,0xaa00a13a311a133a,0x2ea577a755a0e5f4,0xe11e073f461dfd6f,0x7e17e01e11e01e21,0x1000900229af93e0,0x10901102332135f4,0xf8003b057707553b,0xfbf209f8879f491d,0x9a1df285286610f2,0x22e91df2805522,0x14104664e2828662,0x4bfe0df13b0201df,0xbaafd61df0b1e068,0x72e0e61df001e20,0x61df003e25552e07,0xf8143b035f024e0f,0xf0b2afecfdcf0b32,0xf38f471df531df9c,0xfcf0acf66bcf601d,0xaf66ccf0b777056f,0x1df000bf6f0068f3,0x500bf6f506cf6686,0x101078fe21df6260,0x71df445af761df44,0x17f33b61df8f0dfe,0xf9f777f71df51441,0xaf313161fa71df55,0xb2b935b347f5b5b7,0x9f0df781dfb8f2b5,0x81df577504405b1d,0x8babab8b5be4f5b5,0x27fcaf2bb6f681df,0x41df47f2bf5b2b2b,0x8be11dfd2fa81dfd,0xf2b281df2b8babab,0x2b8af2bb81df2b06,0xaf0df8b2be81dfab,0x7cfc5fc81df181df,0xb881df8b8babab8b,0xbf3131998b83faba,0x1df5b2b5b2b995bd,0x5f5b281dfbf0df09,0xb577504405b32b32,0x419902ff81df31f5,0x323b3e02200ad091,0x369f005775011023,0x99131369ff21df99,0x391df98fdb5b3db3,0xf5775044099cf0df,0x9db11191148f291d,0x40933db119131313,0xdf93f491df577504,0xdbfc5b1313a8f031,0x33dbdf0df691dfdb,0x3f591df577504409,0xe1791df0918fdb4a,0x7751e023323e1001,0x4105fc8f131df005,0x11023323b03b3e01,0x3cf4004400057750,0xf7bc0f5cf88855f8,0x66291df9ba91df55,0x791df59b9b542f,0xfbb0e9b0e2f4b4f4,0x9b044040abf9c51d,0x933db1191e1911bb,0xf111bb9b57750440,0xdf9b145f18811145,0x5053f0af0cc66391,0x9aa6afbb991df577,0xe1211131312241df,0x30301e2577532231,0x61df17f1412224af,0x257753223244b225,0xf14124229203031e,0x53223244b28bf2a7,0x1df29444cf1e2577,0xb22288f203034211,0xe257753211143244,0x41041e0229431df3,0x32323b06e0df1,0x57707553b304033,0x2e02240944b41df0,0x753113000232323b,0x807a1df00041e057,0x6262000f0df84,0x4851df406b40d5f4,0x2e08000e7f121df4,0x88086f4000626202,0x5e0266281bf991df,0x5005002662084f,0x60600061e0f91df,0xf401014f41df7776,0xdf0a1df35f141d8,0x8d9c49c4443434ef,0x9aa351df57747554,0x122a2323132122a2,0xf5772755a22a2313,0xa4a47e19040944bb,0xf44c91df84113434,0x4257747554892f1a,0xcf14124323032022,0xdf22423232224b28,0xdf57727554b22d91,0x4aa5e104005f4151,0x577475544411343]) (by decide +kernel)
def n26_d6_1 := decStates n26_I wBank 10 12 [0x583f0b155279043f,0x4f00c7e120584f0,0x4f0bc7e170bc2f45,0x72386e6f8fc240bc,0xc6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_1 : LevelN true n26_T 6 n26_d6_1 := n26_g6 (decHints n26_P 394 [0x220303232422ebf2,0x4b2be0df14124c9f,0x4b70f1e242323222,0xdf000403b5772755,0x24b1f0df8483b8a1,0x4007006b46b0024b,0x32323b035f141000,0xd0057707553b0040,0x3b3f0df10af10006,0x6a1df006d062620,0x511df2077075a1df,0x24e1944651df2442,0x3232e21121313132,0x2f3f222e91df2211,0x51df43b57727554b,0xe7f0808221df449,0x880024b24b3b4b00,0x9fa91df331df8700,0x11df22441df8faf3,0xfa6f7a1df251df03,0x228822fca1df80f5,0x20555008e7f006bf,0x870e7f70212f2802,0x1101011194405f40,0x7553b0011323202,0xb51dfd0f049f1577,0x10111321df52f0af,0x1df0011626202010,0x495770755e7f00f9,0x3434e9f0af435f49,0x1df1e157747552e4,0x1af98944bbf9aa54,0xf881afa8a4a4be18,0xf1e18c3f1af4ea1d,0xf611dfb2f2b2f2b2,0x18228f11df44751d,0x1df82e24243e128e,0x880f22fa]) (by decide +kernel)
def n26_d6 : List (List Nat) := (n26_d6_0 ++ n26_d6_1)
theorem n26_l6 : LevelN true n26_T 6 n26_d6 := (LevelN_append n26_l6_0 n26_l6_1)
def n26_x6 := toC16 n26_d6
set_option maxHeartbeats 0 in
theorem n26_len6 : 204 = n26_d6.length := by decide +kernel
def n26_d7_0 := decStates n26_I wBank 10 22 [0x7e190fc141f8042f,0x71f8163f0387e118,0x607e220fc1c178a,0x7c1b1f8523f31c7e,0x63f1147e000fc2a1,0x160fc04178403f05,0x905e178fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_0 : LevelN true n26_T 7 n26_d7_0 := levelStep_fast (nl := 204) (nx := n26_x6) (decHints n26_P 1368 [0x2d0c5554e719f3e7,0x5c8c01c66ac7ceb,0x2600fbdd06c6621f,0xf4c469f93f140006,0x499f4323220f4148,0x7704f056bc9f80f,0x3fa3fb6f55f3f6b7,0xf40073f2283fd1f4,0x2f6b006b061f080,0xb95f04e3f40f1f22,0x228d063f6b032f06,0x2f6b70f020020c1f,0x11eaf1116b05c009,0x117bf13133e109f1,0x1551171771151d8f,0x8044034f2290f1e,0x202203e107e180,0x2220f20fb0024f02,0x3123d222122240f2,0x5522767726521e30,0x3c2e39d22f71f62f,0xf2e326620c1f2220,0x3034b26262022012,0xfad111026620306e,0xf5f5b72fc2fa7fd0,0x3c0df66f56f35b33,0xb5f4bf58f026fa8f,0xb7cb7cb57b0d2f4c,0x4f1f4f1d0fad1157,0x3fa6f10f91f5b5b7,0xa4f17bcbcb7ba1f4,0xb1f176f15d85f15b,0x5bc0f33f7b16dcb1,0xf7b7bcbcb7b5b22f,0xa72fec7bebcbcb84,0x341fa82ff0fab0df,0x23d00f3afa02311e,0xf86f151b767651b0,0x21e3c5f315d85fa2,0x3131b661b2f1fb4f,0x3f61b1221e2f212e,0xf1e3e5f1bd3f1b15,0x26c66e0f22e312,0xd8f0075f0001bf0,0x7055001112030300,0xe21b1fa0f1507700,0x2212212e095f1e01,0x3b010010110011,0xf10bf6e573e5ae02,0xc4f1b1bd4f133fe4,0x1bd6f13b63f31f3b,0x3b3b1f2f1e5fd3f1,0x334e1a7f111b4b1b,0xb8f1e1daf27f1131,0x51bb0df01e1be0df,0xf4f2e15511717711,0x89d1f903f9aaf7f1,0x8a9da30fbe187d7d,0x387c7d7d06f887da,0x8f82f9c8f28f1933,0xf998f11f023cd311,0xcc51b767651b0240,0x3f9222e3cd3991f9,0x21e3bd31b661b227,0x4f1b6fc61b234f4d,0x1c661d22e33c1e3c,0x100055f010c9f002,0x707051e020303000,0x2e03e29a1f944f50,0xe03b6e01e22e061f,0xe1f13133e136f11b,0x77115101118bf111,0x51f2e101f1551171,0x844fb6f0d50fccaa,0x4f7e186f2e18dcdc,0xc13f88dca8a62fa9,0xa5f108f33380cdcd,0xcd3142f72f54f49f,0x220fed88f46f023,0x60f51f51b767651b,0xbaf22cd3e3f7f74f,0x5f2e31b661b2283f,0x657f61b290f37f2c,0xac6614f25e3d4f1b,0x10002bf010c3f002,0x1e0c6f20030331e0,0x10f07f50f5070705,0x1e26e0f8f03e203f,0xe021e03b5e067f00,0x5f1faf1112e0e8f5,0x9f2bd2e31a4f3e1d,0xe1311e38668202f2,0x65f01e1ce0df5af1,0x13e3551171771151,0xf25e3d6f1b4e123e,0xf13bf111221f6639,0x334e15e01e23e1b3,0x71151011b0f21131,0xe101122e15511717,0xe1d0fad101f1be07,0x9a3f907f9db960f2,0xd0f36fad9bbbbb9b,0x1a0f117f1a2f1db1,0x9f45fe4f9b16cfbb,0xf909af82f93db395,0x7bb59b0952f16ff9,0xdb71fdb79f59b7bb,0xbbb7cf9b9bbbbb9b,0xfc0f79f94f9b2db,0x1e300e6f05bf0003,0xb9f010066008d1e0,0x3b06062e01e30010,0x1e3507676501e303,0x7cf13f0066003e30,0x1e51d2214f06f84f,0x9f092f70f77fe8f0,0xf05558af55e0f223,0x75502203e5024f97,0x8f0922baf9a6f90d,0xf3b003b2e080f40f,0x4178f0440b4f2229,0x8f03b96f64f14f9f,0x2a9f4022031f3b06,0xfc3f420023240f43,0x6bf3b08c0077f080,0x17f153b77fd07055,0x467f04d2237f176f,0x4f9f42afaaf0e3f4,0x213b003b23f38f4c,0xcf012e011011e2f1,0x2f02b2f20f2f3b18,0x2002323d43289f4b,0xdf3b0dd0097f0111,0x53b7781f070556e0,0xf0fc6657f16d6cf1,0x153f1611e7032f68,0xf2e76260555018cf,0x1e7d9]) n26_cfg n26_l6 n26_len6 rfl (by decide +kernel)
def n26_d7 : List (List Nat) := n26_d7_0
theorem n26_l7 : LevelN true n26_T 7 n26_d7 := n26_l7_0
def n26_x7 := toC16 n26_d7
set_option maxHeartbeats 0 in
theorem n26_len7 : 22 = n26_d7.length := by decide +kernel
def n26_d8_0 := decStates n26_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8_0 : LevelN true n26_T 8 n26_d8_0 := levelStep_fast (nl := 22) (nx := n26_x7) (decHints n26_P 44 [0x2d33fd21f7c00fdd,0xb5f57758cfbed81f,0xf750ceb20f4c1c33,0x373536c33dac57c1,0x55c7740f5]) n26_cfg n26_l7 n26_len7 rfl (by decide +kernel)
def n26_d8 : List (List Nat) := n26_d8_0
theorem n26_l8 : LevelN true n26_T 8 n26_d8 := n26_l8_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 9 := lowSearch n26_B n26_l8 (by decide +kernel)

def n27_T : Nat := 0x88aad8f088aad8f0
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,1,17)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := [(0x3333333333333333,5,[2,0,4,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,4,3],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true),(0x33003300330033,3,[0,2,4],false),(0xff00ff00ff00ff00,4,[1,0,2,4],false),(0xffff0000ffff,4,[1,2,0,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,4,2,3],false),(0xaaaa0000aaaa,3,[1,2,3],false),(0xff000000ff00,3,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n27_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 4) n27_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n27_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 1) n27_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 1) n27_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n27_B n5_B n5_L (by decide +kernel)
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[4,5,6,7,11,12,14,15,17,19,21,23,27,31],[0,1,2,3,8,9,10,13,16,18,20,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [0x10,0x20,0x40,0x80,0x800,0x1000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def n27_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 9 9 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0,3,7,4,1,2,8,6,5,9,11,13,10,12,14]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n27_d4_0 := decStates n27_I wBank 10 1 [0x1c83d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 1 [1]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
def n27_d5_0 := decStates n27_I wBank 10 6 [0x7a070f4141b8503b,0x3a3b0a86e2b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 := levelStep_fast (nl := 1) (nx := n27_x4) (decHints n27_P 52 [0x733118666281e254,0x1009122771100227,0x27274e1311366133,0x446684e]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
def n27_x5 := toC16 n27_d5
set_option maxHeartbeats 0 in
theorem n27_len5 : 6 = n27_d5.length := by decide +kernel
def n27_d6_0 := decStates n27_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_0 : LevelN true n27_T 6 n27_d6_0 := levelStep_fast (nl := 6) (nx := n27_x5) (decHints n27_P 37 [0x1b330b145540a1e0,0x4541e02b6e082781,0x31315943b545]) n27_cfg n27_l5 n27_len5 rfl (by decide +kernel)
def n27_d6 : List (List Nat) := n27_d6_0
theorem n27_l6 : LevelN true n27_T 6 n27_d6 := n27_l6_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 7 := lowSearch n27_B n27_l6 (by decide +kernel)

def n30_T : Nat := 0xeac8e2e2eac8e2e2
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,17,25),(4,1,17)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0xff00ff00ff00ff,6,[1,2,0,4],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n30_B n18_B n18_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[1,5,6,7,9,13,14,15,19,22,23,25,27,29,30,31],[0,2,3,4,8,10,11,12,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,0x20,0x40,0x80,0x200,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n30_QM : List Nat := [1,4,8,0x10,0x100,0x400,0x800,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d6_0 := decStates n30_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 2 [0x20fe0]) n30_cfg (LevelN_nil true n30_T 5) rfl rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 := lowSearch n30_B n30_l6 (by decide +kernel)

def n32_T : Nat := 0xeac8f1c0eac8f1c0
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0x3333333333333333,5,[3,0,2,4],false),(0xf0f0f0f0f0f0f0f,6,[4,0,3,1],false),(0xff00ff00ff00ff00,6,[4,1,0,2],true),(0x5555555555555555,4,[2,1,3,4],false),(0x555500005555,3,[2,3,1],false),(0xffff0000ffff,4,[2,3,1,0],false),(0x303030303030303,4,[3,0,4],false),(0x3300330033003300,4,[4,2,0],true),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xf000f000f000f00,4,[1,0,4],true),(0x5500550055005500,3,[4,1,2],true)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n32_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n2_B n2_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(1,[(2,0,1)]),(2,[(2,0,2)]),(2,[(2,0,2),(1,1,2)]),(1,[(2,0,1),(2,2,4)]),(10,[]),(1,[(3,0,1)]),(2,[(1,0,2)]),(1,[(0,0,1)]),(2,[(1,1,2)]),(2,[(1,1,2),(3,3,4)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[6,7,8,12,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,9,10,11,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [0x40,0x80,0x100,0x1000,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n32_QM : List Nat := [1,2,4,8,0x10,0x20,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 20 20 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[0,3,1,5,2,6,7,14,8,4,23,24,9,22,21,25],[26,27,28,20,10,11,13,17,30,29,19,12,31,15,34,32],[33,35,18,16]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n32_d4_0 := decStates n32_I wBank 10 9 [0x4a5a2c4e52d40c3b,0x4e615ca7038dcc83,0x2439897048de081b,0x398172d0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 1 [7]) n32_cfg (LevelN_nil true n32_T 3) rfl rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxHeartbeats 0 in
theorem n32_len4 : 9 = n32_d4.length := by decide +kernel
def n32_d5_0 := decStates n32_I wBank 10 16 [0x6c17394b62baba57,0x572b9622b95ce51,0x2e589786415cae64,0x6413e0b1bc143f0,0x3f8307e0b9905e09,0x30ed5e1dc1c3f834,0xe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 := levelStep_fast (nl := 9) (nx := n32_x4) (decHints n32_P 50 [0x1b0ba6553b2bfb2,0x9bba5b804b483b0c,0x8b272b77b6b3bb73,0xb0b7117117b557a4,0x7336]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxHeartbeats 0 in
theorem n32_len5 : 16 = n32_d5.length := by decide +kernel
def n32_d6_0 := decStates n32_I wBank 10 9 [0x7e2b8dc0e1faba3f,0x71f9903f2c47e0e0,0x120fc641f82]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := levelStep_fast (nl := 16) (nx := n32_x5) (decHints n32_P 255 [0x7441212c2011c011,0x10087988b7311181,0x103181644625520,0x5e60401e60091550,0xa8b4b0b1b551b1e0,0x203139151b51b5e0,0x9300644622553c53,0x2034c08355003000,0x117bab344433239b,0xaab3131ab999b95b,0x6ccb12015c01139b,0x1cb1db3174412211,0x733eb0b7113171,0x7c60105bdb550001,0x644622b53b522500,0x804b8c3331313883,0xeb11484992829890,0x52553032e06b1818,0x464652]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
def n32_x6 := toC16 n32_d6
set_option maxHeartbeats 0 in
theorem n32_len6 : 9 = n32_d6.length := by decide +kernel
def n32_d7_0 := decStates n32_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_0 : LevelN true n32_T 7 n32_d7_0 := levelStep_fast (nl := 9) (nx := n32_x6) (decHints n32_P 30 [0x6b4b1e41e203b5b0,0x2b4044020200b8b,0x1e45e2a07b]) n32_cfg n32_l6 n32_len6 rfl (by decide +kernel)
def n32_d7 : List (List Nat) := n32_d7_0
theorem n32_l7 : LevelN true n32_T 7 n32_d7 := n32_l7_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 8 := lowSearch n32_B n32_l7 (by decide +kernel)

def n34_T : Nat := 0xeaeaefcceaeaefcc
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,8,12),(3,0,8),(4,1,17)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0x3333333333333333,4,[0,3,4,2],false),(0x5555555555555555,4,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xff00ff00ff00ff00,4,[4,2,1,0],true),(0xff00ff00ff00ff,4,[1,0,4,2],false),(0x303030303030303,3,[0,3,4],false),(0xf000f000f000f,3,[0,1,4],false),(0x5500550055005500,3,[4,2,1],true)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n34_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n2_B n2_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[2,3,6,7,8,9,10,11,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,4,5,12,16,18,20,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,0x40,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n34_QM : List Nat := [1,2,0x10,0x20,0x1000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 8 8 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[3,7,2,0,4,1,5,8,10,11,13,20,17,15,6,19],[16,18,14,9,12,21]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d3_0 := decStates n34_I wBank 10 1 [0xf2be46]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 0 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
def n34_d4_0 := decStates n34_I wBank 10 13 [0xc473886e5700453,0x20f1b95c2b94c1e0,0x271babe3e2c4182d,0x61d83c0e91e101b8,0x15c0b96a111eab]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 := levelStep_fast (nl := 1) (nx := n34_x3) (decHints n34_P 4 [0x1771]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxHeartbeats 0 in
theorem n34_len4 : 13 = n34_d4.length := by decide +kernel
def n34_d5_0 := decStates n34_I wBank 10 14 [0x7e2b8dc061f80437,0x71f9623f060760e0,0x907e320fcae1f82,0x6c1e1b85e370747e,0xae1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 13) (nx := n34_x4) (decHints n34_P 74 [0x3084034b3b70042b,0x51e2524026b6945b,0x1210b1a403b166a,0x1e036361311b7b54,0x40081b9b0001e18b,0x71912550b0]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxHeartbeats 0 in
theorem n34_len5 : 14 = n34_d5.length := by decide +kernel
def n34_d6_0 := decStates n34_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 := levelStep_fast (nl := 14) (nx := n34_x5) (decHints n34_P 46 [0x59b25ab2b5357b3,0x34b032363a55b545,0xb26b24202931b384,0x740b048]) n34_cfg n34_l5 n34_len5 rfl (by decide +kernel)
def n34_d6 : List (List Nat) := n34_d6_0
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := n34_l6_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 7 := lowSearch n34_B n34_l6 (by decide +kernel)

def n36_T : Nat := 0xfff0aa80b0b0bf80
def n36_R : List Nat := [0,1,2,3,4,5]
def n36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,4,20),(5,8,40)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0x5555555555555555,9,[4,5,3,2,1],false),(0xcccccccccccccccc,8,[5,2,0,3,4],false),(0xffffffff,7,[2,0,3,1,4],false),(0x3333333333333333,7,[3,4,2,0,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,4,5,3,1],false),(0xcc00cc00cc00cc00,6,[4,2,5,0],true),(0xf0f0,3,[0,3,1],false),(0xf0f00000f0f0,4,[0,3,1,5],false),(0xcccc0000cccc0000,4,[5,2,0,3],false),(0xcccc,3,[0,3,2],false),(0xf000f0,3,[0,4,1],false),(0x3333333300000000,4,[4,3,0,2],false),(0x5555000055550000,4,[5,2,3,1],false),(0x22222222,3,[2,3,4],false),(0xcc00cc00,3,[4,2,0],true),(0x1100110011001100,4,[5,2,4],true),(0x55005500,3,[1,4,2],true),(0x300030003000300,4,[4,0,5],true),(0xf000f000f000f000,4,[1,5,4,0],true),(0x11111111,3,[2,3,4],false),(0x303030303030303,5,[3,5,0,4],false),(0x100010001000100,3,[4,5],true),(0x1111111111111111,6,[4,2,3,5],false),(0x55555555,5,[3,2,4,1],false),(0xc0c0c0c0c0c0c0c,5,[3,5,0,4],false),(0x5500550055005500,6,[1,2,5,4],true),(0x5000500050005000,3,[1,5,4],true),(0x4444444444444444,6,[5,4,3,2],false),(0xc000c000c000c00,4,[4,0,5],true),(0x400040004000400,3,[4,5],true)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n36_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 2) n36_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 4) n36_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 10) n36_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n36_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n36_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 18) n36_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 2) n36_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n36_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 32) n36_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 16) n36_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 1) n36_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 10) n36_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 8) n36_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n36_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n36_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 12) n36_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 8) n36_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 2) n36_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 8) n36_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 12) n36_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 2) n36_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 10) n36_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 10) n36_B n0_B n0_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,3)]),(2,[]),(0,[(3,0,1)]),(0,[(0,3,4),(3,0,1)]),(3,[]),(1,[(2,0,4)]),(4,[]),(5,[]),(0,[(1,0,1)]),(6,[]),(7,[]),(0,[(3,0,1),(2,0,1)]),(0,[(2,0,1),(0,3,4),(3,0,1)]),(8,[]),(9,[]),(0,[(1,0,1),(2,0,1)]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(2,0,1),(0,0,3),(3,0,1)]),(0,[(2,0,1),(2,3,4),(3,0,1)]),(0,[(3,0,1),(2,2,5),(2,0,1)]),(0,[(3,0,1),(2,0,1),(2,2,6)]),(14,[]),(0,[(2,0,1),(3,0,1),(1,2,5)]),(0,[(1,0,1),(0,0,1),(2,5,6)]),(15,[]),(16,[]),(17,[]),(18,[]),(5,[(1,0,2)]),(19,[]),(20,[]),(0,[(1,0,1),(2,2,5)]),(0,[(3,1,2),(1,0,5)]),(0,[(3,1,2),(1,0,5),(0,3,4)]),(0,[(0,0,2),(3,0,1)]),(21,[]),(0,[(2,0,3),(3,0,1)]),(1,[(3,1,4)]),(0,[(2,0,3),(0,3,4),(3,0,1)]),(22,[]),(0,[(3,1,3),(1,0,5)]),(0,[(0,0,3),(3,0,1)]),(0,[(0,0,3),(2,2,5),(3,0,1)]),(0,[(0,3,4),(0,0,3),(3,0,1)]),(1,[(2,0,4),(1,1,5)]),(0,[(2,2,3),(3,0,1)]),(1,[(2,0,4),(3,1,3)]),(0,[(0,2,3),(3,0,1)]),(0,[(1,0,1),(0,2,3)]),(0,[(0,2,3),(2,0,5),(3,0,1)]),(4,[(3,1,4)]),(4,[(3,1,4),(1,2,5)]),(1,[(1,0,4)]),(2,[(2,0,3)]),(0,[(2,3,4),(3,0,1)]),(1,[(0,0,4)]),(23,[(2,1,3)]),(24,[]),(0,[(0,3,4),(1,0,1)]),(4,[(1,1,4)]),(4,[(2,3,4)]),(4,[(1,3,4)]),(0,[(3,0,1),(2,2,5)]),(23,[]),(0,[(0,3,4),(2,0,1)]),(0,[(2,0,1)]),(1,[(3,0,4)]),(5,[(2,0,2)]),(0,[(1,0,1),(0,2,5),(2,0,1)]),(0,[(1,0,1),(2,0,1),(2,2,6)]),(1,[(3,0,4),(2,3,5)]),(22,[(1,0,3)]),(22,[(2,0,3)]),(22,[(2,0,3),(2,2,4)]),(0,[(2,0,1),(3,1,2)]),(0,[(2,0,1),(0,3,4),(3,1,2)]),(25,[(3,2,3)]),(0,[(2,0,1),(2,3,4),(3,1,2)]),(0,[(2,0,1),(3,1,2),(2,2,5)]),(0,[(3,1,2),(0,0,5)]),(0,[(3,0,2),(1,1,5)]),(0,[(0,1,2),(2,0,1)]),(0,[(2,0,1),(0,3,4),(0,1,2)]),(2,[(1,2,4)]),(0,[(3,0,2),(0,1,2),(2,0,1)]),(2,[(2,2,4)]),(0,[(2,3,4),(0,1,2),(2,0,1)]),(0,[(0,1,2),(2,0,1),(2,2,6)]),(0,[(2,0,1),(3,0,2)]),(0,[(2,0,1),(2,2,5),(3,0,2)]),(0,[(0,0,2),(2,0,1)]),(0,[(2,0,1),(2,2,5),(0,0,2)]),(0,[(3,1,3),(2,0,1)]),(0,[(1,1,3),(2,0,1)]),(0,[(3,0,3),(1,1,5)]),(26,[]),(0,[(2,0,1),(2,2,5),(0,3,4)]),(0,[(2,0,1),(2,2,5),(1,1,3)]),(0,[(2,0,3),(2,0,1)]),(0,[(2,0,3),(0,3,4),(2,0,1)]),(1,[(3,1,4),(1,2,5)]),(0,[(2,0,1),(2,2,5),(2,0,3)]),(0,[(3,0,3),(2,0,1)]),(0,[(2,0,1),(2,2,5),(3,0,3)]),(0,[(2,0,1),(3,0,3),(1,5,6)]),(0,[(1,0,3),(2,0,1)]),(0,[(2,0,1),(1,0,3),(3,5,6)]),(0,[(2,0,1),(2,2,5),(1,0,3)]),(0,[(0,0,3),(2,0,1)]),(0,[(0,0,3),(1,1,5),(2,0,1)]),(4,[(3,1,3)]),(0,[(0,0,3),(2,2,5),(2,0,1)]),(0,[(0,3,4),(0,0,3),(2,0,1)]),(1,[(3,0,4),(1,0,1)]),(1,[(1,0,1),(3,2,5),(3,0,4)]),(4,[(2,3,4),(1,1,5)]),(4,[(1,1,3)]),(0,[(2,0,1),(2,2,5),(0,0,3)]),(0,[(2,2,3),(2,0,1)]),(0,[(0,2,3),(2,0,1)]),(1,[(3,0,4),(3,1,3)]),(0,[(2,0,1),(2,2,5),(2,2,3)]),(0,[(2,0,1),(2,2,5),(0,2,3)]),(4,[(3,2,4)]),(4,[(3,2,4),(1,1,5)]),(0,[(2,3,4),(2,0,1)]),(27,[(3,0,1),(2,2,4)]),(0,[(2,0,1),(2,2,5),(2,3,4)]),(0,[(2,3,4),(2,0,1),(1,2,6)]),(0,[(3,1,2),(0,0,5),(2,3,4)]),(0,[(0,3,4),(1,1,5),(2,0,1)]),(0,[(0,3,4),(2,0,1),(1,2,6)]),(1,[(3,0,4),(1,1,5)]),(0,[(2,0,1),(2,2,5)]),(1,[(3,0,4),(3,1,3),(3,5,6)]),(0,[(2,0,1),(1,2,5)]),(25,[]),(0,[(3,1,2),(2,0,5)]),(0,[(0,0,2),(1,1,5)]),(0,[(2,0,1),(0,2,5)]),(0,[(2,0,1),(2,3,5)]),(0,[(2,0,1),(3,3,5)]),(0,[(2,0,1),(1,3,5)]),(0,[(3,1,3),(2,0,5)]),(0,[(0,0,3),(1,1,5)]),(0,[(2,0,1),(0,3,5)]),(0,[(0,0,1),(1,0,1)]),(25,[(1,2,3)]),(0,[(1,0,1),(0,2,5)]),(0,[(1,0,1),(2,2,5),(2,3,4)]),(0,[(1,0,1),(0,2,5),(2,3,4)]),(0,[(1,0,1),(3,1,2)]),(0,[(1,0,1),(0,0,2)]),(0,[(1,0,1),(3,3,5)]),(0,[(1,0,1),(0,3,5)]),(0,[(1,0,1),(1,1,3)]),(0,[(1,0,1),(2,0,3)]),(0,[(2,0,3),(0,3,4),(1,0,1)]),(0,[(1,0,1),(0,0,3)]),(0,[(0,0,3),(2,2,5),(1,0,1)]),(0,[(0,3,4),(0,0,3),(1,0,1)]),(0,[(1,0,1),(2,2,3)]),(1,[(3,1,3),(1,0,4)]),(0,[(2,3,4),(1,0,1)]),(0,[(0,3,4),(0,0,1)]),(0,[(0,0,1)]),(0,[(0,0,1),(3,1,2)]),(0,[(3,1,2),(0,3,4),(0,0,1)]),(0,[(3,1,2),(2,3,4),(0,0,1)]),(0,[(3,0,2),(0,0,1)]),(0,[(0,3,4),(3,0,2)]),(23,[(2,0,2)]),(0,[(0,0,2),(0,0,1)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,0,1),(2,2,5),(0,0,2)]),(0,[(0,0,1),(2,2,5)]),(0,[(0,0,1),(2,2,5),(0,3,4)]),(0,[(0,0,1),(2,2,5),(2,2,3)]),(0,[(0,0,1),(2,2,5),(2,3,4)]),(0,[(2,0,3),(0,0,1)]),(0,[(2,0,3),(0,3,4)]),(22,[(2,0,1)]),(0,[(2,0,3),(0,3,4),(0,0,1)]),(1,[(0,0,4),(1,2,5)]),(0,[(1,1,3),(2,0,5)]),(0,[(3,0,3),(0,0,1)]),(0,[(1,0,3),(0,0,1)]),(0,[(0,0,3),(1,0,3)]),(1,[(1,1,4)]),(1,[(1,1,4),(0,0,4)]),(1,[(0,0,4),(1,2,5),(1,1,4)]),(0,[(0,0,3),(0,0,1)]),(0,[(0,0,3),(1,1,5),(0,0,1)]),(0,[(0,0,3),(2,2,5),(0,0,1)]),(0,[(0,3,4),(0,0,3),(0,0,1)]),(1,[(0,0,4),(1,0,1)]),(1,[(1,0,1),(3,2,5),(0,0,4)]),(1,[(0,0,4),(1,2,5),(1,0,1)]),(1,[(0,0,4),(1,1,5)]),(0,[(2,2,3),(0,0,1)]),(1,[(3,1,3),(0,0,4)]),(1,[(0,0,4),(1,2,5),(3,1,3)]),(0,[(0,2,3),(0,0,1)]),(0,[(0,2,3),(2,0,5),(0,0,1)]),(0,[(0,2,3),(1,0,5),(0,0,1)]),(0,[(2,3,4),(0,0,1)]),(27,[]),(27,[(0,0,1)]),(0,[(0,0,1),(2,3,4),(1,5,6)]),(0,[(0,0,1),(0,3,4),(1,5,6)]),(0,[(0,3,4),(3,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3),(3,1,2)]),(0,[(2,0,3),(3,1,2)]),(0,[(2,0,3),(0,3,4),(3,1,2)]),(0,[(3,1,2),(2,0,5),(2,0,3)]),(0,[(1,0,3),(3,1,2)]),(0,[(1,0,3),(3,1,5),(3,1,2)]),(0,[(3,1,2),(2,0,5),(1,0,3)]),(0,[(2,3,4),(3,1,2)]),(0,[(3,1,2),(2,0,5),(2,3,4)]),(0,[(3,1,2),(1,0,5),(2,3,4)]),(28,[]),(0,[(3,1,2),(2,0,5),(0,3,4)]),(0,[(3,1,2),(3,0,5)]),(0,[(3,1,2),(3,3,5)]),(0,[(0,2,3),(1,1,5)]),(0,[(0,3,4),(0,1,2)]),(0,[(0,1,2)]),(0,[(0,1,2),(3,0,2)]),(0,[(3,0,2),(0,3,4),(0,1,2)]),(0,[(0,1,2),(2,0,5),(3,0,2)]),(0,[(0,1,2),(1,3,5),(3,0,2)]),(25,[(1,1,2)]),(5,[(1,1,2)]),(0,[(3,0,2),(2,3,4),(0,1,2)]),(4,[(3,1,3),(1,4,5)]),(0,[(3,0,2),(0,1,2),(1,1,5)]),(0,[(0,1,2),(2,0,5)]),(0,[(0,1,2),(2,0,5),(0,3,4)]),(0,[(0,1,2),(2,0,5),(2,3,4)]),(0,[(0,1,2),(1,0,5)]),(0,[(2,0,3),(0,1,2)]),(0,[(2,0,3),(0,3,4),(0,1,2)]),(0,[(2,0,3),(2,2,5),(0,1,2)]),(0,[(1,0,3),(0,1,2)]),(0,[(1,0,3),(3,1,5),(0,1,2)]),(0,[(1,0,3),(0,1,2),(2,5,6)]),(5,[(1,1,2),(3,3,4)]),(0,[(0,1,2),(2,3,5)]),(0,[(0,1,2),(1,3,5)]),(0,[(2,3,4),(0,1,2)]),(0,[(0,1,2),(2,3,4),(1,5,6)]),(4,[(1,3,4),(3,1,5)]),(0,[(0,1,2),(0,3,4),(1,5,6)]),(0,[(0,0,2)]),(0,[(3,0,2),(0,0,2)]),(0,[(0,2,3),(2,0,5)]),(0,[(3,0,2)]),(0,[(3,0,2),(2,1,3)]),(0,[(2,1,3),(2,0,5),(3,0,2)]),(0,[(3,0,2),(2,1,3),(1,5,6)]),(0,[(1,1,3),(3,0,2)]),(1,[(1,0,1)]),(0,[(1,1,3),(0,0,5),(3,0,2)]),(0,[(1,1,3),(0,2,5),(3,0,2)]),(1,[(1,0,1),(3,2,5)]),(0,[(1,1,3),(3,0,2),(2,5,6)]),(0,[(2,0,3),(3,0,2)]),(0,[(2,0,3),(0,3,4),(3,0,2)]),(0,[(0,0,3),(2,2,5)]),(0,[(2,2,3),(3,0,2)]),(0,[(2,3,4),(3,0,2)]),(0,[(3,0,2),(1,1,5),(2,3,4)]),(4,[(1,2,4)]),(4,[(1,3,4),(1,2,4)]),(4,[(1,2,4),(3,0,5),(1,3,4)]),(4,[(1,2,4),(3,0,5)]),(0,[(0,3,4),(3,0,2),(1,3,6)]),(29,[]),(0,[(3,0,2),(2,1,5)]),(0,[(3,0,2),(1,3,5)]),(0,[(0,2,3),(1,0,5)]),(2,[(2,0,1)]),(0,[(0,0,2),(2,1,5)]),(0,[(0,0,2),(3,1,5)]),(0,[(0,0,2),(1,1,5),(2,3,4)]),(0,[(0,0,2),(0,1,5)]),(0,[(0,0,2),(2,1,3)]),(0,[(2,1,3),(2,0,5),(0,0,2)]),(0,[(0,0,2),(2,1,3),(2,5,6)]),(0,[(1,1,3),(0,0,2)]),(0,[(1,1,3),(0,0,5),(0,0,2)]),(0,[(1,1,3),(0,0,2),(0,5,6)]),(0,[(0,0,2),(2,0,3)]),(0,[(2,0,3),(0,3,4),(0,0,2)]),(0,[(1,0,3),(0,0,2)]),(0,[(0,0,2),(3,3,5)]),(0,[(0,0,2),(1,3,5)]),(0,[(2,3,4),(0,0,2)]),(0,[(2,1,3)]),(1,[(2,0,1)]),(0,[(2,1,3),(2,0,5)]),(4,[(3,1,3),(1,0,2)]),(0,[(2,1,3),(1,0,5)]),(0,[(2,1,3),(2,2,5)]),(0,[(3,1,3)]),(0,[(1,1,3)]),(0,[(1,1,3),(3,0,5)]),(0,[(1,1,3),(0,0,5)]),(0,[(1,1,3),(0,2,5)]),(0,[(1,1,3),(0,0,3)]),(4,[(1,0,1)]),(0,[(0,1,3)]),(0,[(0,1,3),(2,0,5)]),(0,[(0,1,3),(1,0,5)]),(0,[(2,0,3)]),(0,[(0,0,3)]),(0,[(3,0,3),(2,0,3)]),(0,[(1,0,3),(0,0,3),(2,5,6)]),(0,[(0,3,4),(0,0,3)]),(0,[(0,3,4),(1,1,5),(2,0,3)]),(0,[(2,0,3),(1,1,5)]),(0,[(2,0,3),(2,2,5)]),(0,[(2,0,3),(3,1,3)]),(4,[(1,0,2)]),(0,[(2,0,3),(0,2,3)]),(0,[(3,0,3)]),(0,[(1,0,3)]),(0,[(1,0,3),(3,1,5)]),(1,[(1,1,4),(3,0,5)]),(0,[(1,0,3),(0,2,5)]),(0,[(0,3,4),(1,1,5),(0,0,3)]),(0,[(2,2,3)]),(0,[(0,2,3)]),(1,[(3,1,3)]),(0,[(0,3,4)]),(0,[(2,3,4)]),(0,[(0,3,4),(1,1,5)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[7,8,9,10,11,12,13,15,20,21,23,28,29,31,39,41,43,45,47,52,53,54,55,56,57,58,59,60,61,62,63],[0,1,2,3,4,5,6,14,16,17,18,19,22,24,25,26,27,30,32,33,34,35,36,37,38,40,42,44,46,48,49,50,51])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x100000,0x200000,0x800000,0x10000000,0x20000000,0x80000000,0x8000000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n36_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x4000,0x10000,0x20000,0x40000,0x80000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 344 344 8589934591 31 33 8589934592 0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[31,18,35,9,21,8,19,6,40,12,44,11,29,1,26,32],[72,0,15,2,3,33,16,186,141,77,34,81,78,90,75,20],[62,76,115,57,66,30,71,58,239,60,138,7,100,101,42,271],[188,227,121,88,84,105,69,68,63,36,215,175,178,347,268,193],[65,64,350,353,38,375,185,344,367,152,346,352,355,360,378,79],[314,70,351,361,370,371,399,377,381,85,169,345,349,376,354,401],[358,380,387,582,531,238,153,93,216,10,348,365,373,369,403,386],[396,557,472,525,148,263,260,389,357,388,356,398,359,364,372,407],[400,394,565,583,579,49,282,413,426,445,456,502,503,532,279,142],[287,5,404,362,363,374,406,385,395,434,563,584,577,416,412,280],[580,446,476,465,480,508,533,591,589,574,80,288,99,231,143,262],[232,366,368,390,391,402,379,397,408,409,604,431,432,435,555,415],[419,425,424,428,483,470,566,453,455,457,479,459,475,492,491,497],[501,504,527,529,535,594,602,590,154,132,37,140,149,124,312,307],[321,170,384,281,405,393,468,467,466,433,429,488,546,411,410,414],[423,422,418,420,421,427,484,441,443,444,447,448,454,588,477,558],[474,452,496,486,521,530,538,539,544,536,545]]
def n36_d2_0 := decStates xRoots6 wBank 10 1 [0xe407118c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 0 []) n36_cfg (LevelN_nil true n36_T 1) rfl rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxHeartbeats 0 in
theorem n36_len2 : 1 = n36_d2.length := by decide +kernel
def n36_d3_0 := decStates xRoots6 wBank 10 10 [0x7118014016007c94,0x3e01826032000180,0x2505f00c90019001,0x24a006b09601c88c,0x4003098e7340390f,0x1c80e27982019ce5,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 := levelStep_fast (nl := 1) (nx := n36_x2) (decHints n36_P 2 [0xec0f]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxHeartbeats 0 in
theorem n36_len3 : 10 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n36_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 10) (nx := n36_x3) hs n36_cfg n36_l3 n36_len3 rfl
def n36_d4_0 := decStates xRoots6 wBank 10 48 [0x73505f00c061bd01,0x260303e8822a018d,0x4401a0181f344030,0x40f9a8019200303e,0x40038481f3500311,0xa1001826030028,0x446004d401c00118,0xa200187a009a801,0x11004d400c0704c0,0x60389e00a02019,0x5084d40dc1311cd8,0x280d1301998a0d07,0x33404260f4333,0x46a026591384c84c,0x1c0003d0100c132c,0x6a0061e9306a0720,0x446018f000c13260,0x61307a0322001,0x130190800c3d018f,0x4c0980c88018050,0x280304c0644003,0x320201922031e,0x17c030190121c260,0x88180680c84022,0x8b10440d00c0644,0x5c0060388c78074b,0x4b4001612e037118,0x221c8ac6a0741e,0x134200a00c0704d1,0x6e099b0060141b8,0x3350030e41335092,0x70001ce5c0be0182,0x68e72]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 := n36_g4 (decHints n36_P 27 [0xfc0fc0f20ff0f20f,0x2f80f70f02ff2f02,0xf12f70f80f870f00,0xf12f02ff0f01f71,0x1f01ff0f70f7]) (by decide +kernel)
def n36_d4_1 := decStates xRoots6 wBank 10 18 [0x200c913507b244b4,0x4215932028008081,0xe800384990e4003,0x22792b0980058932,0x68372c43a160b10e,0x1834688341c92a1,0xd4044e800cd13a0,0x20350a1702f80648,0x501c0050003580b,0x1a0180e88056320,0x440c0343742011]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_1 : LevelN true n36_T 4 n36_d4_1 := n36_g4 (decHints n36_P 7 [0xc0f20f70f80ff2f8,0x1d]) (by decide +kernel)
def n36_d4 : List (List Nat) := (n36_d4_0 ++ n36_d4_1)
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := (LevelN_append n36_l4_0 n36_l4_1)
def n36_x4 := toC16 n36_d4
set_option maxHeartbeats 0 in
theorem n36_len4 : 66 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n36_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 66) (nx := n36_x4) hs n36_cfg n36_l4 n36_len4 rfl
def n36_d5_0 := decStates xRoots6 wBank 10 48 [0x73c4030181f1bd11,0x3e018de6a834038d,0x210c014e9854d61,0x2180106701a00060,0x300d01c000211803,0x42280601a000108,0x163020d603403000,0x7a220601a0419c51,0x607d09048000181,0x303e848be000,0x1098000181f44487,0x22f8060000c0fa8,0x4448700c000181f5,0x40f9aa088060303e,0x540304c1f350033a,0x2083e4e8062783e6,0x41a07c953241f274,0x183e6a8820183e6a,0x5c00c9007cd43240,0xf9b8068000f9,0x4034030001f45115,0x2a0a2a018000fa2,0x54101c000400f0,0x600a120180e0001e,0x5434004c701c002c,0x88000980c00a300,0x13541100c06005,0x7000230026e03408,0xf401370460049,0x7a009b81e8024f0,0x4403158014501a,0x26e00e0002600a3,0x3013004dc00c130,0x1826009a8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 := n36_g5 (decHints n36_P 70 [0xf02f75fc0f20ff2f,0xf20fa0f20ffb1c0,0x70f20ff0f22fa0fc,0xff0f81b1bc3f61b4,0xf61b420f00441b12,0x2ffb1f2f81b1b75,0xf71f71fd3f03ffb,0xf7af32f1b32f01f8,0x70df4411f770df32,0xff3f32f44e3f6667,0x71f11]) (by decide +kernel)
def n36_d5_1 := decStates xRoots6 wBank 10 48 [0x60050906916004dc,0x1e000028480e0042,0xf80700001424071,0x26a82a0380000a12,0xc070051100c4f00,0x48060d0026a8220,0x44742407000ca11d,0x1e23a120380007,0x590301311cdc0dc0,0x342393a0886e239,0x18214244808497,0x424a8821093a0a80,0x2740d000213701a0,0xd07a011e80042e,0x58023d00304c023d,0x6a9d600004708348,0x41a008d50acec008,0x84c0013019a0a15,0x332f026000060cd1,0x20a01826199e8098,0xcd1145c2600033,0x4c000668884c3f00,0x2d41a09833354700,0x46a8225913a0d066,0x640003cd5044032c,0x80926a8720792e1,0x493541012497000,0x213a018924b80600,0x7103000590cd0016,0x10c9e21d0010c1,0x6a1a2d439]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_1 : LevelN true n36_T 5 n36_d5_1 := n36_g5 (decHints n36_P 57 [0xfd3f80f04fd3f01f,0xb52f52f432f42f11,0xff71df0b000b14f1,0xf2e0881114b4688a,0xf0084688af8a0021,0x5f021f0081f42f85,0x1b103f04f424f49]) (by decide +kernel)
def n36_d5_2 := decStates xRoots6 wBank 10 48 [0x3260d500c1a260d5,0x4a888010d9720880,0x653c42b014001,0x4158c8028a083074,0x20d60ac641284841,0x158c8241ac15a302,0x63e000220063e0,0x40001e80c7c00023,0x56019300683d018f,0x980c8c022018,0x63e00304c063e00a,0x60980c780180980,0x3e01100c13019300,0x48b00c7c0005180c,0x242b014000191106,0x31d21585a0000c8,0x439000063c487000,0xc908740000c78,0x3000064845f00c0,0x2a0180003242168,0x63c48700c0001921,0x560d00c6c8062780,0x364110300a019090,0x41300c888562080c,0x4403098064440306,0x322201834031e20,0x403018f10440a00c,0x4022068000323020,0x64c00c034000192,0x769d206806000,0x52e403000ed3c40c,0x7806000b29d2002c,0x3a02cb51180b2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_2 : LevelN true n36_T 5 n36_d5_2 := n36_g5 (decHints n36_P 50 [0x81d0f221f67f42f0,0x7f91f87f77fe71df,0x1f8a1f13f91f91f9,0xfa5f91f888af8afa,0x1f9af71f13ff0f34,0x1fc1f77fa0f122fb,0x34f33f20f23fa7fa,0xf31f13f31f20f91f,0x31fc1fc1]) (by decide +kernel)
def n36_d5_3 := decStates xRoots6 wBank 10 48 [0x40f401c00464f1,0x6277000081e21e11,0x104c04101c103,0x202800b11e20680e,0x7800220f800cea2d,0x8c7c018441783,0x4462f003118bc01c,0x208c5e0182317817,0x70f4f800c462d02,0x7a5e0181e9780d0,0x53d0030983d3511a,0x680187a5a03c0d07,0xef3d005000ef3,0x47796c029de5b074,0x58f401400158f40e,0x1580a749ac1c8002,0x4132f00346c133d0,0x19e801922099e848,0x18870132f0034701,0x265e0140380009a,0x604cbc874132f03c,0x2678018038267c43,0xc0704d3000c070,0x67a0181b8267c022,0x705104cbc00c0404,0x50266e014018266,0x4dc0300a04ccc030,0x43e099780612409]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_3 : LevelN true n36_T 5 n36_d5_3 := n36_g5 (decHints n36_P 90 [0xfd1f884b7f8870df,0xf2e4d1f4d1f01f62,0x80f412f477f62fb5,0x441b4448488df0df,0x81f1b67f41b423f8,0x1b1b91f81b44414f,0xc0df4a44a7af32f4,0x8af2e8cb4a8ac5f9,0xf72f43f11fc5f1e8,0x69c0dfa1f95fa852,0x8472f64a1f43f1e4,4]) (by decide +kernel)
def n36_d5_4 := decStates xRoots6 wBank 10 48 [0x604cd400c7b04cf4,0x6805006099a80184,0xa33e11d00c133,0x600e001469400e,0x44912f037000a33e,0x19227a006489680,0x3c40559897044,0x4c402c0007880a2c,0x7000f10b458000e,0x184d00e002424d0,0x4842b0140700111,0xe002423200a0380,0xe407000f1030050,0x1721d00e001e2,0xe9054f0000e93c,0x4d06e001e2064420,0x35405164003c4,0x2872130006a87209,0x26000d50e826000d,0x1c2019dc001e2438,0x7014003c49901400,0x62159120280088ac,0x980044403478003,0x20184c0022274006,0xf122439000f126,0x74006001e2448740,0x43c2d4895a0003c4,0x389e748341e16a28,0x3300c0713cf10300,0x12e129e24b9341b9,0x151f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_4 : LevelN true n36_T 5 n36_d5_4 := n36_g5 (decHints n36_P 77 [0xf8441b1b648881df,0x1e4aaf4d0f41b434,0x8af86424f413fc5f,0xb881dfa5f81b46a4,0x9cb1f4af3faaf0e1,0xf4b1d44f1d44fc7f,0x2f4b4b54f4b54f03,0xb153f164fa0f42f4,0x5f85fa7f64f14b14,0x62f06033f53fb7fd,0xd3f]) (by decide +kernel)
def n36_d5_5 := decStates xRoots6 wBank 10 39 [0x32640531d6901497,0x741312e9004a4b85,0x28074241a160b90,0x215882039b208818,0x1cf10440a00c0744,0x60141ba12208060,0x4b9044920dcd9044,0x2822018726a8822c,0x353c81a2d43a068b,0x1aa120745a8181d1,0x1324032d41117c03,0xa65a426b4440d17,0x156a35803240b40,0x47c1e6028326b056,0x3037108f80304248,0x5a0006e446211780,0x11803458000f8034,0x3800940220680e00,0x301c004c00c0340,0x180686e00250068,0x31290603459000f8,0x22068066e0563212,0x34cc0440c034dc0,0x881a019a808818]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_5 : LevelN true n36_T 5 n36_d5_5 := n36_g5 (decHints n36_P 51 [0xf43fe7fc5fd7f64f,0x71df42f2e3f7af72,0x2fc3f454f54f016f,0x1cb641b1b181b1b2,0xe7f9d7fd7fac0df9,0xc1fe7fac0dfc1f41,0x44144fb31fd7f44]) (by decide +kernel)
def n36_d5 : List (List Nat) := ((n36_d5_0 ++ (n36_d5_1 ++ n36_d5_2)) ++ (n36_d5_3 ++ (n36_d5_4 ++ n36_d5_5)))
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := (LevelN_append (LevelN_append n36_l5_0 (LevelN_append n36_l5_1 n36_l5_2)) (LevelN_append n36_l5_3 (LevelN_append n36_l5_4 n36_l5_5)))
def n36_x5 := toC16 n36_d5
set_option maxHeartbeats 0 in
theorem n36_len5 : 279 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n36_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 279) (nx := n36_x5) hs n36_cfg n36_l5 n36_len5 rfl
def n36_d6_0 := decStates xRoots6 wBank 10 48 [0x535c0502c010d515,0xe0006a7c80a6586,0xd4d7014710d4d70,0x66b9371216e1280a,0xc1f1bcd50d00148,0x18de5a8343796a0,0x4085b0de4916b2f8,0x312e2c001129f206,0x835e271809f0162,0xc008108c868008,0x10140b0040845400,0x106f00e000020423,0x356d020de064010,0x6041bc06a4a041bc,0x580d0a0083780d0f,0x301098832930107,0xdc290082ec03000,0x600421a0681604,0x7902830020cf0280,0x42322c000041,0x4028000210d02807,0x2e05006000108a81,0xa00827c051c4083,0x40413e060140419f,0x6408378f40209d5b,0x5f000210107e1e60,0xd0000837842020,0x106f01a000106e,0x1e03407020de0344,0x510104f128041]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_0 : LevelN true n36_T 6 n36_d6_0 := n36_g6 (decHints n36_P 171 [0x1f00b363f0cf7f5b,0x6331b1b91f1b6003,0xf0f601001b1bd0f0,0x1652df0014c0f000,0x1640400102f3e400,0xe04331b1bd52df1b,0x13b4611e0101b1b2,0x12c0df2422df013b,0x53f05b031f02c116,0xfbaf14113bfb13b8,0xf2f03b113b1110ca,0xf070f522df7b12f0,0x113b032f001f1071,0x32f13b13b80013b1,0x13b441362df3b12f,0xb1170ff2f71f101f,0x81884413b70f13bf,0x1b80f1b3b81b1b4]) (by decide +kernel)
def n36_d6_1 := decStates xRoots6 wBank 10 48 [0x3c1f374228a49e,0x32018000783e8a80,0x181f3e4000181f3,0x2018000303e88800,0x7cd500c000181f4c,0x50000f9ba090000,0x1f3745f0001f374,0x284c0003e6a90e00,0x1f4540a00c0007d1,0xfa2a2f806000,0x70440307cd521c03,0x3c028cc4b8a51513,0x33d6f1989e034662,0x10029487c14002,0x1003c014540700,0xa120801e009ae0,0xf0051501c0003c,0x6806078026b80600,0x700049f000b3004d,0x1f2028003280298a,0x15c40127c0019401,0x28c8000800c00a6,0x18014c411000060,0x26eae40093e01800,0x40f5005150f80b00,0x188207a8026b8000,0x14540700010005,0x1020009ae0900008,0x13f003040013d41,0x2b0029a0002b0,0x12780004c0137003,0x2a42009ae0980]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_1 : LevelN true n36_T 6 n36_d6_1 := n36_g6 (decHints n36_P 231 [0x11f004b024f04b88,0xf22e04b84bf3fd3f,0x52fc0f011f9fc1d,0x80004b84b14f21f,0x81fdaf5d1df122e,0x400d0f401e352f,0xb34f003f1ba1f11f,0x4b0d3ff3f067f1,0xf403301b674f3301,0x1b13f152f00400d0,0x23f1ba5ff0f077f,0x4b021f85f074f14f,0x70952df604221b1b,0x81f095f60e1b0070,0x141116100d0f4033,0xf08f0b0b1011411,0x4f0baaf990b918fa,0xf22fd5f0b90b0b6,0xf22fc7ffafeaf99a,0x100c1f28fea1dfe5,0xf0d1df062fb7f210,0xf0a0f0bf00d1f062,0x202df3102df360d1,0xf66780df441e672f,0x87f6697fc3f6770d,0x70df441e6b7fe3f6,0xdf6770df770df667,0xcf7f6770]) (by decide +kernel)
def n36_d6_2 := decStates xRoots6 wBank 10 48 [0x700001375660049f,0x28c8b0000027c89,0x14a41101c000,0x60380000a620600e,0x4f919c00004f900,0x1f000009ba2c8000,0x4dd00c1200001454,0x5000009ba7b00000,0x145415000013741,0x9e0093e0184c000,0x7004cf0f807004cf,0x26bae60093e0a80,0x33cf10049f014f10,0x21f0026b82a02002,0x49f0943e004d701,0x6b84a8f8026ba3e0,0x4f60049f05405004,0x78340093eb48024f,0x150940135d200049,0x6009ba0d0024e8,0x1354110300137411,0x660c8026f0220180,0x32847374228ac9e3,0x6868000788e6e800,0x18473e40c0000f11,0x1480e0008e7c8000,0x473e40c01c0011d,0x78240008e6e86e00,0x11030473741211c9,0x596a5e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_2 : LevelN true n36_T 6 n36_d6_2 := n36_g6 (decHints n36_P 148 [0xf064fc7fe71df1bf,0x4f670dfe3f2322d,0xf38f00ba22df0c1f,0xd5f132df31022f04,0xb7af000bb1f232df,0xff5f353f1d1fb1fb,0x31f53fd5ff71dfb1,0xf82f84f82f82f84f,0xf0006f1184f82f84,0x4a42df1a42dfbbc5,0x881df44000b0b004,0xb6b1f0b0bbb0b43f,0x87f440b6c3feb0b0,0x52df6662244670df,0xf6eb6672feb77444,0x1d446b1f62f04f97,0xf54f2bf1d68f52df,0x210a7f4b1df42f28,0x722df042f2622df0,0xf75f2032df39254f,0x2375f33f439af3a7]) (by decide +kernel)
def n36_d6_3 := decStates xRoots6 wBank 10 48 [0x7048b527e2c2d49f,0x78426e82a5291,0x84f900006084d90,0x40a80c1099e0000c,0x4800084d50882127,0x109ba05000109ba0,0x4d71282127c15000,0x380a1092e4989410,0x1f16c2125c950849,0x13d168424f0a4109,0x127819084be06421,0x6e28800531ea0684,0x1c0032929144a62,0x27e06e001947c818,0x3cbd8b87e0340b49,0x539784a2e85e1e91,0x44b5d4af5d47f064,0x30046b80a3285079,0x7506526008f6048b,0x4600116e00136011,0x23f0030000600931,0x6c440045f0004400,0x4c023f0a05d8023,0x1242098045f000,0x1c00009210100700,0x480e00004948240,0x23d631000023d4,0xa200]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_3 : LevelN true n36_T 6 n36_d6_3 := n36_g6 (decHints n36_P 171 [0xf0b004b1116114b3,0xf10b13e04b84b144,0xe7f0b01e3886844,0xd7f1b3bf0b000b0,0xcb5fb5f34b044f1,0x304b00335b616336,0x1e81d0b88868ab63,0xbac3b3bf43b3b10b,0xff22df94f70716f3,0xf13b1414a4fa4f54,0x4484718c0df92c0d,0xdf10009113848484,0x8b4faa02df188fe1,0x468b4fa4d8c4f46,0x881e10100114e010,0x7014e048f12e010,0x716f]) (by decide +kernel)
def n36_d6_4 := decStates xRoots6 wBank 10 48 [0x8f509800008d5,0x525b800011f20d00,0x24c4b7000023,0x63824e011e6018fc,0x48022dc931280239,0x116e340240118f1,0x40229c1a008b7144,0x50045a9d80116a75,0x23f01100c023d41,0x17c210045f000210,0x43e42b4a09f28802,0x6000b87a80e000b,0xb62f45a170a70,0x2114665f00a5b16e,0x18334c400018333e,0x2000199ea018000,0x333d412000333d4,0x284c000666a8f600,0xccf9098000ccf,0x63f00019a623f0,0x100c333d4110ccbd,0x591ea001645e82,0x1a4ae0146929c030,0x407a531a0d25701a,0x603d310300001,0x38000801e988060,0x531030070000f4a4,0x1e948060380007,0x590000f3e40c0dc0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_4 : LevelN true n36_T 6 n36_d6_4 := n36_g6 (decHints n36_P 241 [0x12e01011e3110100,0x953010dc61242df,0x14b000110100881,0xb001b3b0063b1102,0xdc67330003b03b03,0x48f00881114b310,0xbb1126f332e011e,0xf1e1001552df111e,0xb0dc111a1df36f4b,0x46246f0b10100100,0x341100b3b8891c4f,0x853b630b33111ac3,0xdfd4f60758f00020,0x6f5f05bf00070201,0x78f00068f3301b33,0x4f667bf6bf58f2e0,0x5bf020020201df0d,0x9bf46246f08bf47,0x74a4abf13774ad4f,0xe1df8e10c488f131,0xfae1df2a8f98f22,0xfb8f256f42f294fa,0x24ba7f0b2222]) (by decide +kernel)
def n36_d6_5 := decStates xRoots6 wBank 10 48 [0x5dcbd0940503cd7,0x667c800031667c80,0x27c051fca701c002,0x24e8462493e19092,0x249f32c4927c0b12,0x2493e000924e8002,0x44927c201249f114,0x28924b80a2493e78,0x351249f0944927c0,0x4c22a128924bc,0x700c00260f500c26,0x727ba525c80b1b16,0x10008dcf53b1292,0x60c9705e0901916e,0x653cc05060653c,0x7980a000ca7880a0,0x405194d701471194,0x40c25d0323097415,0x502dc00040503d57,0x1ae01800281ea080,0x40145039c2b01450,0x7e002f25ec703f8c,0x9b2d6391dd791,0x71d1365b8a64d96e,0x2b0157a35e3b17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_5 : LevelN true n36_T 6 n36_d6_5 := n36_g6 (decHints n36_P 121 [0xa4f2bbf32584f82f,0x8fe5f97b4e16c1f2,0xbf9908feaf97b7b1,0x82f0b0b82f1e90b1,0xbf8b1dff5f34b099,0x811222cbf369c27,0xb3bbb0441000220,0x19115b15b1118407,0x8484dbf11ebf1dbf,0xf1ce52df69c21121,0xab612715272e4fe4,0x6380df113903300]) (by decide +kernel)
def n36_d6_6 := decStates xRoots6 wBank 10 48 [0x7110482dca48f0bb,0x2f1f0905bc7a2416,0x1284839c2b128483,0x62413e8c0905b8c8,0x4c482dc2c120b70a,0xf0905b8c82416e4,0x4a40d0b30ac4825c,0x81a1a16c0a8685b,0x63c409000100193,0x2b00c7c006080,0x63e0030005601930,0x980c9c0000980,0x3e4b4000063e4110,0xc7c9f00000c,0x18eb13c00018f90f,0x2000032620a8000,0x403048000193100c,0xc7c80a0000c78,0x7909800018d91440,0x32320d000031,0x402800019290440a,0xc7c85a0000c7481,0x10400018f9054000,0x31f25c800031b2,0x4415000063a48a00,0xc9884a0000c7,0x42600006444031ec,0x806130000326201,0x64c40a00c000193,0x340317204806000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_6 : LevelN true n36_T 6 n36_d6_6 := n36_g6 (decHints n36_P 255 [0x66f66f0b0dffbfbb,0xb5f10cfb5f113fbf,0xf431df110b0df0cf,0xae1df1e1031f431d,0x2280224b084b4b0,0x80081e04b4b81e01,0xc8f000881e04b4b,0x641df88cb0eb4f00,0x4fcbcbe8fd8fcbcb,0x1ac1df8b7f1cfcbf,0x211c1df8037b1002,0xdf0a8f2c1df87b7b,0xf11111f276f9ca32,0x1dc1df119111322d,0x4b004b84b210186f,0xb2cf1010011e04b1,0xf020176f3c1df857,0x296f73f23cf1cff8,0xf1122522df11173f,0xdf0163f1caf1ec1d,0x4f012e04b84b1ed1,0xaf4cf17b11109f8a,0x14e04b84b44f1e1b,0x4bb32df04b84b01,0x2f0005cf0008004b,0x76f9cf32df58f005,0xdf81e1df52f019f2,0x2df2e1b8f3cf2ed1,0x6cfcc1df110011b5,0x1e10b176f17d1df,0xb1]) (by decide +kernel)
def n36_d6_7 := decStates xRoots6 wBank 10 48 [0x1018b904403018f9,0xc788220600c7c88,0x42018f8044030,0xbd9f206800031f0,0x6c0010a3f3e01500,0x769723114859c803,0xaf9087b9047d000,0x5978068e45702a39,0x3a3d470330b32500,0x16a1e1745b878001,0x40f54647700119,0x140380008262be00,0x4540901c00041310,0x81ea0481400020,0x557d000103d42d00,0x207a9e4000207,0xf55f800040f5054,0x29680816a4000008,0x575f0102dc3c040b,0x5a0816e04814081,0x73c8102dd7d040b7,0x6ebf0205b82a0816,0x2d451040b5200102,0x204806081ea0d020,0x90040f4104102d,0x7c8207a1200816c0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_7 : LevelN true n36_T 6 n36_d6_7 := n36_g6 (decHints n36_P 244 [0x1df112192e1d8fcb,0x6f46f173ff4f219d,0xecbc8fcb1e46f224,0xf81f19fe8fac1df2,0xb98882262f3cf176,0x462df1cb9cbcb88c,0x8f996f11e1df8191,0x448cb49484b23e1f,0x1df198f5517b0049,0x8441e17172910b2e,0x716f00104448108,0x62e10bf161611617,0x8f1239f829f121e1,0x2012312106121110,0x1000331b1b007731,0x39e1df1b00776100,0x3030618f111e0301,0x10740711e0330077,0x3431b1b41b0400,0xf44334b2d1f41e01,0x1bd52df1b1b33139,0xe1b6480e1b64188,0x188]) (by decide +kernel)
def n36_d6_8 := decStates xRoots6 wBank 10 48 [0x5000103d0f9040b6,0x12196a068205b01,0xc0af054000c0ed0,0x6181d22c0605c82a,0x600c0dc303e40c01,0x1825000084910609,0x4000c0ec01c00108,0x1d45e81a1815c06,0x7c002442f4ea1fc0,0x441781e000441,0x62f0881f83c220be,0x3322978230fc0008,0x8a462f1245fcbe0,0x602c905b84523978,0x16492dc89014183c,0x5e07a3f0001e9780,0x9000563f01a0f4,0x31e804806000ac9a,0x36014e92dc1100c5,0x1f8029765b00a749,0x446c132f80046c13,0x380997c00238099f,0x4d3801c0004cf84,0x267e02203800,0x4cfc0280004cdc01,0x80997c8e8000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_8 : LevelN true n36_T 6 n36_d6_8 := n36_g6 (decHints n36_P 318 [0x9f1e414144180e1b,0x1616111614144112,0x20ecb2255cb92119,0xb162dfcb2e2890b9,0x84cb062df8cb8222,0xa99493e890b2e898,0x494aa49f2f2e494a,0x6b4ee1df52ba412f,0xb8fe1df9e1dfa527,0xcf1b1b81b41b4481,0x40e1b6b1c1df81b7,0x8cf4e41bc11df81b,0x4f1df4405f2f1df4,0x4e71df42c1df49f4,0x4459f43f1df8cf4e,0x1c844984a84f71df,0xb1b81b41b441b411,0xdf81b69f1b1ba6f1,0xb41b441b47af43c1,0x5f41bdf0df1b1b81,0xf48441b41b1b1e4c,0x1b4a6f41b846cf15,0x49f1df4436fbf1df,0xbaa4b04b043f41b4,0xc8f01b1ba6f40e1,0xdf61aa72f41e0330,0xf110c11120f11302,0x2dfa4d402dfab02d,0x1df4a4d4702dfac0,0x8e02df1e84d88815,0xf9cf88cb2e883f88,0x889faacf79f4d8e3,0x4bcf92f49c0df4e4,0x1cf9cf44b6f25f2e,0x6a4b4f8a99fccf64,0xa4d]) (by decide +kernel)
def n36_d6_9 := decStates xRoots6 wBank 10 48 [0x4474132f80a04c9e,0x22018267e0060997,0x30133f00c04cbc0,0x6099e8018265a022,0x8b619c222e81100,0x1117d250445f00a1,0x4222f815088be1cc,0x60445f09a1117d25,0x4e088be934222fa4,0x4a1116c3a0444f4,0x28cbc0300028cfc,0x6e0cc9e5e1463f00,0x2dc053e8b7015212,0x65b80b2896e02ca0,0x28b74a8cb2dcfb32,0x1ba02ca45b80ab,0x4073e0003e40a2d0,0x60007a8081e0007a,0x3d1f83c000f90483,0xe278007cca6001,0x1014003cd80000bd,0x7c8b12a0007c91,0x1058000f9162550,0x1f2090b0001f2,0x643e01c003e40a16,0xa038007]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_9 : LevelN true n36_T 6 n36_d6_9 := n36_g6 (decHints n36_P 262 [0x4449c0df9c0df4e4,0xb46a4a4d6449c0df,0x2df1b1b402df1b1,0xd8f81b881b1b81b5,0x61b41bc4f1b89faa,0x3f92f1b1b8bf1b1b,0xf4441b61b4f12dfc,0x8f4f883f8802df99,0xa1b1bf4f84d012df,0x12df487fb6f425fa,0xf4848af2e44d33f6,0xf4dcf602df1b1ba6,0x1b1b81ea702df4cc,0x8f8af88afe02df88,0x41b9bf1becf4864e,0xcf41b95f61b912df,0x9f1eafcf4497f66b,0xb464486484ac1df7,0x6188aa4664641b61,0x2df2e845858863e1,0x7b464409fe12dfd1,0x47b46409fc12df44,0x6161616161684846,0x9001362df1e52df1,0x6242df0716f20bf0,0x17bfe1df801f0df6,0xa4f49f83714a002b,0xb64f22ba4f94f56f,0x2cfbb5b042df1152,0x98462dfab1df7b2,0x11024bd5f1]) (by decide +kernel)
def n36_d6_10 := decStates xRoots6 wBank 10 48 [0x70011901407000f1,0x1403800948220500,0x3e41501c003e40c0,0x6038007c88203800,0x12922807000f914,0x3800948184900e0,0xc01c004a409030,0x8140180e0026245,0x3e40900c070013,0x12338007c82ac08,0x3e40c0283700129,0x141b8007c9241b80,0xf902859000f92,0x20187c001ea048b2,0x68003d41e0f8003d,0x1ea4d0005a8184,0x43a014003d425014,0x28007a806028007a,0x3507805000f50300,0x62d8007ab04001,0x5958002f583000bd,0x7a1d0005e8720017,0x540a000dd610002,0x40021a45014001ba,0x300a0010d0240c02,0x5e81816800769140,0xbd21c002f4f2000,0x6914490006ecae00,0x3d324002f658000b,0x12d0005ecb2001]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_10 : LevelN true n36_T 6 n36_d6_10 := n36_g6 (decHints n36_P 188 [0xb3c0b822df9922df,0x99a22df0bfc22df5,0x62df3e1997d832df,0xd6f2c6f8c0df9cf5,0x53f11d6f28662df,0x92939f052dfbc0df,0x1df0bbbfc12df801,0x5e1df0bd12df822e,0xfc6f2052df8762df,0xdf92862df1205198,0x2df8a9f2bc0df152,0x52df1b962df10be1,0xf752df441fb4b223,0x1616161032df722d,0xf1c6304b1622df2e,0x615b1ebfe6f1df1d,0x52df6129c102df1c,0x132df4b13ca22df7,0x3761911161616611,0x4a36232df7125371,0xf4313714a3712b51,0x52114b1df0b40b28,0xbf4353352fc1df06,0x353352bb9f2]) (by decide +kernel)
def n36_d6_11 := decStates xRoots6 wBank 10 48 [0x4054003b51a000bd,0x8a806c18007a81,0x98004551700c260,0x201872001ea04806,0x543a000b50e4002d,0x18008a8072d8007,0x45f00c003d409028,0x18007a85a018007a,0x7521c03000f50540,0x6001ea40006001,0x6000b92dc002e517,0x5c91202800789d,0xb9478002e4f70,0x23800613000889d6,0x15852d475188003c,0x28ec5a82b2e17a0,0x4040f0b7054762f4,0x68181e17a090785b,0x3d00c4f2f4110f0b,0x16a0189e5a818279,0x52d4151dcbd01477,0xb2f16ac00fe02cb,0x14782d4052a0b50,0x20a9385e80a4e16a,0x5c1561cbd015862d,0x2a565b856029f86,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_11 : LevelN true n36_T 6 n36_d6_11 := n36_g6 (decHints n36_P 313 [0x4317fb6712352b4a,0xdf1c64b0636bf4b0,0x6f5f329c452df202,0xdf1e6165b61c661c,0xd1df38f6b1dfd32,0x1df1c61cfaf66f5f,0x2df117e1df61c6ef,0x2df5b1dfe6f66675,0xeaf636432df86fc2,0xf3daf952df7b9fa4,0x9c2bafee1dfcafb9,0xc25d1dfee1df730b,0x8839c239c2374f9,0x100b009050504b2e,0x55ae1dfb8f3ba4f1,0xdf1e6f1932df1199,0x732df9114b111de1,0xdf220022122282e1,0x880b1221117b1a32,0xb048f0b0000b4e0,0x480044040b0b0055,0x2df78f1e044b1e04,0xb9993e03e2884bc3,0x1601911161116224,0x2b7cf1f0df667011,0x2f1df047a02dfa00,0x4f94f2b4f1df41fb,0x1434434fb05f2e4a,0xc7f424f4a8f56f77,0x1161116311161116,0x3111616111612b71,0x111602e16192e163,0x4b0]) (by decide +kernel)
def n36_d6_12 := decStates xRoots6 wBank 10 48 [0x70165f2dc054b0b7,0x60579e03f80a4796,0x128d71344a2bc153,0x632126251ce15926,0x14592de611ee601f,0x310f61580a389ae0,0x42b014a935e631ee,0x416e02cca5bcc83f,0x3e27c740f89f24d1,0x25a5b8569693e408,0x7268770309a2dc2f,0x3ec480a5bb100296,0x35d2e014974b8052,0x61d00a5b8121280a,0x5c5a014a72640529,0x15912029aeb380a5,0x452014a71a00529c,0x389a0296e0a80a5b,0x3712c052dc0c014b,0x14e5500a4bccc029,0x1dc15014a71cc05,0x6e0a92a5bb043bb1,0x1891]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_12 : LevelN true n36_T 6 n36_d6_12 := n36_g6 (decHints n36_P 119 [0x2df34cf363f61613,0xb132df1a62df2ca6,0x542df1671380df64,0xb30e0b06f64b4e16,0x42df6111ff1df1c0,0x4b9111732df1bb19,0x14b832df331110c1,0xf6932df302df1c61,0x3b60c0c942df380d,0xb663b63b3b63b63b,0xb6111615b161e163,0x611161e1663b3b63,0x11e4b0b6011165b6,1]) (by decide +kernel)
def n36_d6_13 := decStates xRoots6 wBank 10 48 [0x74805f6107f0e87f,0x5e0605a5799a1695,0x6286f6287f12c2d2,0x615b164f82a6715e,0x207f99c7f134522b,0x358ff350ff348ff3,0x4391dcc91fe6c17e,0x3812050066b8743b,0x2b6300436c895a0b,0x34039723a0e04d8,0x1030073e44101cb9,0x5a5c8220180e7882,0x3d411030373e4799,0x25ecdc3e82201808,0x68bd0301a2f41114,0x5e822050066ea340,0x6701f66f1f44100c,0x6822060146ece23e,0x93d09d0440c028c,0x22061246ece43e8,0x5078412f40c104bd,0x4e62097]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_13 : LevelN true n36_T 6 n36_d6_13 := n36_g6 (decHints n36_P 246 [0xe137746b3717146b,0x1c665b7112276b01,0x1cea1df665b665b6,0xe1df61c6002df1c6,0xb42df666852df167,0x82cfb46042dfe5f6,0x815f800bb0bb0444,0x2f000100dc008,0xbc9f0b0b000b00b0,0x9d6fcb83f11990,0x6f222e02df79f2e8,0x812204fc6f3e0224,0x12df1e1221e05e2,0xbc0df75fa9f152df,0x69f47acf77089f9,0x1b9f1df9af444101,0x62dffb9af0410104,0x3f414fb4abf192fb,0x102b2b1b1b41b0,0x1b0b400102b2b41b,0xf0b41e02b2b1b1b4,0xdf73fd6f25fc62d,0xb6f3e4d62df4468c,0x7b446473f152df22,0x2df220077221e10b,0x52df1bc0df4a9f61,0x3f44fbd7f413]) (by decide +kernel)
def n36_d6_14 := decStates xRoots6 wBank 10 48 [0x31ecf59d47d9d07d,0x2a01834131aa0880,0xc1a2d41100c263,0x2050066a83c0d16a,0x558d2f84100cb504,0x129f45b00a7d16c0,0xbc2407e000902f0,0x4cec5b31c3f000c7,0x5064b6066772d81,0x2a0c97d3c0324f0,0x62e4192784d064be,0x6cc78324f31e0c97,0x2da79064b6094192,0x5f0e73d97d3d032,0x787e1367d2f8159f,0x481f800084911f13,0x4bc109902f800109,0x60847e1f23f0007c,0x423e0bc108be000b,0x1f0060845e00e000,0x500c003f00d01c00,0x7e018068007e01,0x440d000dc0780d0,0x68007612800178,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_14 : LevelN true n36_T 6 n36_d6_14 := n36_g6 (decHints n36_P 372 [0xecf2b2b442b2b44,0x4000af1df42e1b64,0xf04005cf00343000,0x1b68f0048b1df4d0,0x42912df40e1b001b,0xcbf4043319f0202,0x1b1b00a6f40e1b1e,0x7070040076f00343,0xbb1f4d0f4000d4f0,0xb000b1b1bbf1df1,0xb0b01007b1df2e0,0x62df444fbe7f6000,0x43cfc6f22bcf3e4e,0xf2e4fb1e4641488f,0x7f41433ed1df052d,0xb81b1e4b11168777,0x64181b1bd52df1b1,0x9494494641b1b81b,0x840b414414449949,0x8183e4842e1f52df,0xb848484843e84484,0x4448cb8444884844,0x2df4062df1e48448,0x181b1b81baad8a26,0xe8ad1e8cb888981b,0x62df90b88cb2e892,0xad162df89898aa90,0xf762df3b5d44aa98,0x90b562df9662df29,0x190b70f0b1199119,0xa1f44fb01f4b62df,0x5d96f662dfc62df9,0xf43bf40b1962df11,0x4e62dfb62df4ac0d,0xf3e4d62dfc62df44,0x3e4844414f8f562d,0x92e43c0df4844418,0x6f862df44d62df44,0x71f49]) (by decide +kernel)
def n36_d6_15 := decStates xRoots6 wBank 10 39 [0x51d8bc03403000f4,0x1a54178068ee5e01,0x367f2f00d1e0bc0,0x25f01a4797d400fc,0x8be034592f80da0,0x913c512c65f01b4,0x6832d8a20489e250,0x75083f01a7e95c06,0x6168ae5e07ea147,0x1a2697c068b4575,0x612c0d2f80c034be,0x3c6781a4f17a0693,0x278110349e3400d2,0x5438fcb78fc3a81a,0x34ae0344d2ba881f,0x4496c2581a570180,0x4622d80d00cb6036,0x3224a17806]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_15 : LevelN true n36_T 6 n36_d6_15 := n36_g6 (decHints n36_P 193 [0xf44e62df3e4143b4,0x13f44fb1e1df762d,0x441414e414144414,0x8414141419441414,0x3b13b962df414184,0x184482e48480fa3b,0x41b4441b3b1b481b,0x43b43b414140b1b4,0x13b2e13b118481b8,0x411143b43bbb4911,0xc0dfac0df4143b91,0x1994413e4ac0df4a,0x3b48484141414141,0x494443c0df43b2e4,0x43e132f4bb3c0df4,0x4fb1e4143b43b43b,0x41e3b13b113b93b4,0x2e18bb]) (by decide +kernel)
def n36_d6 : List (List Nat) := ((((n36_d6_0 ++ n36_d6_1) ++ (n36_d6_2 ++ n36_d6_3)) ++ ((n36_d6_4 ++ n36_d6_5) ++ (n36_d6_6 ++ n36_d6_7))) ++ (((n36_d6_8 ++ n36_d6_9) ++ (n36_d6_10 ++ n36_d6_11)) ++ ((n36_d6_12 ++ n36_d6_13) ++ (n36_d6_14 ++ n36_d6_15))))
theorem n36_l6 : LevelN true n36_T 6 n36_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n36_l6_0 n36_l6_1) (LevelN_append n36_l6_2 n36_l6_3)) (LevelN_append (LevelN_append n36_l6_4 n36_l6_5) (LevelN_append n36_l6_6 n36_l6_7))) (LevelN_append (LevelN_append (LevelN_append n36_l6_8 n36_l6_9) (LevelN_append n36_l6_10 n36_l6_11)) (LevelN_append (LevelN_append n36_l6_12 n36_l6_13) (LevelN_append n36_l6_14 n36_l6_15))))
def n36_x6 := toC16 n36_d6
set_option maxHeartbeats 0 in
theorem n36_len6 : 759 = n36_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n36_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 759) (nx := n36_x6) hs n36_cfg n36_l6 n36_len6 rfl
def n36_d7_0 := decStates xRoots6 wBank 10 48 [0x50043537d304bcbb,0x6a4f80a0086a6b80,0xd4b70843527c010,0x1a97a0586a5eb24,0x74352fc070d4bf00,0x2d86a5b80a1a96e4,0x42d0d4bf0283527c,0x7b261a93e1686a57,0x1f054352bc530d49,0xfe34a62578cc989,0x34c8bb015942dd31,0x689196e0aa645f95,0x2dc713f8bb48c7f0,0x44f84a7f16e029fc,0x568c1fe8b1fc21a2,0x80de5b800080de7,0x4bd1bc7f0006f2f4,0x12d65f32a3f800ca,0x19a34be0356c2f82,0xa9996e02a665f8,0x7150bf04802150d7,0xa2a17e110a85f0f,0x5150b70]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_0 : LevelN true n36_T 7 n36_d7_0 := n36_g7 (decHints n36_P 1012 [0xb6611660b2df0b6,0xf59f66f2f0b5b5b6,0x602f86f60b667b1d,0x6c0f611f2f620f1e,0x611667b60b664c36,0x3301b64c1b667b,0xe63b615fab604b4b,0xb6272dfab6ab6111,0xa2b1ab2bab611663,0x113b1112552a1d9f,0x167a44a7b1e1ab16,0x190f111221555127,0x93df61e1f0f16161,0x23df164b1abf0fb,0xfcb3df4e161611c1,0x164e161e16113c3d,0xf1e14464e10b16b1,0xec3df64e13b1ac3d,0x41e1fc3df3b2e161,0x1118d3df113b1114,0x62e16b117b1e14c6,0xb1b6664e16b3b2e1,0x1331055003301b60,0xb0b1b11ab6911611,0x91331055003301b7,0x6b446bab0b19915b,0x111331255272b2b7,0x61c60c61619ab666,0x4c3df0b3df69112e,0x101815b60b66611,0x4df558800015a3df,0xc3df593df3b90f10,0x21e80105d3df116,0x91682df1200220,0x46b70f13e0880001,0x501255272b2b76b4,0xe61013e08800513b,0xf116696664a3df93,0x12d1c11204df123d,0x1e1493df6113c61,0x161c3df11bb3df91,0xb4b304df1d4b1b11,0xb004b3334b01b1b4,0xb664b94b7c3df1e4,0xdf84b1b00111e4b0,0x3334b01b1b889f1,0x5f04b3330004b00,0x4b08869f4b7b4b,0x2b2b76b446b1e060,0xb554b3334b535537,0x6b111e4b0b664b14,0x255272b2b76b1b1b,0x61043e02b13b2b04,0xa1b1b5d2df1b1a04,0x2df120037c2df01a,0x480f1e02c2df13c,0x4610012e01b1b00,0x7aa1b1b6d2df1b1a,0xc2df130037703331,0x1b00041e0cc2df1d,0x404df1b1a613e01b,0x42b552b01aa1b1b,0xe01b1b0091063df1,0x6b61040012e080f1,0x6b6b1b1b504df1b1,0x42b552b7702b2b17,0x45e01b1b00917b10,0x6aa64604df46a610,0xdf16333612b552b6,0x696696eb66644453,0xb64704df466b4499,0x552b7762b2b676b6,0x445c3df16333612b,0x4cd86e46996eb666,0x32f4494213df4848,0x9412e464844883e4,0x34df144b44df3b44,0xf494790df1e4fb46,0x84145584e4eb4411,0x131d2e41d1e48494,0x1c61c660b03b165b,0xb3df9635b6911666,0xb9660b69961c666a,0xb00033003001b0b,0x33030336bb03dcf,0xb73b7bbbb000bb03,0xf484848554e42b73,0xe44d4882e494313d,0xb3b3b165b1373783,0x11c61c66bb363c72,0xfbb66165b1bb1161,0xc666ab3df9662c3d,0x66163c63c3c61c61,0xbb66bb1]) (by decide +kernel)
def n36_d7_1 := decStates xRoots6 wBank 10 48 [0x70b4d12fc19150be,0x7e7f9a25d82a6897,0x348b7014d22fe8e1,0x1d9be549a45d80a,0x6c150203b37c2d02,0x8767d9fe040766,0x4f3048020ecd708c,0x48461d9f6358041d,0x150ecbf0143b2dc0,0x32c3013e4a0765f0,0x7000602f40b180bd,0x7e168c05780a3016,0x2bc8b1809f054602,0x63f84a3016e0a8c0,0x20dfa447fa407fa3,0x1002041be140020,0x40837c4e0040837c,0x6816008106e80c00,0x1020dd02c01020f,0x1be10002041be000,0x10040837c0700408,0x106f956008106f8e,0x2a401020df3fc010,0x2041be02002041be,0x3c050040835c0500,0x8106f85a008106,0xb4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_1 : LevelN true n36_T 7 n36_d7_1 := n36_g7 (decHints n36_P 624 [0x494bb484848554e4,0x5d3df83e4ad4882e,0x90d3df7b0b9bc3df,0x104b2e05a3df1006,0x72b2b76b446b0022,0x4b22113b12112552,0xb0165b14b62e14b,0xf692e61c6223df66,0xb666117c3df1b3d,0x4a3df96196160b96,0x13b1133b96661166,0x10011e0105510b10,0x13e0801110210b00,0x7c10011e0110110,0xc17e01001000111e,0xe16161616120b002,0xb3b168e161116164,0x44884060b1312110,0x2e81814481812e84,0x11672df118848841,0x15b2b2e152f3b12c,0x112552a1680dfa2b,0xa1680df16113b13c,0x12d1125527167a44,0x23df119161616119,0x1916b3e161611c13,0xf1116116b3b5e161,0x1911161ec3dfcb3d,0xf3b13c3df4e166b1,0xb611161e1611fc3d,0x4b4b003301b60c1,0x5b6663b64c3df5b6,0x272b2b76b446b65b,0xe088003b55101255,0x272b2b76b1b1b6b1,0x1b003b2b2b104255,0x2b2b76b446b1e01b,0x4b3b12221e125527,0xb0b6317b011164b,0x6abf065b0033b7b,0xb321f65bf6f95f00,0xb250df250df37b35,0xf5b5b3b7b7b3b5b0,0xf335b00250df250d,0x133b3b3131661181,0xb1e6f6f3636310b,0x3361e06f6f666cf6,0xb321f85f665b6116,0x5f000f4f6e8f04b4,0x33b031f0014f5b8,0xb35b604b5b6b7f60,0xb5b65b333cc1df69,0x50df6659f6665b30,0x50df6686f60b1e63,0x81f6115b631f1e63,0x616663b63b663b66,0x1363b7b3b3b]) (by decide +kernel)
def n36_d7_2 := decStates xRoots6 wBank 10 48 [0x1020df05401020df,0x2e0a8020419e0e80,0x2940827c25004083,0x60413a0507e041be,0x20df01828020fb29,0x5fd240417e050500,0xfb0d0082dc7f020,0xc041f20000c04,0x72020bf2f80827c0,0x107e814058106e8,0x27e93020bf0240b,0x6e00020041ea8001,0x30020fd040082,0x6110105f0600417e,0x83e40a0000837,0x7e814000106e80e0,0x400020fd0b400020,0x41ea06000041fa0a,0x3da50082f4030000,0x1be3b8105e8ec041,0x51e0082f40a10008,0x3ec38105e9380417,0x1c083ec0a01c083,0x40413f4a8105f83a,0x50082dc05020b7a5,0x4a8105ba6a0416e9,0x16c082dc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_2 : LevelN true n36_T 7 n36_d7_2 := n36_g7 (decHints n36_P 955 [0x65b6d1f013b60b3b,0x663b63b63b1e63b6,0x5b660c363633b611,0x35b63b65b666a8f6,0xb111551ed0df3555,0x3311e06111ae1df7,0xe1b2e067f5b11161,0xfe03b13b108b2e01,0xfd1f91f9e01e1b08,0xb21063b3b21010d0,0x422200610113b03,0x82df1200220021e8,0xf13e088000400916,0x3bb292df213d214,0xdf281bd0df851150,0x2dfc92df1e121e82,0xf11100b92df9110a,0x123f1bd0df1100a5,0xb4b3b21f1100100,0x53e0331e0883b3b0,0x14b4b95b2df4b13b,0xdf13b13b13b2e13b,0x11a1f1da0df11e71,0x131313b3b5b13300,0x3b363b3b2b1315b3,0x1e01b1b3b3b00b33,0x47773e01b1b0033,0x7c2df017a1b1ba,0xc2df14c2df120027,0x331b1b00041e31,0x1ba0477700610010,0xdf12002701e37a1b,0x40333bc2df1ec2,0xdf1610033301b1b0,0x1b7af9cd2df917e2,0xdf3b13b134f01613,0x413f1601bc5f9dd2,0xdf14485584164418,0x841e811818891413,0xf0013b43f13b6148,0x20021e8003b13f62,0xf0fb33df900b2002,0xb1e016e03388009,0x823df4485fa0f000,0xca0df1b53df11441,0x101c1f13b1172f1,0x331a0f0034f22f01,0x19110b631e190f61,0x1f53df963df31610,0xf1300463df1663df,0xf01070a1b1ba6122,0x6473df6342002780,0x1b1b3301b33373df,0x430023f1e0603033,0x7a1b1ba6c1f338b,0x3b13b104255270,0xa6100043e0331b1b,0x10425527007a1b1b,0x331b1b0091383df,0x7a1b1ba6100041e,0x91c83df134255270,0x33342e03331b1b33,0x1b1ba000e3f13b61,0x917b10425527007a,0x4001000331b1b00,0x527007a1b1ba6100,0x1b0091393df10425,0x1ba6100041e0331b,0xdf10425527007a1b,0x1e0331b1b0091593,0xa0fc3f13b610004,0xb3b210191f1e013b,0x88011e088160133,0xc1350df14b11e31e,0x11316b132e161611,0x119113c3dfcb3df1,0x2006131131161e16,0x880010b326b23201,0x30070376130037e0,0x301b1b3313b376b7,0x31551611e3003303,0x1160016c3df356b5,0x1361304b30011001,0x161e161e10b1316b,0x6131131]) (by decide +kernel)
def n36_d7_3 := decStates xRoots6 wBank 10 48 [0x7338082fc790209f,0x7e340104f99c0415,0x27e97020bf148082,0x5fd320417f4c010,0x20bf030082fccd02,0x413e258105fd340,0x40827c810209f1d0,0x78104f9540413e29,0x4d020af22c0827cb,0x320417cc68105f1,0x41fe9b1fc0d0209e,0xf97a0003e4ed3,0x7cf500c0007cd50,0x4578cc9b13e01800,0x46627d361fc5a4d,0x50cc4f81e3313e0,0x5981989f65c6627c,0x38420093e048cc4f,0x1004bf09421004d,0x2678041400277a,0x502c02004fd03c28,0x4009de00004009f,0x35c120080137c070,0x2010027b82401002,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_3 : LevelN true n36_T 7 n36_d7_3 := n36_g7 (decHints n36_P 1106 [0x10008887f181e101,0xf13b13b51e0336e0,0x21e8614b1910d3d,0x910d3df101200220,0x3b6100013e08800,0xb1b97f3b1b663b3b,0x333e03b1e03b0001,0xb2601113b03b21e0,0x3b3b2e1601113b03,0xb23b0111e31e0111,0x3b1bc3df17b10163,0xb1cc3df7b61613b5,0x3b3b6162f3003b13,0xc3df7b633b0312b1,0x771b1b6113b54b1d,0x1b1b7733767b0400,0x62200886103343e0,0x363e0883233267b0,0x331117b1e10c6103,0x6113311e011166b1,0x11165533592e155,0x1204b2880013311e,0x4b333e0886b23320,0x6b133192e14b1033,0x1e83313311e01116,0xdf17b10120022002,0x6100013e08800bc3,0xf144855841648441,0x41e811188891104d,0x841ad41d44161488,0x18891c04df144855,0x841e8111f71df77f,0xb2e13b13b195f148,0xf3b13b13b13b18b8,0xb3b1a1f3b1172f43,0x3bac3b67f3be3f13,0x1d0f1c3f1e13b24f,0xcd13b13b1103f1ac,0x1fba0dfaccd3b13b,0xb2b76b446bca0df1,0x13c1155511255272,0xb76b446b1116113b,0x160e2b61255272b2,0x1b445b6eb666443c,0x6a7f6b1f2e35e01e,0x5e31e1b1e35e042f,0xa1e3d5f2e01e32e0,0x73325527007a1b1b,0x1b3396163df63477,0x431e053f3e03331e,0x1baaf6654f1e3b1f,0x333f32e071f1e01e,0x34e01b009af6b5f6,0xe31e0301e31e1b3e,0xa1b1ba1e3c7f2e01,0x342002780f060770,0x1b33273df6573df6,0x4f60030331e1b330,0x333f431e004f2e04,0xc1b6664f6675f33,0x33361055003301b6,0x6915b660b11e7f16,0x3301b90c1b5b61,0x7b3df193335b1055,0xb95b5b90b0cab911,0x2b76b446b19915b5,0x3c1633361255272b,0x96165b5b60b66611,0x915b660b56656561,0x55003301b60c1b16,0x15b611e7f1633610,0x3301b1ac1b11911,0x4144116113310550,0xb11b3bf1ac1b92e1,0x5050301031301111,0xc1b94e1ac1613131,0x1301111b11b2bf1a,0x1613131505030103,0x3011ac1b11b1e19,0x6911616313150503,0xab60b1b61b565656,0x6611313150503030,0x4b4b003301b60c1b,0xc3b659f5b6333660,0x665b6667b65b1e60,0x4b4b003301b60c1b,0x5b660c3b659f5b60,0x10602df5b666a8f6,0x9990b9110b0b5b10,0x936f0b0b90b4c996,0x134cf0b7b0b133b9,0x10010bc4f60b66f9,0xb60b33b0b5bc4f0b,0x50df8d9cf0b5b5b7,0xb60b110b0b1e00b9,0x60b3f22df7e0b5b5,0xb]) (by decide +kernel)
def n36_d7_4 := decStates xRoots6 wBank 10 48 [0x6004bf09402004f7,0x1e009be348025796,0x3742303c0137c320,0x78026f81607802,0x4df0000f004dd00,0x1001e009be2281e0,0x40137c0703c0133c,0x780a078026b80a07,0xf004d70940f004d,0x25f8fe0095e128,0x10049f34c012bcd3,0x27b800118027e89,0x2423004df014230,0x2009ee18846009f6,0x4bf194012fc0519,0x96e1a0025fb320,0x4fd00006004f90d0,0x1016009ba1001600,0x13d40502c013f41,0x12058026e80a058,0x4004bf0940b004f5,0x27a800080027e99,0x2dc10004bf000100,0x400204009ba08002,0x7c22004be2ec012f,0x27e824000026,0x4dd01c00004f9080,0x2800009fa0900000,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_4 : LevelN true n36_T 7 n36_d7_4 := n36_g7 (decHints n36_P 810 [0x22df3b30b60b113b,0xc1b110b60b467bf,0x335b1055003301b9,0xb0c4949ab9e6f193,0x9f0b8bfd6f0e5b90,0x997bc6f0b90b5bfc,0xb88f0b0b710df119,0xb1cf152df9997b90,0x9f0b9bb7b48f7bf0,0xbcbf0be00df4499a,0xdf97b660cf0b0b90,0x2df9926f994bf1a1,0xf1e9490b9452df35,0xbbd8f0b90b0b610d,0xb06f652df3e926f9,0xdf0b9dc1df0b09f0,0xf999bb99910df752,0x1df0b0b910df1106,0xb06f852df1e966ac,0xb9fc1df0bec1df0,0xb10df3b3b06f9b9f,0x111e9660d1df0b0b,0x64649662cf166155,0x9133b60b6966960b,0x4161333600331666,0x4c9052df90b91e14,0x9f852df3e9bb97b9,0xf99752df652df99b,0x3e96609f0b0b8b1d,0x5b1160b613523113,0x160b10210b650b63,0x9bf0b60662df15b1,0x36bf5b6610213512,0xb100110055b6615b,0x7c190009114f0b60,0x11229bb289470df8,0x470df70f0b0b9112,0xdf852951991990b,0xf09129f82df28986,0xb911592df1901a2d,0x60df1e9ab1df9990,0xb0b68f78fd4f0b8,0xb1324b4b2199121f,0xab0b000bb50df5b5,0xb0b0b5b110b3335b,0xb0b5b1e0bb50df5,0x1f0b7b0e5b130b5b,0xdf9e9f95b93c5b8,0xb91135b5b911938,0x1991c0f0b0be9f66,0xb7b662bab5b2e97b,0x1b35b5b30b97b0b0,0xb904b4b01b9580df,0x80df66ab93b3b3c5,0x2b3b993b5b5b0b5,0x33110010b60b1330,0x61618fe5f60b1,0x27667a44abb2df16,0x66faf6e5f6644211,0x78f08f66d70df6eb,0xb61331100144bf64,0x616eafd70df60,0x27337a44acb2df16,0x1df6d70df6644211,0x8f64d70df6eb66ea,0xb644662277446644,0xb660b60b660b66e,0x550033041b1b40b,0x944df2df193335b1,0x449940e5b90c0bab,0xf86185584664461d,0x6644113df168b13d,0x496460b69669660b,0x5beaf5b0bbaf31e0,0x89570df81324b4b2,0x99255229923df2,0xb999833df733df90,0xbc0b570df9570df0,0xbdbf9ebf08fe4f5b,0xb99985f0bc4f4e90,0x3330e0b1e04426f0,0xf5b5b0b750df440b,0xf0b0b7d1df0b3c1d,0xe0b661e0b18f1c1d,0x60b6bf96f43df131,0x60b]) (by decide +kernel)
def n36_d7_5 := decStates xRoots6 wBank 10 48 [0x4fd01400004f5,0x7a01800009fa1280,0x13f40c000013,0x26e822000026e83c,0x1400004f50240000,0x97a01800009ea1,0x4012f476004bd614,0x40025e9500097a3b,0x6004bd270012f47,0x25f80a7e0027bb,0x13dc120800137cfc,0x12100026f80a1000,0x4bf09420004f70,0x25f84a958027ba56,0x4bf4b0012fe9d00,0x97e478025f9580,0x4012fc59004bf19c,0x38025fa060097e55,0x54004bf0f80127d3,0x26b80a090026f9,0x709412004d701412,0xa009be0f024009a,0x3dc25014013dc090,0x2028026b83c02802,0x6c012dcfb004bf02,0x4d0025bb340097e7,0x254012fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_5 : LevelN true n36_T 7 n36_d7_5 := n36_g7 (decHints n36_P 817 [0x3df69112e61c62d6,0x91e6960b666113f4,0xdf36196160b999bf,0x3df33660b60b1f43,0xf28feb853df33615,0x9760b61c1df73fe5,0xebf9d1df44253df0,0xfbf1353df30b69bc,0x662276674460b0b9,0xf6eb66eb67766744,0xcf73f6670df65b1d,0x8fdbf6669d1df665,0x666458f6462c1df6,0x6991e6960b62b669,0x1b6880df1b6960b6,0xf43df604b4b00660,0x91e65b60b666962d,0x7667a44a696660b9,0x63df63336629c9c2,0xfeb6eb6644e63dfd,0x66e5f65b6eb64b1d,0x46c8fd4fe4f665cf,0x27667a44a41a1df6,0x4083df1600061255,0xb991e65b6eb6664,0x5527667a44a49646,0x644283df16000612,0x4a496460b5b6eb66,0x63336125527667a4,0x5b6eb66644b83df1,0x37a44a496460b1e6,0x3df1633361255273,0x5b665b6eb6664409,0x5527667a44a49646,0x644193df16000612,0x6460b99665b6eb66,0x6125527667a44a49,0xb66644293df16000,0x44a496460b665b6e,0x160006125527667a,0xb5b6eb66644493df,0x104b0893df496460,0x56316893df134b4b,0x324b254b2104b4b0,0xf04b04b4b06793df,0xf4b214b234b1793d,0xb1004b4b261893d,0xba93df324b4b20b6,0xb6966f1021251265,0xf2a3df324b254b20,0x4b4b261021135bfb,0x9ffc1df131001132,0xdf11dc1dfec1df0,0x8f0cf4c4c810df81,0x7b67b0b0b36fd8f8,0x5b32b3df1013017b,0xe0bbb0b0bc50df66,0xdf1135b5b3b3df1,0xb5b0b0b664e0bc5,0xb4b003301b0b0c1b,0xc3b3b5b0bab0b04,0xb660e0b5b5b0b0b,0xb0b1e00b0c0b5b0b,0xb5b0b2c5b0b3b3ba,0x4b3df5b0b5b1e0b5,0x65b4b3df160b65b1,0xa40df60b5b11360b,0x3c66964b3df691e6,0x110356960b960b6,0x86423df860b65b10,0xc160306121122662,0x96160b960b666113,0x60b65b10011032b1,0x306121127667a44a,0xb96eb666443c160,0x5b91004b4b249646,6]) (by decide +kernel)
def n36_d7_6 := decStates xRoots6 wBank 10 48 [0x74a8012dd2a004bf,0x3e970024f8b60093,0x168012bc09094013,0x63c8025785a0095e,0x3c52004af1a0012b,0x5f82a0093e820025,0x4bf134012fc15004,0x97e060025fa7000,0x127d9b004bf12c0,0x24f97a0093e400,0x20049f3400127ccf,0x720093e088024f95,0x22c0127c750049f4,0x660002578e60095e,0x5e9e004b7054012b,0x6bd400096f4f8025,0x403004b702425004,0x71f40097c310025b,0x7f1359c2fc19004b,0xff510ff508fece0,0x72f40c000473f6a3,0xe3f8182397e0008,0x202d4bf1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_6 : LevelN true n36_T 7 n36_d7_6 := n36_g7 (decHints n36_P 1114 [0xb65b14b4b114b32,0x9552e61d6523df66,0x666113c164b34b61,0xb5b0b196160b960b,0x660e0b940df110b0,0x5b3b3df2b3df4e0b,0xb662e0bcaf0b0bab,0xb60b60b34b3df1e0,0xb1055003301b90c1,0x555b5b7b3df19335,0x95b5b90b0cab9145,0xb616611149945b5b,0x63b3b63b666416b3,0x1000626126643b64,0x144e161116426b26,0xb3df3b1e69766741,0xeb6eb3b66476b76a,0x5643b6463b63b3b6,0x56b56bb3df166165,0x3496460b960b6664,0x616436b361336003,0xb3b86fa8f41142e1,0xc7bac3df7b5d1df3,0xbf4f667b6cf4c7b4,0x3b660b9b7bcc1df7,0xdf39663b0b1cb3df,0x70b63b130b644db3,0xb65b644eb3df09,0xb67b315b11fb3df,0xb7b3ab5b1e0b65b4,0xb0b60b7b1e0b7b0,0x7667446336227744,0xc47b6465b5b6eb67,0x336631163361e260,0xc67b6665b5b60c6,0xb36633b663361e06,0x56696665b5b60b66,0x665111c3df166165,0x4196160b960b66b5,0x7766744662276674,0xdf66b1df6eb66eb6,0x66670df6670df670,0x66766747b646daf6,0xb6996eb66b766744,0x62226270df496460,0x60b66b2662966626,0x661e1661696660b9,0x7196160b960b66b1,0x2c3df3b1e6180df7,0x2266443b6eb66644,0x1114411161610006,0x63b666113c3df166,0x643b6663b63b663b,0x55003301b60c1b4,0xb666113c1633361,0x37a44a196165b5b6,0x5b63336624b4b273,0x465b5b6eb666443c,0xb223321b60c1b496,0xb63c5b63336624b4,0x696665b5b60b6663,0x960b6366964b3df6,0x9c27337a44a6960b,0xad3df5b63336629c,0xb6eb65beb6eb6644,0xb47bf6465b665b65,0x24b4b223321b90c1,0x3b3b2c5b93335b5b,0xb2e5b90b0c90cab9,0x5646641d4463b993,0xf164b304df4b6195,0x60b960b66644204d,0x5849ad41d4494964,0x4df198114df89185,0xb1e90b19f0b944a0,0x47db3df3499495f0,0xb2b76b446b7b67b4,0x663c163361255272,0x65b5b6eb66644777,0x2b2b76b446b47b64,0x3363c11331125527,0x76b446b162e16114,0x7761331255272b2b,0xb9660b6696eb6664,0x255272b2b76b446,0xe088004556063330,0xcf447d43df097965,0x6f8f96f98f2e1df8,0x125527667a44a3cf,0x77766e43df163336,0x1e6f41df6eb66644,0xdf646bbf96f1e1df,0x6447ea3df0974ed1,0x6b446b7b67bf41df,0x633361255272b2b7,0x6664477766fa3df1,0x6465e1dff41df6eb,0x4b4b21324b4b247b]) (by decide +kernel)
def n36_d7_7 := decStates xRoots6 wBank 10 48 [0x527cb51fc4b2d4bf,0x4a5f8245293e0794,0x849f024a527c1e2,0x41097e030424f81e,0x212747a0849f01,0x520424f8001097a0,0x40a0849f0482125e,0x783a1093e0a8424f,0x1f0c42127c1d084b,0xfe33b3a5d812109,0x40a63d6a61fea5,0x531fa0814c5b80,0x2987f000a62f40c0,0x2b697c06000651fa,0x36a72f80d494be03,0x2e07e5f8455417c0,0x43e0fcbf0883f2f8,0x580a1f96e0287e5f,0x3e0643f2f8700fcb,0x17a3cae85e81a1f9,0x72f40629cbd008a7,0x523f83a5397a0214,0x7e404bba]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_7 : LevelN true n36_T 7 n36_d7_7 := n36_g7 (decHints n36_P 1259 [0x446b4b4b7b4120b0,0x3361255272b2b76b,0xf64b4b4122266163,0xe1df4b4b7e1df60b,0x514c4191e17b6169,0x441e10b7b1161115,0xf0df45b334b4b1e0,0xb10b11515152e1b,0x166110b133600b31,0x560b60b66b655691,0xb4c1b491e3b1e165,0x33b04b4b003301b3,0xb63b4b3b39f663b3,0xf84b1b1ee1df0b04,0x3334b01b1b88af1d,0x29f2e033004b000,0x1df10563b5004b00,0x1df3b4b64b031bbf,0x1b3b022440010bde,0x4b0003334b01b88,0x3f1df4b7b4b0330,0xf67cf2e35e01e1b0,0x1b1e35e049f62f1d,0x9f2e01e32e05e31e,0x527007a1b1ba1e32,0xb334190f6362e325,0xe0de1df3e03331e1,0x9f6649f1e37cf631,0xb81b3b1e04b00883,0x304b034b3032e081,0xb1b4b7b4b3f1df03,0x6333063b01e31b63,0xb1b01b801e33b63b,0xcf30b1bdb1b3b1bd,0xd08d0b02e38d5e37,0xb3b0b3b0b00b03b8,0x3b63b3b43b3b1440,0xb3b1ba6f3bac1b11,0x3b033b303b49f3b1,0x33b33b114b04b030,0xe3b67b63b3b6611,0x3b2f1df4c1b3b1b,0x4b04b0ee1df7b303,0x17b0b06633b30e3b,0x2e081b81b3b4b4b6,0x304b04b00034b303,0x10b303b556100030,0x60204b2884b64b3b,0x81b81b81b3230320,0x34b3032e0fe1df4b,0xf030305f4b04b000,0x636692e67b4b4b69,0x30ab64c1b61b6b63,0x6315f6ab4b04b030,0xdf01220128863b63,0xb446b001100011a3,0x50001255272b2b76,0x6b1b1b6b011e0511,0x2b0001255272b2b7,0x1b1ba01011e02b11,0x50f0138c2df01a,0x100011e041140022,0x3317a1b1ba0114e0,0x330050f0137703,0xf2e0100011e04114,0xa0110030260f683d,0x2b055512b01a1b1b,0x117e0411400012b,0x2b2b176b1b1b6b01,0x12b2b05512b770,0x83df01013e041140,0x2dfff1df66260f9,0x34df414443cf4410,0xe4944d0df4143b40,0xf44fb2e45d45d5d4,0xf4143b4fb4e4aa24,0x44102df4e494fb0d,0x1414e48403f44141,0x4414414e494ac414,0x1df845555e414414,0x444c4e41d41484c3,0xb173b7d31df44494,0x44d484848554e413,0x44407f444a13df44,0xaa3df37374494448,0xc672b165b1175b71,0x16bb1bb116661c61,0x3c61c661c16615b6,0x54e040406691e63c,0xfd3df4003b0bb5,0x9000dc04448048b4,0x4848554e400bb004,0x12e4944484e4ad48,0x5d6e43b4143b4bb4,0x2b122267f2e49444,0xe24a8a402df14a22,0x707114114225e03,0x12002a1b1ba4e,0x2c11e011e04114,0x1e2cb2227275c127,0xe021aa84502df41a,0x71e022124114221,0x2021ba1ba0007,0xe200010041140001,0x224a4aec12727271,0xb6b4114223e01212,0x255272b2b76b1b1,0x1b73373b2b2b1077,0x11e080060001b1b0,0x1018014b0001a3df,0]) (by decide +kernel)
def n36_d7_8 := decStates xRoots6 wBank 10 48 [0x7010020a0e7aa87f,0x4141d609004141c,0xa0bb170282fc7e0,0x21417e1f0505f948,0x4c282fc050a0b701,0x333c5d81a1417c2,0x59f27eac1feab1fc,0x78ff570ff568fe29,0x36008bf680022fea,0x1700117a3f804579,0x130023d461008bb,0x45f8a6260047b80,0x8b7140022bc500,0x45b8004b0047a8a0,0x8f3ac0022dc9b00,0x5bb420116e3389c0,0x400018023ec34008,0x70045f800030047c,0x72008af1c8022fcb,0x47a808058047a8,0x23d500008bf0480b,0x7a080045b8000800,0xc0022fc000c0023,0x110045f2ec0117c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_8 : LevelN true n36_T 7 n36_d7_8 := n36_g7 (decHints n36_P 928 [0x255272b2b76b446b,0x333e121124b4b11,0x100033114e01100,0x11e0100881e1011e,0x100880010553e07c,0x3b133b2011010180,0x50202e2828255101,0x3df124b21e592925,0x5b1135b236f101ba,0xc60df91c1102515b,0xe15b919965b5b61c,0xbc60df9c60df1661,0x1e19119802df9990,0x19943b3b40191362,0xb94fb44fb1113b3b,0xbd0f0b1191199940,0x21815522cb221290,0xb76b446b00442200,0xb5510330255272b2,0x6b446b5e08823323,0x1255272b2b12b771,0xd60df25524556133,0x7b5e14c191119111,0x46b0b43e18d3df11,0x55127700e2b176b4,0x6b3e045540001220,0x27702b2b176b1b1b,0x2b2b400012205551,0x72b2b76b446b1e04,0x2244b4b112155512,0xb3b96bb031371e14,0x551355539cf33137,0xa70074e1339002e1,0x11433312002a1b1b,0x2313331000303004,0x4000120028448200,0x2df0100013e0411,0x30330900372df3b,0x31472df903313133,0x411443b15b1133b1,0x2df2e10c1335b004,0xdf331e15b5b8d9c0,0x301003111990bce0,0x1e03313933030113,0x901e31b7b4c1b331,0x10b7b472df0b3309,0x1b333b02df111e31,0x2003111331e1331b,0x22008812229e012,0x8012e01000133440,0x31e100200220021e,0x3213d23e0100013,0x92df281211df81e,0x117b4e1001121,0xb310119001183f,0x1e31101228800131,0x113313332b3300,0x131e133113c1e133,0x10f0df1e3422df13,0x13391111e0117c11,0xb1ba01777000b00b,0x127008c2df017a1,0x333411433220050f,0x70011e0330100010,0x701e37a1b1ba0177,0x341143320050f012,0x2900030010001330,0x2df0031131b722df,0x1df4481d43101b82,0x41148811855841c1,0x119881882e1012df,0x155518414d4411d4,0xe141148811013df8,0x119881881]) (by decide +kernel)
def n36_d7_9 := decStates xRoots6 wBank 10 48 [0x8f70f000008fd,0x7609000011ee0200,0x23e47e000023,0x47c80e000047480e,0x1000008f519c0000,0x11fa09000011ea0,0x411000023f40c000,0x47a812000047e,0x3d1f800008f900c0,0x17b588045ea74011,0x22f43c008bf1d802,0x7a0924e011ee3b80,0x2f478008bdac8022,0x4739380117b59804,0x4807008e70100700,0x117e0480e011de0,0x22ec4a008af128,0x38045796e0117f5a,0x3e008b7688022dcb,0x3460116e9d8045b8,0x7350022dda4008b7,0xa0116e29824011a,0x4d4022dd34008b70,0x62d8045b92a0116e,0x7c2d008af0b4022f,0xd00115e340045]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_9 : LevelN true n36_T 7 n36_d7_9 := n36_g7 (decHints n36_P 1006 [0x1ba23df0c23df710,0x483df013311e02df,0x61583df031fcf2b1,0xd01007c0030011bf,0xcf20021e80312016,0x3df0b0009873df0b,0x16e0331e80bf0fd3,0xfb6f100b00092f90,0x2f00ccf4e01e81c4,0x7fe01e89e01e109,0x50120021e81e025f,0x115e0331e10001,0x32b33111a23df010,0x31092f9011199f1e,0x3112d2e1b23df113,0x12df331be0df1e13,0x17c110011522df19,0x39111001025f0b01,0x37260f7683df0b13,0x35f7783df3113070,0x22df89f1b4164462,0x340b6543df0b3106,0x7a1b1ba3110b6f31,0x22009c0c12df2700,0x301b4664333612df,0x3f2e030622df301e,0xb11df833ecf13398,0x1120001c23df081,0x111c12df17b3e10,0xa1b1ba1190011100,0x4114000125527007,0x1b1ba0100013e033,0x114000125527007a,0xb1ba0100013e0334,0x14000125527007a1,0x1070100013e03341,0x1ba13079f1b483df,0x1220555127007a1b,0x1000303334114333,0xbad12df000631333,0x120027007a1b1,0x1ba0100013e04114,0x1220555127007a1b,0x112e0334114000,0x5127007a1b1ba010,0x334114000122055,0x7a1b1ba0100011e,0x1400012205551270,0xe010100011e03341,0x1001003332e092f2,0x10025f00881e1011,0x4e012e0322df13e0,0x4b441134b01abb6f,0x111901df4411554b,0x4482e1333e12df00,0x1140001200220028,0xbcf950100013e04,0x11011e08813013,0x14b3330003300ccf,0x331e07d0f12df0,0xb1346b13fb1e1010,0xb11131133e141143,0x1e1330011392e37,0x331e0326b2320120,0x7300703701300300,0x11e31e03033376b,0x1e100356b531551,0xdf115b2e1304b30,0xb2e1001e1002e12f,0x1615b11c1e50df10,0x97e1e50df1e15b4e,0x1001222020120033,0x3300010030031e01,0x113317770007037,0x115513300012e033,0x2e1e01df11001555,0x33394b4b11e0117c,0x331137e1ab1316b1,0xc113b3e1315b0b13,0x1b922df03300111a,0x900770b09313b0,0x3b2e03b001b3b660,0xdcf3b0033]) (by decide +kernel)
def n36_d7_10 := decStates xRoots6 wBank 10 48 [0x7148022bc52008bf,0x7e408045f8e80117,0x2bc75008bf044022,0x45782a0115e39804,0x8af12c022bcd500,0x114e2d0045b9000,0x40225eb5008b7168,0x45dd6c01176d2,0x19008be1c0022cc7,0xa49417e068045f0,0x76807fadc7f4a07f,0x182e16f5c8ff5c0f,0x2c5c2f44e170b71,0x6000b85e8002e17e,0x5c07170bf1005c2f,0x3f8d62e16e020b85,0x333d4000ccbd2d8,0x495e34d745780600,0x692bc0a1a4af03c6,0xd257b4c3495f5d8,0x10d00f2debc1fc09,0x640795e0000c079f,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_10 : LevelN true n36_T 7 n36_d7_10 := n36_g7 (decHints n36_P 1262 [0x114b4b115591314b,0x119331002e1d01df,0x2931bb42b636475b,0x30f1310b3b56160b,0xacf1b416446235f7,0x71310b14b40b6310,0x667733707b00703b,0x332e103b0333b3e0,0x113b331005e16b3b,0x44553351155443b1,0x4b288119331001e1,0x31e0116b23320120,0xb3341144010334b3,0xb331001e141146ba,0x91bdb1b2e37b111a,0xb111331010112e39,0x1101e31b1db1b190,0xb01b801e31e13330,0x7c311bdb1b91bdb1,0x190b1101010109e3,0x2e3110011311e311,0x1101e31b1db1b11,0xb2c1b01b804e31e1,0x9e37c391bdb1b11,0xb110010012c07c1,0x1551413b4fb44191,0xb4b6e141144b4b11,0x111013b084481194,0x11dcdc1411400155,0xdc05e1dcdc11a2f1,0xf1de0df104e190dc,0xdc1e1d12df1dc1a2,0xdfdcdca2f1e17ddc,0xdf97c7c117c7cde0,0xcde0df2c19a2fde0,0xc97c7c117c7c2c12,0xc917c91bbdc19bbd,0x8190b117c117c117,0x811855841ad41d44,0x881e1a02df141148,0x3b4e1413b4119881,0x13b3b114114fb441,0x3112c110b0df194e,0x2b2b76b446b19115,0xf400453351125527,0x1b1b6b1193e1a22d,0x3701255272b2b76b,0xb6b01011e0433473,0x255272b2b76b1b1,0xb0042b2b47337077,0x72b2b76b446b2e03,0x4b42203302012552,0xb446b0100013e041,0x20330255272b2b76,0x8d3b3b5e04554233,0x213b93bac441e133,0x492e133211233422,0x2b13b2b1116b0df4,0x3b331112552a13ba,0x17b0df13b13b1331,0x2b2b7713b7113b1e,0xd23df7a44a3b13b7,0x4334933144255271,0x11c22df13b15b0df,0x4b273374491138f1,0x436b31113b38f021,0x143b5e13b0df1331,0xac11331121213341,0xb418b411163f97e1,0x1255272b2b76b446,0x343b433643b3333b,0x3b3b4cf3bac4333b,0x3b7b3b3b8d0e3b99,0x832df27007a1b1ba,0x33f5f77733220555,0xdf00033301b46643,0xf5f132df2e030a32,0x7a1b1ba3432df333,0x22009c0932df2700,0x1e301b466433374f,0xdf2e030b32df0030,0x8f732df1e374f232,0x3301b14c1bab133b,0x9111331001555100,0x1b111951ab5153e1,0x1551003301b14c,0xc1b191115b2e1331,0x1ac11b11bf32df1a,0x3150503010313011,0xac1b191115b1e131,0x11ac11b11b042df1,0x1315050301031301,0x1b0b0c1119191e13,0x505030305b90c1b9,0xb35b313e6f915b5b,0xb5ab5ab54149949a,0x3030ab0b0b1b7b1,0x46b6b195b3131505,0xb12b7716b202df41,0x15614331255272b2,0x92e1ac4551541155,0xb281f20df81001e1,0x1193e10b1211221b,0xf281b20df82b2df1,0x2e10b1100121192d,0xb16f1242df0b17b,0x221630df0b1191e1,0x5e1]) (by decide +kernel)
def n36_d7_11 := decStates xRoots6 wBank 10 48 [0x3cb70001003cf5,0x1e578001801e7682,0x3cf92ec0f2f8300,0x201800079fa03800,0xf3f40c0000f3f,0x7a8180001e7683c0,0x47603cbd00c0003c,0x69500797a3b81e5e,0x3f23c0f2fc7803cb,0x15e7e81e578b2079,0x727c7403c9f1680f,0x1e578a60793e4081,0x3caf0300f2bc4d0,0x40796e0181e5b896,0x7ebd1fc1903cbe18,0x5ed7e3fd7c3faee3,0x6c01fcb31fc002cc,0x788a3f97e190fe5f,0x2f1747f2fc041fca,0x15e001a65e8123f9,0x11249f1245f024d3,0x43611722d5825781,0x65262f822b0cbe1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_11 : LevelN true n36_T 7 n36_d7_11 := n36_g7 (decHints n36_P 1135 [0xf1427447a44a1004,0x4414414464224450,0x4a100444bf44194f,0x41446424127337a4,0x42774464448f4414,0x40b0b40bfb444224,0x4422774464440b44,0x41b1b40b1e40bfb4,0x4ab4133405500330,0x80b030df84944144,0x3df0b0b20be23df2,0x90b0b633df000b97,0x56f94f542df3b0d9,0x26f0b90b91e10e0b,0x43df33429c7883df,0xaf414fb653df334b,0xb7467260f7983dfa,0xd1df4410d16f56f0,0x90f334c43df304be,0x274474439f4184f1,0x447b2e4774472244,0xf8f4416f82f440b4,0x744a83df447a44a4,0x3df3342240e9c427,0x4143b44fb1e464a6,0x64f4242df542df1e,0x7447a44a41a1df44,0xe414446410042552,0x425527447a44a491,0x4a493e4144464133,0x34224555427337a4,0x44a491e414446413,0x4224555427447a,0x494410b441444641,0x4f244b241244b273,0x44643322774413b8,0x3301b1ac1b443b4,0x3b1e1ab113310550,0x44830df774419111,0x4c947b44464aa3df,0x6ba3df0b220b7b0b,0x1161e14c949990b6,0x744744943e1ac3df,0xe43b2e4774473322,0x47244274474447b1,0xb7b440b47b2e4774,0x112112214c47b447,0x3347a44a17b5e122,0x3342240e9c427743,0x4143b44fb1e4643b,0x3bac1b47bf443b44,0x333b24b4b223321b,0x113b0b3b3bab3b3b,0x8556e43b91e3b13b,0xb494414440b41484,0x4255272b2b76b446,0x43b4447774464133,0x72b2b76b446b47b4,0x3333b41113342552,0x63b1e13b942df43b,0x272b2b76b446b67b,0x4144774641334255,0x5272b2b76b446b1e,0x15e0455400033025,0x24555427447a44a1,0xb444777446413342,0x44a42dfb42df1e47,0x72b2b76b446b458f,0x4777446413342552,0x76b446b47b447b44,0xb4b1331255272b2b,0x97b77b971e142244,0x5511334b4b007337,0x65544964111332e1,0x1ba661165560b66b,0x3220555127007a1b,0x13314e033341143e,0x3116b63344114113,0xdf0b61633111003,0xbbb0b7b0b4c0bc1,0x2df0b952df0b0b99,0xdf7b7b4c90b0b955,0xdf4cc10df994cc10,0x97b7b9c10df4cc10,0xfc6f7b99a9f152df,0x7b7b97bd6f7b352d,0xb7b3e9c9f9452df9,0xb7b7b0b9990b6697,0xb90b90b0b7b7b1e0,0x1b1ac1b0e0b7b7b0,0x1ab1133105500330,0xe015fe2191113b1e,0x4e410b0b15e05e81,0x4e494513df484855,0x8448558488418848,0x14dff04df8498b0f,0xf1e8448b04df4880,0x77f8a02d]) (by decide +kernel)
def n36_d7_12 := decStates xRoots6 wBank 10 48 [0x7088322f8614a4b9,0x3e028645b8941917,0x148322fc09028323,0x40c8645f1aa1917e,0x5c0569cbf034322f,0x5e80c5c17a02b4e5,0x7f074b82f4042e0,0x6ae03f8096297b62,0x508cb70240008cf,0x467d812050466f8,0x52dc0d08cbe02431,0x425c80c30976028c,0x184bb000612e40b1,0x309767b8c25d808,0x6d991fc1d184bb6a,0x5d80c6b176d49ac5,0x47f012c62ec31358,0x617c0000c261f2b8,0x4c2dcac130b70884,0x985f0322617c028,0x702c502f6c71fc0d,0x7e000a05e8002817,0x4140af080502]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_12 : LevelN true n36_T 7 n36_d7_12 := n36_g7 (decHints n36_P 1072 [0x1e01e2e52df10fe2,0xe40b0b45e02e4848,0x494613df49c48555,0x77a3df744844484e,0x1c6162df39d93df9,0xbb6a93df116111c6,0x665b166196db3df6,0x7b97b662b2b5b61c,0x3df977d3df7d6f0b,0x554e4977b797b92d,0x84e494d04df49c48,0xb4f24df412e48444,0x944844dfd34df443,0x444044df4e4734df,0x2b3b2e414443b48b,0x11c61c61117165b1,0x3df65b6993df1161,0xc61c661c166196db,0x2df1276663c16613,0xf41a22cb2227273b,0x22033021aa84262d,0xba07070022124114,0x1433310002021ba1,0xf127272722313341,0x301212224a4a7e3d,0xb76b446b41142230,0x162b2b61255272b2,0xeb66eb766747763c,0xba070700441e65b6,0x1400010002021ba1,0xb2b76b446b010041,0x746712b2b4255272,0x213138bf43b44774,0x5b2e15b1615b15b5,0x1e1551110c2e15b1,0x13b1e143b1412c9f,0x144df114144fb13b,0xd52df11c7e18b411,0xf3e15b192e15b161,0x1462df1762df362d,0x211802df4e1562df,0x62df4182122cb221,0x1e01e25c21288848,0xfe27227222411422,0xb0b15e05e81e011,0x3df7e22b222b4e21,0xe22e48481e05e2b7,0x2020040b0b45e0b,0x1400010202484800,0x222e52df22010041,0x888962df14822121,0x14223e01e25c1224,0x13e248481212e241,0x212224114223e05c,0x221e05c13e248481,0x72b2b76b446b4114,0x335b3c1155112552,0xb2df104e10c31134,0x5221211000101814,0x2425511220021815,0x2002219001218881,0x10202484800020,0x76b446b010041140,0xb131554255272b2b,0x24b55bf111433433,0xb01000200280805,0x88004b004b84b10,0x584884481d41192e,0x4b092e8486411e85,0x5b1133001010557d,0x115b65b5b61c5b0c,0xc1661110c3df5b9,0x48841d448335b90b,0x92e8480b411e8558,0x13b3b9113b43b3b4,0x44df3b3b4fb44fb1,0x3b1113b98b43b3b2,0xb2b76b446b1e3b91,0xb554b334b5355372,0x4b0b1d91d34b6314,0xdfa2b5b5b2b1192e,0x19335b12552a95f0,0xdf95b35bab3113c,0x1915b10b5f0df95f,0x272b2b779e83df71,0x7a44a5bb62df5b65,0x12559522979f23df,0xf443663442d19339,0xfc62df5b5b0b4f0d,0xb4b244919199a62d,0x335b436b35b00124,0x41142e10c441]) (by decide +kernel)
def n36_d7_13 := decStates xRoots6 wBank 10 48 [0x7014502dc05140bf,0x2c7cd903f83c2816,0x2f8ac258b7000062,0x63b8084d96e0c92c,0x28b7b287fb247f26,0x3517c0a8d45f80a3,0x4055e8b7b2c7f034,0x702a2717e0289c5b,0x37026cc2fc0d138b,0x16e250905f869669,0x7120771207f12848,0x62058685aa0a1a16,0x342d407000343,0x1a16e0e80e1a1e6,0x24342fc120d0b701,0x3a8685b8141a16e0,0x5aa018bb024342dc,0xc788000800c7c,0x7900030018f90001,0x31f200204031,0x63e412000063e404,0x140000c7c8060000,0x18f903000018f90,0x8800031f20f000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_13 : LevelN true n36_T 7 n36_d7_13 := n36_g7 (decHints n36_P 1405 [0x23df1c11145b5b13,0x5b911965b5b61c96,0xdf9e62df1661115b,0x4b11915b1990bd62,0x90c333c5b93b3b4b,0x5b3b3b5b95b90b0c,0x2b12b7716b446b5b,0x5b1551251522172b,0xb111cf0df3553422,0x28080504b510b10,0x4b84b10900b00020,0x54b0100012e04b00,0xe40014b330010905,0x88444940b4848556,0x991bdb1b3e348441,0xb0b90b93390902e3,0xe309901e31bdbdb1,0x1e30b12f572df0b1,0xdb1b91b7b1b01b80,0x909e3372df30b1b,0xb446b0b90b990909,0x31551255272b2b76,0xb446b19114224355,0x31334255272b2b76,0xb0b3b3b0b4334346,0x94e12d611c11c193,0xf19111611161e191,0x8b4435215c73b790,0x1918e49494141414,0x5272b2b76b446b14,0xf112e05115000125,0x6113c5b111c1723d,0xdf1e19192e1d83df,0x4b2e1b80df111772,0x3c5b111c1e70df11,0x21212111b83df611,0x111e70df1e191911,0x1c83df3b33121233,0x115d3b1433105051,0xb4419192e1a24df4,0x92e1ec0df114114f,0x121e801010135111,0x22007c01222005c0,0x8801001000910b1,0x19182df11530b13e,0xe72df91139182df1,0x72df9d72df90b0df,0x119111e9bbbb90bc,0x2b76b446b2e190b1,0x110533511255272b,0x2df10b0df082df10,0xf3e1162dfbb1e1f7,0xf1a72df2e191382d,0x2e1b72df1bb10b0d,0xb0b0df1e191382df,0xf97c117c972dfbbb,0x2df2c190b0df282d,0xc7c117c7c2c12c48,0x9191bbbb19bbbb97,0x5e21e83e0190b3e1,0xe2913e28822910b1,0x801fe25e01e21e01,0x4e21e0190b15e25e,0xfe25e85e27e020,0x221e00b90b91e27c,0xe85e25e022202e23,0x20190b11e27cde25,0x2022582df921292e,0x2001e803302306b3,0x1e13e027c102020,0x3e8010033210202,0xc1020002025c1020,0x10b100910b11e027,0xdf81101010101013,0xdf1818782df16c0,0x212125c1bb21116c,0xe83e011191191121,0x10122110b999be23,0x2bb20e0b84a0df80,0x299911191912120b,0x529553e27729789,0x808221001018115,0x8008010101012200,0x1010102982df002,0xcb8150fcb8100101,0x8081e1222cb50fcb,0x10101019c982df00,0x18cb8cb8cb828820,0x82df112cb2cb2cb2,0xfcb9cb92b22178f8,0xca2dfcb98222ed2d,0x221001cb9cb8cbcb,0xb9cb2921ecb190b1,0xcb81122cb1e15150,0x22910b11001cb181,0x1110b112121cb1cb,0xf8000112515333df,0xdf12692df218c21d,0x101901e100111392,0x5c73df115433df11,0x88f0df8110011151,0xdf1892df218f0df1,0x1492df1cb127a2,0x11010b00910b111,0x59c009c00e9c0b1,0xcb08800808229c5,0x2df00202a82df080,0x92df2208a2df0098,0x23f0492df083f03,0x792df100132df09,0x533df1110d5f53f0,0xf1bb0df811912515,0xf1bb0df1cb18da2d,0xa2df1d92df215a2d,0x92df9a92df1cb129,0x11191192e1010119,0xcb2b2e2cb7bcb60f,0xb92cb20ecb8cb81e,0xf220101cbaa2df9c,0x96ff92df116fa92d,0xf04b0004b04b84b1,0x20200800888873d,0xdf10110100b1e090,0x5f029fde1df00e92,0x35f35f22cb35fcb3,0xecb81ecb35f535f5,0xcbc82dfd82dfcb80,0xdfcbcbba2df8a2df,0xdf0101e1212cbaa2,0x2df9f92df968f992,0x22a4]) (by decide +kernel)
def n36_d7_14 := decStates xRoots6 wBank 10 48 [0x18f917400018f9,0x7601800031e20480,0x2dc71018bb6ac062,0x45785a0315e0280c,0x18bf054062fc6801,0x317e5c80c4f89a0,0x4062bc73018af2f4,0x600c5d84a0316e0a,0x73b38bf034062f80,0xff678fe0aaf65f8,0x21fed21fed11fed0,0x5f17a0597c5eae,0x136d32fdac2f8bf0,0x23a0f44f89a3d17e,0x6ed41fc09001303e,0x6a8fe520f6039485,0x1052dc07001053e6,0x38ff6b0fe768fe31,0x5a1fed91fed81fed,0x3917a058e45ed,0x7028722bc041c8af,0x16d8f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_14 : LevelN true n36_T 7 n36_d7_14 := n36_g7 (decHints n36_P 1274 [0x84b5050004b84b,0x10011e0100202008,0x73df1e0b7b0e0b01,0xf6a2df0b82a0df89,0x1010b2f92df2882d,0xccb5e9c991119190,0xcb821e9c2229c009,0x8b82df800cb8cb28,0xdfcb0cb8cb8cb8cb,0xa2dfcb2cb2cb2982,0x32df02a2dfcbcb2b,0x4f03a2df4a2df02,0x4f6a2df5a2df0c7f,0x324b24b84b242dfd,0x6622292989551e23,0x4dfa60df11005522,0x113c5b112d1c11a0,0x3df11194e1283df6,0x1bb1a60df2c1111c,0x12925e192e1592df,0x2df1bb1cd0df1e12,0x29729789921211b9,0x2cb2289662777200,0xfc04df002292292,0x2dfb93df383df3b9,0xb2273ad04df011c9,0xb1b84e04df44b1bc,0x33004b0003334b01,0xe92df0044b14000,0x673a404b004b0010,0x772bb78bbcb45654,0xf6e13e266220027b,0xa2df1292df11c93d,0xb1bee1df11122110,0x4b01b1b88114df84,0xb00033004b000333,0x1a2df003b4b64,0xcb7bcb60f111e04b,0xb592cb21ecb2b1e2,0x147bbb22cb7b955c,0x94e1924df4115d3b,0xb41148fb8493f411,0x91119bb11da2df1b,0xb27273ba414df1e1,0xf3b90f514df257bc,0x3b51ea2df211183d,0x5372b2b76b446b4b,0x1e254b6522533535,0xe2b976b446b1100,0x5665220330755772,0x446b00222922cb22,0x7557720e2b3b76b,0x28252b2b52772033,0x6b001223b2022cb2,0x50255272b2b76b44,0xb446b1e251152205,0x24551255272b2b76,0x2babf2e15335213b,0x3302552a88a2b22,0xa11001e255bab522,0x3025595227227a44,0x2997e256652203,0x773a614df0b01344,0xd93df7b73252cb22,0x77247440a3df57b5,0xb1e2442247b0024,0x3e60b660b260e0b6,0x6b661116194b14b1,0x7557720e2b476b44,0x24277252b2b50330,0x8823e52224922244,0x82df0221b2df04e2,0x441df980b20b2555,0xe5900872df27b928,0x88008288290b90b1,0x2020b8441df8987b,0x7b090b27b2927b20,0x6b0b90b9091f00b0,0x11255272b2b76b44,0xdf2112533515157c,0x20b1e21e86e1a01,0x18e2882250b0b51e,0x21b881b9900220b2,0x93bab4b03302e233,0x46b93b1e05e28822,0x331255272b2b76b4,0xb2df1bb255254651,0xb76b446b910b1112,0x253357557720e2b4,0x46b1e2cb2244b642,0x7557720e2b4b76b4,0x844b64277252b2b5,0x6b2226d0222cb222,0x7557720e2b476b44,0x42772947b452b2b5,0xb446b22240222442,0xb5335355372b2b76,0x6b1e4b3b1d433414,0xb76b6b84714df44b,0x533535537720e2b4,0xb222b001e2455422,0xb2253353553a88a2,0x110022882214b0b4,0x3554b5327227a44a,0x1e28844b64225335,0x6b323311004b2e20,0x24b200884b33023,0xdf1119212121101,0x10d0df116b2df10d,0x2b76b446b3e1222e,0x423325335355372b,0x3e0455]) (by decide +kernel)
def n36_d7_15 := decStates xRoots6 wBank 10 48 [0x2cfdb747fb707f,0x165e87c0597a0484,0x2cbd0140b2d4050,0x65e812050166e8b6,0x2cbd1e40b2f42d02,0x597a0a8165e9800,0xb2f53c02cbd12c,0x18165e9020597a40,0x7502cbd2fc0b2f45,0x1a05978458165e8,0x42dc04330b7b787f,0x3e3fb5a8017e0919,0x102e8f5b807fb,0x6001745e8205d16e,0x5c00040f53d4ba1f,0x3800081e2081ea5,0x103d404000103d4,0x2812000207e82400,0x40f502800040f,0x205b8080816e048,0x2040b7024102fc12,0x60816a048205b81,0xc0bf000bc0c0fd0,0xe000607c978]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_15 : LevelN true n36_T 7 n36_d7_15 := n36_g7 (decHints n36_P 1462 [0x355372b2b76b446b,0x8823321554b5335,0x5372b2b76b446b3e,0x24b62240b2533535,0xb13b4b24b2114b4b,0xb11a3ba13b12b3b2,0x1331313b31152523,0xb5b2b15b88f1e13b,0xb11ae9fa15b5b112,0x34e152521e9f15b5,0x1e15b15b131135b3,0xb3c12d0e3c5b3c5b,0xf15b3c195b3c5b15,0xdfe9f1e9f11380d,0x9f19380dfe9f9138,0x1e1e9f1380dfe9fe,0x90b2e1915b3e1919,0xfa1ab12bab2b1ab1,0x1ab31152521ab90d,0xb97b0b1e1ab31133,0x110b7b1e92f3df97,0xb2b93b11c6f0b999,0x3ba1e0dfa0e3b2b3,0x1311152523b1e0df,0x22b223b3b1332e13,0x8a2222b22b3f3df1,0x2252528a8a7b2df1,0x2111551221e03030,0x228a8a2222b22b1e,0x5111223030005252,0xb3b2b3b3b90f3b15,0x112e0dfa3ba0e3b2,0x113b3b3131115252,0x333b313b3b7b3b3b,0x8a8a8822b22b1e21,0x12235350053531e2,0x22b224b7e1df4b11,0x5252228a8a2222b,0xbab55bab51122303,0xa0b7b0eab2bab2b0,0x131311152520ba7b,0xb0bab33ab10b10b1,0xa8a8822b22b1e235,0x1993030005252228,0xf12b5b2b162255b5,0x2521a611dfa1611d,0xb3117b13133c3e15,0x8a8822b22b221135,0x353500535322208a,0x822b22b3e214b4b1,0x930305252228a8a8,0xb2b1ab162215ab59,0x52521a321dfa12ba,0xd1113ab391313111,0xb5d3b13b3b18b5d5,0x13b3b15d3b5d3b93,0x2df1d30df19192e,0x13b13b13b13b3e11,0xf92d0df91a1f11cc,0xb1cccc1190b1da0d,0x55272b2b76b1b1b6,0xb37002b112b00012,0x332e0737301e3736,0xb1b0400337470744,0x8b2df40330737301,0xb0b0130b433941e0,0x772b2b12b726b446,0xb552b72270330755,0xb726b446b0021222,0xb0330755772b2b62,0xa01292272272b552,0x1aa1b1b7d2df1b1,0x41140020031d2df,0x2df1b1a0114e011e,0x77033317aa1b1b8d,0xe011e04114003003,0xaa1b1bb14df1b1a2,0x411400012b552b01,0xc14df1b16b1015e0,0x702b2b176b6b1b1b,0x411400012b552b7,0x2df04a1b1ba0412e,0x2df4220050f0432d,0x40012e0db2df45c,0x4faf40012e01b1b,0x4377033347a1b1ba,0xf4fc2df4330050f0,0x1b1b040012e09c2d,0xe2021e0ea1df43e0,0xe232e25e85e27e04,0xfb2dfeb2df1e2cb9,0x71070703394f08f,0xdf107331ba1ba010,0x43312e02020071d2,0x10740707033411,0xf407330e1ba1ba04,0x250f4021e072d2d,0x2df46c2df4001002,0xd2df010118f433a6,0xa140104413131123,0x4711e4a4a9d2df44,0x42122e47474d2df4,0x40c2df44641eb2df,0x4a4a010163d2df44,0xffb2df67677a0df6,0xdf50f6121262882d,0x70700366444640c2,0x7301ba1ba0100710,0x1433000202307333,0x4001074070700341,0x73337300e1ba1ba0,0xf41e0250f4023330,0xeaf433b62df40d2d,0x4131317a0df01016,0x4aad2df44a140104,0x2123747343711e4a,0xdf444ac2df44644,0xa0df64a4a010167a,0x64ac2df121237377,0xe07773e33ea66444,0xe3235ea36ea080f5,0x30202982df020021,0x14df1e5f3d2df17e,0xe14df029011031bd,0xe8f14df89801031b,0x21e0255cb2b22291,0xe23d221e80b90b92,0x91e0cb3e2fd2df93,0xb90b]) (by decide +kernel)
def n36_d7_16 := decStates xRoots6 wBank 10 48 [0xc0ed01c000c0e9,0x605e8141815e0500,0x2f800108303f00c0,0x203800811f221060,0x4be6b87f001ae2f,0x7117c112fe5f0337,0x6e42f819b8cbe066,0xac5e0457297c0c,0x3b2f803000563d00,0x5cc5f0125d97c051,0x4cfc000132f022,0x220997c098fc0880,0x3a0222fae7088be0,0x4228445f5d21117d,0x7804088be100222f,0x5f2481117d750445,0xbe174222f81e088,0x617c04dd65f01211,0x3c2f400bb4bd066e,0x17717a5e0fe001,0x53e0002f4b4000bd,0x7e278005e8780017,0x2dc05000bf0f8002,0x2800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_16 : LevelN true n36_T 7 n36_d7_16 := n36_g7 (decHints n36_P 1513 [0xfd2df28882e2df88,0xb90b93e02525222,0xe008fe21e81e05e2,0xe49747479949fb41,0x47474492e43e2df2,0x749fb44434f42244,0x2e44e2df2e497474,0xfa94413f42247479,0xb2b1e72929aa024d,0xdf292fd2df92aa90,0x9aaa0b977923d0e2,0x2df999ad89024dfa,0x4aad14df1b1b98ca,0xaa9aaa91e2df490b,0xa44982e2df98aa9a,0x989981eaada9a6ba,0x490b4aae14df1b1b,0xb1e84488aa9a9aaa,0x82290b0b91e02e20,0xb002212e20b4e28,0x5652b2b666a44a0b,0x67667746713312b5,0x4640e0b6660b660b,0xb7762b2b676b446b,0x667746713312b552,0x3e4640b6660b0b67,0x494c11df48484855,0xe4ad488444aa485e,0x94713df484848553,0x4884aa4fe2df86e4,0xe49484148555e44d,0x41df84e41481e483,0x4df844214df8443,0x44ad2e48484e4949,0x1df8455544f13df4,0x4df144314df84494,0x113e411e4940b480,0x2f845555e40b4144,0x448484e4941d414a,0xa5e1b3ea1e01ea14,0xa82df2e01e3bea3a,0x428f8f2df45e31e0,0x5e1baaa1e0a1b1ea,0xaaaf2df3ea3aa3aa,0x31e0b82df2e01e3a,0xb444b1df9f2df47e,0x4441b202df441b41,0x1345050304034301,0xb41b1e49445b4143,0x13150503030ab0b1,0x8554e495b4449493,0xaa944492e4941484,0xb484b4f4aaa751df,0xf4603df4ef2df1b1,0x3dfaaa4d3ea003d,0xeac03df3eae03dfa,0xb4f203df881b1b84,0x3df4864c82dfb4f8,0x41b61b41b89f1b40,0xea445b1df66503df,0xaaf03dfb03dfa4d4,0x303df4a41ead03df,0xb61b4486484d82df,0x4aaa4d1ea4664641,0x4ff2df1b1b484b4f,0x4d6ea103df4903df,0xb1b84ea4d2ea4daa,0xdf4864b4f8b4f881,0x1b61b41bacf1b703,0xa446b1df66803df4,0x41ea4da4d4da6b2e,0x1b61b448648443ea,0xa41d84e4aa466464,0x13df48484855444a,0x84843e84482e4948,0x581f2df4114d4d14,0x418491913df14485,0x94d4d94949491d11,0x4188185580f2df49,0x4848554e49946644,0x6e48482e494df0df,0x49482e4948484855,0x858144d411141d44,0x4819841148811885,0x4585884848881848,0x8807f488032df894,0xe1dfe2df4881df6,0x41d1d32f1d999494,0xd44818158584d44d,0x484476f61d607f41,0x8985851e8484881d,0xf68807f488180b1e,0x884848814844fe1d,0x4811881444848585,0x1585864640b60b46,0xb46466444649818,0x14b15650b64640b6,0x8552e4664446494b,0xa485e494b0f48484,0x70e1ba1ba448444a,0x1263df1043553700,0xa61040014e073379,0x305551370071ba1b,0x117e041147337013,0x2b2b71b6b1b6b010,0x411473370135537,0x667eb64a4a01013e,0xd2df163336125527,0x44991e696766744b,0x3e0100e1ba1ba01b,0x2b552b00607c2df,0x7096663df6047770,0xf0400e82df073303,0x6eb64a4a6eb6823d,0x52b669666980df66,0x6bb2df16333612b5,0x82df923df7667477,0xf1ba1ba1ba01b44f,0xdf3e0109e2df8e2d,0xb0783df0683df8c2,0x2b2b0555c23df2,0x664733709b2df777,0xf0a23df092df3e04,0xdf44a4a4a440b23d,0xf883df4a4f444ce2,0x2b444983df44a83d,0x46713342b2b45554,0x4192dfe23df47747,0x2b73b13b173b7cbf,0x165b1178c3df72b7,0x625163c12b72b75b,0x111c661c1c661c1c,0x6bd3df5b3df615b6,0x196eb3df6cb2df16,0x163c13c3c6116166,0xdf033df1661963c6,0xbbbb462]) (by decide +kernel)
def n36_d7_17 := decStates xRoots6 wBank 10 48 [0x10280037c5b000bf,0x2a0017e168005f81,0x160002e480000bf0,0x6001f204840001fa,0x640401c003a40401,0x38007c824038007,0xf903007000f9028,0x280e001f20880e00,0x3a40901c003e47,0x60380078818038,0x5000b918807000f1,0x6e001f2338005ca7,0xb9164002e40c0,0x7e8124e8007c93a,0x3004000fd1440400,0x1ea08808001fa0,0x41e010003d403010,0x6a760017a1f0005e,0x6000bd03106000f,0x7a818090007ea,0x507812000f500c12,0x7a028005a80a0017,0x2f45b000bd3d8002,0x5e8f60017ad7800,0xbd098002745100,0x7e814018007e8340,0xa000fd02403000,6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_17 : LevelN true n36_T 7 n36_d7_17 := n36_g7 (decHints n36_P 1409 [0x2b7ab1ab179c3df7,0x97bac2dfcd3df2b7,0x2df3b152df7b0b7b,0xcc3df3b79d3df7bc,0x2df3bbb2b72b73b9,0x2df73b7dd2df7bec,0x2292df2b72b73b6e,0xb0b77b70d2dfab35,0xb828823522b72b7a,0xb8cb8cb88008cb8c,0x2cb02cb02555cb8c,0x2cb2ed2dfcb2cbcb,0xb2bcb7b00133dfcb,0xbf3f7b233df2b22c,0x433df07b0333df7,0xab1df7b533df0a5f,0x2335e8524b24b27b,0x9100052524e020,0x1092f90000b90b90,0x1e81e01e85e0190b,0x92f8e0500504fe0,0xf0b02333e81e01e1,0xdf0b024e02020e3d,0x900b0011e0202d73,0xb0025f0b2e090b0b,0x4df97c0df80b0b00,0xbec0b7c0df989812,0x33df2eb2df243df3,0xa33df92921e3df9c,0x115252990b933df9,0x9a0f0b11038f0999,0xe25e828990b90b99,0xe22e3df92fd2df97,0x3df225e0cbcb2cb1,0xf0b56febf043dfa3,0xf6e820b1e1dfe33d,0x2230f22203df303d,0x22e3df2223e3df02,0x3e2cb2220b20b2e,0xe33df9dbf933df3e,0xf0ae23e822b42df9,0xb20b2220b222f73d,0xdf220b50b5993e00,0x8c0b85a0df80b5a0,0x43dffb2df343dfab,0xdf4e0b2e33df20b0,0x90f0f00bb6f0b2b2,0x81e05e2990e0b90b,0x2cb9e2fd2df9e25e,0xf143dff33df7e01e,0x4e2822ff1df2e1d,0xe20223223225e83e,0xe01e29c8e23e3df5,0xdfe4f343df243df9,0x23225e81e05e2542,0xdf227d22000fe232,0x20b90b99e0222f73,0x22b222e48481e05e,0x1e25222503fe22b2,0x81e05e240b0b45e0,0x503fe22b222b225e,0x543df15e01e25222,0xe2df4e23e828166f,0xe25e3df3d0e2df20,0x3df2230305cb2cb4,0xf843df743df82f64,0xe1b1e35e2002df98,0x36e22e32b332b335,0xf7e31e252225222e,0x284ffbfa43df943d,0x2b222b225e81e05e,0x5e01e25222501fe2,0x621e60b8680b660b,0x60b0600b560e0b62,0x3799f01106660b66,0xdf403df1b1301301,0x1b416406e3df78e3,0x3007071e31ba1ba0,0x92df2e020206e3df,0x5f34664333062df3,0x391e391e03001e3f,0x4a4a33310b9372df,0xdf17753df713bfb1,0x441633df52521b43,0x1c43df43343190f3,0x7331ba1ba0cf144,0x92e391e052520307,0x443339334664333,0x707001ba1ba10310,0x7730111e05353000,0xf079e3df1041143,0x72df4863df413026,0xba1ba01bbbf44130,0xf3df407331b1b331,0x9c4020040300707d,0xf43400492df00202,0x2df333c62df4673d,0xb1c1df4b1f433343,0x300ef3df0b0331b1,0x330b0007d0b1e0,0x3330b0b313330b99,0x2d11c2d14a4a7cf6,0x3df117953df715b1,0xf1e1521251521615,0x131139334111733d,0x61c1c61e191353df,0x2d1c11c2d12d111c,0x10e3c2d162d6191c,0xb2df16f63df053df,0xf11166196253df6b,0x33df91562df1a73d,0x53df2e1592df1918,0xe1ba1ba1662e1913,0x54535e078b407000,0x763df40400105303,0x2c1df44010377394,0xf17a53df71ab4a4a,0xb31110b52521553d,0xba0b1e10b3113340,0x2233272723331ba1,0x353532111e251525,0x3331ba1ba41141e,0x7391e05252000707,0xb466433393379373,0x1d2df3e01ba1ba01,0x52b52b08e3df9010,0x1df07070692df1e0,0x4664377399f07df,0xb0005e35e1b1e35e,0xdf5e08b001e34e08,0x43ecf2e38b1e3792,0xba1ba01b1b00b40b,0x1b1b5f2df41ba1,0x2df000df3df000dc,0x4000b09e3df0402d,0x52b02b5452b4000,0xf0740707000892df,0x3094863df440912d,0xdf4fb3c1df437073,0xbe3df7ce3df1a224,0xdf34c1f43c22df34,0xf8f2df6c54f43c32,0xb363553df9c23d2d,0x3dfa324df3630b60,0xdfa33df0f3df975f,0x3df4d53df61eca92,0x4c5]) (by decide +kernel)
def n36_d7_18 := decStates xRoots6 wBank 10 48 [0x2000dd0780a000fd,0x5a04814001ba0881,0xb4002f40c028003,0x2d80005e8f20017a,0x74c0000bd410002f,0x5ea700017a0a8005,0xfdbbc002f5b1000,0x68820017a0612400,0xc000fd0240c000f,0x5e8960017a450,0xbd2e4002753c,0x5e8120f0007e90,0xbd14c002f4810,0x40017a680005e99e,0x54002f4bf000bd6c,0x450005e9160017a3,0x47b000f5094002d4,0x1ea0184c001aa01,0xa00c003d4030980,0x5a812018007a8,0x44e8bd026f02f462,0x6c5e9f03f9683f80,0x1d8bd048762f4041,0x61e0fe048ec5e814,0x4f1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_18 : LevelN true n36_T 7 n36_d7_18 := n36_g7 (decHints n36_P 1656 [0xdf106f3df1b424df,0x449f44cf0b391943,0x4503df3e4524df1e,0xff3dfbe3df48c0df,0x3df0f3df47474744,0x92df933df221e41f,0x9444c53df4464149,0xc2df173df97b449,0x90bc53df9d53df99,0xe4a9f0b9661190b9,0x442c0df2e4724df3,0x441f3df449474747,0x22f4a92df643df22,0x4a4a444e53df4464,0x373df3b3b0b4e0df,0x3df97563df71c2df,0xb92df911952529f5,0x14a6643341e13134,0xf1271e24a8a624df,0x152522202e272740,0x221e030301211e25,0x74491e4a4a114554,0x9525244944478b44,0x1ba4447746431349,0x25200070703331ba,0x4a1141147e311e05,0x522211e27273e24a,0x5411223030005152,0xf473df3b3b4a4a45,0xf7cd2df963df4c2d,0x1b33df5e2df7663d,0x43df20a2dfc92df1,0x431115ea2df52524,0x6cf6b53df110b0b3,0x4332f1df34b53df6,0x23272723331ba1ba,0x353335152522212e,0x3331ba1ba4114335,0xb5252020b2e07070,0x64a4a4664445e350,0x20b0b6667671e60b,0x40b4431315652526,0xf75f3df766677646,0x41743dff33df4f3d,0xe4a4a2e4363df647,0x4dfce3df44bc0df1,0x5f3df44d2df14400,0xbd92dfc33df3e494,0x7747674313452b52,0xf20b8c043df0b74,0xfa476760b4d53df6,0x843df143df0bc13d,0xf4e53df60f2f92df,0x71e24a4a8846363d,0x54b5353234b3e272,0xa464b41122353500,0x220b1e27271e24a4,0x54422303050b5252,0x5e35e1b1e35e0566,0xdf2e01e30008b4e0,0x440b0b45e31e0e92,0xdf673dfabab4a4a4,0xb20e0b7863df76c2,0x4431311150b52520,0xf360b6330b40b40b,0xb60b30b4b00ba43d,0x7273e24a4a883130,0x6303000525222922,0x6164a4a162256549,0x2521d33df1767161,0x36341613132d3e15,0x23331ba1ba1b1b11,0x3352522212272722,0x33942df119615353,0x3331ba1ba1b1b,0x3e35252000b00707,0x60b64a4a33416969,0x960b0b67676660b6,0x9313160b56525262,0x4a88664476767464,0x224b22027271e24a,0x14b4b13535005353,0x27273e24a4a8822,0x652522262220b22,0x64a4a22456569303,0x11525210b1767161,0x4a6a114363613131,0xdf1e67b6d13df64a,0x2b52b62bf92dfe33,0x4464c53df3131565,0x5e35e1b1e35e0664,0xe01a2df2e01e36e0,0xa1ba01b0b6697e31,0x3df003007071e31b,0x4f2a2df2e02020af,0x33374f3346643337,0x1b3e31e1b4e01b00,0x3000bf3df003331e,0x1e3000e73df3e030,0xdf4333f33a2df2e0,0x3b8f1e3b52df4b63,0x31e1b331ba1ba01b,0x300707df3df4073,0x29c4021e0cf3df40,0xf4341e04a2df0020,0x732df333f7f4773d,0x8fc63df4333f4333,0xa824df44a4fb444c,0x4df447143b1e4a4,0xc244ff3df2e47470,0x345a2df243df9c29,0xdf446475f43d32df,0x9f2df6c66c444173,0x7663d2df6ab64a4a,0x2626a2df343df676,0xdf6c63df9c69c29c,0x44464173df363073,0x25e35e1b1e35e266,0x227d227d2e23e36e,0xb64a4a0b90b99e32,0x649010152526767a,0x707331ba1ba66444,0x411400010052520,0x1b01b1b6b1b6b010,0xb552b72b12b7701b,0x703b63b604777002,0x3b041e062e073303,0x776eb66eb46b46b6,0x33612b552b72b62b,0x76674776cb2df163,0x44bbbb6696980df6,0x52520707331ba1ba,0xba01004114000100,0xde3df407330e1ba1,0x52025452000707,0x404001000940b404,0x1e4a4a924df44a0b,0x24447479f3df4471,0x4494464140104525,0x52526767ab64a4a4,0x1b6b664446490101,0x2dfae2df1b6b1b6b,0x2b72b12b77001bbe,0x70ab2df777002b55,0x6d06d1e04664733,0x6b0583df0483df2e,0x444de2df446b46b4,0x342b552b72b42b77,0x4fa4f44774746713,0x1cf1e4a4f4a]) (by decide +kernel)
def n36_d7_19 := decStates xRoots6 wBank 10 48 [0x5048772f4041dcbd,0x7a048ee5e8143b97,0x2fc05bc8b7012f12,0x26f80a2296e2508a,0x7c52114bf0240a11,0x7997ad68fe6a88a5,0x4a82f40a2a0bd012,0x28805f87c2017e04,0x70100bb014402dc0,0x17a038f05cde83f8,0x2f4121e0bd01078,0xe5f8123c17a050f,0x41cb7015072fca94,0x24e17a021385e80a,0x7ef61fc09bd4bd02,0x5ddf23fdf03fdee3,0x2fb2fefa1fd3f4f8,0x28405b80a7e16e10,0x202fc090282037c0,0x405f82a1017e168,0x3080bf200202fefc,0x960fe04dfa5fb6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_19 : LevelN true n36_T 7 n36_d7_19 := n36_g7 (decHints n36_P 1080 [0x52030707331ba1ba,0x3133411433310052,0x3df407330e1ba1ba,0x2545200030707fe,0x31333940b4340052,0x4aa24df44a0b4343,0x78f3df4474411e4a,0x414313452522e474,0x66ab64a4a4449446,0x4649313152526767,0x707331ba1ba6644,0x41140001005252,0xb4e1611611c1c101,0x13373711163e1915,0x12b2e1611615b5b1,0xb3e15b15b112b12b,0x373737352df2b112,0x72b2b71b6b1b6b37,0xe031137337012552,0x707331ba1ba01013,0x4000111e05252000,0xab24df44a0100411,0x374734374411e4a4,0x4944641431345252,0x2373766ab64a4a44,0x7664446493131525,0x165b1373713b173b,0x19116661c661c1c6,0x6969616615b6165b,0xdc2e0444804406,0x403b095508b2df0,0xb1b6b00900090904,0x770255272b2b71b6,0x73303702b13b2b0,0x5e81e05e263b041e,0xb95e01e255504fe2,0x707331ba1ba0b90,0x1400011000525200,0x330e1ba1ba010041,0x522e0707ee3df407,0x40b4040010520254,0xf44a0b4040010009,0xf44711e4a4ac24d,0x1041952522e47474,0x64a4a44494464140,0x5252620b0b6767ab,0xb566444649010156,0x2b75b75b75b72b7b,0xc1c66bb075b165b1,0x1bb116661c661c61,0x3c61661965b1163c,0x1babb66bb669663c,0x10052520707331ba,0x64a4a01004114000,0x1565252626767ab,0xb64a4a6644464901,0x101565252626767a,0xb6b1b6b664446490,0x255201002b72b71,0x2b112b7337077,0xb86be24df146b001,0xb222b7272b12b746,0x5422033075571e2c,0x42b746b46b002245,0x30755729222b272b,0xb46b27722b552b03,0xcb222b272b12b746,0x2772033075572122,0x107c0010002b552b,0xb46b00014b04b2df,0x112b72b71721df46,0x21124b4b7c112552,0x3df14b4b1324b4b2,0x165b11693df11c8a,0x70df6e191fb3df5e,0xe165b11f70df11cf,0x191fb3df11515153,0xb24b2452df51151e,0xb25b2df7b9dc3df4,0x24b24b24b4b34b24,0x4b24b24b4b34b24b,0xd46b46b4b14b1322,0x5534b4b2b72b71d1,0xb2422954b3334b53,0x111e4b264]) (by decide +kernel)
def n36_d7_20 := decStates xRoots6 wBank 10 48 [0x42dc042b0b76b07f,0x7c3f8125617e0915,0x248f2fc0a23cbfb,0x60280e5f87c0397e,0x7c1501cbf014072d,0x1f808039d62980e5,0x46201cf3030072ed,0x6a7a5d82ac097e0e,0x3f0104a2bd731fc1,0x16e0f0945f926251,0x72ec0919cbf24c4a,0x685d862339760e8c,0x164bf028592fc1d6,0x77f8fe0e8b25d812,0x6c051c4b7014712f,0x5d8125597e188e25,0x4bf0c5b52ec312ac,0x697618a065d81281,0x1d2ec31274bb0749,0x6025f8138017edb1,0x52a4b7014a92dc09,0x63fe043f96e3f84,0xc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_20 : LevelN true n36_T 7 n36_d7_20 := n36_g7 (decHints n36_P 880 [0x52002b72b746b46b,0x11e0411423320125,0x4b330536b3511010,0xe19f0df111e05115,0x4b114b3351515002,0x10b100911e051515,0xb72b746b46b01013,0x4b2533535534b4b2,0xaf24df4b4b422421,0x24b26ab424b27341,0x13b133b2633df4b,0xb1124b2733dfd8f1,0x1ca70df1c11015b5,0xb60ba70df9a70df9,0x11e9833df9bb5b65,0x1117c1997d8b3df9,0x3bb33df2e1991166,0xd33df0f4f11682df,0x12e019124b21615b,0x593e280001100055,0xcbcb2cb1e27b9552,0x1b2df924b20293e2,0xb3b443df220020b,0x11e288023b7b517b,0x46b46b4422001255,0x25521e02b72b788,0x320513b503b3330,0x44e8f3b03b3e0233,0x95353500111621df,0x182df39441155133,0x3f1df0b15e12df91,0xb3f1df0b11382df3,0xf9f93df91b9a3df1,0xb4b09930300be93d,0xb04b4b7c182df904,0xbe12df94b4b05ba,0xb543df3b3b4f1df,0x552211e288211312,0x13df12e811220012,0x1001242255211e20,0xb7b772791e28227b,0x134df22cb7b25527,0x524b23b23943df1b,0xb24b2aba43df24b1,0xb255224b1e21b1b4,0x2b78846b46b22334,0x4b333053553002b7,0x3e02330320514b55,0x2915b5b1535b203b,0x2f2df1c91c31f0b0,0x6995b65b60b3a3df,0xf91661991115b916,0x99120f0b6699662d,0x2226962552062681,0x121e5121888131,0x71223b2022688222,0x24b2224255206772,0x34b255204b24b84b,0x866220b2550b3e23,0x220b662552061e26,0xb0b2df60b6226266,0x524b262153121e60,0xa3df4f2df111c24b,0x15b11083df161116,0xb2e19194e191e13c,0x4b4b0b1d1d1b4b1,0x4b91e4b34b30304b,0xb04b0094b334b64b,0x846b46b114b4b064,0x2b72b700873df008,0x33305004b0005353,0x90464b453035054b,0x70046b46b1100b00,0x330010052522b72b,0x46b0010511523320,0x53532b72b70046b,0x10514b5233253350,0]) (by decide +kernel)
def n36_d7_21 := decStates xRoots6 wBank 10 48 [0x727c094dcbf3b87f,0x7f828ff820fe45b6,0x10b76e0042bf061,0x20215e288085f80a,0x48042bc68010af0b,0x60085f82a0217e2,0x411010bf12c042fc,0x782a0215e3980857,0x2f12c042bcd5010a,0x6103fe0e3f900021,0x21fc1e0f8b7c247f,0xc5fe183fe163fe1,0x1ff0d1fd061fc0c4,0x46a16e049a85fe1c,0x489f6e07fc3c7f07,0x917e340244f8f20,0x1227c4b048bf030,0x18244f9020913e3a,0x3f0489f2a81227c5,0xfe968fe458244f9,0x310]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_21 : LevelN true n36_T 7 n36_d7_21 := n36_g7 (decHints n36_P 1060 [0xb973df0bbb46b46b,0xb0b52522b72b70b0,0x1995225546513310,0x2df1196e14411010,0x6b86b834df146b67,0x522b7072b12b7004,0x455400010052021,0xb6b934df11b6b010,0x2b70712b7001b6b1,0x1042b2b400015252,0xb7111a21df46b46b,0xb4b1151251522b72,0x331e0881942244,0xf11c060df1331101,0xb135e165b1e1060d,0x13312c3e15b11316,0x2e1ac137fcf0010,0x3b31e1316b3b3110,0x3b073b7001b3b31,0x33b036637773092e,0x5115111921df00,0x1ab3193113555311,0x310130303cc1df13,0x41640730f703df1b,0x33660007b1e07700,0xb133113b111001e1,0x44b4b11005511443,0x1000133220088334,0x443b111001144331,0x2b71146b46b0b133,0x435531152522b7,0x2b7001b6b1b6b194,0x33437730152522b7,0xb72b70046b46b104,0x3022203010052522,0x3dffbfb0100414b4,0x111e3b334b4b3bc4,0x1b6b43b8b43b7b3b,0x52522b72b7001b6b,0xb042b2b437730770,0xb72b70046b46b00b,0x4322303300052522,0x146b46b000100455,0x5531152522b72b71,0x1b6b103001901103,0x53532b72b7001b6b,0x6b10411437730100,0x522b72b7001b6b1b,0x6b10311337730152,0x52522b72b70046b4,0xb010411432230100,0x3b04b33551e04b24,0xb70046b46b00014b,0x2353350053532b72,0x46b46b0010455432,0x53532b72b70088,0x4b435053053354b0,0x8434df1411900046,0x12e012e01001004,0x10003103114b1,0xb001b1b534df3b1b,0xe03b003b1e03b003,0x33b033b3b3303b2,0xf0077b00dcf0b00,0x4413172df47b4326,0x4b41124b27b5e1df,0xb9e1df4131f62df5,0xdf400070747001e1,0xbb00047b041e0fd3,0x5c0b00044885b433,0xb0b06002020b21e0,0x4410c5b4330b0000,0x1117b110011001e1,0x1e1445b4133115b,0x4b4b911100515150,0x100448800311310b,0x133002024b2000,0x11001e1444b1330,0x46b46b1e31191110,0x172b12b7111ca3df,0x52121521da3df2b7,0x110b35535b0041e1,0x2b7000e1b6b1b6b1,0x452521e02b072b4,0x401037735b334]) (by decide +kernel)
def n36_d7_22 := decStates xRoots6 wBank 10 48 [0x52fc816e4bf6e47f,0xa5b84a0296e0480,0x14b71ac052dc890,0x60296e0f00a5b83a,0x74052dc31014b714,0x3be223f8120296e2,0x47fc487f3d87f3ec,0x712a5b8124a97f89,0xa16c9f174952dc1,0xba2d96e0f0b65b8,0x7027142fdba16cb7,0x7f8b8ff8b0ff8a8f,0x1ff191fcf71ff181,0x6051fa57e343fa3c,0x7f1d1ff1c1ff1b1f,0x3fe3c3f8343f8a23,0x5a2bc5ac80afc7c,0x48b457b762d15e05,0x6b1ff221ff211fc0,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_22 : LevelN true n36_T 7 n36_d7_22 := n36_g7 (decHints n36_P 1519 [0x2b72b7008846b46b,0x14b4011e05025152,0x632029101032235b,0xb5b1610b5b133610,0xe0c5b5b1c0c1b0c1,0x65b630305bf43df0,0x5b1793df4b04b05b,0x2f6335b5b333b661,0xf65b615b115b936f,0xdf1106f4b3df1159,0x1bf2df112d11c3f2,0x33df19b3dfcf2df,0x161dd3df11a73df1,0x94e13c15b11f83df,0x9116b3df9114b1e1,0xc1d3f1112c111e6f,0xcdf2df10c112d11,0x5b11093df1633111,0xb3df91333e1223c1,0xf1112c111e6f9117,0x70df070df111c1e7,0x15b11193df161110,0xc0c2e195e191113c,0x353df0e0c5b5b1c0,0xa3df4b4b5b65b65b,0x335b95b13b115b12,0x159f65b62c15b1e1,0x1168e1661e166116,0xdf112d11c1611166,0x3df1611113df1660,0x3df199e13c161129,0x66116112cf1911bb,0x166111332e1661e1,0xe60b60b661c0b611,0xb1610b61610b60b3,0x146b46b661116190,0x21522b7172b12b71,0xb355304ab011521,0xe25e81e05e20b1e1,0x6b1b6b16615e00cf,0x2b072b42b7000e1b,0xb4040050354531e0,0xbdaf440103773947,0x72b42b7001b6b1b6,0x34ab3045252002b0,0x6b46b0b440103773,0x152002b72b700884,0x234b4ab101005025,0xb24b00b0b1101032,0x55007d4b00088104,0xf61e013304b4b900,0x1004b335504b0005,0x110b1140b7e14401,0xab0b334b4bab0b0b,0x5f6ab6ab0b0b1133,0xab611162c1133111,0x5f6611272df60b33,0x1b6b01b14b324b11,0x72b42b7000e1b6b,0x705252000405b02b,0x37735b2b2b4bb070,0x2b72b7008846b46b,0x303000905025952,0xb46b32235b554900,0x53002b72b7008846,0xb551900035350053,0x2b71146b46b32234,0x631ab313152522b7,0x34df146b91311334,0x22b73df2246b86ba,0x221522b7272b12b7,0x5422005050221252,0x2b72b71146b46b45,0x1235535151115252,0xc73df1bb46b46b21,0x1522b7172b12b711,0x24ab251510b15212,0x71146b46b0b13553,0x351511152522b72b,0x4df440b1311334ab,0x4332247473b2e473,0x46b282e49747473b,0x4b2b72b27022246b,0xb52b522575726d2b,0xb46b28464b472272,0xb2b72b2702228846,0x2b522575720262b4,0x6b72274b7b4b92b5,0x2662b72b7ab646b4,0x66774672b12b1525,0xb6b1b6b01b4640b7,0xd9012b72b7071e01,0x70bb00052b52b06,0x3773fcf07ef1df07,0x6b1b6b01b1b04664,0x1b1b6f2df41b6b1b,0x2b42b7071e0dc3e0,0x4000b0dc042b07,0xbb0502b5452b40,0x7b4401bf07407070,0xb6bbaf4370733094,0x2012b72b7001b6b1,0x12b3773007070525,0x2b7001b6b1b6b2b1,0x5252000ab2b072b4,0x73302b4ab2b7070,0xbb34df1ac1b0b437,0x103130111ac11b11,0x1131315010515030,0x119115b1e13b363f,0x1b11bc34df1ac1b1,0x5030103130111ac1,0x63f1113113b50101,0xb2e19515b5151113,0x3030ab0b0b1be0f1,0x191931310bab5050,0xb0b1be0f1b95b11,0x310bab50503030ab,0x6b46b95b11494931,0x43152522b72b7114,0x51541561155113b3,0xb70046b46b191145,0x3030010052522b72,0xb46b511532230010,0x2b700d73df008846,0xb50250b52002b7,0xdf0b00030b03031e,0x233054ab50b0322,0xb0b32]) (by decide +kernel)
def n36_d7_23 := decStates xRoots6 wBank 10 48 [0x50289fc907fc8c7f,0x180517e268145f82,0x2f40a27c4b028bf0,0x6680144f99e0513e,0x7c110289f2a80a27,0x4f8ea0513e9c8144,0xaf1340a2bc8b028,0x38fe258145781805,0x2d2bf261ff251fd9,0x64e3f8121695e0e8,0x61fc091e4afca07f,0x5e0e8d05799c3799,0x62c7f6c07f024682,0x60f0a45fe522917e,0x3c09148af174522f,0x3f8623997e04a085,0x5981fc31054bf334,0x697f958fe26e545f,0x7f6a07fcb07f0c44,0x1978ff970ff968]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_23 : LevelN true n36_T 7 n36_d7_23 := n36_g7 (decHints n36_P 1088 [0x70e5b90b0c46b46b,0x10b952525b92b72b,0x15b5b95b5b3133c9,0x5696555b5b555b54,0xb7ab0b46b46b1991,0x31310b0b52522b72,0x5ab541ab55ab0bab,0xf443b3b191956965,0x7b3b42e10e3bb53d,0x673ad34df1133b3b,0x977bae34df47b47b,0x34df47b47b63bbb4,0x4df441602df27b8f,0x3322747473b2e404,0xdf1ac4447b446414,0x2221212114411144,0xf3bac3b111611433,0x3b03b9443b3b244d,0x3b3b6614330003b0,0x162e1551e1441149,0x3df3e4344df2e491,0x4748c0df8c0df480,0x414224448c0df747,0x497474795e47b446,0xdf95c0df49446414,0x2229292994499444,0x6e14411490b96611,0xb2e4844df2e49116,0x43b4332244747473,0x2e4944df4e47b446,0x224494747472c0df,0xb446462f4bb2c0df,0x1a44df11d0df4447,0xdf2e1224e11d0df1,0xb544df146b1e1702,0x2b12b7111ac46b16,0x111313452522b717,0xb46b111941555146,0x2b472b42b73b1e46,0x4447746431345252,0x2b73b93bac46b46b,0x1e131341152522b7,0x222e1fd0df664334,0x1441e13b611191e1,0xb46b644df446b661,0x42b7472b42b71446,0x7746414313452524,0xb86b744df146b444,0x2b7072b12b70046,0x543e030300052520,0x161440022665e145,0x72b7221e846b46b6,0x30301e25252e22b,0x5e2166144b64221e,0x615e00cfe25e81e0,0x2229772729228916,0xb3b63b3b66221e09,0x463b63b963b67763,0x2b791e46b46b661e,0x1345252492b472b4,0xf46b46b444774643,0x2522b72b71111d3d,0x142244b4b1131315,0x1139d7f0b1519391,0x550b611133169f0b,0x3300331166114411,0x63b7313dfa616144,0x6b1e83b52b3d3df6,0x2e22b72b73e246b4,0x41661223032e0525,0x93df413df90f464b,0x3df0113b6c3df3b3,0xb71146b46b3b554d,0x1116343152522b72,0xb647473455154119,0x143b1e46b46b4447,0x5252442b472b42b7,0xfa477476742b12b4,0xf7b2d3df5237613d,0xac46b46b7b556d3d,0x45252112b72b7111,0xb46b43343133b515,0x22b12b72b7272246,0x5050001525222122,0x11df46b46b455422,0x5252112b72b71110,0xb46b422435355151,0x12b12b72b271e246,0x5542230305757222,0x792228846b46b284,0x5757262b62b72b2,0x72272b52b5303]) (by decide +kernel)
def n36_d7_24 := decStates xRoots6 wBank 10 48 [0x2fc411fc0c248bf,0x7f990ff988fe25e6,0x1fd6e1ff341ff331,0x3fe6e3fe6c3fe6a,0x749fce87fce47fce,0xe97e3a03a5f9720,0x7fcec7f66c7f2f4,0x7e7a3f9540f17f9e,0x7f6cc7fcf87f6987,0xffa00fed90ff9f8,0x41ff431ff421ff41,0xe3fe8c3fe8a3fe8,0x5287fd247fd207fd,0x7a60fedd8ffa58ff,0x7f4e1fc8a1ff4d1f,0x4f8123a13e188e84,0x245327c09204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_24 : LevelN true n36_T 7 n36_d7_24 := n36_g7 (decHints n36_P 1375 [0xb2e47b64743b477b,0xf4bc0df411e46b46,0x4794bc0df414bc0d,0xbbb2e42b472b42b7,0x47674313452b52bb,0x46b44b612127b477,0x2b72b74b4b11d46b,0x4b4b353553531e4b,0x246b46b422424b21,0x5355353222b72b72,0xb4b46b46b4554223,0xb53534b4b2b72b74,0x4b4b14b3b35354b4,0x246b46b284334b34,0x227b2b4b2b72b272,0x464b422353557572,0x7990bf60df46b46b,0xb31315252992b72b,0x6b5225995654d1f0,0x22b72b7111ac46b4,0x53352123b5154525,0x723b202246b46b82,0x5757122b3b2b72b2,0x52b2b52727003030,0x2b72b70046b46b,0xb523230035355353,0xb72b72246b46b514,0x1152250505252222,0x2b72b272246b46b5,0x2230305757222b7b,0x72b72246b46b5665,0x112235355353222b,0x32e041b41b564b5,0x304b04b1e0134b3,0x2b4465b7414b4003,0x46b46b5654643756,0x252112b72b71110c,0x2c1113133c115b15,0x311133117b363411,0x2b72b7008846b46b,0xb535351e053531e0,0x6b1d7b3202330154,0x4b2b72b74b4b46b4,0xb135354b4b53534b,0xb0b364b4b334b114,0x6b46b88363161030,0x5252222b72b71e24,0x622164b416303000,0xb72b75b646b46b0b,0x63133c6165b52522,0xb886656565141961,0x2222b72b72246b46,0x6b225153b5050525,0x2522b72b70b646b4,0x1426262161931315,0x292246b46b884b4b,0x57222b62b72b2722,0x25653b9630300057,0x2b760b0b646b46b2,0x313160b5252962b7,0xb886644767674649,0x222b72b71e246b46,0x4b61613030005252,0x2b72246b46b88224,0x53500535322202b7,0x46b46b162254b513,0x4b53532b72b74b4b,0x314b35354b54b4b1,0x2246b46b884b134b,0x722202b4b2b72b27,0x7b4b4b9353500575,0x2b71e246b46b8822,0x56150505252222b7,0x2246b46b88223b51,0x5757222b62b72b27,0x46b88223b5653030,0x322202b72b72246b,0x8822154b53535535,0x2b72b71e046b46b,0x456569303052520,0x2b72b70b646b46b0,0x6647676931315252,0x2b72b74b4b46b46b,0x34b335354b4b5353,0x72b71146b46b4b11,0x636131311152522b,0x2b7ab646b46b1143,0x4931316ab52522b7,0x6b46b66447676746,0x3152522b72b7ab64,0xb661456565161931,0x522b72b7ab646b46,0x6444647b2b12b152,0x22b72b71146b46b6,0x6b1113b615151525,0x7b6e13df646b46b6,0xb52b62b62b72b767,0x66444647b3131652,0x2b72b74b4b46b46b,0x4b64b11135355353,0x72722a13df644888,0x7277b6004241e206,0xbbbb667677b64427,0xb6676b674446496,0x9666960b62626696,0x1667b64c6626b626,0x616b61e1619616]) (by decide +kernel)
def n36_d7_25 := decStates xRoots6 wBank 10 48 [0x7024732bc1d1ccaf,0x2a578126015e668d,0x94b7024152bc1d0,0x21296e1884a5b83a,0x24032dc0a00cb702,0x3a8c45b8143116e0,0x58c010bb024622dc,0x683c38166380085d,0x7d3b07dd407dd3c7,0xf25e8220197a0d0,0x42f4411f4f41f591,0x225f0220196a0881,0x54cbe013522f819d,0xc97c228325f033,0x10192f8ad064be10,0x2a0325f0240c97c0,0x1e064be028192fb,0x70ba0c97c798325f,0x7e000422f009064b,0x5e01a0017c210,0x5100be034452f80d,0x68405f01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_25 : LevelN true n36_T 7 n36_d7_25 := n36_g7 (decHints n36_P 1601 [0x7b27b2227b72722,0x667673b666277270,0x476b674643b63bbb,0xcfe25e81e05e266,0x1262661116615e0,0x1e161426b6241410,0x7b121227b4e127b2,0x166113b6ae1df1e1,0x6416b63b4643b616,0x34b3032e081b81b6,0x11e030304b04b000,0x81b81b884b64b3b1,0x3032e0b13df4b81b,0x30004b04b2e034b,0xb1b61b0094b4b93,0x6ab4b04b03030ab6,0x446663b6669363ab,0xe4a4ac44df44a4fb,0x24437473437143b1,0x4643b433b349c29c,0xab6c66c444cd3df4,0x373766ab6ab64a4a,0xdf363ab6ab9c29c2,0x3bac1b6644464cd3,0xbac3b1b3b1bd44df,0xb2323b233b323b93,0x33b114b23b27d3b4,0x3b3b5b0e3b13b33b,0xf2281b81b880e3b9,0x4e20b3232e2f73d,0x223b4bab9993032e,0xb0b1be0f1b0be0f,0x2eab4b24b23232ab,0x195b0e3b93b93ab3,0xe143b41ed3df4fb4,0xb41144b4b15517c2,0xa2f114848114b194,0x15517c2e103b01,0x880011101904114,0x98a2f87d7d84b7d8,0xa2f3b8a2fac88008,0x3b03b07d3b04b7d0,0x4b4b94b93b03b2e0,0xcdc0004b7d3b4b00,0xb0dc3b3b90b3bdc7,0x6fe277702fea0dc3,0x702fea10b0b15e00,0x190b17e006fe277,0x83b8101df81e3088,0x101dfcc80b8101df,0xdf70cc1701e3cc18,0xe310010010101f52,0xb3bbb3b2e3422df5,0xb01b4010b0b11e30,0x41b4301df1b1b001,0xdf41b41b41b7f2df,0x8b12b2e08b41b301,0xf1010e3df04dc2b0,0xf3df044001007a2d,0xdf1ef3df01001f1d,0x3df408b18b040522,0xb8b400048b40b4ae,0x2ea05ea47d1df0b0,0x220202a03dfb03df,0xe3df7733228a2df0,0x4006040622df06,0x40a32df0080f6,0x87773fbe3df008b4,0xdf18e44df1c11df,0xe3dfbb222121213d,0x171e211003131124,0xdf114d0df112bb1e,0xf5d0df913b3b15d0,0xd0df5d0df3b94d0d,0xcc1cc5d0dfcc13b4,0x302df173b19191e1,0x13b13b13b13b3e17,0xb9ec3b1e71df11cc,0x3b1cc192f3df0b13,0x4fb4fb41414fb13b,0xe18b446d0df4e4fb,0x49a2df1911e3df91,0x1411442bbc0df12b,0x4417f3df4916f3df,0x490b4495f3df4411,0x2c03dfd03df6ea2e,0xe3df2aa2df22e3df,0x7001e2aa2df230f5,0xd1df1f3df40f3df7,0x48cf44f3df494949,0xf6ea77498b45f3df,0x3dff03dfeeaaf2d,0xf246f3e3df20202e,0x632422622ba2df46,0x40b32df0af3df432,0xf3df4044f60cf3df,0xf66ff3df4080f60d,0xad1488777466445c,0x448558ee2df411ad,0x8841e8411488b0f1,0xbb4114841e11d114,0x4114881188585814,0xb414848554e48198,0x554e413e411e4940,0x482e494c11df4848,0x2e49484848556e48,0xb484848556e4948,0x11484182e4844494,0x4881188585814ad4,0xad44414e48198411,0xf485451e4262df44,0x44940b414845862d,0x482e4840b1e4810b,0x4854545b41df481e,0xf4493f5e4111df49,0xf44ad44411e4db0d,0x414418458544502d,0x84841d81d4449449,0xb1e8985851e84848,0x1df88e04df488180,0xe4741df44af1dfbf,0x545841d1e4a41df4,0x4919f48441f71df4,0x8848418144920df4,0x8144484858588484,0xad40b0b4840b8118,0x949818158580e0b4,0x94814df81ea99444,0x41b1b914df4fa2df,0x4df5eaadaa1e41ea,0x14df881b1b84ea02,0x1b94894ca2df989f,0x41b7af1b41b722df,0xa14df49481ea490b,0xad2ea1e41ea41b1b,0x9881b1b84eaad3ea,0x1b822df1b9489498,0xb1e490b41bc5f1b4,0x2df144c44df3b443,0x44944dfe34df44ad,0x44344df4e44e2df9,0x145d45d5d44148b4,0x43f4bbbb5e4945d4,0x4824df224df40e5d,0x24df324df49d2df1,0x524df3e43e2df947,0x191124df91e18b44,0xf14114144fbda2df,0x118b4fb44191424d,0xe490b4fb44fb472f,0x16e43b43b4141415,0x43b4941444144414,0xe3f4449496e43b41,0x44dff34df6e143b4,0x14fb4416b2df911a,0x3e141]) (by decide +kernel)
def n36_d7_26 := decStates xRoots6 wBank 10 12 [0x6d54042f80d01cbe,0x7c068d65f01a0217,0x2f8a21a0be250792,0x25f6ac0697c0e81a,0x507ed5c0d2f81e03,0x510fc4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_26 : LevelN true n36_T 7 n36_d7_26 := n36_g7 (decHints n36_P 403 [0xe9124df9bb3b43b4,0xdf193bd44df3b911,0xf0b94fb44fb11782,0xb1119918b499444d,0x7e143b41190bc3f0,0x1e19141143b1fb44,0x413b6e13b3b143b4,0x413b3e1914114fb4,0x7e15d13b41b24df1,0xdf911c34df91e13b,0x2df414cdfb11f32,0x41143bf1118b4112,0x1402df14e44df1bb,0x18881818818149bb,0xa3ba1141146b1e81,0xb898aa3b2ea5d3ba,0xa1e3b1b3b1b3b993,0x113b3b43b3b46b1e,0xb41c24df1493c0df,0x414fb199e1915d13,0x1e4d24df44144114,0x491414414144415d,0x43b43b424df3e494,0x13b1134df1193b3b,0xb3b8d2e3bac3b191,0x43b4fb4fb3b3b113,0x1e43b44a6f0e3b8b,0x44fb4441144234df,0x48b1e4ea0df4493b,0x48624df44ba0df44,0x494bb484847b2df8,0x481414481812e85e,0x18434df484418181,0xa2e490b48449487f,0xb1b88ea5d3ea5d2e,0xb948949448989881,0x41b334df1b922df1,0xb97f3b1b534df41b,0x2e490b41ea1]) (by decide +kernel)
def n36_d7 : List (List Nat) := ((((n36_d7_0 ++ (n36_d7_1 ++ n36_d7_2)) ++ (n36_d7_3 ++ (n36_d7_4 ++ n36_d7_5))) ++ ((n36_d7_6 ++ (n36_d7_7 ++ n36_d7_8)) ++ ((n36_d7_9 ++ n36_d7_10) ++ (n36_d7_11 ++ n36_d7_12)))) ++ (((n36_d7_13 ++ (n36_d7_14 ++ n36_d7_15)) ++ ((n36_d7_16 ++ n36_d7_17) ++ (n36_d7_18 ++ n36_d7_19))) ++ ((n36_d7_20 ++ (n36_d7_21 ++ n36_d7_22)) ++ ((n36_d7_23 ++ n36_d7_24) ++ (n36_d7_25 ++ n36_d7_26)))))
theorem n36_l7 : LevelN true n36_T 7 n36_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n36_l7_0 (LevelN_append n36_l7_1 n36_l7_2)) (LevelN_append n36_l7_3 (LevelN_append n36_l7_4 n36_l7_5))) (LevelN_append (LevelN_append n36_l7_6 (LevelN_append n36_l7_7 n36_l7_8)) (LevelN_append (LevelN_append n36_l7_9 n36_l7_10) (LevelN_append n36_l7_11 n36_l7_12)))) (LevelN_append (LevelN_append (LevelN_append n36_l7_13 (LevelN_append n36_l7_14 n36_l7_15)) (LevelN_append (LevelN_append n36_l7_16 n36_l7_17) (LevelN_append n36_l7_18 n36_l7_19))) (LevelN_append (LevelN_append n36_l7_20 (LevelN_append n36_l7_21 n36_l7_22)) (LevelN_append (LevelN_append n36_l7_23 n36_l7_24) (LevelN_append n36_l7_25 n36_l7_26)))))
def n36_x7 := toC16 n36_d7
set_option maxHeartbeats 0 in
theorem n36_len7 : 1260 = n36_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n36_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1260) (nx := n36_x7) hs n36_cfg n36_l7 n36_len7 rfl
def n36_d8_0 := decStates xRoots6 wBank 10 48 [0x72fd2f1fc09d60bf,0x6a5f8101a97e04a5,0x24352fc351fc020,0x6042645f802ca17e,0x7c08d64bf004fe2f,0x5f8102a13e00a665,0xbf004542fc08150,0x217e030a85f8042a,0x542fc121509f0105,0xa85f8622a17e0e8,0x73447f020d12fc09,0x764f9a43f8026917,0xecbf0203b2fc080,0x61d976010765f802,0x3b2f40b0ecbd08,0x90764f8081d97e0,0x4c00ecbf1e43b2fc,0x78d61d976048765f,0x3f004602fc08180b,0x104f8c03f808301,0x7020bf004082fc01,0x40417e140105f87,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_0 : LevelN true n36_T 8 n36_d8_0 := n36_g8 (decHints n36_P 3040 [0xb6bb60b6666c66c6,0xdf66906df7b6bb6a,0x678c64a4a2b66506,0x60bbbb2628c6667,0x22826b266444647b,0x3e2722b22b2726b2,0x7f22d20df2202323,0xcfe25e81e05e21,0xe66c60b60b660b5e,0x6df0b60b6ab60b2,0xb868566606df66b,0xf60b626262620b6,0x6660b6660b0600bc,0x301b15e0df1b9d11,0x3b17e1df11011003,0x1d9f15e0df105f11,0x181f7b112c3e1616,0x4e161e161152fd3f,0x3301b14c1b8b116,0xdf7b1333df110110,0x1ab1d9f14c111f33,0x4f1121f111ab4e16,0x4c6b17b1117b6e11,0x12b6716bd9fed1ed,0x11f121515121762b,0xf21f1f9f81f7bb2f,0x1ed11d9f6abab6e1,0x614c7b7bd9f1abab,0xab170fab1171f616,0x1f2e1661ab6ab616,0x12c1ab1ab3e17b10,0xc6120f66f3f12c11,0x6145df60b2e66c64,0x6df66d06df7b60b,0xe67b64c66d9f3667,0xb611f616616180f1,0xf66111617b12f6a,0x692e6eb60c69d662,0x66282df960af5b69,0x3301b60c1bd82df,0x3f5b6336604b4b0,0x6665b5b60b6663b6,0x1df6e0df11b20069,0xf0133310fd1b11bf,0xfe1df18cf1e1ed1d,0x16e0df8000de1df1,0x1167f01551001608,0x110011160091d0f1,0xdf6626661100100,0x666bdeb66c92df29,0x5b6696752df666bc,0x72df872df66692df,0x6e82df66182df969,0xf96553e61d6290df,0xa1f164b34f4b6191,0x196160b960b66611,0x32e0301b01b02b33,0xba3333b03b05e1df,0x3420027701e3a1b1,0x2e301b1b333b13b1,0x6eb62b6661333400,0x92df5b66969666eb,0xf96672df572df667,0x6a44a092df66082d,0x6626927766bc6,0x96eb6664443fc5f6,0x2b32b33496460b69,0x3030001b002b333,0x31e1b39f3e04e33e,0x639b32e032b32b33,0x1e31e01e3033b63b,0x1e02e30be3031e1b,0x2b7372b32b7371e3,0xe31e0301b01b02b3,0x333b03b05e1df302,0x27700e2b37a1b1ba,0xb30333b63b634200,0xe033300301e301e1,0x673b663b3339b431,0xb62b62b7672b62b7,0xb65b6bb69666eb6e,0x2df966392dfbb66b,0x760e2b67a44a6608,0xf63336626080df27,0x6eb6eb6664497f87,0xb646bb2e6bc6bcbc,0xf43dfae2df07074b,0x1b01b08e2df10707,0x133df302e31e030,0xf633df00e33df7b0,0x2b37a1b1ba33733d,0x64333bb20027700e,0x1e3001e303046,0x27573372fbb1e3bb,0x282552727d04dfbb,0xfbb2202022552228,0xa3d2ff3df922404d,0xb3d7aa84881df4bb,0x42203302bb7720e2,0x23d2022cb2282466,0x1b01b00022bb211e,0x165dfbb07071e030,0xb001e3c45df10707,0x33255df900855dfb,0x2b32b7301ba1ba30,0x202333003332b707,0xbb334664333bb000,0x3e03030001b00333,0x1e303d65df2e06e3,0x31e1b1e31e1b1e0,0x7e32b3032b32b3e3,0x31e01e30009b0030,0x372f1e3bb4bb439b,0x2202022552228282,0x73c5df922806df7b,0xdf080df275755272,0x20224a4a827b21e5,0xb40f2b72b727240f,0x30bb2bb22212222,0x1e28282466422003,0xf20202b35df22555,0x2b52b7276292cc5d,0x4a8a88822b62b757,0x1e230f2022c3f64a,0x1e202b62b72b7271,0x66bb9b6303000424,0xb6666c66c622e3f,0x6df7b66bb6ab6bb6,0x767664c5df0b6690,0x6c62b62b7672b62b,0x72e68c68c8c64a4a,0x262bb62b62b72b76,0x4464bb363bb6bbbb,0xe03301b080510664,0xaf1df7cf00bbf2,0x869f10ae1df9e1df,0x12200d5f0120021e,0x5e08800aaf164f10,0x6b222826b2610001,0xe202e2722b22b272,0xdf1e2a06dfdc5df1,0x5e227f222c5df1c5,0x8e2002fe25e81e0,0x6690df656616615e,0x6892df5b6692e6eb,0x2df96472df372df6,0x6690df8192df66f7,0x662266b1f9626628,0xb6669604fc7f6000,0x2826b2696660b960,0xe2722b22b2726b22,0xf22585df02232334,0x5e81e05e21af2293,0x5000b6697e00cfe2,0x303ce0800503053,0x5a7f3e01e80bf4e,0x54f142f109b0005,0x5352020afe01e89e,0xe03301b080515332,0x8101010bbf003332,0x12205551220021e,0x1ae01e8000b1d7f1,0x6526216610009b10,0x2e6eb60b65652625,0x92df0b160b65b60b,0x60df866f72df9164,0x1226555622662861,0xb6661144f160006,0x160b696633f0b0b6,0x153df102029b10b6,0x1b0807e2df10202,0x33df003332e033,0x551220021e810101,0xaf1e01e100012205,0x20075f11e0114e09,0x5551e2001fe29b1e,0xe01e28b8e25555e2,0x3fb5f17e09e25e81,0x82a22b272222b213,0x202323222525a222,0x5134df222234df22,0xe01e5be25251e255,0x2e523e521e55e81,0xa22282a210b0b17e,0x222525722b22b272,0x2220c4df22202323,0xe01e51e2555db4df,0x5521e5de25255e81,0x16617e02e522e52,0xf102020003301b08,0x30b45df10202265d,0x202001e810101003,0x114e0520251520,0x9bbe082e01001e10,0x5e0c65df3e030300,0xe09b5e01e81e01e8,0x109b8e0500059b5a,0x8282075f1e00b10b,0x222d20df120204e2,0xe21e8e7f18811e21,0x2e25252203e25c11,0x8282111551225e01,0x293f1213e20204e2,0x225251e205e21e81,0xb6155111225e012,0x160b6ab60b2e66c6,0xc5df0b16b06df0b,0x6856526256526266,0x6b5f0b62620b60b8,0x160b5652526260b6,0x20266111610b010,0x50202505002002e2,0x25e83e51e0200255,0x20202023e500200,0xb5e54e09af1e0525,0xed1110b0b12e59b8,0x1011003301b19d1b,0xd19f1df113b198f1,0x8f4e16161680df19,0x16114bf9111a1df4,0x90df636664e161e,0x96fcfc69692e6eb6,0xdf6292df66e72df,0xb69112e6680df609,0xb66611c4f1667bf5,0x21df1b196160b960,0x8b11011003301b12,0x11155df91f45df11,0x21df1680df221df1,0xf1115b7e165b1e12,0x9d6b111913bf1126,0xb6716b680df9d19d,0xf121515121762b12,0x6f145f4bf9fcfcc4,0x1680df65b5b637f2,0x80df9d915b5b19d1,0x1136f69d169d6196,0x5b65b6165b12bf5b,0xb15b3e19192e1661,0xf6383f3661662e15,0xf41f641f41f63620,0xe9b18f6eaf2e6f6,0x382dfab1df8b1df6,0xf66b1df7b1df20f6,0x6606f6f41f641f41,0xf5b6008f6e5f0606,0xb5b1df4b1df363db,0xf41ff6f65b5b60e9,0x6f0c5b5bf6f41ff6,0x5b88f641ff6f41ff,0x65b65b65b6d4f5b6,0xa1df78f5b5bfaf5b,0xf5b28f68f6bfcbfe,0x3ed613639d615b5b,0xdf692e6eb641f636,0x2df482df660b6662,0x1f1b66e72df96659,0x3361011003301b64,0xb66f6f661198f163,0x9b9b669b1e6abf69,0x19b69b19b65b69b6,0x8bf016d2df06770,0x272b2b7a1b1ba77,0x1b033bb67b63420,0x1df6003e31e0301b,0x301b1b039b1004f,0x206e4f33341e03e3,0x2058f014e2df03b2,0x900b255220021e82,0x3301b0800097b7b,0x10059f600100331e,0xb1e0fbf4e0889b,0x9b11ed116bf0cf00,0x31b1db1b8b119d11,0xdf7b112c3101101e,0x3533df433df11f33,0x101101e31b1db1b3,0xdb9b11105f111333,0x33133311e011e311,0x5bf13]) (by decide +kernel)
def n36_d8_1 := decStates xRoots6 wBank 10 48 [0x7138082fc6a020bf,0x7e058105e80c0417,0x2fc00020bd000082,0x5f95a0413e20010,0x20bf080082ff5a02,0x417e608104f80e0,0x82fcff020bf2ac,0x68105f8140413e02,0x1d020bf054082fc2,0x120417e188105f8,0x7004bf1987f1985f,0x40097e140025f87,0xc8012fc0f0049f0,0x6260025f8460097e,0x7c4e004bf1a8012f,0x5f8160097a030025,0x4bf000012f400004,0x97e200025f88a00,0x12fc20004bf41c0,0x25f8e20097e038,0x20049f010012fca9,0xa0096e028025f82,0x25004bf0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_1 : LevelN true n36_T 8 n36_d8_1 := n36_g8 (decHints n36_P 3618 [0xba7705c015c01770,0x34255272b2b7a1b1,0x1b01b033914d3df1,0x1006d06d03e3fd30,0x2e301b1b9b1006d,0x21e0551613334001,0x5121e31b881b5512,0x3919d3df13102055,0x335cf302e30801b3,0x3800010001010130,0x31130033302e3088,0xf04df1155178f133,0x81ad0df855153f11,0x4df1e12552213d2,0xef3df911504df0,0xd1b11a6fad0df11b,0x1119d1df0133310f,0x9b11115f11100133,0x11c8f16cf1ad0df,0x8f1100100fbf0100,0xdf3ba82b2e32b36,0x515120a80e0df10e,0x34df3b2bf13cc320,0xd6e3034df3b70f13,0xe0df81e30880be3f,0xdf0e0df80e0df80,0x10101e30e0df180e,0xf12e3cc2e3100100,0xb1ba1d4fabfe8ff4,0x7f010e4df06770a1,0xb2b32b2b3770770b,0xb84df63425527702,0x3001b1b033a84df6,0xc1df305e301b1b03,0x6000fc1df049f0d,0x330304e3033100,0xf3334006cf030033,0xa1bfd1fdfda1b686,0x207031f1184df670,0xf36f18b8b1205151,0xbaf71f11c4df5d1d,0x8001b1b0333cb4df,0xd1bfd1b1b331b01b,0x30333fd11bfd61bf,0xa8f0cc1df037d1df,0x330100600ec1df0,0x100100c8f101daf0,0xcaf18b1e38b13131,0x6770a1b1ba188f66,0xb7770a0f01bf4df0,0x3967b634200272b2,0x1e0301b1b01b1b03,0x3330100060003e3,0xe1b619f333400333,0x8b31e032b32b2e31,0xe30001b003b13b13,0xe03031e1b1e31e01,0xde30309f2e03e33,0x2b33a1b1ba1e31e,0xb63b63420021e377,0x1b1b0301b1b0333,0xdf02f1df01e31e03,0x3341e03e305e3ac1,0x2201e31b881b63b3,0x2055512220551551,0x3115df1215df1312,0x2e301e38801b803,0x9f100d8f03f1df03,0x33310003339b1006,0x3b22020021e8faf1,0x5222023f01925df0,0x901f225df900b25,0xaf0030308801b800,0x103c1df003335e0d,0xb3e096f010006000,0x1e8ea1dff8f0000,0xb005050002e1df2e,0x88e083e03b13b108,0x1cf3e030307fe01e,0x22050120021e89e0,0x3b13b10167f010,0x334e030308801b80,0x1330300010100,0x13b818f100010001,0x551d5f01013b08,0xb11b003b13b11120,0x30373f10111acac1,0x31a7f10101e10031,0x11c1df11e1df13,0x1beaf11001133130,0x9d1101101e31b1db,0x11318b11ed119b11,0x5df911955df455df,0x1db3111bdb1b3315,0x133311e010104e31,0x31339b1119f1df11,0xba0df3b128f13331,0xe13b13b13bba0df1,0x3b19bee1df18b8b2,0xca0df3bf3f1aa5df,0x11ca0dfba0df3b3b,0xdf9b113b3b1ba0df,0xbca0dfdf1df9bba0,0xdfba0dfca0df9b19,0x11caf86fba0dfca0,0xb3b0113b3b1f4f3b,0xf3b19f166f9b03b9,0x1f8f101102e13be4,0x3b13b131131110cf,0xac3b4e0df41f9b9b,0x9f2e3b93baaf2e3b,0xb52fd3f13b4bf91f,0xf3bac3b1bac1b3b3,0x10103b3b30303bba,0xe3b11313154f3b11,0x3b1333b39b13b111,0xb90f6b1df67b1df6,0xbd0f3b64f2e3bac3,0xb11a1df48f18d0e3,0xb3b3b45f0e3b81f7,0x5d1df3bacac1b3b1,0x1010113b3b30303b,0x11e3b31311142f3b,0xbab1df68b1df63b1,0xdd0df81333b39b13,0x7b1e12552217b281,0xf11cb5df911c06df,0xe5df115515519b,0xdd0dfdd0df1b11b0,0x3130376f10111,0x1313100111096f,0xbf1119b11cbf1001,0x122162819d0df81e,0x5df111a35df21555,0x35515532200091ec,0xd0df1b1fd11b1631,0x3cf1000110d1df19,0x1001e10101131303,0x129f61313138cf11,0x6c90df60002c1df1,0xb6935df60b2e66c,0x5df0b66d06df7b66,0x3ed613639d6166db,0x6c90df1b61b9b636,0x101069b303066e8f,0x63137e1df616ab66,0xb1b41f66111619b3,0xdf1e31e51e31bdbd,0xa02df85fb02df402,0xb1bdb1b1e31e51e3,0xb1b1e35e55e33e5d,0x2b3736b1bdb6db16,0x2df65e35e5732b3,0xb5df124f6fc5df16,0xb1b1e31e51e35559,0x1b1bdb61b1b0b1bd,0x19e3de5de33e5db1,0x1702df6c02df69cf,0x776a44aec66802df,0x26730df272b2b62b,0xdc2dfcc2df633366,0xb69666eb6eb66644,0x6eb1e65b6bb65b6b,0x46bb669666bc6eb6,0x60df85e2df9947b6,0x992552297b289b,0xb9990e2dffd2df90,0x5b5b6ebb60df9eb0,0x60b9995b5b79f996,0x90bb60df9b60df96,0xb9996bf0b012df4e,0xdfbe2df912df89f0,0x3301bc2fc2f1bb53,0x199f333ecf101100,0xc2feb7b7b11f23df,0x9979f65b5b6ebc2f,0xb0b7b5b5b99462df,0xc2fc2f0b20f67b69,0x12df25f99acf92f,0x612df0bb6f95b5b9,0x2df0b17b7b10b5bf,0x9d00df9293df9ba2,0xdf2e9bb97b9e00df,0xdf322df9622df522,0xdf9b0b8b8b9422,0xb7b0be00df9b0bd,0xb9b9b0b0b990b7b,0x110df9b0b962df9b,0xdfd00df7b7be00df,0xfe00dfd00df99e00,0xb9d00dfe00dfd00d,0x99f12dfe12df97b7,0xbccf7bdcfd12df7b,0xc12df9fcf97b7b97,0x7b7b9989f991bf99,0x1df666a3df667769,0x272b2b7a44a776ff,0x3df5b63336624b4b,0x9666eb6eb66644b9,0x6582df65b6362df6,0xeb9b666b82df6669,0x5b665b6665b6eb66,0x1132df3364ccf646,0x335bef1df166b3df,0x255223321b0c0c1b,0xa3df1c22df3335b1,0xeb5b0cebab63f11a,0xf0e5b2af5b65b5b6,0x82df65b5b95b682d,0xb38f0c0c9b0b5b6c,0x5b5b33f4cf5b90e5,0x5b93361c12df63f1,0x90c1b335b9d5b69b,0x5b5b04b4b003301b,0x93b3bfb3df5b9333,0x65b5b6eb5b0cebab,0x65b5b90e5b95b95b,0xc90c9b0b5b6d82df,0x93b5b5b91e5b90b0,0x765c665c667763b9,0x1255272b2b7a44a7,0x666443d3df163336,0x65b65b6bd66eb6eb,0x66eb2e69696862df,0x9556496460b9996,0xb9b70df1b5590060,0x1933391255223321,0x70dfeb0b9118d3df,0xdf695bbc5b96eb9b,0x662e92af95b5b352,0xd70df990bb70df0b,0xf0b995b95b9d70df,0x2269b99556199178,0x293d289760df8559,0xf091cf3df2955592,0xb911df3df190604d,0x99d92df760df9eb0,0x9f695bbc5b96bdeb,0x1e9262df5b5b999a,0x60df9b0b96e82df6,0xb3e9432df9bb0b7,0x9bcbc2b5b199168f,0xdf280dfa92b5bbc,0x29ab50df280df928,0x32df5b2bf9295959,0x832df732df35b33a,0xbeccc9d24dfc24df,0xbc5bbc5b8c932df0,0xc5b95bbc2e5bbd0e,0x80df99b50df0b5bb,0x9280df5b5bb50df2,0xdf0b9b50df280df,0xdf0bb50df280df28,0x90b2e95b5b74f280,0xb8f0b5bacf5b990b,0xf0bcc95bd4fabf5b,0x44accd12df0b932d,0xd1f661e4df66776a,0x2b2b62b2b6776776,0x4df6333662552776,0xebeb66644784df68,0x65b666eb66ebeb66,0x2dfe6f66a92df5b6,0x2df66696782df6f3,0x6bcbc66969b666f8,0xbbb1e696bc6bc6bc,0xda64e12df64694fb,0x84df676aebbd6bdb,0x6295659267662f62,0xd4df3c6f942df36f,0xdfca4df06f84f367,0xb6ddc9f68b8b9da4,0xbbdebbdeb9eb6ebe,0x6bd6eb9ebbdebbde,0xdfa42df60ebcbd0b,0xf6d32dfc32df6052,0x2df66d6f6696b42d,0x542df9938f956f04,0xcf99660b432df999,0xb88f6682f0b992f2,0xbf12df0bc9f68b90,0x76336336776a44a8,0x33361211272b2b77,0xebeb66644fe4df16,0x65b65b65b666eb66,0xb665b65b2e65b65b,0x6776a44a4dcf6465,0x2b677762b2b62b2b,0xf63336626927760e,0xeb666449f4df8f4d,0x65b6969666eb66eb,0x92df6665b6b32df,0x6460b6696969b666,0x6667762b66a44a49,0x60006626105df2bc,0xb66644305df205df,0xb69666eb66eb6ebe,0xc2e6965b6bb65b6b,0xf1b4bb646bb6696b,0xdf22623321b2af2a,0xa5f4b6715df4b162,0x52df1255222952df,0x1f05df1b52df333d,0xeb2afeb530dff7f1,0x4f56f5b65b60e2af,0x79f882df9995b5b7,0xb9f95b5b90b660b9,0x70df81fcff7f1faf,0x5655922629bb2891,0x99229555922295,0xb999125df025df90,0x170df9eb170dfeb0,0xbb5b65b60b170df9,0xb92df5b3e9542df9,0xf61e9f5f232df95b,0x25f2e99b0b96192d,0x81bf0b999ea1df0b,0x6599295c289190df,0xdf90009991f96922,0x9eb0b999735df635,0xb60b190df190dfeb,0xb5b952df66995b65,0xf0b66999660b2e95,0x1d9390df90b99908,0x1f96105df9980df9,0x45df4b912999556b,0xb0b911345df194b4,0xb390df390dfeb9e,0xc95b65b152df9699,0x5b5b062df669966b,0x991e5f0b9660b2e9,0x3301b9f50df1b1,0xb193363399d16011,0x911f45df19333918,0x50df9ebf50dfeb0b,0x2f4e95b65b6990bf,0xb96292df6995b5bc,0x9128f0b5b995b9b0,0xb650df650df0b19,0xb5b00b750df650df,0xdf0b00e0b00b0bb5,0x33d62df5b0b9bb72,0xb0bc62dfb62df35b,0x50df5b5b750df8b8,0xb650df0b0b750df6,0xb0b750df650df9b0,0xdf0b0c5b5b750df9,0x82f94f0b750df650,0xb9b5b0bb8f5b0b5b,0xb5bbb5b0b2e5b9bb,0x5bb9f0b9b0b9b0b0,0xb0b41f9b9b2e0b5b,0x5b0b0b9b0ba82df0,0xd5b612dfb6fe62df,0xdf5b5bc5f2dfcfc2,0xb5b635df11c7f205,0xdf5b072dfc4f1635,0xf62df1103f5b6b75,0xc2dfcebfceba75df,0x6732df84f0efc2df,0x952df3c63c65b65b,0x2df9b52df9032df9,0x62df9c2f5b9669c2,0x95b20f602f69b0bb,0xbb62df999f172df,0xb1df64b1df6c62df,0x61322dff62df10b5,0x3f62d2dfc6fcfc2d,0x4f6305df63c63c64,0x35df9a1f6345df90,0x93b75df0af072df7,0x6385df272df62c2c,0xdfc2dfc992d63c3c,0xb6fc60b92dfc9fc2,0x832df3c6906f6fc0,0xdf1e6963c63c63c6,0x660b2e9f22df9852,0x2df0b999f172df99,0x2df62c90bf0f66c6,0xc0c1b2c422df0b27,0x5b604b4b003301b0,0x5df5b072df3367bf,0x72df3b3bfc5bfcb7,0xeb0c5b5b880dfabc,0x65b942df0e0ceb5b,0xd52df5b65b65b65b,0x695b5be52df95b5b,0x2df0b5b5becf5b96,0x2f5b95bdbf65b6d6,0x83f65b69b0b5b5bc,0x3b522dfc72df3b5b]) (by decide +kernel)
def n36_d8_2 := decStates xRoots6 wBank 10 48 [0x7074012fc6b004bf,0x7e188025f83c0097,0x27c09004bf174012,0x23f84a0096e04802,0x74bf0847f0845f29,0x1f97e016b65f804c,0x3f2fc0f0fcbf008,0x207e5f8f41f97e03,0xa0fcbf0483f2fc0,0x621f97e0e87e5f8,0x12fca71f4090fcbf,0x41417e808fe0120,0x3c282fc020a0af0,0x2058505e80c14176,0x7c070a0bb000282f,0x5f8081415e020505,0xbf028282fc120a0,0x417e408505feb814,0x267cbf6787f0242,0x980116e078045f8,0x71a8022fc96008b7,0x270045b89c0117]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_2 : LevelN true n36_T 8 n36_d8_2 := n36_g8 (decHints n36_P 3071 [0x1255223321b90c1b,0xf5b6d75df193335b,0xdf5b9556555b602d,0x5bbd5bebab9118a5,0x5b90b0c16f5b0ceb,0xb5b65b452df5b60e,0x5b0b95b90e5b9bc5,0xb5bd72df90e5b90e,0x5b69b0b5b5bbcf95,0xdf819915b702df6,0x912552297b289e6,0x911e75df190e06df,0xdfeb9eb0b9fd5df9,0xdf96990be60dfe60,0xdf3e9bc95b65b552,0x199cbf0b5b95ba62,0x1b0c0c1b9660b199,0x335b5b04b4b00330,0xb3bf75df5b172df3,0xb7b9e5df5b982df3,0xf0e0ceb5beb0c0ca,0x2df95b5b65b65b2c,0xb2e5b95b95b5b56,0x3b5bc2f5b5be62df,0x65b69b0b5b3b7b7b,0x66286260df85b83f,0x61835df26555622,0x611185df160f06df,0x617f665565562266,0xf6260df66bd6eb0b,0xe6652df1e696242d,0x60b6966694cf9bc1,0xf6919615b66772df,0xb66722df6966182d,0x4b4b003301b60c1,0x6611285df1633361,0x6e1f163363369d16,0xdf1e65b60c66eb9b,0x6165b6665b966762,0x22df66282df1919b,0xdf641f66922df18,0xb660b60b2e66c611,0x5dfa75df66016dfa,0x6eb0b660b8b0b638,0xb9660b5e60b60b6,0x95b660b0b660b966,0xdf68b60b9b60b9b6,0x2df69692e64c6110,0x2dff62df6992dfc7,0xb66b8cbc69b9b927,0xf4c110df994c67b7,0x7b7b9110df4c110d,0x10df0b6110df60b9,0xb6932df7b69c9f61,0x9f7f1e6967b67b67,0x7b7b99660b2e963f,0xb0b20f66a72df0b9,0xf60af0af1b69b9b0,0x63636061b880df0a,0xf0934f6445df9060,0x8d9fcb75dffc072d,0x5b6016df992df68d,0xdf0af99880df65b,0x80df0af90c5b5b88,0xf60af0b60af60b98,0x65b6a32df5b65bc6,0xf52df1e65b65b65b,0xf5b99660b2e95b5b,0x2df66d62df0b5bec,0xf0b992df68d95be0,0x6e41df16b68d622d,0x2b62b1766b1e41df,0xdf131319bf15e571,0xc126d20df1bc6675,0x6f41dff41df6555e,0xb1e41dfe41df11e5,0xf610be41dfe41df0,0xf13e5e41df16e41d,0x10b6f41df616f41d,0x10b1ca2df1be5166,0x2df611ebf11ba2df,0xbdbdb1baa2df16da,0xe3013f4b2df01e31,0x2f7b2df83f5b2df2,0xe301b801e36b2dff,0x32b2df3db1bdb1b1,0xe3fa2df08b2df0de,0x6b1bdb6db3b6b1b1,0x653b20732b32b373,0x9f3bbc638d6e3205,0x1b804e3ec3bed6f,0x61b1bdb1bdb1b1e3,0x3b2df3db3b1b1bdb,0xb2df09b2df006fe3,0x2df3b00ab2df6000,0xb4e35b2df8d3e31b,0x83f6bb2df66b2df3,0xb14c1b200ea2df3b,0x1e1e13df01333101,0x814c81e1000d23df,0xcb2df015510017b0,0x3119001005e10011,0xf32e0301b01b02b3,0x1b1ba1010333c23d,0x4333120027701e3a,0x7313331000330411,0x2b32b7372b32b73,0xf302e31e0301b01b,0xba10a33df033c23d,0x27700e2b37a1b1,0x30300346643337b2,0x73bb3337b000301e,0x42b42b7472b42b74,0x443b4143b4bb414e,0x7a44a8b444b73df4,0x24730df27740e2b4,0x47b2e464bc2df334,0x25cbb247b1e40b44,0x20225525cb1e2828,0x2df4bba12bb23d20,0x7720e2b3d7aa84fc,0x228466422033027b,0x7227b223d92e2cb2,0x2552727714df4275,0x3b20202255222424,0x44a8b422514df422,0x330247720e2b47a,0x92e2442422bb47b4,0xe0301b01b0224224,0xba1ba0310bb06e31,0x201e302b72b7301,0xb3346643337b0002,0x7071e0301b01b037,0xe38b40707195df40,0x38b400075df4003,0x2b32b7300e1ba1ba,0xdf402003e302b707,0xb47b434000202ec2,0x4e4bb43433bb333b,0x3b4bc44143b4bb41,0xe4a4a0d2df44a3e4,0x442b7472b42b7ec1,0xdf3442730df24494,0x447b4464e4f439c2,0x5df225551e282824,0xb52b7277b2020213,0x7e5df22b7b2b7572,0xb72792e24a4a2812,0x27b1e27b2b7b2b72,0x828246642230307b,0x2230f20202255222,0x527279b122406df6,0xa88287d5df627575,0x692e2ac2df64a4a8,0x1e202b62b72b7272,0x6227b66bb3030424,0xab6bb60b6666c66c,0x66506df666ab6bb6,0x2b7672b62b7679b6,0x6668c64a4a66c2b6,0x22b62b72b767660b,0x444647b363bbbb26,0xdea9e7a16df6e766,0x3d2df25d2df20202,0xd2df04d2df8b29b2,0xb8b066f9b09b8b02,0x3301b0805108b9b9,0x143df7b0b23df2e0,0x2df0120021e81010,0x3e01e1000122007d,0x6b222826b2010001,0x2202e2722b22b272,0x8b222de5df22255f,0xe00efe25e81e05e2,0x32535202179f7b15,0x32e03301b0805153,0x33df010b23df0033,0x5557b220021e810b,0x7b1e2df0b0009220,0xd2df907bae01e80b,0x1012df7b100b0009,0x303be0503053500,0x505bd2df3e01e83e,0x89e01e109d2df000,0x21e0ad2df07fe01e,0x4fb54520b250b524,0x3b10b0b43b3b4fb4,0xbc73df0b941113b,0x20b7b280b4c88b49,0xdf000b220b5550b2,0xb110e0b990b0bed2,0x2df589f0b90b9110,0x2cb28282914df5dd,0x592925550202cb22,0x800828821e5200fe,0x20b8341df8987b8,0xb090b27b2927b202,0x20b90b90fbf00b07,0x22282a22b272222b,0x255502323222525a,0x51e2cc222734df22,0xe55e81e01e5be252,0xa20b90b97e06e522,0x722b22b272a22282,0x2323222541df525,0x8b222ec4df222555,0x25255e81e01e51e2,0x90b97e06e522e5de,0x5551e26b5557e20b,0x5504fe25e81e09e2,0x800b90b97e01e25,0x30b65df91e03301b,0x202005e810901003,0x9000992e052522e0,0x109d2df90000b90b,0x300e45dfae0190b,0xfe01e81e01e8ae03,0x109d2df6e0500502,0x20003301b042e01e,0xb40202295df0b020,0x175df0b001003308,0x5c0b02003e88b400,0x520250b52000202,0x90b0b900b000b00,0xb00b00ad2df0b2e,0x9943b3b4fb44fb0b,0x411fd5df9913b3b1,0x2e2df9eb0df840b9,0x7b2990beb0df9898,0x99119525292925c9,0x990cf0b110cd2df0,0x4e28242990b90b9,0x222922217f921202,0x25296e25c91e23e8,0x82229959595e0225,0x9293e2920204e282,0x52522298e23e88b,0x7b0b6c225959995e,0xab7b0b0b6abab66c,0xb96606df691e0bab,0xb526256520b29b0,0x7b20e0b87b80b7b5,0xb50b52520b22e0b2,0xe0b90b907b00b7b0,0x7226b222826b2990,0x33e2722b2b222b27,0x2293f25252220232,0x5e81e05e28b25252,0xe23e2df5e2002fe2,0xbed11190b17e08b2,0x3df01333101b14c1,0x3df011743df110c1,0x43df7b1923df1152,0x4e1413b4fb441112,0xe18b4116e2df113b,0x13138b417b1110b6,0x413b4fb441343ed1,0x411d73df1143b4e1,0x11003301b14c1b8b,0x7b1923df11333110,0xb1e10b4e13b3b1e1,0x1b0d3df35f2df317,0x33309901e31b7b4c,0x7c7e30b7b0f2df0b,0x1e32c2e3501df2e3,0xdb1b91b7b1b01b80,0x909e3fe2df30b1b,0xf2df30b90b990909,0x1101e31b1db1b36,0x7c7e312c12c11333,0x1e32c33a23df5e3,0x2c1b0b1bdb1b01b8,0x1009e34f2df311b,0x177010b0b1101010,0xa1b1ba7705c015c0,0x312205551272b2b7,0xf301b01b0411433,0x6d6d006d7b003e30,0x333112e01e301010,0x81b551221e055131,0x31020555121e31b8,0xf302e30801b1e133,0x100013033a13d,0x2e302e3083380101,0xf2df0131312e3100,0x1df87c120311df09,0x17c12001e308141,0x8081e133327f2df,0x7c13337c037c30,0x2c0107c1823df001,0x98411df808800330,0x7c3037c018411df8,0x1010010030303030,0x190b110]) (by decide +kernel)
def n36_d8_3 := decStates xRoots6 wBank 10 48 [0x51e8022fc06008bf,0x7a000045f8160117,0x2fc40008bf000022,0x45f95a0117e93804,0x8af01c022fc2000,0x117e338045f80e0,0x22fc7e008bf304,0x10045f8080116e02,0xa008bf048022dc1,0x3a0117ec98045f8,0x70c4022fc53008bf,0x7e358045b8120117,0x2fc691bc691fc5c1,0x65f8460797e1901e,0x3cbf1a80f2fc4c03,0x797a0301e5f89c0,0xf2f40003cbf02c,0x1e5f88a0797e00,0x703cbf0800f2fc4,0xd60797e0201e5f8,0x70780f2fc1d03cbf,0xc1917e698fe3f8f,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_3 : LevelN true n36_T 8 n36_d8_3 := n36_g8 (decHints n36_P 3337 [0x213d281111df8000,0xdf11b1e100112552,0xf1b11a43df111,0x7c1e1813df013331,0xaf2df1e100013313,0x17b0101e1bf2df1,0x11a14df115511190,0x13b284485518d2df,0xf1b4114001125522,0xdf01333101b1801d,0xb11133137c1e1613,0x3df323df11043df7,0x10002e1801df0042,0x2b2e32b311900110,0x1df1511df511dfa8,0x2df320515120a851,0xf1834df1cc11e3ff,0x80be300f3e3cc170,0xf8511df87b81e308,0x1007c2e318511d,0xdf3e3ff2df310101,0x1ba1acf7b11e3003,0xe4df0913df770a1b,0xb37707703c2df016,0x3df27702b2b32b2,0x4333903df220555b,0xe30033001b1b0466,0x3df07b0303df305,0x4e303310c33df05,0xaf2df2e033030303,0x1b3a03df333903df,0x70a1b00f100f00fa,0x2c2df1384df803df,0xf05155513df12070,0xf03df1b94df2e03d,0x1fc4df18b133310f,0x1b8001b1b08b171f,0xf1b00f1b1b331b0,0xdf3033311b00f1b0,0x113df0203df03413,0x3010213df0403df0,0x3dfc03df007c037c,0x11010bf2df1001d0,0xdf1fe2df1e3f03df,0x13df14f2df313013,0xb7333a1b1ba192f3,0x46643339200272b2,0xb03e31e03001b1b0,0x3390003303330107,0x702b33a1b1ba30b3,0x6643337b20021e37,0xe31e0300301b1b04,0x30301e30107b05,0xb1ba3b13df3337b0,0xdf01705df01770a1,0x200272b2b7770eb2,0x3001b1b041143331,0x3103df07b01e31e0,0x11e3100033033303,0x2201e31b881b332c,0x2055512220551551,0x1e301b801e133312,0x43df7b007c303330,0x10ef2dfdf2df001,0x1e83133310003331,0x2545df0623df2002,0x1f325df0b0009255,0x30301e801b800b0,0xdf003337e0c03df0,0x10d33df0109f2,0xb000023df92e07b,0xe01e8125f223df10,0xdf00505000723df2,0x4e01e8de01e10023,0xe0303301fe0d03df,0x20021e81e0123dfe,0x1cb2df010220501,0x30300801b801e100,0xf003333e0e03df00,0x1010133030009f2d,0x101000107f2df1e0,0x2202002844801000,0x20db2df01645df01,0xb804114000125522,0xdf003333e0303001,0xe010cf2df07b08f2,0xdf8002c11e010012,0xd2df01016d081e11,0xf2e1001120005517,0x1df1b100f11be11d,0xdf1b03df603df1e1,0x1303713df1011513,0xbd2df7b0107c3e13,0x3130007c113331e1,0x1b1db1b119003e13,0xb1b1e133301101e3,0x10106e31133111bd,0x13e31e1333001331,0xe17b3314c14c1313,0x334c1e13336b3331,0xf1501df114c501df,0xdf197b7b914c501d,0xf03df903df14c501,0xb393bb31ff2df313,0x97c117c113bb3137,0x32e19d2df91023df,0xb190b12c1112c133,0x8b4101101e31b441,0x33318b41ed11fc11,0xb1b8b411275df114,0x13e311db133111bd,0x843df1104e3de2df,0x11e013311ee2df10,0xf2df11243df7b113,0x33314e31332f2df1,0xbe0df1ae0df1b6f1,0xf23df3e1b13df331,0xf113332c12c1fc2c,0xe0df2c12c12ce23d,0xf11be0dfae0df33b,0xf0b1be0df2c1ae0d,0xdf2c10bbe0dfae0d,0xa03df2c1be0dfae0,0xc31003df313013df,0x32c13bb30b32cbb2,0x43df2c7c11372fbb,0xb1123df0b7c12c19,0x175f112c11ad2df0,0xf2df2c0b12c0b2c1,0x612df0b0b2c13333,0xdf5e1413b4fb4411,0xf3f1118b413b19e5,0x1bb43df1ea0df1b4,0x130111ea0df100f1,0x113b3b32d2df103,0x9111313132c2e101,0xe17b11c2f1112c11,0x13b4e1413b4fb441,0x1b14f1118b41e1f1,0x111d11df11bd11df,0x10b1e10101e13030,0x31112c11313132c1,0xb2814c81117b3c2f,0x1f25df2155512217,0x1313551553220001,0x3df10114c1b11b1e,0x1e107b01131303d1,0x131313d23df11900,0x611df1e1f2e10001,0xe2df115b4e1615b1,0xb1e1f8b11121f116,0x1e130301111be1f1,0x3df110f2df1e1010,0xb31313f23df1e1e2,0xb01df8113c2f3117,0xf21555122130f281,0x9e2df3e10011035d,0x1df5d5df11551551,0x1df1b100f11b1b0,0xf13df1011703df1b,0x1000117c1131303,0x13233df1e19001e1,0x11933df1833df313,0x7b4c6c00ce2df17b,0xdf0b0b7b6abab66c,0x67b0babab0b0be25,0xb0b19b0b7b6706df,0x7b1b30b3ed613638,0xb30307b313df4c1b,0xb10107b223df0b0,0x333df0b10e0babab,0x2f1117b17b30b313,0x1203e31b1db1b7bc,0x31e11e3543df3201,0x1bdb1b3e301b801e,0x1fe37c311bdb1b9,0xaf07c1010010037c,0xe3443df343df3319,0x190b12e3643df2c4,0x4b0df14b0df3b6b1,0x73b2b12b3b716b3b,0x9d18b8b121515121,0x1318b145f3b3133b,0xdf3b3b5b0df8b13,0xb14b0df115b0df4b,0xdf4b0df5b0df13b3,0x4b0df9b14b0df5b0,0x3df553df9b15b0df,0x3b3b1453df3b1165,0x13b9c2df3b753df1,0xdf11a53df1113b3b,0xe1cd2df1853df353,0x253df3b13b953df3,0x1b19b9b18b1118b1,0x3736b1bdb7bdb96b,0x5555e35e5732b32b,0x924f0bee5df98b0b,0xb1b1b1e31e51e38b,0x1bdb1bdb91b1bdb7,0xf99e3de5de33e50b,0xbbcf9363df0b063d,0xe31bdbdb1bf53df0,0x63dfe53df1e31e51,0x31e51e3163df95f2,0x5e33e5db1bdb1b1e,0x8a3df447741e35e5,0xe2b47a44a7748b44,0x643b334244b27740,0xb443b4773df416e4,0x4973df0b44e73df7,0x44ccf1e414443b4e,0x3318b14bb3df1133,0x5551223321b1ac1b,0x44fb11ab11331221,0x413b13b1e143b141,0x3b3b1c12df7e1411,0x3301b3bac1b2d3df,0xb3b3b333b04b4b00,0x3b3b4fb44fb3b3ba,0x3b4113b3b0b113b4,0xb0b13b1113b0b43b,0xb445c447743b93b3,0x4272b2b7a44a7748,0xb5e4641334224555,0x4e40b40b41414148,0x4001554494410b1,0x321b1230df1b5510,0x1110b11331255223,0x3df4110d3b14fb44,0x1141140b10b2e147,0x1191110b2e1330df,0xd281920df8d14df1,0xe10b110012552213,0x1465ffb14383df41,0xb4e1373df4110d3b,0xb11663df1bb41140,0x2b1191e10b1110bb,0xfcca12b3b0d10d3b,0x515121acccc1b30d,0xbb24df13131cc121,0x3b0d3beccc18ccc0,0x7b3b13b3b18b0e0d,0xdf0d13b0d3b10b3b,0x13b3b1b30df11d30,0x2e1cccc10b7b7b0b,0x2e13b13b3e10b10b,0xaccd12df0bcc0bcc,0xb447e4df44774a44,0xb2b42b2b47747748,0xf334224555427742,0xf3b443bae464584d,0x7b44963df144183d,0xe4b63df0b44f73df,0xd4140d40d0d4412,0x12df44bbbb1e40b4,0x474a48b465f4a44e,0x58b124748b4484df,0x18b4a94df28b1545,0x4dd8b0b5a4df1343,0xfb41414fb1e48b8b,0xdf40e0d2e4fb4fb4,0x4863df14273dfe63,0x3df0b4173dff63df,0x1d63df0b1e11e4a6,0x3df14114663df10b,0x8b0b8b441140b107,0x774a44a8bf12df0b,0x272b2b7774334334,0x41416e4641334241,0x1e41412e43b43b41,0xb2b78c44a44a4dcf,0x647f4df334249272,0x43b4143b40b416e4,0xdf1b491e40b40b2e,0x4b122423321b1430,0x5522218b4b4c15df,0xb4111530df113312,0x83df7b6e143b44f,0x3e14114763df0b11,0xbb280be20df81fcf,0x2552845df0b0b20b,0xb990b0bf15df000b,0xf0bbb3b43b44fb4f,0x3df3b0b11e0bd63d,0xb411563df10b3b28,0x90b91110b0b140b0,0x1b1720df1b1bf0b,0x31495df110110033,0xb4114fb41110b113,0x41143b6e13b3b143,0x21b1ac1b191e10b1,0x4133102155512233,0x5a5df115545518b1,0xf141465f1fb11ab1,0x573df1413b11c63d,0xb113b7e10d13b41,0x11f53df0b11a73df,0x19114802df1118b4,0x155512217b2814c8,0x2240b11001825df2,0xb11d20df11554551,0x73df140b7b11414f,0xb7e10b10d13b416,0xa2df1118b4119111,0xb003301b3b4c1b4a,0xf3b3b3333b3b04b4,0x33b8b3b4ab3b065d,0xb3b3bf9f3b3b3343,0x43b43b073df4fb4f,0x3b1873df110b3b3b,0xb3b3b112e3b10b11,0xa2df0e3b8b43b3b7,0xdf7b931df96b7b4e,0x2b7b2b977b6b9931,0x7b399e2df7b5e579,0xf90d0b555d55df93,0xdf7b7b4cec920b17,0xf4c931df4c1e5931,0x31df0b97b7b9931d,0xf7bc83df3e50b4c9,0x7b0b97b7b97bb83d,0x7bd83df9be50be3f,0xfe83df0b9ce2df7b,0xf9f83df0b90b2c1d,0xb1db4c6b1b0b722d,0x732b32b3736b1bd,0x1f10d18e32051512,0x301b801e3ec1ed1e,0x1bdb1b4c1b7b1b1e,0x10004fe3093df31,0xb11e32c4e3101010,0x922df822df193df7,0x2727f14df4b27571,0xf202255222828255,0xba12304df292104d,0x2b4b7aa84f93df44,0x6422033024b7720e,0x23d02e2cb222844b,0x224b2]) (by decide +kernel)
def n36_d8_4 := decStates xRoots6 wBank 10 48 [0x7028322fc7a0c8bf,0x7e188645f83a1917,0x574bf2e07d024322,0x41197e000465e809,0x44232ec0908cbf02,0x6b17e308f6308fe1,0x406130bf3587f010,0x78002617a3d0985f,0x3f0744c2fc0a130b,0xfe048985f862261,0x258bd018962fc50,0x12c917e0e92c5f80,0x1c6a2ec04658bf0,0x6090d45f8083517e,0x7c091a8bf0286a2f,0x5f8082717e023525,0xbf0284e2fc12138,0x8fe0f09c5b81227,0x770d07f01c342dda,0xc5c800031761a0,0x18bf114062fc00,0x5680c5f88]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_4 : LevelN true n36_T 8 n36_d8_4 := n36_g8 (decHints n36_P 3276 [0x552727024df42757,0x4df2022552224242,0x2b47a44a42429241,0x93df40330247720e,0x2e2442422a93df4e,0x15df414e42242240,0x471d5df447473b4d,0xb5dfba5df448b447,0xa5df444995df9446,0xa3df44a448b444e,0x42b714443b1e4a4a,0x34424b2442b7472b,0x4c93df44643b433b,0xb202255222828244,0xf4b2757552727927,0x4a28128e5df2a95d,0x4b2b72b72702e24a,0x304b24b1e240f2b,0x52228282464b4223,0x1262922d5df20225,0x95df4b2757552727,0x3df4b4a4a8a8828b,0x2b72b7272602e299,0xf30304241e202b4b,0x622b83df4b4bd93d,0xe15df60b6666c66c,0x67671e60b67b6ab6,0xc95df66767006df6,0x6ab666ab64a4a66c,0x3ab4b24b22b72b76,0xe76644464c93df36,0x332dea9e7916df6,0x29b23a3df25a3df2,0x8b3de2df34a3df8b,0x1b08b9b9b8b39b3,0xb05e32b331e0301b,0x707301ba1ba0310b,0x3bb00020203303e3,0x1b3a33bb33466433,0x35732b32b373a333,0xdf3332c4df3331e5,0x8b3330d4df3330b4,0x5355e1b1e31e51e2,0x25e523e5356e22e3,0xfb138f9a3df15e35,0x113431e143b14144,0xb13b8b413133d5df,0xb8b411fa5df11413,0xc11b11bda3df1ac1,0x21e132123132111a,0x1113131115212515,0xf6c111ba3df115b,0xdfab6abab66cabe,0x66ab0bab7b0eab53,0x363106df613ab30b,0xf1be0f1b895df0b1,0xbab3232ab9a3dfe0,0x252b5fca3dfab0ba,0x1163f1ba3df31315,0x5551e2828263f5b1,0x5dc58b121dc21212,0xa2f8a2f880082882,0x23e5a2f18a2fac8,0x3e5123b23b23b202,0xf11e5dc501010101,0x6b2522e514cfca3d,0x222b277226b22282,0x22025253e2722b2b,0x32595df2224d5df2,0xe0228284e2325252,0xf4e21b3df2225e81,0xf22202220ce20b3d,0xb222fa3df2225b3d,0x210b0b15e08b2229,0x593df22893df2828,0xb3df24b3df202022,0x8800828828b29b23,0xb89b8ef0df8ef0df,0xb29b25c25c202028,0x8b0ee2df02b3df8,0x1b0808b9b9b8b09b,0x13300330511e0330,0x202001e810103000,0x13e07b3df1002020,0x6b201001e1000101,0x22b22b2726b22282,0x2525232025253e27,0xe28b222fe5df2223,0x2e2005fe25e81e05,0x2229b3df228b3df,0x47f4b0553190b15e,0x220028080550323,0xb01000bf3df20555,0xb880c3df84b1b100,0x4b0003334b01b1,0x4b00eb3df04b3330,0xcb3df00883b4b0b,0x4b05531192e04b00,0x28040550303824df,0x403b010002552200,0xb0003334b01b881b,0x880094b94b033004,0x331b3a392e04b000,0x53533373330373a3,0x1d4df33310f2e323,0x35e1b1e35e08b333,0xcb3df2e01e36e05e,0xb91e3fe2df3e31e0,0x43b3b4fb44fb0b90,0x3b3b3433b3b9113b,0xb4118b43b33b345f,0xb8b43b3b0b5df3b3,0x1b3b1b1c3df3bac1,0xb033b303b93bac3b,0x3b33b114b04b0303,0x913b13253df3b3b3,0xe3b93b3b5b0e3b,0x100025522002808,0x1b88100b0b65df4b,0x34b3032e081b8,0x100303090004b04b,0x280804b0b4b3b1,0x3031060100025522,0x88395df4b0553550,0xdb3df4b81b81b81b,0xb04b2e034b3032e0,0x94b4b9303090004,0x6abab66cabe0f6c0,0xab0b0eab0bab0bab,0xe0f495df0bab0b66,0xab0b0b1be0f1b0b,0xb0b0eab4b04b0303,0x95b0e3b93b93ab3a,0xdf93f0df3f0df6b9,0x2b5b796b4f0df3f0,0x9295959297bb2b5b,0x3df35b3ac3df5b9d,0x8b8b9fcfc9c3df8c,0xdf30bbc98c0b35b,0x4f0df3f0df5b5b4f,0x5b5b4f0df3f0df99,0xdf3f0df3f0df90c,0xf0df9b0b3f0df94f,0xf4c3df9b0b4f0df3,0x5b3c3df5b95b5c3d,0xbbb5b0b5bbb5b91e,0x90b2e95b5b6c3df5,0xac3df5b7c3df990b,0xb3f2df2f2df1f2df,0xb90b8b95b9b5b0b5,0x3724df4b05538b0,0x2552200280805503,0xdf44b1b10900b000,0x3334b01b1b84ec3,0x3df04b3330004b00,0xcc3df0044b1400dc,0x3a3100010004b000,0x3373330373a3331b,0x333c4df3e3235353,0x1e35e08b336a4df3,0x2e01e36e05e35e1b,0x4f2df1e31e0cc3df,0x2808040b0b48b4e3,0x3900b0002552200,0xa65df4b05535503,0x34b3032e041b41b1,0x3030104b04b000,0xabe0f6c414b40010,0xbab0bab6abab66c,0xb66ab0bab0bab66,0xb1be0f1bb2f0bab,0xab4b04b03030ab0b,0xb12f6ab363ab660b,0xf1b0b5b0e3b0b3b0,0x1011003301b1121d,0x111310b3133137f1,0x12c6e143b4114fb4,0x10b13bf1118b413b,0x5255541df23e592e,0x5e81e05e24e55c3e,0x55500fe22b222b22,0x1b00b90b97e01e2,0x5c107073310f301b,0x6d9001e35c10707,0x301ba1ba10106d90,0x11e052522b72b733,0x1b0313341143331,0x75c40707338b301b,0xb00b01e38b4070,0xe1ba1ba8b4006d40,0x2b7072b32b733300,0x3400105202545233,0xb434331333940b4,0x447471414148b3e4,0x1e494948b447475c,0x713e4a4a5d3df44a,0x1952522b7472b42b,0xc644494464143134,0xf6ab6ab6dd666c66,0x7671e60b60b6945d,0x64a4a5c667675c66,0x620b0b2b72b70b66,0x4446493131565252,0x1426dfe21df11b66,0x4df013331010f1b1,0x915df1120011ce,0xb01118e21df81e10,0x7b3df10515010b,0x1b01901e1007c11,0x15338e4df302e308,0x1302025150005,0x3081b81b01010001,0x3330500251524e,0x1b31331e1337c31,0x45339e4df302e304,0x101302025150005,0x8881b81b00010004,0x251522e3003e30,0x33910b1310033305,0x14fb4410b1313313,0x51e1ae4df411ec3b,0x4919104051501054,0xad3df1cc0df1b411,0xdf111cc0df1811b,0x521e1301231321dc,0x193353df11313152,0x6a0df6c11191191e,0x60bab8cab0b66c0b,0x530df0bababbe4df,0x506050b50b662e0b,0xb1b6a0df1b00b056,0x2327a0df7a0df0e0,0xb0b5252ab0bab0b3,0x1e09911191931310,0x3031e07d033302e3,0xb81b1e01e31e07d0,0xfe30381b81b1e381,0x7c31e01e3231e000,0x6b03e30b90b93,0x22722b02b0726b08,0x6d3df02e25050,0x25030305000db2df,0x25e81e0802002200,0x2020200200202220,0x2020202022022020,0x11e08b008f2df2e0,0xe23202e21e019b9b,0x5e83e28284e27e01,0x27c00fe23e3df8e2,0x21e3df222ae3df22,0xb90b95e25e3df2,0xb02b0726b080006b,0x30502e2505022722,0x20023f0008b05030,0x26e82e0802002200,0x2020022002202220,0x2020022002202020,0xdf0006e3df002020,0xdf0007e3df0009f2,0x232df8e3df1003c1,0x7c2002200208081,0x77f0cd3df09f2df,0xf8311df828822882,0x311df8311df8311d,0xc22e3df2224e3df2,0x7c27c25c25c25c25,0xbe3df9e3df7c27c2,0x1e5cb5e5563dff5f,0x21e525e52b552b2b,0x8cb2cb8cb8cb2288,0x5cb8cb8cb8cb8800,0x4dfcb2cb02cb0255,0xcb2cb2cb2cbcb270,0x3dcbcb23d0cb23d0,0xb23dcbcb23dcbcb2,0xbb0af2df0bb3dcbc,0x84df5e51ebb06cf0,0x2ecb1e5541df3e5d,0xfcbb0fcbb0fcbb0f,0xdfcbb0fcbb0fcbb0,0xfde3dfcbaf3df3f3,0x3dfcb5f3dfcbee3d,0xf3dfcb7f3dfcbfe,0xfbf2df6f3df1f3df,0x8f8f3df2f3dfcb3d,0x9f3df4f3dfcc3dfc,0x6df41a663df432df,0x2535331775aa8462,0x330217720e2b1777,0x2551e28824114220,0x2cb221212926d202,0x26df49a221222022,0x2b52b2b9775aa847,0x297720e2b977722b,0x2e28824664220330,0x920202ce3df22555,0x2229222cb22120b2,0x5aa84826df41a229,0x7772525a05df2177,0x220330217720e2b1,0x2022551e28824114,0x1222cb2212920b20,0x221222]) (by decide +kernel)
def n36_d8_5 := decStates xRoots6 wBank 10 48 [0x7048062fc04018bf,0x7e0f00c5f8140317,0x1fc09018bf174062,0x3d17e228f45f97c,0x787a2fc041e8bf10,0x3a0a5f8129817e0,0xbf1c87f080722fc,0x597a100165e841af,0xb2f4c102cbd01c0,0x165e8240597a020,0x7d7c7f0240b2f40a,0x7e660ffb00fed50f,0x40b5000102f5001,0x5e8203b8203f800,0x1022f4301fc000c,0x176110fc5d8fc0,0x2fc04000bf01c,0x48005f8140017e09,0x7000bd080002f40,0x1820017a038005c8,0x48002f404000bd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_5 : LevelN true n36_T 8 n36_d8_5 := n36_g8 (decHints n36_P 3602 [0xb11926dfb21df11b,0x2e4df013331010f1,0x1120253533151511,0x1e1000915df11333,0x1f3df1bb18b21df8,0x3df125152123d211,0x901e10011901058b,0xf1b14a26df411b01,0x113e4df013331057,0xb41515795df11545,0x400a15df11333118,0xdf88b411375df11,0x3df1bb17f0df187f,0xa3df123d13d2112f,0x5fa3df1251520013,0x910b111000b010,0x6df4110b1011010b,0x1ec3b14f1ffb14c2,0xf115453e14e4df41,0x5df1149124251593,0xdf18b0df88b4111b,0xb18b0df1b0f18804,0x23d13d2114f3df1b,0x1251529bb13d2df1,0xe10101911153e2df,0x6df84b1b11191192,0x3334b01b1b88d2,0x33037d04b04b0,0xbce5df4b545df04b,0x6f3df008008883b4,0x5252004b1e020200,0xdf10110100b1e090,0xfa2df0b2df00204,0x1b1b88f26df84b1b,0x33004b0003334b0,0x3533050514b14b00,0xf008008745df04b5,0x2004b00202008f3d,0x6c0110011e010525,0xb0b036df1a0df0b,0x60bab8cab0b6dd6c,0x5dfabab0e0b5e4df,0x45df0e0b660e0bb1,0xdf0bbb0b81a0df88,0x22e0b23d20b0b9f3,0x8991119190101525,0x1df9f31dff31df6b,0x722b92bbb726b8f3,0x306d3df922595922,0x9222815df214df30,0x2288250bbc98c0b5,0x898f31df88008288,0xdf222114df20b89b,0x2bb292bb20202014,0x929292292202020b,0xf9b09b0b0cf2df09,0x44a8b0b90b8b901c,0xb47772535334775a,0x4df40330247720e2,0x44244222ee4df42f,0x423b23b202255222,0xa44a224222022242,0x772525905df24775,0x40330247720e2b47,0x5522244244222949,0x922242423b202022,0x1b1521df1b224222,0x1511fd4df0133310,0x5df11515695df115,0x11a55df9111331c0,0x21df484800a25df9,0x5252123b21115,0xb019041140011101,0x4b0003334b01b881,0xb7b4b033037d04b0,0xb535330505c25df4,0x88400800535df04,0x4b052520002020,0x8b400103b1e090,0xbe90df6c01b2df3b,0xf60bab8cab0b66c0,0x15dfabab0b66ed4d,0xdf0b20e0b662e0b6,0x6614df0b60b1de90,0xb660e0bbbbb0b0b,0x94b14b1c0f60b565,0x20b1e21e89911191,0x50b0b51e025521af,0xb14df3e288284222,0xe3df022c14df05e2,0x1e20b1e20b222121,0x4b23321b881b9900,0x4b225335355355f2,0xe288288214b515df,0x24b24b1e24b22206,0x47f1d6b811001e20,0x4b2bbb726b847f4b,0x4b3254b54b32722b,0xb8b4b22254b30305,0x28b0ba5f4b0f5df0,0xf47f880082882288,0xf20b847f847f9847,0x202324df222424d,0x202020b2bb292bb2,0xdf94b24b24b224b2,0xb0ef2dfdf2df0524,0xb90b624df90d8f00,0x23321b881b763df0,0x4b5335355327f24b,0x4222d05df4b315df,0x224b24b206e28828,0xb2e3001e201e24b2,0xa2be3535732b3332,0x55e81e31e522a282,0xf222434df2221e53,0xc222934df222324d,0x24df15e37e531e5c,0x22b2222b2e2174fa,0x282ace2541df5257,0x25255e81e01e522a,0x552e3df02232331e,0xe5cc222a34df2225,0xe20b90b97e03e525,0xce2525722b2222b2,0x5e81e01e522a282a,0xdf22202323222525,0x52ce5014df222534,0x10f3e310b0b17e05,0x80880be32b3332b3,0xdf1a8031df031dfa,0xf898031df81e3031,0xe35120512018031d,0xf2df310101001001,0xbf1b34df1cc11e3f,0x13e3ff2df1e3cc12,0xcc332b38b3e3190b,0x80de32b32b3b16df,0xcc1a8001dfcca808,0xfcc80b8001df81e3,0x5cc5120cc18001d,0x101e3510b3dfcc2,0xbcc13cc31001001,0x33c3df0bcc1634df,0xc133cc2e3003df4e,0xc3bec3b1b8f0b0bc,0x3b2b113b3b18b0ee,0xbec2b3bf16dfccec,0x3b3b193bec3bec12,0x3b12d0df11da0df1,0xdfcc2d0dfcca113b,0xcc13d0dfccaccc34,0xfcc19da0df2d0df9,0x15122e1cc1cc2d0d,0xdf131cc3e1919512,0x11cc13b13b131453,0xb0dcc1bccc91f4f,0xcabcc1cc9ccf24df,0xb8c2eabdd0e8cab8,0xb8c0bab8c8cab0ba,0xf8c0b2bab8c8c2ba,0xabd9f8a0df0b0bd9,0xb0b7b7b0b8a0dfab,0x7ba0b0bd9f8a0df0,0xf8a0df0ba7b8a0df,0x50b27e0bababa24d,0xbab7bab0b50b20b,0xabe24df0babe8fab,0xf24df0b3ab70f7b3,0xd0bcc0b932df0bcc,0xa6ba932dfbc0bcc0,0x72b2b272b1e76b2e,0x5df222023232222e,0x2522b2805df2226d,0xe725e7dea1e72b25,0xe08b9e20227779b7,0x76b2ea6ba10b0b17,0x2222e72b2b272b1e,0x22b252522b202323,0xa1e78b2221f5df22,0xe24e75c3e725e7de,0x90b95e01e2ce3df6,0x72b7776b2ea6ba0b,0x77722505022772b,0x300eb2df000d34df,0x2e7dea1e72b2e32b,0x202020202e3be73,0xba19b9b11e38b2e3,0x772b72b7776b2ea6,0xe32b377722505022,0xe700a0f0008b02b2,0x202e3be732e7dea1,0x2e3e34df30202020,0xb32df7b11e3f34df,0xb72b7776b2ea6ba1,0x34df922595922772,0x73f4df044df3030d,0xb0bbc98c0b2b5b77,0xe7bc2e700fea1e72,0xf09929292920202b,0x9f9b09b0b0103d,0x7375ea8b0b90b8b9,0xdf07772b250532b3,0x8b0002c2df000544,0x2fea1e70031f000,0x28e7454df31e7377,0xe3df020020023032,0xdf003a44df00202d,0xdf003b44df003203,0xc32dfc44df103cc1,0xf20027454df71ea1,0x744df0fb2df0344d,0x1df779ea1e7022f0,0xf250f944df25e745,0xf50f250f2ee3df50,0xdfd32dfe44dfd44d,0xb37776b2ea6ba863,0xb353532b31e72b72,0x2df000644df07772,0x700b7f0008b0003c,0xf31e732e702fea1e,0x20202e323ae7451d,0xdf333f44df302020,0xdf333054df333303,0xa1e6f154df133dc1,0x2033777451df771e,0x44df00c2df0444df,0xf2e79ea1e70c1f08,0x250f250f25e7451d,0x54df254df50f250f,0xdfaaa963dff32df3,0x4df73ea136dfac54,0x3df9592b2b3d27b5,0x30544df92b255fe,0xb9777e74df554df3,0x8b0b62f92d4df0b8,0xf6e73d7700fea1e7,0x4df2202024e7b54d,0xfe3df9229854df75,0xf00b0403df099292,0xb90b954df90ec1d,0xfad54dfa6baa63df,0x3d7776b6b1ea236d,0x259592b21e72b72b,0x54df3030644df92b,0xdf0b8b9777f74df6,0xea1e78b0bd1f92f5,0x5e73d4e73d2e700f,0x992929229220202,0x90fc1df00b0503df,0xab63df0b90ba54df,0x2b254512b278b75e,0x8b4d74df130308b4,0x7084df68b44c4df6,0xe7231df7700fea4e,0xe54df202027778ba,0x14221220f3df121,0x42df668b4010401,0xdb1bdb1e31e51e34,0x9e33e51bdb1bdb1b,0xa64df964df5e39e5,0xd4d264dfc63df16f,0xdf664df1e5074df4,0x4df174df693df674,0x74df8c2df774dfb6,0x507fe71df3af07f2,0x4d993df4d374df3e,0x7f4dac2df4d474df,0x574df9e54dc3f4d0,0xfdb3df703df874df,0xf07f0d1df974df07,0x207f242dfa74df07,0x555e81e03e28284e,0x6e22b2222b22b225,0x22b1e22b8e2525df,0x25c222022202222b,0xe25c2225c2225c22,0xb01ebb7e01e25553,0x301ba1ba033001b1,0xd95df055df070733,0xf302e3644df10707,0x5df090555df0f44d,0x32b7073330331075,0x301e32b32b7072b,0xdfbb1e0525230303,0x3df334664333903,0xa1ba033001b1b039,0x5df4070733300e1b,0xdf302e38b40707e9,0x40000b0e65df0054,0x32b7073330334000,0x301e32b32b7072b,0x2025452300330033,0xf4c84df43400bb05,0x3433a03df3334c3d,0xa336df44a5e494f4,0x116df3b443b3e4a4,0x5df44747254df144,0xca5df448b447479d,0x444a54df9447b5df,0xec44148b4442b5df,0x72b42b74714ec4ec,0x21e494ec42b42b74,0x43553df34bbbb525,0x6444984df446486f,0x64a4a66c6c666c6c,0xf66216dfab66ab66,0x60b67b6354df154d,0x6767206df667671e,0x68c8c660b6064df6,0x671e60b68c68c68c,0xbb2b62b7672b62b7,0x3884df56525262bb,0xe26644464984df36,0xb03301e522a282a2,0x2b27281b81b81b81,0x57e232325352b373,0xf2229c4df2221e53,0xb2223d4df222424d,0x30305e5255531e58,0xe2156fe84df13030,0xe022e52522a282a2,0x252b2722b2725e81,0xdd4df31e2525de25,0x2225554e3df02232,0x2555258b2224d4df,0xe055255522e523e5,0x8288228820b90b97,0x8541df8541df8800,0x22b22541df8541df,0x44df02894df022b2,0x4df2794df394df29,0xdf2494df2854df75,0xe3df02994df02e54,0xb14df2594df25553,0xc03df0094dff84df,0xdaf0194df0d03df,0xf542df694df294df,0xe522a282a2e2d63d,0x22b2722e48481e01,0x222525de25252b27,0x222ac4df22202323,0x5525e525e5114df,0x8001b1b040b0b47e,0x1a1b10f10fa1b01b,0x1b10f1b1b331b10f,0xdf7033311b10f1b9,0x544df1702b4df0a4,0xf0a44df033a4df30,0x20102a4df0901a4d,0x84df000330512051,0x1f3df1001094dff,0x133300ff03df1101,0x38b136f15d4df18b,0x3133f03df14a4df3,0xb4001b1b0190b131,0xb8b4a1b57f4a1b01,0x7f41b41b41b1b331,0xb4df4703338b41b5,0x8b478b70c16df8b4,0xf0b44df03aa4df30,0x1204004000b09a4d,0x541b3df8b2058b5,0xf3df101194df0033,0xb8b4fd8b14001002,0x5c3df0b8b4cc4df0,0x13df1ba4df31333,0xb0b8b4338b18b333,0x482f0]) (by decide +kernel)
def n36_d8_6 := decStates xRoots6 wBank 10 48 [0x5028002f403000bd,0x7a0f0005e8180017,0x2f45d000bd044002,0x43e8060016a04800,0x4bf1dc7d1d87d4e,0x2297e0508a5f809b,0x4452fc31114bf074,0x78082017e540fa04,0x3f028402fc12100b,0x17e188805f83a201,0x42b4bf1e07d02440,0x7e4e0fa0e95a5f80,0x1fc044f8bf027622,0x41017e020405fa7c,0x2c202fc0a080bf04,0x48405f97e1017e2,0x5ab1ff641ff631fc,0x200e5f91e3f9583f,0x1201cbf010072bc0,0xea0397e0500e5f8,0x188072dc0901cbf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_6 : LevelN true n36_T 8 n36_d8_6 := n36_g8 (decHints n36_P 2962 [0x64df304fea777a77,0x454df34e73775ea7,0x23777d16df3e7377,0x2532b3532b302e3,0x377702023f3df020,0x333413df3333a4df,0x3337d1df333aa4df,0x1e3c53df3331b4df,0xf102df1e33b4df8b,0x6b4df5b4df33002d,0x4fb1e4e63dfa42df,0xf8bf1f4a44fb4141,0xb4fb8b4a8ba4436d,0x40eec8b44f1f444f,0x44df14bd4df5b4df,0x26df8b6c4df474d,0xdf7b4df48b478b74,0xb4df44954df94bb4,0x542151241e18b449,0x144f3df191294df9,0x134653df1318b441,0x4caf118b4918b4df,0xb4df0b8b8b4bd8b9,0xa777a778b48b98ba,0x54df9e740f7708fe,0x7126df77b54df77b,0x4df394df22020277,0x25f3df60f2260f79,0x2b2560f2bc94df2b,0xf260f255f3df560f,0xdf0113df01a4df60,0xf1c2df308a4df7a4,0xa8f09a4df302c2d,0x4dfbb4df7b4df777,0x73dff63dfb42df7c,0x4df8c4df8b5c4df1,0xc2df4a2df3a2df6d,0x3a31e1b1e35e08b4,0x732e05e32e1b3a33,0xdf3e02e32e037333,0x33353d94df3236f3,0x5e34a4df331e0535,0xb4df300f2e3ba4df,0x33073df2cfdc4df8,0xf3b2df1e3bc4df8b,0xafea7a1e7332b2d,0x730f77c64dfd64df,0xf3e7226dfd16df77,0x2028b778b6e7126d,0xdf35f235f494df20,0xb2562b24226227f3,0x40213df02a4df542,0x31f630ea4df4060,0xdf44d6f669b4df43,0xdf462f66d4df6eb4,0x5e1b1e35e0777883,0x36e05e31b3a333a3,0x3df2e01e30373337,0x3e3533353231e08f,0x3fb4df316614e38b,0x6c6c63fd3093df2e,0xd6cdd6cdd6c0b6c6,0xc0b666c0b6cdd6cd,0x60e8cdd0ba6dd6a6,0xc44df6cd4df6b4df,0xe60b67c4df6e44df,0xf54df6766d4df672,0xb0b9a3df0be84df,0xb9f3df0e0b694df,0x94dff94df20b0b66,0xb5614df50b2656e,0x660b0b313dfdc4df,0xb71f636fa4df0b0b,0xbc9f68bab4df0b30,0x7c9fbd68b8b0b8b0,0x5ea864df6ea777a7,0x6df3e7454df77377,0xc894df2033277722,0xf9c29c2af3df9c29,0xad4df3d53df38d4d,0x202df302df39d4df,0x52dfcd4dfbd4df3,0x772b7dea1e7273df,0xf0fd4df9e59e72b7,0xb9b8b09b08b0613d,0xb7772b7dea1e78b9,0x3df02e4df9e59e72,0xf09d1df03e4df081,0x73dfa9f5e4df4e4d,0x72b7772b7dea1e73,0xa13df38e4df9e5be,0xae4df35cf39e4df3,0x473df352dfbe4df,0x1e0301ba1ba01b1b,0x10333e34df302b33,0x20237071e3010,0xa1e4313341143331,0x1413e4a4a536df44,0xb434374734374714,0x42b7441412e43b43,0x4313442122b7472b,0x8824440f4df44641,0x7b2022552224a4a2,0x1231375755372792,0x2b72b72722022212,0x42230301212222b1,0x14a4a8a882882411,0x2dc225551e2374df,0x553727121292dc20,0xb727220222313757,0x304241e202b12b72,0x22c83df111f4df30,0x6ab6664a4a66c6c6,0x671e6ab6ab6ab6ab,0xab6ab63637673637,0x313112122b72b766,0xa1e766444640f4df,0x9e5be72b7772b7de,0x2df6f4df5f4df5e3,0x1ba01b1b0573df45,0x2b32b7371e0301ba,0x4df302e32b32b737,0xb32b730100b033e3,0x20230332b7072,0xb1b0393346643339,0x71e0300e1ba1ba01,0x8b407070a5df4070,0x400033f34df302e3,0xb7072b32b7304000,0x2af4df4023330332,0xb333940b43400020,0xdf44a1e40b434330,0x43b49413e4a4a636,0xb42b7472b42b7471,0xb4443b5df4443b42,0x942b7472b42b7948,0xf43753df34429244,0x4a28824449446419,0x929202022552224a,0x727229222120b25c,0x309292222b92b72b,0x8a88288246642230,0x255222474df64a4a,0x5527271262920202,0x229222244df62757,0x41e202b62b72b727,0xc6c6229669303042,0xb60b60b6664a4a66,0x60b60d3e6ab67b6a,0xb92622b72b7660b,0xea1e766444649363,0xf2e59e72b7772b7d,0x3df0df4df5e5cf4d,0x4df076f0ef4df0d1,0x73df552df005dfff,0x301ba1ba01b1b06,0x707f95df107071e,0x33900b01e3d34df1,0x20230332b72b730,0x3331334114333100,0x22552224a4a2882,0x757552727920b202,0x2b7272212144df12,0x301212e2122b12b7,0xdea1e74114220030,0xdf9e59e72b7772b7,0x3cf08b0f13df0405,0x68b652df505df8b0,0xb60b6664a4a66c6c,0x3e6ab60b67b6ab60,0x67678c2e60b0b62b,0x44640b0600b0b262,0x30301e801b80664,0x6e3df00511e02020,0x5df101010524df90,0x1e10001000202b0,0x3e26b2826b2e2010,0x2b2722b2725e81e0,0x47f22311df005fe2,0x9e28b2223f5df222,0x81b01b80190b15e0,0x5152024e301e381b,0xf655df0030515202,0x1010524df900b55d,0x3100033352025152,0x1b01b4031331e133,0x3203e301e38881b8,0x305452025152022e,0x75df1000b0f65df0,0x33520251528b4004,0x3df1415df1310003,0x41b9f1313313336c,0x736df1fc0df1b4fb,0x143b41fc0df1811b,0x2421e13212313211,0x8b44b212bd5df14b,0xf9118b5dfda5df11,0x152521e14114624d,0x15df112af111313,0x281b81b882882111,0x4b3e27d02223234e,0xe2024b24b247f4b2,0x1112235350053531,0xb8828824b7a2df4b,0x2dc223234e281b81,0xb4b24b3e24b24b20,0x35350053531e2028,0xc530df6c2214b4b1,0xf1b530df1b530df6,0xfe84dfab6ab6530d,0xe0babab3232a24d,0x20b20b660b0b7b7b,0xf0b4b262306df64b,0x52520babab0b924d,0x111f7f1015df3131,0xb2826b21e3f7f2af,0x81b81b81b1e33e26,0x3232b3732b37381b,0xd5df22252e3502fe,0x2525222224df222c,0xb17e38b6e23e38b,0x31df4b6b8088010b,0x81e5631df16b86,0x9b8631df8631df88,0x2b4b709b18631df,0x3b03b2e03e52b17,0xf4bc05df18e5103b,0x24df4b8d2df1dd5d,0x1de58b4b3130201,0x19b9b18b0108b101,0xe33e26b2826b21e3,0x37381b81b81b81b1,0x3502fe3232b3732b,0x22247f252522252e,0x2e23e38b2224f5df,0xb90b97e31e2bf3df,0x8841df4b6b808800,0x880081e5841df16b,0x41df8841df8841df,0xe52b1702b4b70188,0xe5106d06d06d2e03,0xb8b147f4b3130208,0xe58b4b53f15f5df4,0x1eb3df010915df1d,0xdf1dc3df010a15df,0xa777a771262dfb15,0xb1e700fea6baaa6b,0x2e735e72b32b7772,0x2b32b3533e733e73,0x4df222ed5df22253,0x38b2226f5df222e1,0x5dfd15df5e35e23e,0x1b80773df362dfe1,0xf84df0030305e80,0x3325352024e02020,0x6e3df0033300515,0x9052025952100b01,0xb90b900091e0,0x89e0190b10023df9,0x94df4e01e81e01e,0x3000503053504fe0,0x5000425df55e030,0xb42e01e10023df6e,0x194df0030303e801,0x22e02025c0b0200,0x8b402027a5df0b02,0x107e3df0033300,0x520250b5240000b0,0x90b0b900b1e00b0,0xb00b00123df0b2e,0xf94c0df84fb4fb0b,0x40b4c0df9898836d,0x299294df9bb3b43b,0xf3b919992925c9bb,0x2429e3df193b316d,0xf0b9411545292595,0x29259528b4994b5d,0xb110853df0919915,0x82990b90b999f8f0,0x9e2594df3e23e828,0xb2ae3df022416df0,0xe20b28b0b20b3e20,0x20b50b5993e05252,0xa0df0b6c3a0df6c2,0x6ab60b83a0df80b3,0x20b0b694df0bbbab,0xab516dfab2e0b2bb,0xe0bbe3df8e3df0b,0x21e0bd14df0e0b66,0x1f00b223df0b525,0x284e2990e0b90b90,0x232225e81e03e21b,0x4fe2994df222322,0x6df2227d22311df0,0x5df3e2c14df22241,0xb90b99e05e262]) (by decide +kernel)
def n36_d8_7 := decStates xRoots6 wBank 10 48 [0x21fd3d1fc1d01cbb,0x323fb683f8ce3f89,0x1fc711fc04304bf1,0x23fa063fb6a3f956,0x7da21fc09274bf27,0x236e5feca3fa6e3,0x53f010bf048042fc,0x783a0217e050085f,0x3f22c042fc31010b,0xfe0f0085b812021,0x41fda31fd3b1fc3e,0x6e0e8245f9a83fb4,0x14770147f078122,0x64a8fe9a8fe9a0fe,0x3c7f0245b2fc5b1f,0x2d0de2d0fe7e8fed,0x4bf0286b2fda517c,0x517e0e8145f81235,0x780]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_7 : LevelN true n36_T 8 n36_d8_7 := n36_g8 (decHints n36_P 3418 [0x87b8800828822882,0x2e20b80c0df81e59,0xcf4df525927b2020,0x625df020b27b22e5,0x5814df1e55e3df02,0x7b090b20b2914df,0xb9525096f00b1e5,0x6b2826b2e21e50b9,0x2b2725e81e0283e2,0xfe2a94df2222b272,0x2d20df2520232305,0x20228b2525222522,0x15e08b5e2825df2e,0xb94afbbbbcd10b0b,0x54af96bcd4af4af6,0x4af94afcd4afcd1e,0x4af9b0b4af9cd4af,0x97bb2bbb799b0b9b,0x93dfbbee4df3e52b,0xbbbbb0b9bbbb9bba,0xfb25dfc05df95e50,0x3dfdd3df3933d25d,0x95550e3dffd3dfed,0x9be58b0bbc98c0b2,0xf323dfc25dfa25df,0x8b90b9b9b0b9423d,0xb2826b2e28b0b90b,0x725e81e022281e26,0xb94df2222b2722b2,0x311df02252506fe2,0x7f5df22252323252,0xf25df2204e28b222,0xf15e0222035df2e2,0x777a771462dfe25d,0x1e700fea6baaa6ba,0xe725e72b22b7772b,0x3232223e75c775c6,0xf222522b22b25202,0x35df3e28b2228f5d,0xb21e31ebb5e04e21,0xb1e321b3e26b2826,0x2b37381b81b81b81,0xfe3d94df2332b373,0x2255f252524e3503,0x38b2229f5df22252,0x7e34e2435df2224e,0xf562df335df235df,0x30484801b80873d,0xdf10202000202003,0x3306d3df102026a5,0x1000525210900b00,0x1004114000100,0x1e03e26b2826b2e2,0xfe22b2722b2725e8,0x9b25252220232306,0x3df6e2522217f252,0x97e0222835df22cf,0x26b2826b2e20b90b,0x2722b2725e81e03e,0xf2220252506fe22b,0x3252e04df2223e5d,0xa35df3e202e25232,0x62df935df15e0222,0xa6baaa6ba7a1e716,0xb22b7772b1e700fe,0x5e75c2e707725e72,0x22202323222777cc,0x252c04df2224e5df,0x2b35df7e2522b22b,0x1e33bbbbb3b7e022,0x1b1e33e26b2826b2,0x32b37381b81b81b8,0x52e3502fe3232b37,0xb04df2225e5df222,0x3e23e3522227f252,0x35df17e3222d35df,0xb2826b2e21762dfc,0x22b2725e81e03e26,0x5fe2e94df2222b27,0x252229b252023230,0x35df3e252221af25,0xb5e0222f35df2e2e,0xf80b6cf90df6c1e0,0xb6ab6ab60b8f90d,0x660b2bb20b6f94df,0x62e0bbd3dfabab0b,0xf60b660b0b50e0b6,0x80f00b0b262045d,0x806b01e51e05e0b,0x2b0703e55e83e06b,0x2004fe59e02b070,0x555311df0003030,0xf3e08b000af5df00,0x1e70b90b92e0823d,0x2e7bea6baaa6b2ea,0x55be72b7772b7775,0xc0777be52b5552b5,0x5c0008b0005c0005,0x862df945df15e300,0xea6baaa6b2ea1e71,0x72b7772b77752e7b,0x9be52b5552b555be,0x8b97776d5c30305c,0xd98b0b5c9bf5df0b,0xb906d00b06d6d06,0x936df1421df1b0b9,0x21df4fb41110f11b,0x37a3df1031301114,0xf10616df110143b4,0x953df119d6e1ab3d,0x13b12c1e17c3df91,0xb11918b411a45df1,0x11db11bdb1b41b41,0x10103334a3df17e3,0x12b3df10716df110,0x9d11b2f118b411e0,0x5df114332c318b41,0x5df0b11318b41157,0x3311e37c3df911c5,0x1b18f21df80b1313,0x106d011f21df1b1,0x5df10313034f4df1,0x425df901e15150b0,0x132e1002007c2e10,0x2e13000133101903,0x36df11b0df1b4fb4,0x1111b0df110f11ba,0x4d2df103130143b4,0xb43e10101e13b3b3,0x143b13439d113138,0x131318b4115b5df1,0x91192e1913953df1,0x1b11b18d21df8111,0xdf10127b211d21df,0x1090525231303df4,0x313101901e12e02e,0xdf18821df81e1000,0x1df1b110f11b1821,0x1230f211574df182,0x515231303405df10,0x1010001159b3df12,0x1551d45df3e1002e,0x13101901d3df1155,0x83df1911355df193,0xf1b1321df37f100d,0x1303016ab1e11b37,0x45df11ab1e10103e,0xe10b18b11126f11a,0xf6c11130b3913132,0xbd90df1b0b6cd90d,0xb3030ab6ab60e0b1,0xbabab7b0b10103e0,0xbab2d3df0e0b660,0x991119193131ab0b,0xb91bdb1b01b801e3,0xb1bdb1b1e391b7b1,0x7d9002fe34a4df30,0x390901e390907d90,0x8d90d3df3fc3df1e,0xb93501df38d0b90b,0xdf3b3bac3e30b90,0x3b6b1340df11ac34,0x1340df16b3b340df,0x340dfac1cd3b3bcd,0x4df19b9b1340dfac,0xb24df3b115a4df58,0xb3b12b173b2b3b71,0x3bbc2df3b7f4df13,0xe15121512113b3b1,0xb3e1ed2df1f15df1,0x33bed1f9f3b318b8,0x5df3b18b131318b1,0x1118b13b923df106,0x1e31962df0e9b18b,0xb1bdbdb6b1b01b80,0x1b91bdb1b1e3db96,0x72e36a4df30b1b9b,0x59209e32b3732b3,0x90909009001e3592,0xb8b91e3a23df6e3,0x23df2e38b0bbc98c,0x28b0b90b8b95e3a,0x806b0006b0200220,0xb0720222025e81e0,0x2020020022b0722,0x2022502250220202,0x302220202020202,0xe058f0008b030505,0xe7190b12e0b23df3,0xe7bea6baaa6b2ea1,0x2be72b7772b77732,0x2020202e35022502,0x332b32b333777020,0xdf1e3008bf0008b0,0x8801bbbb12e3c23,0x6b8051df4b6b81e5,0x51df88008051df1,0xe518051df8051df8,0xd2e02b1702b4b703,0x3109fe5106d06d06,0xdf4b8b1302055f4b,0x5df018b4b9bf1cf5,0xdf101010d23df196,0x8af0df81a62df865,0x2111af0df41b41b1,0x1015a3df1240f17b,0x51520031303ef4df,0x11100b055b3df12,0x45518b14910b1110,0x3110b00bc3df1155,0x18b410b100011031,0x1b801e34ba2df11,0xb1bdb1b3b1bdb1b,0x3db3b1bdbdb1b1e3,0xb0ce38d5e3ba4df,0x7d3b8d0816df8d7d,0xb000b001e30b00b0,0xac3df0b3b0b8d3b3,0xb0b8d3b32c2e38d3,0x2df8d3e33be62df0,0xc112dfc5b5b2d35b,0x1fc16b2dfcfc6b1f,0xc2dfc12d5bfc5b2d,0xffc12dfcfc1fc2df,0x4df5b11ca4df684d,0xb171a3df2b5b71c2,0x3df5b3c5bfe4df12,0xc2df5b8f4df3c1b9,0x215121187f5b15bc,0xf1d75df1f05df151,0x1025df8d3df1aa3d,0x8b19dc4f3e1fd2df,0xf1319b8c3df3135b,0xf5bf45df131ed1e1,0xb3df5bf23df1f75d,0xc198f1285df12c1f,0x3c3c2d1fca75df12,0x2dfc2dfc2dfc2dfc,0xfcfc2dfc2dfc2dfc,0xda4df784dffc2c2d,0xdfd24df3c3d3df3c,0xf4df3c2a3df3cde4,0x7f3c2c3cdc2df3c9,0x3dfc75dfe05df3c9,0x75df125df7d3dfea,0x5df2cdf3df0e2dfe,0xdff75df2c2c44f18,0xf085df2c9c3dff23,0x22cfc385df2c2c32,0x6b0006b02002200,0x720222025e81e08,0x20022b070722b02b,0x2050220202020200,0x200220022509b02,0xb45df0222020202,0x505030007e2df00,0xbbf2e0033df1e03,0xaa6b2ea1e710b0b1,0x32b77732e7bea6ba,0x50229e737772b2e7,0x202020202e35022,0xe2df000c45df0777,0xdf3e32b32b333008,0xbbb135e1df2e3133,0xdf4b6b81e508801b,0x8008b31df16b8b31,0x1df8b31df8b31df8,0xe5b31df18b31dfb3,0xc2e02b1702b4b703,0xe5dc5e510dc0dc0d,0xdf4bd45df1ce5dc4,0x2c3df4b9e2df1be5,0x5df01302027f4b31,0xb85df010233df1a8,0x772df985df108cf1,0xdfb2fababb90df1,0xb2fb2f6b1b2f11b9,0xabab1b2f16bb90df,0x2f10bb90dfb2f0b1,0xa4df884df1b90dfb,0x2bab71e24dfab11f,0xab0b1abab12b17bb,0x2151211bbab1abbb,0x11f3e10b10b1e151,0x313ab8b19b0b31ed,0x85dfab1319d137f1,0xe85df11ab333df1d,0xb0bc85df117e1df1,0xb6cb2f6c1a72df0,0xb60e0bb90dfb2f0b,0x2e0babbbab0bab6a,0x660bab0e0b6610b1,0xdf6ab660b0b30eab,0x10b10bab11f61f85,0x821e3a72df0b0b11,0x1bdbdb6b1b1e321b,0xdb1b91bdb1bdb16b,0x2b376e30b4df311b,0x512251229e32b373,0x3353331212122122,0xf1df5df18b1ae353,0xa1e7190b18b1ef1d,0x32e79ea6baaa6b6e,0x1e37e72b7772b4e7,0x9292292259225922,0x77e32b3332b33392,0x1df9ef5df0b8b977,0xb90b995df98b0bff,0xb1e31e51e3973df0,0x1bdb96b1bdbdb6b1,0xb1bdb91b1bdbdb1b,0x32b372e33e50b1bd,0xf5e306fe59e32b37,0x43df343df6e3343d,0xf5df0b8b95553e34,0xa5df98b0b602df9f,0xbd72df94a5df0b2,0x1b1e31e51e3a73df,0xe5db1bdb1bdb1bdb,0x3443df1e39e59e33,0x2df3a5df1a5df2e,0xb1e31e51e3493df5,0x5db1bdb1b8b1b9b1,0x5e32e59b5e59e33e,0xfb9b8b9b8b3643df,0xc1b964df1414f1f1,0x1ac11b11bb36df1a,0x3b415f4df1413b11,0x523e130123132ec1,0xdf113132e1501251,0x15158b41e13b3a53,0x2a5df91545463df1,0x1118b411063df911,0xb6c1119115b149cf,0x64dfabe0f6cabdda,0xeab0b0b1be0f1ba,0xcabab6ab6f4dfab6,0xbab0b0eab0b32328,0x1310b0eab52520b0,0xbabab4a5df0bab3,0xab69b0babab363df,0xa5df0bababc02df6,0x195ab524f6ab5659,0xdf1fb0df895b1119,0x414fb10c0df18e36,0x240f17b2111fb0df,0xf1492c0df15d2df1,0x15252ec13b41ff4d,0x2df1196e10102e19,0x1b4114111919115e,0xb1b3b1b046df3bac,0x8b4df3bac4fb4fb3,0x43b4303b033b303b,0x5df114b04b093b3b,0x33b38d3b3b13b123,0xe3b8d2e3b19133b,0x13b3bb53df3b3b5b,0xdf0e3b8b41e3b7b1,0x46b2]) (by decide +kernel)
def n36_d8_8 := decStates xRoots6 wBank 10 48 [0x11fc2d1fc090289f,0x83f8a43f8d03f8f,0x547f3007f1cc7f4,0x6d88fe9c0fe268fe,0x7cd51ff671ff661f,0x3f8963fed03f8183,0x41d2fc1e074bf4f0,0x79722f8120e97e2e,0x1e2fc31078bf2007,0xfe408fe3a0fe048,0x1fccf1fcbd1fc53,0x543fed43fed23f9a,0x2fc7f4e47f0447f2,0x25f8ba1897e3a8fe,0x245d2fc8b1fc090c,0x5d0125fb6c0497e0,0x621dc031dc251dd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_8 : LevelN true n36_T 8 n36_d8_8 := n36_g8 (decHints n36_P 3837 [0xf994c790df7b7b4c,0xdf4c790df4c790d,0xb97b7b991e9b979,0x790df0b7b790df7b,0xdf7b99ab4df984df,0xbc93df7b0f4dff24,0x7b7b999bbb9b7b97,0xf9015df0b7b7b0b9,0x9b990b90b6e9ba3d,0xc85df0b97b7b999b,0x10df9b90bf3f7b7b,0xb293df393df9b0b1,0x5f3b3b4e0df8b8b0,0x4e0df45f994e0df4,0xf45fac6b3bac3b3b,0xf45f945f3b6b4e0d,0xe0df45fac3b94e0d,0xcb4dfa84df45f3b4,0xb72e3b034df3b93b,0xbbb3b92b3b73b2b3,0x23b93b3b115df2e3,0x99cb5df9953b2959,0x8b3b3b0b93bef3df,0x155df933b9b3b33b,0x2e3b533df433df3b,0x33b33bec3b9d4bf9,0xdf9db5df0b3b0d3b,0x8288228823be72,0xfc36df93f93f6b88,0x93f16b93f6b8246d,0x4df21893f89893f8,0x720202134df222db,0x2df722be16df2bbb,0x25c925cbb22b171d,0x51225122020212bb,0xb45df11212122122,0x100130053df130,0x122200bf10c65df1,0xc5df0b10d15151ec,0x6b6ea1e71f72df90,0xa6ba346dfd36dfaa,0xc2b4e7ec2e77ea6b,0x25e7ec7772b2e7e,0x5df9253b22592202,0x3b3b292ff3df923c,0x30e43df3b30c45df,0x33df633df0255df9,0x39f3b0d65df3b07,0xb2b3b2b3bec3b777,0x2df94c5df0b3b0d3,0xe551fbbbb51f3b08,0x6b0e51f6b91e51f1,0x1f0b951f51f951f9,0x1f4df3e551f0b0e5,0xb2bbb79bbd93dfbb,0xbbb0b9bbbb92b97b,0xdfd45df904fe50bb,0x39d43dfc43df37c5,0x833df8c5df355df9,0x29f9c5df0b9933df,0xb291af0bec95550b,0x82df9ac5df0b90d0,0x1b1e301b801e30b1,0xb1bdb16b1bdbdb6b,0xb4df311bdb1b91bd,0xbe32b3732b376e3f,0x1010010051205120,0xd137f1ec105fe310,0x2df9bc5df0b10d19,0x6baaa6baea1e7128,0x7772bae70d2e73ea,0x6df7b202021e72b,0x2253b22404dfbb28,0xb3b2cc5df25904df,0xb0e33df7b0855dfb,0x8e2df3b30e55df3,0xdf7b3b77703b03b3,0xec3b3b392dfbb906,0x28820d3b2b3b2b3b,0xb80b87b880082882,0x20df4c6b8d20df16,0x20c4df218d20df8d,0x5c7b20202234df22,0x2b7b722b1725c0b2,0x21221220202127b2,0x100112125122512,0x7e2df130f55df10,0xb06df0b122201013,0x15151ec11492df0b,0xf90ff9f3b3b90f0d,0xc3b3b90ff9f90ff9,0xb6b90f4c7b7b90fa,0xc3bf9f4c6b3bf9f3,0x1c4dfb84df3b90fa,0x3b334df3b4d3df3b,0xb3b73b3b7b3b7b1e,0x15df1e3b2b3b73b2,0xb225df9d3df3b3b2,0x4df004df7bc06df7,0xdf23b53b2725df50,0x3bd7fec5df3b5a04,0xdf7b3b955df455df,0x8b3b33b9b3b3bf33,0xd7b8d0e3b8d3b33b,0x6df7baa5df3b81fe,0x92df382df482dfd0,0xb33becaa5df3b3b5,0x7a770d3b337b2df3,0x73ea6baaa6bcea77,0x3772b7772bae732e,0x4df227b221e3777,0xf25314df2257b221,0x32b6e3414df22d5d,0xfba5df7771e32b33,0x3df7b582df7b6b5d,0x6df7b8b0d5dfe7,0xe38b7bf92dfe92df,0xc1b7b1b1e321b821,0xdb4c6b1bdb16b1b4,0xae32c4df311bdb1b,0x227c6e32b3732b37,0x1212512251221221,0xdf7b14e3533356e3,0xdf1106df18b11682,0xe301b801e38b10a2,0xb7b6b1b0b1b7b1b1,0xb1b9b1bdb0b6b1bd,0x732b37ae33c4df30,0x200b000b005e32b3,0xe30b00b050b2050b,0xb0b8b0e0b8b0b03f,0x1e78b0bbc0b8c0b8,0x2e73ea6baaa6baea,0xe51e72b7772bae75,0x2b5552b55c5e55c2,0x906d7b06d91e52b5,0x6d00b305c7b306d,0x5c0b8b90b90b9777,0x1e51e08b0b1a2df9,0x806b0006b01e81e0,0xb0702b076e03e52e,0x2036e004fe51e02,0x8b00b90b95551e03,0x7b7b4c002a2df000,0xc531df4c1e5531df,0x7b531df7b9531df4,0x531df7b6b9531df9,0x9b9b0b531df96b7b,0x93df7b2f4df3e50b,0xb2b7b7997b7b97be,0xfe50bbb7b0b2b977,0x43df7b7ba55df904,0x2df7b37b365df990,0x95550b9b9b0b398d,0x8c0b8b98b0b90b8b,0xbcea777a7720bbc9,0x740f2e73ea6baaa6,0xf2b7772b2e740f8e,0x22020277740f7740,0x4df60f227b525df,0xf2b257b2b40f2b27,0x60f260f2704df560,0xdf465df07b0555df,0xdf303c2df7b30565,0xca5df777049f0e65,0xdf7b782df7b7b5df,0x6df7b8b8d5dff73,0x78b7b6a2df5a2df2,0x73ea6baaa6bcea1e,0x772b7772bae78c2e,0x20b20b202027778c,0xb0b20b250b2250b2,0x7b30665df0b07b00,0x77709b00b30eb2df,0xb2b0b8b0e0b8b0b,0x8228822babbc0b8c,0x55f855f7b8800828,0x1d6b855f4b6b855f,0xc4df255f855f855f,0x7b20202434df2229,0x22b7b722b4b727b2,0xb227d027d027b27b,0x254b3254b324b224,0xb55df655df4b24b,0x54b3054b0143df7b,0x2203f1df0f65df30,0x2df7b8b5dfda5df2,0x8bad5df083df7b88,0xa2df8a2df306df4b,0x8288228828b4b9,0x41df7b6b80b87b88,0xb89b8041df0b6b80,0x2534df222ac4df20,0x22b7b720b27b2020,0x202020b27b22b0b7,0xb2250b220b220b2,0xf0b07b00b0b20b25,0xb30db2df7b30765d,0xe0b8b0b22209b00,0x50bbc0b8c0b50b8b,0x32e0800881b81b88,0x4b04b3e020234b30,0x9050525435df02,0xb0030303965df4b0,0x3555f04b11010000,0xca2df4b3b5053325,0x9b2df006e5df104b,0x800881b81b08b2df,0xb1e020234b3032e0,0xe010303052524b04,0xdf04b4b14b110013,0x6c015053305352e5,0xb60e0b87b84c6c0b,0x28c0bab6ab005df0,0x5e35df0b24e0b27b,0xab0bab865df50b52,0xb1119190b0b0101,0xe0bda2df60b69b0b,0x39950b52625659b0,0x1bdb1b1e301b801e,0xbc4df38b1b9b1bdb,0xf06e5df02e39bde3,0xb8b5e38b09b0204d,0x6f0dfabab4c8b9b9,0xbab4c6f0df0b0b4c,0xb7b6f0df7b0be0fa,0xf0df7b6b0b6f0df0,0x9b0b6f0df0b6b7b6,0xabcc4dfc84df0b9b,0xb0b1eab634dfab0b,0xb77b2bab70bab7ba,0x415dfabbbab0b2ba,0xb20b50b23e0babab,0xf7babc55df2e0b50,0x7b3abb2f0bab243d,0xb0bab9bab0b3abed,0x2df0b0b8b9b0b8b8,0x8c0b339b0b8b0ba8,0x80083abbca82df0b,0x4df4b81b81b81b88,0x34b3031e02020087,0x4b0005252007d00,0x5df4b000b1e0904b,0x4b8c5df0130303a8,0xab2df6009b107b4b,0x3550553ae5df4b00,0x4c6cab6c4c7b0030,0x6abdc4df4c1b7b1b,0x5df0bab3030ab6ab,0xab4b04b00babab33,0xdf0babab0b1eab0b,0x7bab7b3ab3ab3d85,0xb69b0bab0e3b7b3b,0x39b0bababbb2df6a,0x77b5b3ab3ed6ab36,0xaa6baaa6b01fea1e,0x22b7772bee7bc2e7,0xdf62bb27e5df2020,0x225622514df42406,0x75df40a33df0bb54,0x775df404f1df600,0x46506df64308bf63,0xb4bc62b6ec4b73df,0x8008288228827772,0x7f0b817f689817f8,0x7f17f6b817f66b81,0x2734df222ec4df21,0x5c625c62925c2020,0x9202022b6722b672,0x5922562292262292,0x175df0b0b33df09,0x875df975df059f6,0xb6606df693058f63,0x59bc656ec9c73df0,0x11611df65b5b6222,0x1f611df15b5b1e1f,0x16e1f61e1f611dfe,0x1f16b6e1f66b1e1f,0x834df5b11fc4df6e,0x116615b65b6165b1,0x25df1e12b1762b67,0x1215123e11e2df13,0x12c275df15b15b15,0xc085dffc12c105f1,0x6df612c319d131f,0xbc636ec1d73df167,0x1fea1e721fed131,0xee732e7aa6baaa6b,0x8e5df21e32b7772b,0x5622422622304df2,0xf42b3332bae35422,0x5df44b82df66ea5d,0xf4ff1df6006df6ab,0x321b821e3777483d,0xbdb61bdb1bdb1b1e,0xb6b1bdb16b1bdb11,0x3701fe30d4df3db3,0x2212121e32b3732b,0x5ae3512251221221,0x82df66fa5df15333,0x1106df1bb5df3b1c,0x4e3583df3bef1df,0xb0b1bdb1b1e301b8,0xb66b1bdb3b1bdb61,0x31d4df3db3b6b1bd,0x1e32b3732b3701fe,0x6203b006000b00b0,0x5df3b00fe353b205,0x45f3b3bd82df660b,0x1e73330d3b9d68c6,0x52e7aa6baaa6beea,0x52bee52b7772bee7,0x6d106d401012b55,0xf44664305c1306d4,0x683df45c65c6eb5d,0x5e81e01e51e0777,0x7ae03e5806b0006b,0x1fe501e52b0702b0,0xdf0166130203ae00,0xb6555783df2e0fb5,0x1df741df11e56bbb,0xb741df741df0b174,0xb6741df66b116610,0x616bb13e5741df16,0x762b67116610b6bb,0xb1ce5df104fe52b1,0xdf1115f11375df10,0xb5df13153f131485,0x8c693f11e82df661,0xfea7a1e75550d126,0xdfaa6baaa6ba6b01,0x7730f2e7e64dff64,0x730f7e730f2e730f,0x20230f2b7772b2e,0xb242262235f235f2,0xdf0755df542b2562,0x30685df406040c33,0xdf662b5df430b7f6,0x206df65c5df44f82,0xeea4e7983df4d1f6,0xe78c2e7aa6baaa6b,0x2022b7772b9e78c3,0x2562242620b20b20,0xdf4060407b00b542,0xb5df430a0f630785,0x68c62b44092df663,0x288228827770d42b,0x7f6827f827f88008,0xb827f4b6b827f182,0xdf2223d4df227f16,0x262dc2dc20202934,0xdc022b1722b4b721,0x224b224b24b20dc2,0x10154b3254b324b,0x54b069f10475df1,0x6c5df116613054b3,0x3df1a5f4b306df4b,0x800828822881e2a8,0xf0b81af680b81af8,0xaf0b6b81af66b81a,0x2a34df2224d4df21,0x26226220b2bb2020,0xb202022b6722b67,0x2256220b226220b2,0x600b0d33df00b50b,0x3023f630885df0b0,0xb192df664b5df0b,0x82220d0b568c650b,0x74df4b81b81b81b8,0x234b3032e080089,0xd35df024b04b3e02,0x85df4b0001050525,0xb4b9c5df0030303b,0x4b01001001e83df4,0xb650533253527f0,0x4df60a0df66dd66c,0x5df1e60b60b868a7,0x3df0b62628c1e650,0x35df6260b6660bca,0x1ab66985df56525f,0x6ac5df60b1619010,0xaf3e611f83df60b6,0x6abab65652625651,0x1abab137f11321df,0x16610b321df37f0b,0xf637f16b637f66b1,0xab1b34dfab115d4d,0xb6711661ab6ab616,0xe10b10b1e12b1762,0xf1ab1ab151215123,0xb2f119f1df11575d,0xf665b5df131ed131,0x10d1368c6311292d,0xb61be0f666c26f9d,0xdf30301e6ab6e0f1,0x6ab4b04b00b66c35,0x6313e85df616ab66,0x66bc5df10b1619b3,0xf611e611193df17b,0x660b363ed6136337,0x74df64c66dd66c0b,0xc1e6605df3e60b6b,0x60b5656045df60b8,0x9ab66095df4b14b1,0x1e6f83df60b11161,0xc4c1b61b266da2df,0x1e63030ab64c666,0x660b66245df4b04b,0xb6ab3636f85df6ab,0x6193df67b63b6667,0x801e3ed66bb2df1e,0x1bdb1bdb1b1e301b,0x2fe37d4df3db1bdb,0xdf0604df0e06df00,0x16df8d7e38d0f06,0xa36ea777a778d0af,0x7733e732e732e75e,0x9c29c29c29c21e37,0x2df216df116df7e3,0x321b821e3183dfa9,0x1bdb1bdb1bdb1b1e,0x7d202fe3dd4df3db,0x16df9e37d27d27d2,0x283dfb92df516df3]) (by decide +kernel)
def n36_d8_9 := decStates xRoots6 wBank 10 3 [0x347e0647e1c07b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_9 : LevelN true n36_T 8 n36_d8_9 := n36_g8 (decHints n36_P 159 [0xcdccdff0dfdcdccd,0xcdff0dfcd3e5a2fd,0x9bff0df9b8bff0df,0xaf4df3e51edc9b8b,0xc9bdc8bdcec2dfdc,0x816dfdc716df1e5d,0xdc8bdc943df843df,0xf8b9b9b8b7e5dc9b,0x1e5164dfadadc74d,0xf793dfb26df326df,0x4dfb0f5af5af364d,0xf7afe26df526df46,0xdfad626df3e5564d,0xc2dfad726dfadf93,0xd881dfad826dfadf,0xdfd26df926df9e5a,0x6dfa26df0c3dfa43,0xfc26dfec3dfa6ff2,0xdf383dfd92df036d,0xd5d3df5d436df336,0x3df5d536dfc34df5,0xd2df5d636df5d0a,0xd8b5d5c2df5dcd5d,0xfb36df736df5d9b5,0xdf836dfad3dfda3d,0xfcd804df2e2dfe36,0xb9b8bcd6c2dff36d,0x3df046dfa36df8b9,0xdf146dfcd1c3dfb4,0xdf1df0e9b8bcd7c2,0xbf1ff71df6afcd8b,0x8bf1f9b8b8b9b9b8]) (by decide +kernel)
def n36_d8 : List (List Nat) := (((n36_d8_0 ++ n36_d8_1) ++ (n36_d8_2 ++ (n36_d8_3 ++ n36_d8_4))) ++ ((n36_d8_5 ++ n36_d8_6) ++ (n36_d8_7 ++ (n36_d8_8 ++ n36_d8_9))))
theorem n36_l8 : LevelN true n36_T 8 n36_d8 := (LevelN_append (LevelN_append (LevelN_append n36_l8_0 n36_l8_1) (LevelN_append n36_l8_2 (LevelN_append n36_l8_3 n36_l8_4))) (LevelN_append (LevelN_append n36_l8_5 n36_l8_6) (LevelN_append n36_l8_7 (LevelN_append n36_l8_8 n36_l8_9))))
def n36_x8 := toC16 n36_d8
set_option maxHeartbeats 0 in
theorem n36_len8 : 435 = n36_d8.length := by decide +kernel
def n36_d9_0 := decStates xRoots6 wBank 10 34 [0x70207f0ec7f1507f,0x7e140fe1f8fe008f,0x1fc321fc0f1fc021,0x43f92c3f8983f846,0x687f0187f1387f1a,0xfa000fe058fa3,0x4ad1fc401fc451fc,0x79823f80e3f8403f,0x7f1ac7f0487f0107,0xfe0f0fe0e8fe050,0x91fc5d1fc31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l9_0 : LevelN true n36_T 9 n36_d9_0 := levelStep_fast (nl := 435) (nx := n36_x8) (decHints n36_P 2964 [0x72b72b6b777a76b7,0x737771b2df777577,0x7ed2df777bc2df77,0x1e2b71e2bbd2df77,0x72e2b75e2b72bdea,0x5f203322e2b72b2b,0x381f9b224f221f29,0xf3fd3f385f9b314f,0xf86b29b52f03f9b3,0x2726b8731df2731d,0xd0f29b9b2722b22b,0x2f23f2ac2df03230,0x2dfb7f02f2fd2df6,0x825522882555ad,0xdf8731df8731df88,0xa0f25522f29b8731,0x9b25c25c25c20202,0x52525a5f2e71df52,0x13f0c1f9b1e59b2,0xf9b091fa1f031f9b,0x1ed2f6bfd9b34fd1,0x4f2b32b3732f6bfd,0x501f59afd0f67f75,0x71df0e9b0b2df75f,0xf20f0e2dfe7f43ff,0x3fd3339d2dfd7f12,0xfdd2ffdd2ffdd2f3,0xfdd2ffdd2ffddb33,0x53fd2f9bfdd2fd2f,0x1e3d5f3881df3c7f,0x3f3b1f9b3c3f304f,0xa7faaf3342f3f3fd,0xbf33f9b64f87f3bf,0x97f3b5f9b91fa1f2,0xf44f9b9b1e39b9b3,0x1f6bbd9b72fe3f36,0xc2bbc711f6bbd1e6,0xf23f77f7ea1df2bb,0xffa2dfeaf580f5e5,0xdf3fbf7b1df43f7a,0xb1df5b1df371f503,0xf0e9b9c2df8c2df6,0x1fbcbcbde2f66fe4,0x61fbd61fbd61fbd6,0xd61fbd61fbd61fbd,0x4f61f9bbd61f61fb,0x8f68fbc6bfbcabfd,0x48fbcfafbc58fbc8,0xdf08fbc52fbc9bbc,0xfcbf18f5bf8bf8b1,0xf9b34fdbf9b78f26,0xb9bf1a1dfab1df28,0xb72fe3febf4b1df9,0x9b7bf9b66fe4f0e9,0x72b72b6b777a76b7,0x73777ca2df777577,0xdf7770e2b4c2df77,0xdea72e2b9b7772f2,0x22b76e2b76e2b72b,0xdf2d8f2cc1df2033,0xf3c8f3e8ff4f2dc1,0xc1df09f3c3f3ac1d,0xc41df86b21cf48fe,0xb22b2726b8c41df2,0x86f2241df73f2722,0x9b25553c2df03230,0xcf02f23f2dfed1df,0x88008255228829b3,0x41df8c41df8c41df,0x2557d1df2c41df8c,0x5c25c25c20202a8f,0xdf1e573f252525c2,0x5cf9d1df52525d1,0xf087f019f0cafdaf,0x6b00fbaf26ff8f76,0xb376cf6b00f1ea3f,0xf0d1df7ee1df2b32,0xf1df53c1df559f86,0x3b3f15f05fba2df3,0xdfdf1df9b1e1df33,0x9bbf1df12ff2f4f2,0xfa3f00fa3f3300f,0x3f00fdb3300fa3f0,0xfa3f00fa3f00fa,0x35e1df329f39fa3f,0x8f3de1df1e3ae1df,0x37cf314f3fe1df3c,0x9f7e1df8cf3002df,0xfcafdafa6f2f1df4,0xf13fef1df4f1df0b,0x98f1e315f05f9e1d,0xbbf397f39f1df69f,0xf1a1dfff1dfaf1df,0xb400df9b6b8b2e1d,0xd2b0d78b6b65f9b8,0x58b59b9b8b79b2b0,0x8b39b9b8b9a2df9b,0xbe2f9b9b1c2df9b3,0xdf0d0d65f9b9b8,0xdf65f400df65f4,0xdf65f400df65f4,0xdf65f400df65f4,0xfb02df8b65f9b8b4,0x2df0d702df0dc02d,0xdf0d402df0d83fa0,0x9b0d8b0d1cf0de02,0x2df502dfacf79f0d,0x9cfbaf92f012df80,0xdf25f89f8b9b9b8b,0x8b9b9b8b602df2e1,0xa76b79b7bf1e9b8b,0x7757772b72b6b777,0x2df7770e2b0a2df7,0x2df7770d2df7771e,0xbdea72e2b9b7775f,0xe32b7ae2b72e2b72,0xcf2ccf299f2bcf21,0x8fc12df912df5e3e,0xb333db36b3402df5,0x1df33732b32b3736,0x3332e2df33355535,0x3336f2df333fc2df,0xdb1b1e325521e39b,0x2df3db1bdb1bdb1b,0x2525231e5de355f1,0xfdcf5e35a5f21bf5,0xdb36b3502df8bffc,0x3732b32b3736b333,0x3f2e3e92df353533,0xe39b3337f2df333b,0xb1bdb1b1e301b801,0x3922df3db1bdb1bd,0xf0722df038f002fe,0x98f3e3822df0c22d,0xdf9bf63fa22df1e3,0x736b333db36b3602,0xf3535333732b32b3,0xf3333e2df3e3c92d,0x1b801e39b332c2d,0xb9b1bdb1bdb1b1e3,0xf002fe3032df38b1,0x8b09b0f22df0132d,0xb9b8b9b4e3bbf1e3,0x72b6b777a76b78b9,0x737770e2b551df2b,0x74e2df7776b2df77,0x78f2df7777b2df77,0x2b72bdea1e2b9b77,0x74f5e5432df2e5ee,0x881df3b8f35e1df3,0xdf6bf832df732df3,0xb555251df56b5702,0xf7552b52b2b55756,0xf555351df2e5282d,0xf5555b2df5555e2d,0x1e503309b5559f2d,0x251df8251df88338,0x33e5251df8251df8,0x30451df33451df3,0x32df5e533e530303,0xdf37e1df8cfe6f3a,0x2dfc32df3aaf3b32,0xf556b5802df5bfd3,0x756b6b1e5903df5a,0x82df7552b52b2b55,0xf55f92df55533e51,0xb555af2df555241d,0xf1e55af3d3db0f9,0x5afb0f5afb0f5afb,0xfb0f5afb0f5afb0f,0x2df2e556f594f55a,0x8f3d82f3d99f3d54,0x7e53d21f3d84f3dd,0xb42df06f1e55d1df,0x2cf942df722df0bf,0xd6fa42dff22df64f,0x5131df56b59cf78f,0x52b52b2b55756b55,0xdf55533e5082df75,0xdf5556e2df555d92,0xdf231dfcd9b55aa2,0x1dfcd1e5131df231,0x131dfcd131dfcd13,0x131df9b8b131dfcd,0x31dfc6f3e59b8b9b,0xdf052df231dfecf2,0x1df8b231dff4f231,0x152df9bbe58b9b23,0xb8b822df9e1dfa9f,0xe2b8b9b9b8b8b9b9,0x53d0df9e2b551df3,0x1df333d0df651df5,0xd0df651df3d0df65,0x651df3d0df651df3,0x5852df651df3d0df,0x5b9f5a8f5952df53,0x3ae1df3b52df5a0f,0x2dfd52df3d5f3f7f,0x7a76b7a02df68fe5,0xbdea72e2b72b776b,0x7603df31e71e2b72,0xf777762df662df1e,0xf777962df7777e2d,0x2b71e2b9b777bf2d,0xe2b70e2b70e2b72e,0x2b2b70e2b70e2b70,0x94f525d62df25352,0xdf339f3e62df5252,0x2df072df353f3f62,0x5a7aa7b02dfd4f17,0x1dfa551dfa551dfa,0xfa551dfa551dfa55,0xf70e2b551dfa551d,0xf462df7f72df872d,0x862df7a72df7562d,0x72dfa62df7c72df7,0x2df372df5f12df52,0x72df56f57d1df547,0xb72df672df522f55,0x2df772df922df29f,0xf972df032dfc7fd7,0x76b7c02dfabfe72d,0x72bdea1e2b776b7a,0x770e2b377757772b,0x2b37773777377737,0xdf21e37e2b75e2b7,0x2682df2542df2582,0x782df482df5e3c6f,0x776b7a76b783f88f,0x57772b72bdea1e2b,0xf7773777062df777,0xcf2df7770e2b262d,0xe2b79e2b72b9b777,0x282f2c82df203323,0x982df052df2d82df,0x4f3a82df3de1df3,0xdffafe82dfb82df3,0xe2b776b7a76b7e02,0x77757772b72bdea1,0x62df7773777f52df,0x62df7778e2df7771,0x22b2b7de2b71e2b3,0x9b284f2192df2033,0xb3fe1df3092df8b2,0x9b9b8b3b1f9b39b8,0x8351df86b223328b,0x83382552351df26b,0x1df8351df8351df8,0x3722b372351df835,0x852df355272df22b,0x5551e323232321e3,0x9e2df992df592df2,0xb2652df552df86f2,0xfd0f2df2dfa92df9,0x25255333559b752d,0xf37cf3692df52525,0xdf892df342f3792d,0x6b2288279f08fb92,0x2241df26b8241df8,0xdf8241df88008255,0x2241df8241df8241,0xfd62df22b2722b27,0x432df55472df372d,0x5c25c20202952df2,0x2c41df73f25c25c2,0x3df37a2df0592df,0x42df16f042df0327,0xf2df5a2df9b25552,0x52529b452df23f2e,0x2525573f28a2df55,0xf49f02a2df1a2df5,0xf0a7f03a2df02f1d,0x12df18f6a2df4a2d,0xb8e31df86b228820,0x1df8800825529b26,0x728b89b8e31df8e3,0x55572df22b2722b2,0xb25c25c20202b9f2,0x9b2731df9b28b29,0xdf9b9b2f32df0323,0x52555c9f9b9b2ae2,0xf559b29b55525252,0x9b8b04f1df0ea2d,0xf8b9b9b8b033f9b,0xf10fb3f10fb3f331,0x10fb3fb3f6b10fb3,0xfdb3310fb3fb3f6b,0x3f10fb3f10fb3f10,0x72dfe62dfb3f10fb,0x382dfb52df374f36,0x1e32b37e12df2b37,0x3092df3e8f3982df,0xdf592df492df381f,0xdf622df522df5ab2,0xa32df33692df5932,0xfcb2df2a2df1a2df,0xfea2df06f5cf9d1d,0xf05f152dfc1fdb2d,0xf9b8b2df333a3f15,0xf43fc5f103dfeb2d,0x5f05f0c2df339bf5,0x2df3b5f39b2df331,0x57f89f28ffb2dfbb,0xf9e0df57f9e0df33,0xdf9b6b8b9e0df57,0x3357f9b8b6b57f9e,0xdf57f9e0df57fdb,0x8b57f9e0df9b8b9e,0xb8f3772dff62df9b,0x9b2b9b2b378bf7f3,0xdf1e32b3d12df9b7,0xb39b8b3ac1df3a82,0xdf9b59b9b8b385f9,0x22df9b322df9b803,0xb32df33792df58b4,0x2df19f6c2df3a2df,0xb9b8b31f0e9b8b94,0xbfe2df9b9b8bd2f9,0x9b2df3334cf9b9b8,0x339f1df69f7c2df3,0x1df0e9b8b330e9b3,0x6b51e31e51e38b4b,0x62df5db56b5556b5,0xb1bdb1bdb1bdb1bb,0x5882df5753e33e5d,0x3555e32b52b5752b,0xf1e35355e71dfce5,0xdf1d2df552e3002d,0x302df202df1e52d2,0x4bf1e53d2df9b1e5,0xf5d2df4d2df55c4f,0xafececf1facf8b1d,0xf1f6aff1f6aff1f6,0xf9b6b8b6aff1f6af,0x9b6bf1fa03df9b6a,0xff1f6aff1f9b8b6b,0x9b8bf1f6af9b8b6a,0x32dfec972df072df,0xfec482dfd52dfec7,0xb9b2bec78bec912d,0xf2becfc1df9b79b2,0xbec8bec09fecb82d,0xdcf4d2df892dfec9,0x6f9b59b9b8bc32df,0x6f6d2df4a2df58b9,0x8b8b9b9b8ba42df7,0xf38b102df9b39b9b,0xdfaf1df7d2dfbb2d,0x9b8b44f0e9b8ba22,0x8d2df0e9b8b61f9b,0x40f0c0df9b8b0e9b,0xc0df1e5d41df40f,0xfd41df0c0dfd41df,0xdf0c0dfd41df0c0d,0x41df56b5556b5d41,0xc0dfd41df0c0dfd,0x40f582df3e5d41df,0xdf40fc82df40fbcf,0xb5f82df57540fcc1,0xf192df2b52b5752,0x58a2df3e540f95f4,0xfa6fbe2dfcb2df8e,0xc2df32e55c2df538,0xf5132df3bfce2df6,0xfde2df6d2df5c41d,0x550cf5559b592fcb,0xbdb1b1e301b801e3,0x1bdb36b3336b3db1,0x7ae3b72df3db1bdb,0xf0e6f6e32b3732b3,0xda2df3b42df0be2d,0xa9f00f2df0533353,0x37c2df5e30c2df33,0x1f2df7d2df3a3f2e,0xe2df9b3325fab1df,0x331c1df2c1df1e3e,0xe53af30f30fdb0df,0xafdb0df3afdb0df1,0xafdb0df3afdb0df3,0x9bdb0df3af3af9b3,0xf56b5556b56b53af,0x682df3e5c62df53a,0xfd82df30fccf30f,0x4f30f9b30fdc1df3,0x52b5292df57530f2,0x4e51bf1e52b52b57,0xf0f2dfdb2df4e59b,0xff2df9bc22dfef1d,0xb32e5cc2df59b2bf,0xd2df59bdbf003df9,0xe35731df5b6f2e5c,0xb1bdb1b1e301b801,0xb3336b39b1bdb1bd,0xb37ee3d72df3db36,0xce2df01e32b3732,0x2df39b0ff2df02cf,0x4e39b3e35333532b,0x2df39bebf203df9b,0xd3d2f3612df2e3dd,0xfdde2fdde2f8c8cd,0x2fdde2fdde2fdde2,0xd9bdde2fdde2fdde,0xe2f6bdde2fe2f6bd,0xf8ce72df172dfe2f,0x782dfe52df8c832d,0x8ce82df8cc12df8c,0x8c03f8c9b8cec1df,0x8c7c0f2b8c7392df,0xffcf5d2dfb92df2b,0x8fde2df6a2dfd32d,0x9bd1f003df9bd6ff,0x5303df3b2df4b2df,0xb2df5352df02ff0f,0x9b63fff1df1f2dff,0xfec2df9b36f203df,0x12f70f3403dfdc2d,0xf9b8d2df9b3232df,0xf61fe4f2e9b66fe4,0x66]) n36_cfg n36_l8 n36_len8 rfl (by decide +kernel)
def n36_d9 : List (List Nat) := n36_d9_0
theorem n36_l9 : LevelN true n36_T 9 n36_d9 := n36_l9_0
def n36_x9 := toC16 n36_d9
set_option maxHeartbeats 0 in
theorem n36_len9 : 34 = n36_d9.length := by decide +kernel
def n36_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l10_0 : LevelN true n36_T 10 n36_d10_0 := levelStep_fast (nl := 34) (nx := n36_x9) (decHints n36_P 44 [0x3f2b85f81f02fe6b,0x2b01f2b95f21f2bf,0xf2b03f2bf2f2b24f,0xd3f80fa1f67f2bc0,0xf77f52f12f13fd0f,0xfa5f23f14f02fa0,0x11ff0f22f91f32f7,0x71f20fc1f34f]) n36_cfg n36_l9 n36_len9 rfl (by decide +kernel)
def n36_d10 : List (List Nat) := n36_d10_0
theorem n36_l10 : LevelN true n36_T 10 n36_d10 := n36_l10_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 11 := lowSearch n36_B n36_l10 (by decide +kernel)

def raw : Nat := 18442427943779090304
def wit : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [2, 12]⟩, ⟨.not, [8]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [15, 0]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n36_T) (V := 13) (p0 := 8) (p1 := 24) (p2 := 28) (p3 := 30)
    (by decide +kernel) (by decide +kernel) n36_B n36_L h hlt

end PEqualNP.Outside.V_meta_128718__k13

theorem PEqualNP.Outside.V_meta_128718__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442427943779090304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442427943779090304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128718__k13.upper, PEqualNP.Outside.V_meta_128718__k13.lower⟩
