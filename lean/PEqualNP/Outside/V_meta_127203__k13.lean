import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127203__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 12731870419501494448
def w7 : Nat := 17072280789786094828
def w8 : Nat := 3038287259199220266
def w9 : Nat := 12153149036796881064
def w10 : Nat := 3617008641903833650
def w11 : Nat := 723401728380766730
def w12 : Nat := 5787213827046133840
def w13 : Nat := 2459565876494606882
def w14 : Nat := 11574427654092267680
def w15 : Nat := 18085043209519168250
def w16 : Nat := 3472328296227680304
def w17 : Nat := 18229723555195321596
def w18 : Nat := 868082074056920076
def w19 : Nat := 10127624197330734220
def w20 : Nat := 4919131752989213764
def w21 : Nat := 18374966859414961920
def w22 : Nat := 13473286821273844474
def w23 : Nat := 8102099357864587376
def w24 : Nat := 10304393179985645312
def w25 : Nat := 13902824189954408688
def w26 : Nat := 17908837185407744136
def w27 : Nat := 18062524867779689130
def w28 : Nat := 1075813776603614958
def w29 : Nat := 3526372316402430192
def w30 : Nat := 17447774138291909154
def w31 : Nat := 17601461820663854148
def w32 : Nat := 16915778314696714944
def w33 : Nat := 17197820544983690922
def w34 : Nat := 12943542831852598176
def w35 : Nat := 6124988953138320640
def w36 : Nat := 17294086455919964160
def w37 : Nat := 14916149568230969088
def w38 : Nat := 15402545749803718080
def w39 : Nat := 8309268101867795280
def w40 : Nat := 16932104112457837306
def w41 : Nat := 14450019894223751304
def w42 : Nat := 3612504973555937826
def w43 : Nat := 16204198715729174752
def w44 : Nat := 15046755950319947984
def w45 : Nat := 13889313184910721216
def w46 : Nat := 5832250510525092080
def w47 : Nat := 14699973487531969536
def w48 : Nat := 12249977906276641280
def w49 : Nat := 15914838024376868060
def w50 : Nat := 5764695485306654720
def w51 : Nat := 12610271374108307200
def w52 : Nat := 11596945995831746800
def w53 : Nat := 16927600444109941482
def w54 : Nat := 13455272147882261178
def w55 : Nat := 768438411859724970
def w56 : Nat := 18216212550151634124
def w57 : Nat := 922126094231669964
def w58 : Nat := 4557361348983324672
def w59 : Nat := 9800075783509695744
def w60 : Nat := 10304516325287984896
def w61 : Nat := 17940362863843014904
def w62 : Nat := 18446462603027742720
def w63 : Nat := 8101975731525910528
def w64 : Nat := 17870556004450629632
def w65 : Nat := 8608349214746279936
def w66 : Nat := 18084954904991541930
def w67 : Nat := 17361376567555522560
def w68 : Nat := 9800105470323652608
def w69 : Nat := 17940239237504338056
def w70 : Nat := 17940089119807373312
def w71 : Nat := 18446612720724707464
def w72 : Nat := 8140257393519362296
def w73 : Nat := 18446650250148948650
def w74 : Nat := 18014673391583296000
def w75 : Nat := 14467963923993233544
def w76 : Nat := 12250065867206883840
def w77 : Nat := 3616990980998308386
def w78 : Nat := 9184826459858341632
def w79 : Nat := 9800113166905048832
def w80 : Nat := 9800107669346908672
def w81 : Nat := 8608386744170521122
def w82 : Nat := 6148820867675914240
def w83 : Nat := 15625477333024561368
def w84 : Nat := 3472540227093983472
def w85 : Nat := 15987084373654341768
def w86 : Nat := 11574515958619894000
def w87 : Nat := 12250071364765024000
def w88 : Nat := 7378622570635338274
def w89 : Nat := 11025054882439683328
def w90 : Nat := 3472398939849781360
def w91 : Nat := 3978648796731473920
def w92 : Nat := 14612679591480437418
def w93 : Nat := 14468034567615334600
def w94 : Nat := 15924971278159633664
def w95 : Nat := 4557407708860328490
def w96 : Nat := 15924728286089838592
def w97 : Nat := 242992069795072
def w98 : Nat := 13889345070747934144
def w99 : Nat := 2315115122590281968
def w100 : Nat := 15986934255957377024
def w101 : Nat := 18374686483949813760
def w102 : Nat := 280375465148160
def w103 : Nat := 14411761803010825472
def w104 : Nat := 3978686326155715106
def w105 : Nat := 14411756305452685312
def w106 : Nat := 14468052228520859864
def w107 : Nat := 6510792164482153210
def w108 : Nat := 6872399205111933610
def w109 : Nat := 8102028714242486320
def w110 : Nat := 723578337436019370
def w111 : Nat := 9982979173465631402
def w112 : Nat := 17723283843579232448
def w113 : Nat := 13889366167627297008
def w114 : Nat := 17723336826295808240
def w115 : Nat := 9800057091812019200
def w116 : Nat := 18084955248588925690
def w117 : Nat := 14465787131487898816
def w118 : Nat := 18446687728033582272
def w119 : Nat := 18446674533894045888
def w120 : Nat := 6510703859954526890
def w121 : Nat := 14916202344789114624
def w122 : Nat := 14772049773284351232
def w123 : Nat := 17361517854799724672
def w124 : Nat := 9259665749612490992
def w125 : Nat := 264913582878960
def w126 : Nat := 9838387132317104376
def w127 : Nat := 273744035641592
def w128 : Nat := 123626338676848
def w129 : Nat := 18084767257870336000
def w130 : Nat := 12297917687000660730
def w131 : Nat := 8070573679429316608
def w132 : Nat := 10344486871501832192
def w133 : Nat := 8070730909592125184
def w134 : Nat := 130841883735808
def w135 : Nat := 17868014964358770928
def w136 : Nat := 18446727516610621680
def w137 : Nat := 17361553176610775200
def w138 : Nat := 9838378301864341744
def w139 : Nat := 17870563701032025856
def w140 : Nat := 18408462381651328768
def w141 : Nat := 9223635921792987136
def w142 : Nat := 9151330937621974784
def w143 : Nat := 93458488382720
def w144 : Nat := 576477245112061696
def w145 : Nat := 9838389339930295034
def w146 : Nat := 7378697629483820646
def w147 : Nat := 16203951463051821056
def w148 : Nat := 8246779703540740722
def w149 : Nat := 14757170082422194176
def w150 : Nat := 3617229403222899450
def w151 : Nat := 15564677810327967744
def w152 : Nat := 15625389028496935048
def w153 : Nat := 12610359335038549760
def w154 : Nat := 4957338167155622092
def w155 : Nat := 7089336938131513954
def w156 : Nat := 8574984534393648896
def w157 : Nat := 14974187289516638208
def w158 : Nat := 1085086035472220160
def w159 : Nat := 10344636989198796936
def w160 : Nat := 3689292520605548544
def w161 : Nat := 13889101254044418048
def w162 : Nat := 3472275313511104512
def w163 : Nat := 1080880403494997760
def w164 : Nat := 9799982325021313024
def w165 : Nat := 13455254486976735914
def w166 : Nat := 1013009672410427118
def w167 : Nat := 14757320200119158920
def w168 : Nat := 2089702113423662336
def w169 : Nat := 14757382013288497344
def w170 : Nat := 14757183328101338124
def w171 : Nat := 13889326430589865164
def w172 : Nat := 17506092235042726434
def w173 : Nat := 3399973773903864354
def w174 : Nat := 13474975696904305408
def w175 : Nat := 14829659269150640264
def w176 : Nat := 3617079285525934706
def w177 : Nat := 3689330050029789730
def w178 : Nat := 11574251045037015040
def w179 : Nat := 17361464872083148880
def w180 : Nat := 14468072097039575786
def w181 : Nat := 9838338564826909900
def w182 : Nat := 15987155017276442824
def w183 : Nat := 723666641963645690
def w184 : Nat := 14411799186406178560
def w185 : Nat := 14700029562624999168
def w186 : Nat := 14612502982425184778
def w187 : Nat := 17361588498421825728
def w188 : Nat := 12297904441321516782
def w189 : Nat := 12297679264776069666
def w190 : Nat := 17361429550272098352
def w191 : Nat := 8102064036053536848
def w192 : Nat := 9838301035402668714
def w193 : Nat := 14411793688848038400
def w194 : Nat := 14468089757945101050
def w195 : Nat := 4900009854208333056
def w196 : Nat := 4195941955474750202
def w197 : Nat := 18229670572478745804
def w198 : Nat := 868294004923223244
def w199 : Nat := 14612767896008063738
def w200 : Nat := 17723071912712929280
def w201 : Nat := 11285066962739960988
def w202 : Nat := 15852912584593300480
def w203 : Nat := 10088343543123869440
def w204 : Nat := 8318992938620354560
def w205 : Nat := 12659425385036861520
def w206 : Nat := 14974257933138739264
def w207 : Nat := 15770157678700714714
def w208 : Nat := 6149008514797120170
def w209 : Nat := 11574339349564641360
def w210 : Nat := 13889288901165623978
def w211 : Nat := 18158790778715962368
def w212 : Nat := 8463671076683317248
def w213 : Nat := 9982943851654580874
def w214 : Nat := 14974339614826793610
def w215 : Nat := 18158786380669450240
def w216 : Nat := 4557548996104530602
def w217 : Nat := 14974374936637844138
def w218 : Nat := 11068102738362092748
def w219 : Nat := 15987159432502824140
def w220 : Nat := 14178669461036646592
def w221 : Nat := 15046738289414422720
def w222 : Nat := 15408433634571829440
def w223 : Nat := 14468038982841715916
def w224 : Nat := 15625464087345417420
def w225 : Nat := 18014678889141436160
def w226 : Nat := 17433980550169882864
def w227 : Nat := 16204216376634700016
def w228 : Nat := 9259612766895915200
def w229 : Nat := 17940314296352820428
def w230 : Nat := 10127694840952835276
def w231 : Nat := 11936211303777300720
def w232 : Nat := 18446687779573189836
def w233 : Nat := 14178722443753222384
def w234 : Nat := 14829734327999122636
def w235 : Nat := 11574462975903318208
def w236 : Nat := 15948877959487933440
def w237 : Nat := 8598835140628919040
def w238 : Nat := 8463724059399893040
def w239 : Nat := 8138058335903559920
def w240 : Nat := 8646629811587842048
def w241 : Nat := 12297922840961417130
def w242 : Nat := 5832162549594849520
def w243 : Nat := 16195208971219431616
def w244 : Nat := 15055745694829691120
def w245 : Nat := 2450014272953004800
def w246 : Nat := 12695911441462521904
def w247 : Nat := 11529478931543552000
def w248 : Nat := 5533812113732799692
def w249 : Nat := 3616446782871974704
def w250 : Nat := 14180921312390463692
def w251 : Nat := 17725886662480691200
def w252 : Nat := 10091665219291761676
def w253 : Nat := 5832426432385577200
def w254 : Nat := 12105952878120729600
def w255 : Nat := 6123770677074591996
def w256 : Nat := 18398892232440938240
def w257 : Nat := 16861757384266153728
def w258 : Nat := 9187108126875134506
def w259 : Nat := 12322128958819729152
def w260 : Nat := 12538301740983844608
def w261 : Nat := 13402992869640306432
def w262 : Nat := 18085025548613642986
def w263 : Nat := 15408221703705526272
def w264 : Nat := 6148891511298015296
def w265 : Nat := 13816949832134142634
def w266 : Nat := 3038516850971048698
def w267 : Nat := 4557626262566203632
def w268 : Nat := 12105956176655613696
def w269 : Nat := 9944228355014459136
def w270 : Nat := 9983067477993257722
def w271 : Nat := 14612644269669386890
def w272 : Nat := 9983014495276681930
def w273 : Nat := 13402987372082166272
def w274 : Nat := 13455342791504362234
def w275 : Nat := 12659524727630441130
def w276 : Nat := 16861751886708013568
def w277 : Nat := 16909603362904406698
def w278 : Nat := 12586065256249995178
def w279 : Nat := 17197745778192984746
def w280 : Nat := 14468001453417474730
def w281 : Nat := 12153113714985830536
def w282 : Nat := 17293822573129236480
def w283 : Nat := 1081144286285725440
def w284 : Nat := 18014585430653053440
def w285 : Nat := 18389040754282659618
def w286 : Nat := 4340569318434327756
def w287 : Nat := 9838334149600528584
def w288 : Nat := 2459583537400132146
def w289 : Nat := 17207408432409018060
def w290 : Nat := 4957342565202134220
def w291 : Nat := 9187061766998130688
def w292 : Nat := 18446586229366419568
def w293 : Nat := 8102240645108789488
def w294 : Nat := 506373483220369408
def w295 : Nat := 17216698429492559872
def w296 : Nat := 5787125522518507520
def w297 : Nat := 17216886076613765802
def w298 : Nat := 578862669948815496
def w299 : Nat := 8608472841084956784
def w300 : Nat := 6148909172203540560
def w301 : Nat := 2242511139975921664
def w302 : Nat := 1157690018086580464
def w303 : Nat := 17216945682169913568
def w304 : Nat := 17216713882784894478
def w305 : Nat := 16204214169021509358
def w306 : Nat := 15046526358548119552
def w307 : Nat := 3399936244479623168
def w308 : Nat := 14988208261797302272
def w309 : Nat := 936763016362331392
def w310 : Nat := 4629771061636907072
def w311 : Nat := 4919056694140731392
def w312 : Nat := 16348879061405328098
def w313 : Nat := 17216735958916801058
def w314 : Nat := 15987163847729205456
def w315 : Nat := 2459795468266435314
def w316 : Nat := 13816762185012936704
def w317 : Nat := 5714786453487026176
def w318 : Nat := 12731941063123595504
def w319 : Nat := 13475050463695011584
def w320 : Nat := 4629965331597684976
def w321 : Nat := 17650807902529930308
def w322 : Nat := 289431334974407748
def w323 : Nat := 6872211557990727680
def w324 : Nat := 9259626012575059148
def w325 : Nat := 6510615555426900570
def w326 : Nat := 6872222596056680970
def w327 : Nat := 17723248521768181920
def w328 : Nat := 17072196900484849824
def w329 : Nat := 11574511543393512684
def w330 : Nat := 5787401474167339770
def w331 : Nat := 12297641735351828480
def w332 : Nat := 18084855562397962320
def w333 : Nat := 187647121205930
def w334 : Nat := 18446683364346808520
def w335 : Nat := 18084988019189401800
def w336 : Nat := 18084822448200102450
def w337 : Nat := 225176545447116
def w338 : Nat := 13527593556008217258
def w339 : Nat := 578937728797297868
def w340 : Nat := 14178457530170343424
def w341 : Nat := 14901859258551110154
def w342 : Nat := 723618074473451214
def w343 : Nat := 15914595186925895680
def w344 : Nat := 1157442765409226768
def w345 : Nat := 18446550907555369040
def w346 : Nat := 12659337080509235200
def w347 : Nat := 14757240726044295232
def w348 : Nat := 14757412919873166556
def w349 : Nat := 14757324615345540236
def w350 : Nat := 88304527626320
def w351 : Nat := 12442509728149187756
def w352 : Nat := 18229445395933298688
def w353 : Nat := 15914683491453522000
def w354 : Nat := 1157513409031327824
def w355 : Nat := 18229710309516177648
def w356 : Nat := 5787196166140608576
def w357 : Nat := 12659491613432581260
def w358 : Nat := 12297791853048793224
def w359 : Nat := 6148895926524396612
def w360 : Nat := 5787368359969479900
def w361 : Nat := 5787143183424032784
def w362 : Nat := 8319081243147980880
def w363 : Nat := 4629788722542432336
def w364 : Nat := 12297652773417781770
def w365 : Nat := 6872299862518354000
def w366 : Nat := 4919281870686178508
def w367 : Nat := 5787390436101386480
def w368 : Nat := 16927554084232937664
def w369 : Nat := 12587011257156897804
def w370 : Nat := 18229630835441313960
def w371 : Nat := 17578393774649966592
def w372 : Nat := 17578572591318409890
def w373 : Nat := 18229719139968940280
def w374 : Nat := 1085273682593426090
def w375 : Nat := 13889171897666519104
def w376 : Nat := 868223361301122188
def w377 : Nat := 13889359544787725034
def w378 : Nat := 868260890725363374
def w379 : Nat := 361695345157406720
def w380 : Nat := 6124895494649937920
def w381 : Nat := 15924952586461957120
def w382 : Nat := 17149987760484974336
def w383 : Nat := 1229764173535182848
def w384 : Nat := 8574909767602942720
def w385 : Nat := 17207409531920646092
def w386 : Nat := 18082233914359873520
def w387 : Nat := 720592433221472000
def w388 : Nat := 12249790989299875840
def w389 : Nat := 1519120449661108224
def w390 : Nat := 6076481798644432896
def w391 : Nat := 12153241756550888700
def w392 : Nat := 6076574518398440532
def w393 : Nat := 6727546665606908940
def w394 : Nat := 5859464591549988864
def w395 : Nat := 4991395763172212736
def w396 : Nat := 2459715994191571626
def w397 : Nat := 12297866911897275596
def w398 : Nat := 6149085781258793200
def w399 : Nat := 11574438692158220970
def w400 : Nat := 16927342153366634496
def w401 : Nat := 16927529800487840426
def w402 : Nat := 9259588483150817962
def w403 : Nat := 6293499005738876928
def w404 : Nat := 18374311181117467306
def w405 : Nat := 12586998011477753856
def w406 : Nat := 6727533419927764992
def w407 : Nat := 18157293974023023274
def w408 : Nat := 578900199373056682
def w409 : Nat := 17289225145645247146
def w410 : Nat := 16204128072107073696
def w411 : Nat := 15046614663075745872
def w412 : Nat := 6076570103172059216
def w413 : Nat := 9982802564410378762
def w414 : Nat := 5787249148857184368
def w415 : Nat := 11574498297714368736
def w416 : Nat := 5787355114290335952
def w417 : Nat := 18084972565897067194
def w418 : Nat := 723543015624968842
def w419 : Nat := 16927618105015466746
def w420 : Nat := 13835321941294116864
def w421 : Nat := 864707621330882304
def w422 : Nat := 14699749187159851008
def w423 : Nat := 14178532589018825796
def w424 : Nat := 720762857523816960
def w425 : Nat := 17654204001891144960
def w426 : Nat := 3038428546443422378
def w427 : Nat := 6076556857492915268
def w428 : Nat := 18158738002157816832
def w429 : Nat := 864915429028580352
def w430 : Nat := 12587260717447442158
def w431 : Nat := 17216956720235866858
def w432 : Nat := 17216890491840147118
def w433 : Nat := 16927604859336322798
def w434 : Nat := 9259542123273814144
def w435 : Nat := 9838113388281462784
def w436 : Nat := 13527405908887011328
def w437 : Nat := 5497853135693827148
def w438 : Nat := 18446639212082995360
def w439 : Nat := 14178673876263027908
def w440 : Nat := 18446473641093696010
def w441 : Nat := 18085032171453214960
def w442 : Nat := 14757245141270676548
def w443 : Nat := 17361652519204354810
def w444 : Nat := 12587190073825341102
def w445 : Nat := 11719107999768421026
def w446 : Nat := 12297818344407081120
def w447 : Nat := 18446744069414584320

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w3,w6,w4],[w3,w7,w2],[w8,w4,w2],[w9,w4,w2],[w10,w3,w2],[w11,w12,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w13,w3,w4,w2],[w14,w3,w4,w2],[w3,w4,w2,w15],[w11,w3,w4,w2],[w16,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 6365935209750747224
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,64]
def s1_QM : List Nat := [1,2,4,32,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w3,w5],[w9,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w3,w2],[w13,w3,w2],[w3,w2,w17],[w18,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 8970181431921507452
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,64]
def s2_QM : List Nat := [1,2,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,3,1]]
def s2_d_1 : List (List Nat) := [[w19,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w4,w2],[w20,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 15625477333024561368
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,16,128]
def s3_QM : List Nat := [2,4,32]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 8391460049216894068
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,16,32,64]
def s4_QM : List Nat := [1,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 4 2 4 85 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 17795682518166861558
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,16,128]
def s5_QM : List Nat := [1,8]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 4 2 4 85 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,1,3]]
def s5_d_1 : List (List Nat) := [[w11,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w3,w2,w17],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 16001533640073862672
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,2,1],false) := mkSlice (w := 8) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(3689348814741910323,4,[0,3,2],false),(17361641481138401520,3,[3,1,0],true),(18374966859414961920,4,[0,2,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,9,10,14,15],[0,1,5,6,8,13])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,512,1024,16384,32768]
def s6_QM : List Nat := [1,2,32,64,256,8192]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 63 5 6 64 17043521 1073741823 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,0,3,2,4]]
def s6_d_4 : List (List Nat) := [[w12,w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [1]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 1 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 1) (nx := s6_x_4) (decHints s6_P 16 [3638347825631400928,50]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 15336116641672254676
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[2,4,7],[0,3,5])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16,128]
def s7_QM : List Nat := [1,8,32]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 3 3 8 73 511 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 17672394597143213376
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[6,8,10,12,13,15],[2,4,7,9,11])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,256,1024,4096,8192,32768]
def s8_QM : List Nat := [4,16,128,512,2048]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 6 5 32 34636833 1073741823 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [992]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 15803372232766446416
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (18374966859414961920,5,[0,2,1],true) := mkSlice (w := 8) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(18374966859414961920,5,[0,2,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[4,8,9,11,14,15],[0,3,5,7,10,13])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,256,512,2048,16384,32768]
def s9_QM : List Nat := [1,8,32,128,1024,8192]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 6 6 64 1090785345 68719476735 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [36832]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 6034915586180404160
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[6,7,9,12,14],[1,2,4,11,13,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,128,512,4096,16384]
def s10_QM : List Nat := [2,4,16,2048,8192,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 5 6 64 17043521 1073741823 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [45024]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 17872807838624577544
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,3,[2,3,1],false) := mkSlice (w := 1) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,3,[2,3,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,11,13,14],[1,2,7,8])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,2048,8192,16384]
def s11_QM : List Nat := [2,4,128,256]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 13679892606733565400
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (17361641481138401520,5,[1,3,0],true) := mkSlice (w := 4) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18374966859414961920,5,[1,2,0],true) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (14757395258967641292,4,[2,3,0],false) := mkSlice (w := 2) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(17361641481138401520,5,[1,3,0],true),(18374966859414961920,5,[1,2,0],true),(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,1,2],false),(14757395258967641292,4,[2,3,0],false),(6148914691236517205,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,2),(1,3,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(1,0,2),(2,3,1)]),(6,[]),(1,[(1,1,2),(0,3,0)]),(1,[(1,1,2),(2,3,0)]),(1,[(0,0,2)]),(2,[(0,0,2),(3,3,1)]),(1,[(2,0,2)]),(6,[(3,0,1)]),(6,[(0,0,1)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(2,[(2,1,2)]),(5,[(2,0,2)]),(1,[(0,0,1)]),(2,[(3,0,1),(1,3,2)]),(1,[(3,0,1)]),(2,[(0,0,1)]),(1,[(3,1,2)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(2,[(2,0,2)]),(2,[(0,1,2)]),(2,[(3,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[2]],[3,4,6,7,8,10,11,12,13,15],[0,1,2,5,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,64,128,256,1024,2048,4096,8192,32768]
def s12_QM : List Nat := [1,2,4,32,512,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 36 36 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,8,4,3,6,5,14,13,11,16,36,39,44,21,38],[15,40,17,42,48,43,19,51,41,54,37,26,58,60,64,68],[46,70,20,49,73,75,69,53,24,72,55,57,31,45,47,33],[50,34,52,61,35,2,7,9,10,12,18,22,74,23,25,56],[27,28,29,71,30,76,78,79,32,81,82,84,86,91,59,95],[62,85,94,98,100,66,67,96]]
def s12_d_3 : List (List Nat) := [[w13,w22,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4_0 : List (List Nat) := [[w23,w24,w3,w4,w21],[w0,w3,w25,w2,w21],[w3,w4,w2,w26,w21],[w0,w4,w2,w27,w21],[w28,w3,w4,w2,w21],[w13,w29,w3,w2,w21],[w3,w4,w2,w30,w21],[w3,w4,w2,w31,w21],[w20,w4,w2,w27,w21],[w3,w4,w32,w2,w21],[w14,w4,w33,w2,w21],[w3,w34,w4,w2,w21],[w12,w35,w3,w4,w36],[w12,w3,w4,w37,w21],[w3,w4,w38,w2,w21],[w12,w4,w33,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 15 [4698674694053997840,17]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := [[w39,w3,w4,w2,w21],[w3,w22,w4,w2,w21],[w3,w4,w40,w2,w21],[w3,w41,w36,w2,w21],[w42,w3,w36,w2,w21],[w3,w41,w2,w27,w21],[w42,w3,w2,w27,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 9 [6450188456114]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := (s12_d_4_0 ++ s12_d_4_1)
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append s12_l_4_0 s12_l_4_1)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 23 = s12_d_4.length := rfl
def s12_d_5_0 : List (List Nat) := [[w23,w3,w4,w2,w21],[w23,w3,w4,w21],[w16,w0,w3,w2,w21],[w0,w3,w4,w36,w2,w21],[w12,w3,w4,w1,w2,w21],[w3,w4,w43,w2,w21],[w3,w4,w1,w36,w2,w21],[w3,w4,w44,w2,w21],[w13,w3,w45,w2,w21],[w13,w3,w4,w36,w2,w21],[w3,w6,w4,w2,w21],[w20,w12,w3,w4,w2,w21],[w20,w3,w4,w36,w2,w21],[w46,w3,w4,w2,w21],[w14,w3,w47,w4,w2,w21],[w16,w48,w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 23) (nx := s12_x_4) (decHints s12_P 218 [16313237417539674386,15212598663954243073,8107007224265575230,10376312303760723975,10737174578740611847,11533742126602063877,376723752988316179,3553659033365998419,1175447969806361141,3545048842362684849,1168807461230694500,3544631975585447937,1477271023231107589,15123757233466462273,3945757730710512447,202306]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := [[w12,w3,w4,w49,w2,w21],[w12,w19,w3,w4,w2,w21],[w50,w3,w4,w2,w21],[w12,w3,w51,w4,w2,w21],[w52,w3,w4,w2,w21],[w12,w35,w3,w4,w2,w21],[w16,w12,w3,w4,w21],[w12,w3,w47,w4,w2,w21],[w16,w35,w3,w4,w2,w21],[w12,w3,w4,w36,w21],[w3,w4,w53,w2,w21],[w29,w3,w4,w2,w21],[w3,w54,w4,w2,w21],[w3,w25,w4,w2,w21],[w3,w4,w36,w2,w27,w21],[w3,w4,w2,w27,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 23) (nx := s12_x_4) (decHints s12_P 255 [843072612520243251,4905284430566993973,14066925339975628033,146845371031696951,3463703730810204674,3221833296740644611,4909223023488975665,11185572733327262500,14064742027121209359,1369194346590572795,293088279482615345,7133756853435371824,1188332114992912179,3364862123427496216,1459707291349770163,18186436221436235827,16369207046463104015,4703196517124343393,82961]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_2 : List (List Nat) := [[w55,w3,w4,w36,w2,w21],[w3,w4,w36,w2,w56,w21],[w57,w3,w4,w36,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_2 : LevelN true s12_T 5 s12_d_5_2 := levelStep_fast (nl := 23) (nx := s12_x_4) (decHints s12_P 18 [231107874595815867,30319597071]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := (s12_d_5_0 ++ (s12_d_5_1 ++ s12_d_5_2))
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append s12_l_5_0 (LevelN_append s12_l_5_1 s12_l_5_2))
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 35 = s12_d_5.length := rfl
def s12_d_6_0 : List (List Nat) := [[w0,w3,w4,w2,w21],[w3,w4,w1,w2,w21],[w13,w3,w4,w2,w21],[w20,w3,w4,w2,w21],[w14,w3,w4,w2,w21],[w12,w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelN true s12_T 6 s12_d_6_0 := levelStep_fast (nl := 35) (nx := s12_x_5) (decHints s12_P 246 [18089552397273530880,2372412872065303008,11253937685160403680,2513045984218511643,360889042840218410,17678059095931028741,45557763216328096,2461975936994791968,16285581539172885540,6126515006558513925,1432232675670719277,1013032856408408080,17362024329717613102,5909304457141269984,2243958243340648994,15407343388497878560,6005497553654773462,18177447007324606668,12839219464023777823,4268059986290085155,8079086623]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := [[w3,w45,w4,w2,w21],[w16,w3,w4,w2,w21],[w3,w4,w36,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelN true s12_T 6 s12_d_6_1 := levelStep_fast (nl := 35) (nx := s12_x_5) (decHints s12_P 114 [16213719383683493888,1161391176021729777,3315741698872590336,135430503222358497,6146016146638525745,1353852704899916037,15614456964343410192,12908665768672115122,13547885353021287966,16231287800322000581,4422]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := (s12_d_6_0 ++ s12_d_6_1)
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := (LevelN_append s12_l_6_0 s12_l_6_1)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 9 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 9) (nx := s12_x_6) (decHints s12_P 24 [10149725336926681867,9026563488751508804,82219]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 13634040944620066816
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17294086455919964160,5,[1,4,0],true) := mkSlice (w := 12) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (71776119077928960,3,[2,1,0],true) := mkSlice (w := 16) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (14757395258967641292,6,[2,0,4,3],false) := mkSlice (w := 2) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (5787213827046133840,3,[1,4,3],false) := mkSlice (w := 4) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (17361641481138401520,6,[1,0,4,3],false) := mkSlice (w := 4) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (280375465148160,3,[0,1,2],false) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (18374686483949813760,5,[1,2,0],true) := mkSlice (w := 24) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (12297641735351828480,3,[1,3,2],false) := mkSlice (w := 17) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (12297829382473034410,4,[2,4,1,3],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_17 : SliceProp true s13_R s13_T (18374966859414961920,8,[0,1,2,4],false) := mkSlice (w := 8) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_18 : SliceProp true s13_R s13_T (14757170082422194176,3,[3,0,2],true) := mkSlice (w := 18) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_19 : SliceProp true s13_R s13_T (14699973487531969536,4,[2,4,0],false) := mkSlice (w := 10) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(17294086455919964160,5,[1,4,0],true),(4919131752989213764,4,[2,3,4],false),(6124988953138320640,4,[1,2,4],false),(71776119077928960,3,[2,1,0],true),(868082074056920076,3,[0,3,4],false),(14757395258967641292,6,[2,0,4,3],false),(11574427654092267680,3,[1,3,4],false),(5787213827046133840,3,[1,4,3],false),(3674993371882992384,4,[0,2,4],false),(3689348814741910323,5,[0,3,2,4],false),(1080880403494997760,3,[0,1,4],false),(17361641481138401520,6,[1,0,4,3],false),(280375465148160,3,[0,1,2],false),(18374686483949813760,5,[1,2,0],true),(18446462603027742720,6,[3,2,1,0],true),(12297641735351828480,3,[1,3,2],false),(12297829382473034410,4,[2,4,1,3],false),(18374966859414961920,8,[0,1,2,4],false),(14757170082422194176,3,[3,0,2],true),(14699973487531969536,4,[2,4,0],false)]
set_option maxRecDepth 16384 in
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_19
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(0,[(0,0,2),(3,3,1)]),(1,[(2,1,2)]),(3,[]),(4,[]),(5,[(1,0,1)]),(6,[]),(7,[]),(8,[]),(1,[(0,0,1)]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[(0,0,2)]),(5,[]),(14,[]),(15,[]),(16,[]),(17,[]),(14,[(0,2,3),(3,4,1)]),(14,[(0,2,3),(1,4,1)]),(18,[]),(5,[(3,0,2)]),(13,[(3,0,2)]),(13,[(0,0,1)]),(13,[(1,1,2),(0,3,0)]),(5,[(1,0,1),(0,4,3)]),(11,[(3,0,2),(3,4,3)]),(11,[(3,0,2)]),(11,[(0,0,2)]),(11,[(3,0,1)]),(13,[(3,1,2)]),(14,[(0,2,3)]),(0,[(0,0,2)]),(13,[(0,0,2),(3,3,1)]),(17,[(0,0,1),(3,4,3)]),(2,[(0,0,1)]),(14,[(3,2,3)]),(14,[(0,1,3)]),(14,[(0,0,3)]),(17,[(0,1,2),(0,0,1)]),(11,[(1,0,1)]),(5,[(1,0,2)]),(17,[(0,1,2),(2,0,1)]),(19,[]),(17,[(0,1,3),(2,0,1)]),(17,[(0,1,2),(3,0,3)]),(13,[(1,1,2)]),(14,[(0,1,2)]),(13,[(1,1,2),(2,3,0)]),(14,[(3,1,3)]),(0,[(2,1,2)]),(17,[(3,0,2),(0,4,3)]),(0,[(0,0,1)]),(11,[(1,0,2)]),(11,[(2,0,2)]),(0,[(3,0,1)]),(19,[(1,0,2)]),(0,[(2,0,1)]),(19,[(2,0,2)]),(13,[(3,0,1),(1,3,2)]),(14,[(2,1,2)]),(13,[(3,0,1)]),(13,[]),(14,[(3,1,2)]),(17,[(0,1,2)]),(14,[(0,0,3),(3,4,2)]),(17,[(3,1,3),(0,0,1)]),(17,[(0,0,1),(3,4,2)]),(0,[]),(17,[(3,1,2),(0,0,1)]),(17,[(3,0,1),(0,2,3)]),(17,[(0,0,1),(0,2,3)]),(17,[(0,0,1),(2,2,3)]),(17,[(0,0,1),(3,2,3)]),(17,[(0,1,2),(1,4,0)]),(17,[(1,0,1),(3,0,2)]),(17,[(0,1,3),(1,4,0)]),(17,[(1,0,1),(1,0,3)]),(17,[(1,0,1),(3,0,3)]),(17,[(1,0,1),(0,4,2)]),(17,[(1,0,1),(0,4,3)]),(17,[(0,2,3),(1,0,1)]),(17,[(1,0,1),(2,2,3)]),(17,[(2,0,1),(3,4,2)]),(17,[(2,0,1),(3,4,3)]),(17,[(3,0,2),(3,4,3)]),(17,[(0,2,3)]),(17,[(0,2,3),(2,0,1)]),(17,[(2,0,1),(3,2,3)]),(17,[(3,0,1),(0,4,2)]),(17,[(3,0,1),(3,4,2)]),(17,[(3,0,1),(3,4,3)]),(17,[(3,0,1),(1,0,2)]),(17,[(3,0,1),(3,0,2)]),(17,[(3,0,1),(1,0,3)]),(17,[(3,0,1),(3,0,3)]),(17,[(3,0,1),(1,2,3)]),(17,[(3,0,1),(2,2,3)]),(17,[(3,0,1),(3,2,3)]),(17,[(0,0,3),(3,4,2)]),(17,[(0,0,2),(3,4,3)]),(17,[(3,0,3),(3,4,2)]),(17,[(3,0,2),(0,1,3)]),(17,[(0,1,3),(0,0,2)]),(17,[(0,0,2),(2,1,3)]),(17,[(3,0,2),(0,2,3)]),(17,[(0,2,3),(1,4,0)]),(17,[(3,1,2),(1,0,2)]),(17,[(1,0,2),(3,1,3)]),(17,[(0,2,3),(1,0,2)]),(13,[(2,1,2)]),(17,[(3,0,2),(1,0,3)]),(17,[(3,0,3),(3,0,2)]),(17,[(3,1,2),(3,0,2)]),(17,[(3,0,2),(1,1,3)]),(17,[(3,0,2),(2,1,3)]),(17,[(3,0,2),(3,1,3)]),(17,[(3,2,3),(3,0,2)]),(17,[(0,1,2),(0,0,3)]),(17,[(0,0,3),(2,1,2)]),(17,[(3,0,3),(0,2,3)]),(17,[(1,1,2),(1,0,3)]),(17,[(2,1,2),(1,0,3)]),(17,[(3,1,2),(1,0,3)]),(17,[(0,2,3),(1,0,3)]),(17,[(2,1,2),(2,0,3)]),(17,[(3,0,3)]),(17,[(3,0,3),(3,1,2)]),(17,[(3,1,3),(3,0,3)]),(17,[(2,2,3),(3,0,3)]),(17,[(0,1,2),(3,4,0)]),(17,[(0,1,3),(3,4,2)]),(17,[(0,1,2),(3,4,3)]),(17,[(2,1,2),(1,4,0)]),(17,[(2,1,2),(3,4,3)]),(17,[(3,1,2),(1,4,0)]),(17,[(3,1,2),(3,4,3)]),(17,[(3,1,3),(1,4,0)]),(17,[(3,1,3),(3,4,2)]),(17,[(1,2,3),(2,4,0)]),(17,[(2,2,3),(1,4,0)]),(17,[(3,2,3),(1,4,0)]),(17,[(3,0,1)]),(17,[(0,0,1)]),(17,[(1,0,1)]),(17,[(2,0,1)]),(17,[(3,0,2)]),(17,[(0,0,2)]),(17,[(0,0,3)]),(17,[(1,1,2)]),(17,[(2,1,2)]),(17,[(3,1,2)]),(17,[(0,1,3)]),(17,[(3,1,3)]),(17,[(1,2,3)]),(17,[(2,2,3)]),(17,[(3,2,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[11,12,14,15,16,18,20,21,24,26,27,28,29,31],[0,2,3,4,5,6,7,8,9,10,13,17,19,22,23,25,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2048,4096,16384,32768,65536,262144,1048576,2097152,16777216,67108864,134217728,268435456,536870912,2147483648]
def s13_QM : List Nat := [1,4,8,16,32,64,128,256,512,1024,8192,131072,524288,4194304,8388608,33554432,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 161 161 131071 14 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,2199040032896]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,12,17,14,18,20,8,13,19,15,9,5,2,21,6,7],[10,0,4,33,44,35,66,32,51,27,24,72,47,68,40,49],[31,25,53,55,50,42,64,90,38,22,110,161,78,89,56,58],[130,185,71,29,54,11,167,181,23,41,162,170,105,134,136,182],[198,201,124,135,164,176,178,184,228,229,254,67,150,163,169,217],[220,222,30,168,173,174,192,193,197,204,209,213,214,221,230,235],[253,34,43,45,536,74,75,80,106,144,156,166,177,180,183,188],[191,195,199,202,207,210,212,215,236,237,241,243,244,247,248,252],[258,288,297,298,349,350,57,93,103,104,109,146,152,165,16,179],[186,187,194,200,203,205,206,208,211,223,227,234,238,239,240,242],[245,246,250,251,255,257,260,261,263,265,272,287,292,303,309,336],[342,354,46,388,525,113,128,133,147,171,175,196,216,218,219,224],[225,226,231,249,264,270,277,284,291,300,307,308,314,315,327,330],[335,343,345,353,359,360,366,369,371,372,373,375,378,380,381,405],[408,409,459,485,519,531,151,160,3,172,189,190,232,233,256,36],[259,262,266,267,268,273,274,278,280,281,283,285,286,289,290,294],[296,299,304,305,310,313,318,319,320,324,325]]
def s13_d_3 : List (List Nat) := [[w58,w59,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w60,w3,w4,w61,w62],[w63,w3,w4,w64,w62],[w65,w4,w61,w66,w21],[w65,w3,w4,w67,w64],[w65,w60,w3,w4,w61],[w63,w65,w3,w4,w64],[w65,w68,w3,w4,w2],[w3,w4,w64,w69,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 5 [940358152299]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w68,w3,w4,w61,w62],[w3,w4,w64,w70,w71],[w3,w4,w64,w69,w71],[w72,w3,w4,w61,w62],[w65,w3,w4,w64,w70],[w65,w68,w3,w4,w61],[w72,w65,w3,w4,w61],[w23,w4,w66,w21,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 1 [107]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_2 : List (List Nat) := [[w23,w65,w4,w66,w21],[w23,w65,w60,w3,w4],[w23,w68,w3,w4,w62],[w23,w60,w3,w4,w71],[w63,w4,w15,w21,w73],[w63,w3,w4,w74,w62],[w23,w75,w66,w21,w62],[w23,w76,w3,w4,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_2 : LevelN true s13_T 4 s13_d_4_2 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 0 []) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_3 : List (List Nat) := [[w65,w3,w4,w67,w74],[w65,w75,w2,w66,w21],[w77,w65,w2,w66,w21],[w65,w76,w3,w4,w2],[w63,w65,w3,w4,w74],[w78,w79,w3,w4,w2],[w65,w80,w3,w4,w2],[w59,w4,w2,w15,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_3 : LevelN true s13_T 4 s13_d_4_3 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 3 [129871723]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_4 : List (List Nat) := [[w81,w4,w67,w15,w21],[w3,w4,w69,w74,w62],[w82,w4,w83,w67,w21],[w84,w3,w83,w21,w62],[w12,w82,w4,w69,w21],[w59,w3,w45,w2,w62],[w58,w81,w3,w2,w21],[w58,w3,w85,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_4 : LevelN true s13_T 4 s13_d_4_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 5 [218958592]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_5 : List (List Nat) := [[w58,w0,w86,w3,w21],[w58,w0,w87,w3,w2],[w58,w3,w2,w69,w21],[w58,w0,w2,w66,w21],[w68,w3,w45,w2,w62],[w16,w68,w3,w2,w62],[w88,w89,w3,w2,w62],[w84,w3,w69,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_5 : LevelN true s13_T 4 s13_d_4_5 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 0 []) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_6 : List (List Nat) := [[w84,w0,w66,w21,w62],[w90,w3,w69,w21,w62],[w91,w3,w2,w69,w21],[w0,w92,w2,w21,w62],[w90,w0,w66,w21,w62],[w91,w0,w2,w66,w21],[w63,w68,w3,w4,w62],[w82,w93,w94,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_6 : LevelN true s13_T 4 s13_d_4_6 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 1 [107]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_7 : List (List Nat) := [[w82,w4,w94,w67,w15],[w91,w3,w94,w2,w62],[w84,w3,w94,w15,w62],[w58,w3,w94,w2,w73],[w95,w3,w94,w2,w62],[w58,w82,w3,w94,w2],[w58,w3,w96,w94,w2],[w97,w58,w3,w94,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_7 : LevelN true s13_T 4 s13_d_4_7 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 5 [15899611312]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_8 : List (List Nat) := [[w3,w98,w94,w2,w62],[w99,w3,w93,w21,w62],[w3,w4,w100,w67,w74],[w13,w87,w93,w2,w62],[w13,w82,w4,w67,w74],[w13,w58,w87,w3,w2],[w58,w3,w94,w2,w101],[w102,w58,w3,w94,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_8 : LevelN true s13_T 4 s13_d_4_8 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 2 [3339]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_9 : List (List Nat) := [[w3,w103,w93,w2,w62],[w104,w3,w103,w2,w62],[w3,w105,w106,w2,w62],[w107,w4,w67,w21,w73],[w108,w4,w67,w15,w21],[w109,w3,w4,w74,w62],[w91,w86,w3,w93,w21],[w91,w87,w3,w93,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_9 : LevelN true s13_T 4 s13_d_4_9 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 0 []) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_10 : List (List Nat) := [[w110,w82,w4,w67,w74],[w111,w4,w67,w74,w62],[w87,w3,w4,w2,w112],[w87,w3,w113,w4,w114],[w115,w4,w2,w116,w62],[w87,w3,w117,w2,w118],[w58,w87,w4,w53,w2],[w8,w87,w4,w2,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_10 : LevelN true s13_T 4 s13_d_4_10 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 0 []) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_11 : List (List Nat) := [[w8,w58,w87,w4,w2],[w35,w82,w113,w47,w2],[w8,w76,w4,w2,w62],[w58,w76,w3,w4,w2],[w120,w75,w2,w21,w62],[w111,w75,w2,w21,w62],[w3,w75,w121,w2,w62],[w3,w75,w67,w64,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_11 : LevelN true s13_T 4 s13_d_4_11 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 0 []) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_12 : List (List Nat) := [[w3,w75,w122,w2,w62],[w109,w76,w3,w4,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_12 : LevelN true s13_T 4 s13_d_4_12 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 0 []) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_4 : List (List Nat) := (((s13_d_4_0 ++ (s13_d_4_1 ++ s13_d_4_2)) ++ (s13_d_4_3 ++ (s13_d_4_4 ++ s13_d_4_5))) ++ ((s13_d_4_6 ++ (s13_d_4_7 ++ s13_d_4_8)) ++ ((s13_d_4_9 ++ s13_d_4_10) ++ (s13_d_4_11 ++ s13_d_4_12))))
set_option maxRecDepth 16384 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append (LevelN_append (LevelN_append s13_l_4_0 (LevelN_append s13_l_4_1 s13_l_4_2)) (LevelN_append s13_l_4_3 (LevelN_append s13_l_4_4 s13_l_4_5))) (LevelN_append (LevelN_append s13_l_4_6 (LevelN_append s13_l_4_7 s13_l_4_8)) (LevelN_append (LevelN_append s13_l_4_9 s13_l_4_10) (LevelN_append s13_l_4_11 s13_l_4_12))))
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 98 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w63,w3,w4,w61,w21,w62],[w23,w3,w4,w64,w62],[w23,w3,w4,w70,w21,w62],[w3,w4,w67,w61,w21,w71],[w3,w4,w123,w61,w21,w62],[w3,w4,w2,w70,w21,w71],[w3,w4,w2,w69,w21,w62],[w3,w4,w123,w61,w21,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 24 [18260807479058066251,1202754700627523178,45086]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w3,w4,w2,w64,w71],[w3,w4,w2,w69,w21,w71],[w124,w3,w4,w61,w21,w62],[w79,w3,w4,w2,w61,w62],[w65,w3,w4,w67,w61,w21],[w125,w65,w3,w4,w61,w21],[w65,w3,w4,w2,w64,w62],[w63,w65,w3,w4,w61,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 26 [6591986385387654058,17345248916503798257,17774643505134224]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w65,w124,w3,w4,w61,w21],[w65,w126,w3,w4,w2,w21],[w65,w79,w3,w4,w2,w61],[w65,w3,w4,w2,w64],[w3,w4,w69,w61,w21,w62],[w0,w4,w61,w66,w21,w62],[w0,w3,w4,w67,w64,w62],[w126,w3,w4,w61,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 29 [18015513103856147409,9363284556118736181,17347821918570542007,380837776]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := [[w0,w4,w2,w66,w21,w62],[w3,w4,w64,w61,w62,w71],[w3,w4,w70,w61,w21,w71],[w3,w4,w64,w61,w71],[w3,w4,w69,w61,w21,w71],[w65,w79,w3,w4,w61,w62],[w79,w3,w4,w61,w62],[w65,w3,w4,w64,w61,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 36 [17309619940112388759,1938793161385814528,8870942220961441776,2251750470609230606,169]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := [[w65,w3,w4,w70,w61,w21],[w127,w65,w3,w4,w61,w21],[w65,w126,w3,w4,w61,w21],[w65,w79,w3,w4,w61],[w65,w3,w4,w64,w61],[w0,w3,w4,w64,w70,w62],[w87,w3,w4,w61,w62],[w0,w60,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 37 [17357359083617788401,15778279620182245281,18022185962620320287,7473273408651787649,151744726]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5 : List (List Nat) := [[w63,w3,w4,w2,w21,w71],[w23,w3,w4,w67,w21,w71],[w23,w3,w4,w123,w21,w71],[w23,w79,w3,w4,w2,w62],[w23,w65,w3,w4,w67,w21],[w125,w23,w65,w3,w4,w21],[w63,w23,w65,w3,w4,w21],[w23,w65,w124,w3,w4,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 18 [17373215117131428272,7616433030627603]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_6 : List (List Nat) := [[w23,w65,w79,w3,w4,w2],[w23,w3,w4,w69,w21,w62],[w23,w0,w4,w66,w21,w62],[w23,w126,w3,w4,w21,w62],[w23,w0,w60,w3,w4,w62],[w63,w23,w3,w4,w21,w71],[w128,w23,w65,w3,w4,w21],[w23,w65,w79,w3,w4,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_6 : LevelN true s13_T 5 s13_d_5_6 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 22 [5039545661013299569,1948387041444039959,7406143]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_7 : List (List Nat) := [[w23,w79,w3,w4,w62],[w23,w65,w79,w3,w4],[w60,w3,w4,w2,w62],[w63,w3,w4,w15,w21,w62],[w63,w3,w4,w2,w21,w73],[w23,w4,w15,w21,w62,w73],[w23,w3,w4,w74,w62],[w23,w3,w4,w129,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_7 : LevelN true s13_T 5 s13_d_5_7 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 15 [292678223263398683,8401215081933]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_8 : List (List Nat) := [[w23,w3,w4,w67,w21,w73],[w23,w87,w3,w4,w2,w62],[w82,w23,w3,w4,w67,w21],[w125,w82,w23,w3,w4,w21],[w23,w3,w4,w66,w21,w62],[w23,w4,w66,w21,w62],[w23,w3,w130,w4,w21,w62],[w23,w60,w3,w4,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_8 : LevelN true s13_T 5 s13_d_5_8 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 8 [2182477753811200]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_9 : List (List Nat) := [[w63,w23,w3,w4,w21,w73],[w82,w63,w23,w3,w4,w21],[w128,w82,w23,w3,w4,w21],[w131,w132,w3,w4,w21,w62],[w133,w23,w3,w4,w21,w62],[w82,w23,w87,w3,w4,w62],[w23,w87,w3,w4,w62],[w124,w3,w4,w2,w21,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_9 : LevelN true s13_T 5 s13_d_5_9 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 7 [342887632]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_10 : List (List Nat) := [[w65,w79,w3,w4,w2,w71],[w79,w3,w4,w2,w71],[w65,w3,w4,w123,w2,w21],[w0,w4,w2,w66,w21,w71],[w3,w4,w2,w74,w71],[w65,w124,w3,w4,w2,w21],[w65,w3,w4,w2,w69,w21],[w65,w0,w4,w2,w66,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_10 : LevelN true s13_T 5 s13_d_5_10 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 24 [827355141150280475,1806480053604749579,20914673]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_11 : List (List Nat) := [[w65,w0,w60,w3,w4,w2],[w134,w65,w79,w3,w4,w2],[w79,w3,w4,w2,w135,w62],[w124,w79,w3,w4,w2,w62],[w124,w3,w4,w2,w21,w73],[w82,w124,w3,w4,w2,w21],[w65,w79,w3,w4,w2,w73],[w65,w79,w3,w4,w2,w136]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_11 : LevelN true s13_T 5 s13_d_5_11 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 11 [8870784065527242507,129347707]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_12 : List (List Nat) := [[w125,w65,w79,w3,w4,w2],[w79,w3,w4,w2,w15,w62],[w12,w79,w3,w4,w2,w62],[w65,w4,w2,w15,w21,w73],[w65,w3,w4,w67,w15,w21],[w65,w3,w4,w2,w74,w62],[w12,w65,w3,w4,w67,w21],[w65,w3,w4,w137,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_12 : LevelN true s13_T 5 s13_d_5_12 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 18 [17784873313319106827,159046140605248]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_13 : List (List Nat) := [[w65,w86,w3,w4,w2,w21],[w65,w87,w3,w4,w2],[w65,w3,w4,w2,w66,w21],[w65,w4,w2,w66,w21],[w65,w138,w3,w4,w2,w21],[w65,w3,w130,w4,w2,w21],[w65,w60,w3,w4,w2],[w63,w65,w3,w4,w15,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_13 : LevelN true s13_T 5 s13_d_5_13 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 16 [4545925696740923321,17247733528980]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_14 : List (List Nat) := [[w12,w63,w65,w3,w4,w21],[w65,w79,w3,w4,w2,w135],[w65,w3,w4,w2,w139],[w65,w124,w3,w4,w2,w140],[w65,w124,w79,w3,w4,w2],[w65,w141,w3,w4,w2,w21],[w65,w142,w3,w4,w2,w21],[w143,w65,w79,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_14 : LevelN true s13_T 5 s13_d_5_14 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 7 [6286518761728]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_15 : List (List Nat) := [[w65,w141,w79,w3,w4,w2],[w144,w65,w79,w3,w4,w2],[w65,w79,w3,w4,w2,w15],[w12,w65,w79,w3,w4,w2],[w65,w145,w3,w4,w2,w21],[w65,w3,w4,w2,w74],[w146,w3,w67,w2,w21,w62],[w0,w3,w147,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_15 : LevelN true s13_T 5 s13_d_5_15 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 15 [17328544687804120495,12309814657563687251]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_16 : List (List Nat) := [[w148,w3,w149,w2,w21,w62],[w81,w4,w2,w15,w21,w62],[w0,w4,w67,w15,w21,w73],[w84,w0,w3,w15,w21,w62],[w150,w0,w3,w2,w21,w62],[w0,w3,w149,w2,w74,w62],[w3,w4,w69,w15,w21,w62],[w0,w3,w4,w67,w74,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_16 : LevelN true s13_T 5 s13_d_5_16 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 17 [13978289369164936117,15582726700074881968,6]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_17 : List (List Nat) := [[w82,w4,w83,w2,w21,w62],[w3,w149,w83,w2,w21,w62],[w3,w4,w151,w2,w62],[w3,w4,w83,w67,w21,w62],[w3,w4,w152,w2,w21,w62],[w0,w3,w153,w4,w2,w62],[w12,w82,w0,w4,w67,w21],[w84,w12,w0,w3,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_17 : LevelN true s13_T 5 s13_d_5_17 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 27 [12253743769240668928,1229681386516856331,40265348569602166]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_18 : List (List Nat) := [[w12,w3,w4,w69,w21,w62],[w81,w59,w3,w4,w2,w62],[w59,w3,w4,w2,w62],[w81,w3,w45,w2,w21,w62],[w81,w3,w4,w67,w2,w21],[w58,w0,w3,w2,w21,w73],[w95,w0,w3,w2,w21,w62],[w3,w4,w2,w69,w21,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_18 : LevelN true s13_T 5 s13_d_5_18 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 22 [16192612954774773579,5814349107212038641,392922308264850703]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_19 : List (List Nat) := [[w87,w3,w4,w85,w2,w62],[w3,w45,w85,w2,w21,w62],[w3,w4,w85,w67,w2,w21],[w0,w86,w3,w45,w21,w62],[w154,w0,w87,w3,w2,w62],[w0,w87,w3,w45,w2,w62],[w0,w87,w3,w149,w2,w62],[w58,w82,w0,w3,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_19 : LevelN true s13_T 5 s13_d_5_19 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 16 [6152183516539881397,2321485530093631]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_20 : List (List Nat) := [[w82,w3,w4,w2,w69,w21],[w82,w126,w3,w4,w2,w21],[w155,w3,w2,w21,w62],[w58,w0,w3,w67,w2,w21],[w125,w58,w0,w3,w2,w21],[w3,w45,w2,w69,w21,w62],[w0,w45,w2,w66,w21,w62],[w126,w3,w45,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_20 : LevelN true s13_T 5 s13_d_5_20 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 8 [2236424114122248688,42494]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_21 : List (List Nat) := [[w156,w3,w157,w2,w21,w62],[w0,w3,w157,w67,w2,w21],[w125,w0,w3,w157,w2,w21],[w16,w3,w2,w69,w21,w62],[w16,w0,w2,w66,w21,w62],[w16,w126,w3,w2,w21,w62],[w88,w3,w2,w21,w62],[w84,w0,w3,w67,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_21 : LevelN true s13_T 5 s13_d_5_21 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 9 [18185416503954108689,241]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_22 : List (List Nat) := [[w158,w84,w0,w3,w21,w62],[w3,w149,w2,w69,w21,w62],[w0,w149,w2,w66,w21,w62],[w159,w3,w149,w2,w21,w62],[w156,w3,w113,w2,w21,w62],[w0,w3,w113,w67,w21,w62],[w158,w0,w3,w113,w21,w62],[w160,w3,w2,w69,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_22 : LevelN true s13_T 5 s13_d_5_22 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 6 [73030302815]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_23 : List (List Nat) := [[w160,w0,w2,w66,w21,w62],[w160,w159,w3,w2,w21,w62],[w3,w161,w2,w69,w21,w62],[w162,w3,w2,w69,w21,w62],[w3,w75,w67,w2,w21,w62],[w3,w75,w2,w69,w21,w62],[w3,w4,w36,w69,w21,w62],[w163,w3,w4,w69,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_23 : LevelN true s13_T 5 s13_d_5_23 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 13 [6891617481098919617,11774898461]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_24 : List (List Nat) := [[w0,w161,w2,w66,w21,w62],[w162,w0,w2,w66,w21,w62],[w164,w4,w2,w66,w21,w62],[w156,w4,w2,w66,w21,w62],[w0,w75,w2,w66,w21,w62],[w77,w0,w2,w66,w21,w62],[w110,w0,w161,w2,w21,w62],[w0,w165,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_24 : LevelN true s13_T 5 s13_d_5_24 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 15 [12916209055640260383,7346410233132963315,2879]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_25 : List (List Nat) := [[w68,w0,w3,w4,w2,w62],[w63,w126,w3,w4,w21,w62],[w68,w126,w3,w4,w2,w62],[w68,w3,w4,w2,w62],[w0,w76,w3,w4,w2,w62],[w3,w4,w43,w74,w62],[w166,w163,w3,w4,w21,w62],[w3,w167,w44,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_25 : LevelN true s13_T 5 s13_d_5_25 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 24 [3153629958329725727,18041171668046705439,6144027824308816821,104]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_26 : List (List Nat) := [[w3,w4,w44,w67,w21,w73],[w87,w3,w4,w44,w2,w62],[w82,w3,w4,w44,w67,w21],[w82,w4,w94,w2,w15,w62],[w3,w93,w94,w2,w62],[w3,w149,w94,w2,w15,w62],[w3,w4,w94,w67,w15,w62],[w3,w4,w94,w2,w129,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_26 : LevelN true s13_T 5 s13_d_5_26 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 30 [1796949110252091316,2644934701353136304,6560613651411275611,161878422559]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_27 : List (List Nat) := [[w12,w3,w149,w94,w2,w62],[w3,w45,w94,w2,w62,w73],[w3,w167,w94,w2,w62],[w3,w4,w94,w67,w2,w73],[w82,w59,w3,w4,w2,w62],[w82,w3,w45,w94,w2,w62],[w82,w3,w149,w94,w2,w62],[w82,w3,w4,w94,w67,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_27 : LevelN true s13_T 5 s13_d_5_27 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 26 [13092157780963696443,11893825725200990243,18559759325470523]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_28 : List (List Nat) := [[w125,w82,w3,w4,w94,w2],[w3,w45,w94,w53,w2,w62],[w168,w3,w45,w94,w2,w62],[w3,w161,w94,w2,w62],[w3,w45,w94,w2,w62,w119],[w58,w3,w45,w94,w2,w62],[w58,w3,w94,w2,w62],[w3,w45,w96,w94,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_28 : LevelN true s13_T 5 s13_d_5_28 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 22 [6587759494029855488,18329476713842170658,65620108065608]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_29 : List (List Nat) := [[w97,w3,w45,w94,w2,w62],[w84,w3,w94,w2,w62],[w3,w149,w94,w67,w2,w62],[w158,w3,w149,w94,w2,w62],[w3,w4,w94,w2,w66,w62],[w3,w169,w94,w2,w62],[w3,w130,w4,w94,w2,w62],[w130,w4,w94,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_29 : LevelN true s13_T 5 s13_d_5_29 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 30 [6582920406145283471,4262023400910982946,800245651618117042,528537395794143]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_30 : List (List Nat) := [[w3,w170,w94,w2,w62],[w3,w171,w94,w2,w62],[w3,w93,w100,w2,w21,w62],[w99,w3,w4,w15,w21,w62],[w3,w4,w100,w67,w15,w21],[w3,w4,w100,w2,w74,w62],[w13,w87,w4,w2,w15,w62],[w13,w82,w93,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_30 : LevelN true s13_T 5 s13_d_5_30 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 17 [17766479277720746843,1115681043089060712,219093245]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_31 : List (List Nat) := [[w13,w82,w4,w67,w15,w21],[w13,w82,w4,w2,w74,w62],[w13,w91,w3,w2,w21,w62],[w13,w84,w3,w15,w21,w62],[w13,w3,w149,w2,w74,w62],[w13,w3,w4,w67,w74,w62],[w13,w58,w3,w2,w21,w73],[w13,w95,w3,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_31 : LevelN true s13_T 5 s13_d_5_31 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 21 [15041476315844967455,808660630771196154,6868550251221355371,8952]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_32 : List (List Nat) := [[w81,w87,w3,w4,w2,w62],[w13,w154,w87,w3,w2,w62],[w13,w87,w3,w45,w2,w62],[w13,w87,w3,w149,w2,w62],[w13,w58,w82,w3,w2,w21],[w58,w3,w94,w2,w21,w62],[w13,w58,w3,w2,w101,w21],[w102,w13,w58,w3,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_32 : LevelN true s13_T 5 s13_d_5_32 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 18 [17676893209280973611,17523289967067859762,1921879490424]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_33 : List (List Nat) := [[w84,w3,w94,w2,w21,w62],[w3,w149,w2,w172,w21,w62],[w173,w3,w149,w2,w21,w62],[w13,w76,w3,w4,w2,w62],[w13,w76,w130,w4,w2,w62],[w174,w4,w2,w66,w21,w62],[w91,w3,w4,w2,w21,w73],[w104,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_33 : LevelN true s13_T 5 s13_d_5_33 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 9 [3143581333241522]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_34 : List (List Nat) := [[w91,w3,w93,w2,w21,w73],[w104,w3,w93,w2,w21,w62],[w104,w3,w2,w21,w62],[w3,w175,w2,w21,w62],[w90,w3,w4,w15,w21,w62],[w3,w167,w4,w2,w74,w62],[w90,w3,w167,w15,w21,w62],[w176,w3,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_34 : LevelN true s13_T 5 s13_d_5_34 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 18 [6948985015764776625,114464503783430]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_35 : List (List Nat) := [[w3,w167,w2,w74,w62],[w3,w106,w2,w21,w62],[w177,w3,w2,w74,w62],[w178,w4,w67,w15,w21,w73],[w3,w4,w67,w74,w73],[w3,w4,w137,w74,w62],[w3,w93,w179,w21,w62],[w3,w4,w179,w74,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_35 : LevelN true s13_T 5 s13_d_5_35 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 42 [4824679790303152856,17763745836594630879,229884147889225683,906437894387712]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_36 : List (List Nat) := [[w3,w93,w180,w2,w21,w62],[w109,w3,w4,w15,w21,w62],[w181,w3,w4,w2,w74,w62],[w86,w3,w93,w4,w21,w62],[w86,w3,w93,w21,w62],[w87,w3,w93,w4,w2,w62],[w87,w3,w93,w2,w62],[w10,w87,w3,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_36 : LevelN true s13_T 5 s13_d_5_36 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 27 [13022746506794308787,9714533943961406356,15472857736763321]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_37 : List (List Nat) := [[w3,w93,w182,w2,w21,w62],[w91,w82,w3,w93,w2,w21],[w110,w82,w4,w67,w15,w21],[w183,w82,w3,w4,w67,w21],[w82,w3,w4,w67,w74],[w3,w184,w4,w2,w62],[w3,w93,w185,w2,w62],[w91,w3,w184,w93,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_37 : LevelN true s13_T 5 s13_d_5_37 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 26 [17581559500529145011,16210256520315876966,1887538101613558]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_38 : List (List Nat) := [[w3,w184,w93,w2,w62],[w84,w3,w186,w4,w21,w62],[w3,w149,w4,w67,w74,w62],[w3,w4,w187,w74,w62],[w188,w4,w2,w74,w62],[w189,w4,w2,w74,w62],[w3,w4,w190,w74,w62],[w191,w4,w15,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_38 : LevelN true s13_T 5 s13_d_5_38 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 21 [16746825993478036315,524158698289]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_39 : List (List Nat) := [[w192,w4,w67,w15,w21,w62],[w3,w193,w194,w4,w2,w62],[w3,w193,w4,w2,w62],[w3,w194,w4,w67,w21,w62],[w195,w185,w4,w2,w15,w62],[w3,w185,w4,w67,w15,w62],[w160,w3,w4,w67,w74,w62],[w107,w3,w4,w67,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_39 : LevelN true s13_T 5 s13_d_5_39 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 13 [12732553606012018475,14564425665428]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_40 : List (List Nat) := [[w178,w3,w4,w67,w74,w62],[w110,w3,w4,w67,w74,w62],[w196,w3,w4,w67,w21,w62],[w183,w3,w161,w4,w21,w62],[w3,w161,w4,w67,w74,w62],[w3,w4,w67,w74,w197,w62],[w183,w198,w3,w4,w21,w62],[w198,w3,w4,w67,w74,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_40 : LevelN true s13_T 5 s13_d_5_40 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 7 [101551481025382]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_41 : List (List Nat) := [[w111,w4,w67,w15,w21,w62],[w3,w199,w4,w67,w21,w62],[w3,w4,w121,w67,w15,w62],[w162,w3,w4,w67,w74,w62],[w3,w167,w2,w200,w21],[w87,w3,w4,w2,w200],[w201,w3,w2,w21,w62],[w12,w3,w149,w202,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_41 : LevelN true s13_T 5 s13_d_5_41 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 22 [13165270209288778863,2190913283655994544,1915]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_42 : List (List Nat) := [[w12,w19,w3,w157,w21,w62],[w203,w3,w4,w2,w62],[w204,w3,w4,w2,w21,w73],[w19,w87,w3,w4,w2,w62],[w19,w3,w157,w2,w21,w62],[w3,w205,w4,w2,w21],[w153,w4,w2,w66,w62],[w12,w3,w4,w206,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_42 : LevelN true s13_T 5 s13_d_5_42 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 4 [350129]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_43 : List (List Nat) := [[w90,w12,w3,w167,w21,w62],[w110,w12,w4,w67,w21,w73],[w82,w3,w51,w4,w67,w21],[w110,w12,w82,w4,w67,w21],[w12,w82,w48,w4,w67,w21],[w12,w4,w207,w21,w62],[w12,w3,w47,w157,w21,w62],[w158,w12,w3,w185,w4,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_43 : LevelN true s13_T 5 s13_d_5_43 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 12 [549592308885831425]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_44 : List (List Nat) := [[w110,w107,w4,w67,w21,w62],[w110,w12,w4,w67,w200,w21],[w208,w209,w3,w4,w2,w21],[w58,w3,w210,w4,w2,w21],[w95,w3,w4,w67,w2,w21],[w3,w167,w2,w211,w62],[w212,w4,w2,w21,w73],[w213,w4,w67,w2,w21,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_44 : LevelN true s13_T 5 s13_d_5_44 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 15 [1130414020657376575,153]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_45 : List (List Nat) := [[w3,w4,w214,w67,w2,w21],[w3,w167,w2,w215,w62],[w108,w3,w4,w67,w2,w21],[w216,w3,w4,w67,w2,w21],[w111,w4,w67,w2,w21,w73],[w3,w4,w121,w67,w2,w73],[w3,w4,w217,w67,w2,w21],[w82,w209,w3,w4,w179,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_45 : LevelN true s13_T 5 s13_d_5_45 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 8 [4010334271616612]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_46 : List (List Nat) := [[w82,w87,w3,w4,w179],[w208,w87,w3,w4,w2],[w181,w87,w3,w4,w2,w62],[w218,w3,w2,w21,w62],[w3,w45,w219,w114,w21,w62],[w3,w220,w219,w2,w21,w62],[w3,w4,w221,w114,w21,w62],[w3,w4,w222,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_46 : LevelN true s13_T 5 s13_d_5_46 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 5 [129393078]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_47 : List (List Nat) := [[w3,w223,w219,w2,w21,w62],[w3,w4,w224,w2,w21,w62],[w3,w4,w219,w2,w225,w62],[w87,w3,w45,w219,w2,w62],[w87,w3,w4,w221,w2,w62],[w87,w3,w4,w226,w62],[w181,w3,w227,w21,w62],[w87,w3,w4,w227,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_47 : LevelN true s13_T 5 s13_d_5_47 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 12 [1495345082882385]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_48 : List (List Nat) := [[w181,w218,w3,w2,w21,w62],[w181,w4,w2,w66,w21,w62],[w181,w3,w153,w4,w2,w62],[w109,w3,w4,w114,w21,w62],[w181,w3,w45,w114,w21,w62],[w181,w3,w4,w2,w225,w62],[w181,w86,w3,w45,w21,w62],[w228,w87,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_48 : LevelN true s13_T 5 s13_d_5_48 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 13 [556330177510586768]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_49 : List (List Nat) := [[w109,w87,w3,w4,w2,w62],[w65,w181,w87,w3,w4,w2],[w181,w87,w3,w45,w2,w62],[w16,w181,w87,w3,w2,w62],[w125,w82,w109,w3,w4,w21],[w82,w181,w3,w113,w2,w21],[w82,w3,w4,w2,w229,w21],[w181,w3,w113,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_49 : LevelN true s13_T 5 s13_d_5_49 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 2 [149]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_50 : List (List Nat) := [[w87,w4,w2,w66,w62],[w230,w3,w4,w114,w21,w62],[w230,w87,w3,w4,w2,w62],[w231,w3,w4,w21,w62],[w87,w3,w45,w4,w114,w62],[w87,w3,w220,w4,w2,w62],[w87,w3,w4,w2,w114,w232],[w160,w87,w3,w4,w2,w114]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_50 : LevelN true s13_T 5 s13_d_5_50 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 8 [368357744022869]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_51 : List (List Nat) := [[w82,w3,w4,w187,w114,w21],[w82,w3,w4,w2,w112,w21],[w82,w3,w113,w4,w114,w21],[w82,w3,w233,w4,w2,w21],[w87,w3,w234,w2,w62],[w86,w3,w223,w4,w21,w62],[w87,w3,w223,w4,w2,w62],[w86,w3,w223,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_51 : LevelN true s13_T 5 s13_d_5_51 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 8 [167716477792335]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_52 : List (List Nat) := [[w87,w3,w223,w2,w62],[w86,w87,w3,w45,w4,w62],[w82,w235,w3,w4,w2,w21],[w82,w86,w3,w4,w187,w21],[w82,w86,w3,w113,w4,w21],[w58,w86,w3,w4,w21],[w86,w3,w171,w4,w21,w62],[w87,w3,w4,w236,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_52 : LevelN true s13_T 5 s13_d_5_52 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 13 [10572049747189257624,8]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_53 : List (List Nat) := [[w237,w87,w3,w4,w2,w62],[w87,w3,w4,w222,w2,w62],[w8,w82,w87,w4,w2,w62],[w238,w87,w3,w4,w2,w62],[w82,w87,w3,w4,w187,w2],[w82,w87,w3,w113,w4,w2],[w239,w87,w3,w4,w2,w62],[w240,w87,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_53 : LevelN true s13_T 5 s13_d_5_53 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 9 [12776436129871919915,176]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_54 : List (List Nat) := [[w115,w3,w241,w4,w2,w62],[w242,w115,w3,w4,w2,w62],[w115,w87,w3,w45,w2,w62],[w16,w115,w87,w3,w2,w62],[w87,w3,w4,w243,w2,w62],[w87,w3,w4,w244,w2,w62],[w245,w87,w3,w45,w2,w62],[w87,w3,w246,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_54 : LevelN true s13_T 5 s13_d_5_54 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 6 [40724161903]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_55 : List (List Nat) := [[w154,w247,w3,w4,w2,w62],[w248,w87,w3,w4,w2,w62],[w87,w3,w117,w4,w2,w62],[w87,w3,w117,w2,w62],[w249,w87,w3,w2,w62],[w87,w3,w250,w4,w2,w62],[w87,w3,w4,w2,w251],[w87,w4,w2,w116,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_55 : LevelN true s13_T 5 s13_d_5_55 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 10 [136679670202459800]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_56 : List (List Nat) := [[w252,w87,w3,w4,w2,w62],[w253,w87,w3,w4,w2,w62],[w87,w45,w4,w53,w2,w62],[w87,w4,w53,w2,w62],[w8,w87,w45,w4,w2,w62],[w8,w87,w4,w2,w62],[w87,w3,w45,w4,w2,w119],[w58,w87,w3,w45,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_56 : LevelN true s13_T 5 s13_d_5_56 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 17 [5717238728778873723,9868037184239995123]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_57 : List (List Nat) := [[w58,w87,w3,w4,w2],[w254,w3,w4,w2,w62],[w255,w3,w4,w2,w62],[w84,w87,w3,w4,w2,w62],[w87,w3,w113,w4,w2,w62],[w110,w87,w4,w2,w62],[w198,w87,w3,w4,w2,w62],[w87,w3,w171,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_57 : LevelN true s13_T 5 s13_d_5_57 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 14 [13149254609073094553,621463]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_58 : List (List Nat) := [[w3,w4,w222,w2,w256,w62],[w48,w4,w222,w2,w21,w62],[w35,w4,w222,w2,w21,w62],[w3,w4,w222,w67,w2,w21],[w125,w3,w4,w222,w2,w21],[w3,w45,w4,w257,w2,w62],[w3,w4,w257,w2,w62],[w58,w82,w4,w53,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_58 : LevelN true s13_T 5 s13_d_5_58 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 4 [2421009]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_59 : List (List Nat) := [[w87,w4,w53,w2,w21,w62],[w8,w82,w4,w2,w21,w119],[w8,w58,w82,w4,w2,w21],[w82,w258,w4,w2,w21,w62],[w8,w82,w4,w67,w2,w21],[w125,w8,w82,w4,w2,w21],[w3,w259,w4,w2,w62],[w3,w260,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_59 : LevelN true s13_T 5 s13_d_5_59 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 5 [2297893711]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_60 : List (List Nat) := [[w238,w3,w4,w2,w256,w62],[w35,w238,w4,w2,w21,w62],[w238,w3,w4,w67,w2,w21],[w125,w238,w3,w4,w2,w21],[w3,w261,w4,w2,w62],[w82,w4,w187,w2,w262,w21],[w82,w3,w113,w4,w2,w256],[w35,w82,w113,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_60 : LevelN true s13_T 5 s13_d_5_60 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 4 [7794697]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_61 : List (List Nat) := [[w82,w3,w113,w47,w2,w21],[w82,w4,w2,w66,w197,w21],[w110,w108,w4,w67,w2,w21],[w110,w82,w4,w67,w179,w21],[w3,w4,w263,w2,w21,w119],[w8,w264,w4,w2,w21,w62],[w8,w265,w4,w2,w21,w62],[w125,w3,w4,w263,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_61 : LevelN true s13_T 5 s13_d_5_61 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 3 [115603311]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_62 : List (List Nat) := [[w266,w3,w4,w2,w21,w62],[w8,w130,w4,w2,w21,w62],[w58,w191,w3,w4,w21,w62],[w58,w3,w4,w2,w66,w21],[w58,w267,w3,w4,w2,w21],[w58,w3,w130,w4,w2,w21],[w76,w3,w45,w4,w2,w62],[w268,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_62 : LevelN true s13_T 5 s13_d_5_62 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 11 [17673522670783821935,4520070]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_63 : List (List Nat) := [[w269,w3,w4,w2,w62],[w125,w212,w3,w4,w2,w21],[w212,w124,w3,w4,w2,w21],[w212,w269,w3,w4,w2],[w213,w4,w2,w66,w21,w62],[w270,w3,w4,w2,w21,w62],[w213,w3,w170,w2,w21,w62],[w3,w271,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_63 : LevelN true s13_T 5 s13_d_5_63 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 22 [8897872304149170955,294980759793115799]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_64 : List (List Nat) := [[w272,w3,w4,w2,w21,w62],[w16,w76,w3,w4,w2,w62],[w3,w273,w149,w4,w2,w62],[w84,w3,w273,w4,w2,w62],[w48,w274,w4,w2,w21,w62],[w3,w273,w4,w2,w62],[w84,w212,w3,w4,w2,w21],[w84,w3,w4,w66,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_64 : LevelN true s13_T 5 s13_d_5_64 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 8 [2138734507777]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_65 : List (List Nat) := [[w84,w3,w275,w4,w21,w62],[w192,w4,w2,w66,w21,w62],[w3,w113,w4,w276,w2,w62],[w3,w4,w276,w2,w62],[w3,w185,w4,w277,w2,w62],[w3,w278,w185,w4,w2,w62],[w3,w185,w4,w279,w2,w62],[w3,w185,w4,w2,w66,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_65 : LevelN true s13_T 5 s13_d_5_65 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 8 [161878540951]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_66 : List (List Nat) := [[w3,w275,w185,w4,w2,w62],[w3,w171,w185,w2,w62],[w3,w280,w4,w2,w21,w62],[w120,w3,w4,w2,w21,w62],[w178,w3,w75,w2,w21,w62],[w120,w4,w2,w66,w21,w62],[w120,w4,w2,w21,w62],[w178,w75,w2,w66,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_66 : LevelN true s13_T 5 s13_d_5_66 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 5 [356276055857]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_67 : List (List Nat) := [[w110,w3,w75,w2,w21,w62],[w281,w4,w2,w66,w21,w62],[w3,w75,w2,w197,w21,w62],[w111,w4,w2,w66,w21,w62],[w3,w92,w4,w2,w21,w62],[w3,w4,w121,w2,w66,w62],[w162,w3,w75,w2,w21,w62],[w3,w75,w67,w61,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_67 : LevelN true s13_T 5 s13_d_5_67 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 21 [4548718289141311592,10877810547514339707,959]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_68 : List (List Nat) := [[w90,w3,w75,w67,w21,w62],[w3,w75,w67,w2,w21,w71],[w91,w3,w75,w67,w2,w21],[w3,w75,w282,w2,w21,w62],[w283,w3,w75,w2,w21,w62],[w3,w75,w36,w67,w21,w62],[w163,w3,w75,w67,w21,w62],[w283,w77,w3,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_68 : LevelN true s13_T 5 s13_d_5_68 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 6 [587704935409]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_69 : List (List Nat) := [[w163,w77,w3,w67,w21,w62],[w90,w3,w4,w66,w21,w62],[w91,w3,w4,w2,w66,w21],[w77,w3,w75,w2,w21,w62],[w48,w75,w2,w66,w21,w62],[w90,w3,w75,w66,w21,w62],[w91,w3,w75,w2,w66,w21],[w3,w75,w2,w284,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_69 : LevelN true s13_T 5 s13_d_5_69 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 12 [12873246742911324207,317730564]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_70 : List (List Nat) := [[w3,w4,w122,w2,w66,w62],[w77,w3,w2,w66,w285,w62],[w77,w3,w122,w2,w66,w62],[w77,w48,w2,w66,w21,w62],[w77,w3,w2,w284,w21,w62],[w3,w4,w67,w179,w200,w21],[w110,w3,w153,w4,w2,w62],[w110,w120,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_70 : LevelN true s13_T 5 s13_d_5_70 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 10 [681880322725063279]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_71 : List (List Nat) := [[w110,w153,w4,w2,w62],[w110,w283,w48,w4,w2,w62],[w110,w48,w4,w36,w67,w62],[w281,w3,w161,w2,w21,w62],[w286,w3,w2,w21,w62],[w109,w3,w130,w4,w21,w62],[w287,w76,w3,w4,w2,w62],[w288,w76,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_71 : LevelN true s13_T 5 s13_d_5_71 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 17 [7129680584191219320,74733856380239]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_72 : List (List Nat) := [[w76,w3,w4,w289,w2,w62],[w290,w76,w3,w4,w2,w62],[w242,w76,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_72 : LevelN true s13_T 5 s13_d_5_72 := levelStep_fast (nl := 98) (nx := s13_x_4) (decHints s13_P 2 [3765]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_5 : List (List Nat) := ((((((s13_d_5_0 ++ s13_d_5_1) ++ (s13_d_5_2 ++ s13_d_5_3)) ++ ((s13_d_5_4 ++ s13_d_5_5) ++ (s13_d_5_6 ++ (s13_d_5_7 ++ s13_d_5_8)))) ++ (((s13_d_5_9 ++ s13_d_5_10) ++ (s13_d_5_11 ++ s13_d_5_12)) ++ ((s13_d_5_13 ++ s13_d_5_14) ++ (s13_d_5_15 ++ (s13_d_5_16 ++ s13_d_5_17))))) ++ ((((s13_d_5_18 ++ s13_d_5_19) ++ (s13_d_5_20 ++ s13_d_5_21)) ++ ((s13_d_5_22 ++ s13_d_5_23) ++ (s13_d_5_24 ++ (s13_d_5_25 ++ s13_d_5_26)))) ++ (((s13_d_5_27 ++ s13_d_5_28) ++ (s13_d_5_29 ++ s13_d_5_30)) ++ ((s13_d_5_31 ++ s13_d_5_32) ++ (s13_d_5_33 ++ (s13_d_5_34 ++ s13_d_5_35)))))) ++ (((((s13_d_5_36 ++ s13_d_5_37) ++ (s13_d_5_38 ++ s13_d_5_39)) ++ ((s13_d_5_40 ++ s13_d_5_41) ++ (s13_d_5_42 ++ (s13_d_5_43 ++ s13_d_5_44)))) ++ (((s13_d_5_45 ++ s13_d_5_46) ++ (s13_d_5_47 ++ s13_d_5_48)) ++ ((s13_d_5_49 ++ s13_d_5_50) ++ (s13_d_5_51 ++ (s13_d_5_52 ++ s13_d_5_53))))) ++ ((((s13_d_5_54 ++ s13_d_5_55) ++ (s13_d_5_56 ++ s13_d_5_57)) ++ ((s13_d_5_58 ++ s13_d_5_59) ++ (s13_d_5_60 ++ (s13_d_5_61 ++ s13_d_5_62)))) ++ (((s13_d_5_63 ++ s13_d_5_64) ++ (s13_d_5_65 ++ (s13_d_5_66 ++ s13_d_5_67))) ++ ((s13_d_5_68 ++ s13_d_5_69) ++ (s13_d_5_70 ++ (s13_d_5_71 ++ s13_d_5_72)))))))
set_option maxRecDepth 16384 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_0 s13_l_5_1) (LevelN_append s13_l_5_2 s13_l_5_3)) (LevelN_append (LevelN_append s13_l_5_4 s13_l_5_5) (LevelN_append s13_l_5_6 (LevelN_append s13_l_5_7 s13_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_9 s13_l_5_10) (LevelN_append s13_l_5_11 s13_l_5_12)) (LevelN_append (LevelN_append s13_l_5_13 s13_l_5_14) (LevelN_append s13_l_5_15 (LevelN_append s13_l_5_16 s13_l_5_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_18 s13_l_5_19) (LevelN_append s13_l_5_20 s13_l_5_21)) (LevelN_append (LevelN_append s13_l_5_22 s13_l_5_23) (LevelN_append s13_l_5_24 (LevelN_append s13_l_5_25 s13_l_5_26)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_27 s13_l_5_28) (LevelN_append s13_l_5_29 s13_l_5_30)) (LevelN_append (LevelN_append s13_l_5_31 s13_l_5_32) (LevelN_append s13_l_5_33 (LevelN_append s13_l_5_34 s13_l_5_35)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_36 s13_l_5_37) (LevelN_append s13_l_5_38 s13_l_5_39)) (LevelN_append (LevelN_append s13_l_5_40 s13_l_5_41) (LevelN_append s13_l_5_42 (LevelN_append s13_l_5_43 s13_l_5_44)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_45 s13_l_5_46) (LevelN_append s13_l_5_47 s13_l_5_48)) (LevelN_append (LevelN_append s13_l_5_49 s13_l_5_50) (LevelN_append s13_l_5_51 (LevelN_append s13_l_5_52 s13_l_5_53))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_54 s13_l_5_55) (LevelN_append s13_l_5_56 s13_l_5_57)) (LevelN_append (LevelN_append s13_l_5_58 s13_l_5_59) (LevelN_append s13_l_5_60 (LevelN_append s13_l_5_61 s13_l_5_62)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_63 s13_l_5_64) (LevelN_append s13_l_5_65 (LevelN_append s13_l_5_66 s13_l_5_67))) (LevelN_append (LevelN_append s13_l_5_68 s13_l_5_69) (LevelN_append s13_l_5_70 (LevelN_append s13_l_5_71 s13_l_5_72)))))))
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 579 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := [[w20,w0,w3,w67,w2,w21,w62],[w291,w3,w4,w2,w21,w62],[w291,w3,w4,w2,w21],[w23,w3,w4,w61,w21,w62],[w3,w4,w2,w61,w21,w62,w71],[w3,w4,w2,w61,w21,w71],[w65,w3,w4,w2,w61,w21,w62],[w65,w3,w4,w2,w61,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 209 [8302137493289979923,2166759259548363531,12042082109443643303,8494173734370244985,1238772546291321630,1201856427744211377,18238347107588235281,75132524864583591,12960570689162219761,16155603571914830256,1950341229799550485,2237069508904722874,15727696832457980579,16930925128045818672,12222628282359160592,1124370759614003627,12971901035344315,17418412329498903521,2713299235]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w0,w3,w4,w67,w61,w21,w62],[w125,w0,w3,w4,w61,w21,w62],[w0,w3,w4,w2,w64,w62],[w0,w3,w4,w2,w70,w21,w62],[w3,w4,w61,w21,w62,w71],[w3,w4,w61,w21,w71],[w65,w3,w4,w61,w21,w62],[w65,w3,w4,w61,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 181 [4681807995108924625,5412724284474739472,3722900792015838577,13447949383093967523,6584895939453596144,4193961462086740586,1183760879233864223,3319170839759413266,15737250234201530624,1975723556068380077,495680602029416811,15779199238780763931,15123451488319183789,13767058875092103984,16213273126934671792,1992666552995656177,7204257535838248990,3320806857426021915,728206195115630096]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w0,w3,w4,w64,w61,w62],[w0,w3,w4,w70,w61,w21,w62],[w127,w0,w3,w4,w61,w21,w62],[w3,w4,w61,w21,w62,w73],[w82,w3,w4,w61,w21,w62],[w63,w0,w3,w4,w2,w21,w62],[w23,w3,w4,w2,w21,w62,w71],[w23,w3,w4,w2,w21,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 168 [15754927864537311418,2283882069397732015,18022188943065897837,17752945574313531984,13902982536541507521,2075731590164957,338134005159323142,30230089567495755,7738982093609545990,434085022746240619,1327925403301470214,6987722911042105778,12595024379177564740,12806560851597240231,1946365508114997488,12011570176442]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := [[w23,w65,w3,w4,w2,w21,w62],[w23,w65,w3,w4,w2,w21],[w23,w0,w3,w4,w67,w21,w62],[w125,w23,w0,w3,w4,w21,w62],[w63,w23,w0,w3,w4,w21,w62],[w128,w23,w0,w3,w4,w21,w62],[w23,w3,w4,w21,w62,w71],[w23,w3,w4,w21,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 127 [2267468376952091815,16184453384550131198,6893484884163771921,13410345377563013564,11959378567796691873,3531239093633617247,1945851218424979436,1203579574734082095,12082817033171889373,1946646854843621543,1954018942388385582,16149374917416034746,8081403413]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := [[w23,w65,w3,w4,w21,w62],[w23,w65,w3,w4,w21],[w63,w3,w4,w2,w21,w62],[w132,w3,w4,w2,w21,w62],[w23,w3,w4,w15,w21,w62],[w12,w23,w3,w4,w21,w62],[w23,w3,w4,w2,w21,w62,w73],[w82,w23,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 202 [1288218882850400167,17415858952584502046,4548102489653645633,13410345377558445993,1337338308355809441,1308108165393539102,8327005138767999266,538592992608866809,797580482331152435,10923368378631138091,743644451104847024,72516116678379264,10349755350419356160,3346456068712230052,2517696029185739386,9134864655292449652,10849021601387272826,219149812]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := [[w23,w3,w4,w67,w21,w62],[w23,w3,w4,w21,w62,w136],[w125,w23,w3,w4,w21,w62],[w158,w23,w3,w4,w21,w62],[w63,w23,w3,w4,w21,w62],[w23,w3,w4,w21,w62,w292],[w128,w23,w3,w4,w21,w62],[w23,w132,w3,w4,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 193 [523674785089328947,17723229649903779343,11577232469638185217,1238061589412774304,1657332430179075953,769288620178121447,3996029289907622058,16210433580494532787,1979174806335484719,17014165221060376439,768566079700254583,16692400763687672330,8148982081091243778,2207942411944426030,4690580083289407,32182859681]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := [[w23,w3,w4,w21,w62,w73],[w82,w23,w3,w4,w21,w62],[w293,w3,w4,w2,w21,w62],[w293,w3,w4,w21,w62],[w65,w3,w4,w2,w21,w71],[w0,w3,w4,w67,w2,w21,w71],[w0,w3,w4,w123,w2,w21,w62],[w0,w3,w4,w123,w2,w21,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelN true s13_T 6 s13_d_6_6 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 176 [2949434618873375,283588370022636,1219484456796141339,1952019185755336960,13842662479679717999,8264869743365926414,10926549762289210167,135556189715829216,1229557497670787422,1948711713923601424,1229501694656593694,12302150761995833824,1108150494688295195,8195724558141588473,17370964773142032991,17316223985173721344,4116]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := [[w3,w4,w2,w15,w21,w71],[w12,w3,w4,w2,w21,w71],[w124,w0,w3,w4,w2,w21,w62],[w65,w79,w0,w3,w4,w2,w62],[w79,w0,w3,w4,w2,w62],[w65,w0,w3,w4,w67,w2,w21],[w125,w65,w0,w3,w4,w2,w21],[w63,w65,w0,w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelN true s13_T 6 s13_d_6_7 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 146 [72480908170526720,9824304312501667840,72075771489295131,9223513342487530112,9156136122110707712,8888710501865058174,13094144720972083391,8870784476939784375,18311490379532119886,10930434684655205185,1475873888261798876,238591794668971249,18023195709191287041,9867861842199728053,39722219023]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_8 : List (List Nat) := [[w65,w124,w0,w3,w4,w2,w21],[w65,w79,w0,w3,w4,w2],[w65,w3,w4,w2,w135,w21,w62],[w65,w124,w3,w4,w2,w21,w62],[w124,w3,w4,w2,w21,w62],[w65,w79,w3,w4,w2,w62],[w79,w3,w4,w2,w62],[w65,w3,w4,w2,w15,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_8 : LevelN true s13_T 6 s13_d_6_8 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 175 [17383630793666925423,6577216706590743493,8888834059753061243,18383547972311080766,17777741256040807208,4969606953415317894,8152096159898381217,3391618674835794807,827302895223828725,17980332733624981433,8905577689680608068,11128179146958273433,833367900687481099,15855779123865292985,827356076009533051,795896565888039179,4122235443338066299,7998686985981442739,10632889286572]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_9 : List (List Nat) := [[w12,w65,w3,w4,w2,w21,w62],[w65,w3,w4,w2,w21,w73],[w82,w65,w3,w4,w2,w21],[w65,w3,w4,w67,w2,w21],[w65,w3,w4,w2,w21,w136],[w125,w65,w3,w4,w2,w21],[w158,w65,w3,w4,w2,w21],[w63,w65,w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_9 : LevelN true s13_T 6 s13_d_6_9 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 220 [17707999226252334245,13055692277220903638,12328886240645519089,10500894225904697601,8041899514087344411,40668708592130462,1376206548987083076,13805994705650159929,10380829507005778185,16085718085469006251,6888538211541363969,4692341707938451,4123401932446022033,11099527077037536095,11056875472649455888,11238943495812721047,13373833788354789529,11139973631921068433,660015640350]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_10 : List (List Nat) := [[w65,w3,w4,w2,w135,w21],[w294,w65,w3,w4,w2,w21],[w65,w124,w3,w4,w2,w21],[w65,w79,w3,w4,w2],[w65,w3,w4,w2,w15,w21],[w12,w65,w3,w4,w2,w21],[w146,w3,w2,w21,w62],[w0,w3,w43,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_10 : LevelN true s13_T 6 s13_d_6_10 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 208 [11582129797566802345,11072554536378892704,11072400469049543072,11140096858252743097,11141640852205050537,773087565858283002,8150945352235159553,8905790846200295865,17977165720319515515,18008761843716946907,10339134390247465245,17793923302762722748,11736657644399598234,11736398333051252896,11149393270857125659,12392385665907556618,77161392272634298,7521151435352508158,2306146337556236315,2364439860241650]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_11 : List (List Nat) := [[w0,w3,w295,w2,w21,w62],[w0,w3,w1,w67,w2,w21,w62],[w148,w3,w4,w2,w21,w62],[w0,w4,w2,w15,w21,w62,w73],[w0,w3,w149,w2,w15,w21,w62],[w0,w3,w4,w67,w15,w21,w62],[w0,w3,w4,w2,w74,w62],[w0,w3,w4,w2,w129,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_11 : LevelN true s13_T 6 s13_d_6_11 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 120 [17449307738219995170,2450544319416127239,804784284962525441,12694787396741403721,5404323743507292067,2157532028115279247,13051275718144872274,13428877283897929603,12735721980858901848,7780678020349605558,18074299535115243983,1646497875297778268,2]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_12 : List (List Nat) := [[w3,w4,w83,w2,w21,w62],[w296,w0,w3,w4,w2,w21,w62],[w12,w82,w0,w4,w2,w21,w62],[w12,w0,w3,w149,w2,w21,w62],[w12,w0,w3,w4,w67,w21,w62],[w81,w3,w4,w2,w21,w62],[w0,w3,w45,w2,w21,w62,w73],[w0,w3,w4,w67,w2,w21,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_12 : LevelN true s13_T 6 s13_d_6_12 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 131 [10022566357206503499,13280867135947219233,7849978817259064100,16787524474264271403,2157701507756187531,17296191419569436386,1049194609862266663,4904463909558712527,1948777944132362577,1222991946962636331,716072602476552225,17338676817378020016,2519818827292602780,14907890161910]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_13 : List (List Nat) := [[w0,w3,w4,w137,w2,w21,w62],[w82,w3,w4,w85,w2,w21,w62],[w3,w4,w85,w2,w21,w62],[w0,w86,w3,w4,w2,w21,w62],[w82,w0,w87,w3,w4,w2,w62],[w0,w87,w3,w4,w2,w62],[w82,w0,w3,w45,w2,w21,w62],[w82,w0,w3,w149,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_13 : LevelN true s13_T 6 s13_d_6_13 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 130 [369697148124950881,4683748028776772017,116814391999004737,12876548585494274108,1590829082085494816,18172551243694528359,827422180942093228,7473641494993221561,8897748329211586367,3593726800061762248,13605229050812136285,17811669584794687991,5534742665374791100,5]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_14 : List (List Nat) := [[w82,w0,w3,w4,w67,w2,w21],[w125,w82,w0,w3,w4,w2,w21],[w0,w3,w53,w2,w21,w62],[w58,w0,w3,w2,w21,w62],[w0,w3,w45,w67,w2,w21,w62],[w125,w0,w3,w45,w2,w21,w62],[w0,w3,w157,w2,w21,w62],[w16,w0,w3,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_14 : LevelN true s13_T 6 s13_d_6_14 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 84 [9220546915846783647,2094002029147053826,2472544447856857419,1231383827467014488,18230236889633198427,1169230990580865883,18226932012292238578,2383495554571362338,16089656311848847858,911035538497]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_15 : List (List Nat) := [[w125,w16,w0,w3,w2,w21,w62],[w0,w3,w297,w2,w21,w62],[w84,w0,w3,w2,w21,w62],[w0,w3,w149,w67,w2,w21,w62],[w158,w0,w3,w149,w2,w21,w62],[w0,w3,w113,w2,w21,w62],[w160,w0,w3,w67,w2,w21,w62],[w158,w160,w0,w3,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_15 : LevelN true s13_T 6 s13_d_6_15 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 82 [1890176895153200929,1307562334161073424,1563049491079173457,4706788585772095473,9160606767218053599,2400945547189231092,1234652624794365442,9592092707487610239,11464565820198723393,43846]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_16 : List (List Nat) := [[w0,w3,w4,w2,w69,w21,w62],[w3,w4,w67,w2,w69,w21,w62],[w3,w4,w2,w69,w21,w62],[w298,w3,w4,w67,w2,w21,w62],[w0,w3,w4,w2,w66,w21,w62],[w0,w4,w67,w2,w66,w21,w62],[w0,w4,w2,w66,w21,w62],[w110,w0,w4,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_16 : LevelN true s13_T 6 s13_d_6_16 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 120 [1327758078614585293,10735545633002615058,10157624727095714269,16074505921817956946,2387370635767445057,5211191594354233823,2161536364881124561,804784287577397766,1388300365263339763,8584239944317144928,1113884698921705367,7052420666929698292,13804464234320764403,2474198018855746041,15526708723298230751,2583262982]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_17 : List (List Nat) := [[w0,w3,w161,w67,w2,w21,w62],[w162,w0,w3,w67,w2,w21,w62],[w299,w3,w4,w2,w21,w62],[w300,w0,w4,w2,w21,w62],[w0,w126,w3,w4,w2,w21,w62],[w126,w3,w4,w2,w21,w62],[w0,w3,w130,w4,w2,w21,w62],[w159,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_17 : LevelN true s13_T 6 s13_d_6_17 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 170 [2999267548070803791,5329305486391833727,2387807230919201247,12876548559837665810,12158217860227010976,11578959371154302245,5380317951329739844,1237099752776798011,1306365233097957855,2159377193876177143,3113661608306346934,12948160155771538219,2159548447963609779,8716219256291372004,3684434198217795828,3101592161126261266,2160223281505438507,1063388599079264069]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_18 : List (List Nat) := [[w3,w93,w1,w2,w21,w62],[w3,w4,w43,w15,w21,w62],[w3,w4,w1,w2,w74,w62],[w19,w3,w1,w2,w21,w62],[w12,w3,w4,w43,w21,w62],[w3,w167,w1,w2,w21,w62],[w3,w4,w295,w2,w21,w73],[w181,w3,w1,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_18 : LevelN true s13_T 6 s13_d_6_18 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 155 [12914548108893884705,340104805239535284,12837990901098754891,16842230515999703076,11193005659481757056,6247912819260079007,3755421624828450904,3828627828795007457,14970974069007026,12709264870073308800,361484239989922560,11457475212604351056,134618645]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_19 : List (List Nat) := [[w87,w3,w4,w1,w2,w62],[w82,w3,w4,w295,w2,w21],[w3,w4,w147,w2,w21,w62],[w301,w3,w4,w2,w21,w62],[w3,w4,w43,w21,w62,w136],[w125,w3,w4,w43,w21,w62],[w302,w3,w4,w2,w21,w62],[w166,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_19 : LevelN true s13_T 6 s13_d_6_19 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 188 [7312547157722617099,12845710896974366053,6918936699951469602,2406760653449290998,9833440954197444641,7072396761135920467,9360329294545103659,11199215762959342438,8683540973941524920,4995765669615672219,2536215652087632417,2599176223402256008,4265510327949134658,616819285375223867]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_20 : List (List Nat) := [[w3,w4,w303,w2,w21,w62],[w130,w4,w1,w2,w21,w62],[w3,w4,w304,w2,w21,w62],[w3,w4,w305,w2,w21,w62],[w3,w4,w44,w2,w21,w62,w73],[w82,w3,w4,w44,w2,w21,w62],[w3,w4,w306,w2,w21,w62],[w307,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_20 : LevelN true s13_T 6 s13_d_6_20 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 161 [3612204741941428982,5859820995886123811,13066725082180882753,2406633129296544848,3686243758879418145,3612205113955923554,13165748451589950243,12986028509802498489,8614105754602293752,5859704254729712095,3501393347211632929,3110592213421269251,2006611723]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_21 : List (List Nat) := [[w3,w4,w44,w67,w21,w62],[w158,w3,w4,w44,w21,w62],[w3,w4,w94,w2,w15,w62],[w12,w3,w4,w94,w2,w62],[w3,w4,w94,w2,w62,w73],[w82,w3,w4,w94,w2,w62],[w3,w45,w94,w2,w62],[w3,w149,w94,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_21 : LevelN true s13_T 6 s13_d_6_21 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 248 [4774416874607673395,10025576319481575282,339094061895071610,16481743006012014619,8205317394276523938,12734610717527483574,13290649856570825633,1990784695452475568,11532040838384910347,737213340549247456,3314842955498392320,4470702377635274507,792810215206597295,809225034700694016,11460304270325432207,2157478337277112334,16071128194177163511,409927632417653121,8205278897391667071,2459952617786701246,9358298984717254491,9358264153027386870,8218499231215914488,409927689036872251,12724672190517997579,12733278962863693568,3062975492261644277,16077299934832626466,220030917720961]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_22 : List (List Nat) := [[w3,w4,w308,w94,w2,w62],[w309,w3,w4,w94,w2,w62],[w3,w4,w96,w94,w2,w62],[w97,w3,w4,w94,w2,w62],[w3,w4,w94,w67,w2,w62],[w3,w4,w94,w2,w62,w136],[w125,w3,w4,w94,w2,w62],[w158,w3,w4,w94,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_22 : LevelN true s13_T 6 s13_d_6_22 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 202 [12851901945053118896,3317775435059379056,2453066519781957818,16193270852584059058,121609334544186017,12810631935465491211,12803801958570500832,1005904370908990208,12745384517075602179,4470698494758334647,12626698022023601648,6568639949426925042,12951087949205414834,840662266883912112,6560350109652683275,801836494766595851,17343377608110291486,12682330823083423773,12795253598458093744,4258186368078033632,3071641865965931323,13410324586650061346,7838548076292448480,49941187339]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_23 : List (List Nat) := [[w3,w4,w100,w2,w15,w21,w62],[w12,w3,w4,w100,w2,w21,w62],[w99,w3,w4,w2,w21,w62],[w3,w4,w100,w67,w2,w21],[w125,w3,w4,w100,w2,w21],[w13,w310,w3,w2,w21,w62],[w13,w311,w3,w2,w21,w62],[w13,w20,w3,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_23 : LevelN true s13_T 6 s13_d_6_23 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 110 [14067355304050528735,5355846030403259123,8152096159800179113,5268633440607742839,2572873702821018487,690099209887752994,2157509219595231776,17368149644009279796,9151615026119840089,16]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_24 : List (List Nat) := [[w13,w82,w4,w2,w15,w21,w62],[w13,w3,w93,w2,w21,w62],[w13,w3,w149,w2,w15,w21,w62],[w13,w3,w4,w67,w15,w21,w62],[w13,w3,w4,w2,w74,w62],[w13,w3,w4,w2,w129,w21,w62],[w13,w12,w3,w149,w2,w21,w62],[w13,w3,w45,w2,w21,w62,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_24 : LevelN true s13_T 6 s13_d_6_24 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 114 [8727399652958467023,12761672882865593072,7740363172396354324,16090100052258409291,17319446344280773521,17892723382816936282,10511396155431020317,9272748806061209021,6534320497590203567,11594158849454738331,6171780728614211339,10511273487260056205,7751401446081165533,8205326464414413279,17950769355422938393,663025]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_25 : List (List Nat) := [[w13,w3,w167,w2,w21,w62],[w13,w3,w4,w67,w2,w21,w73],[w82,w81,w3,w4,w2,w21,w62],[w13,w82,w87,w3,w4,w2,w62],[w13,w87,w3,w4,w2,w62],[w13,w82,w3,w45,w2,w21,w62],[w13,w82,w3,w149,w2,w21,w62],[w13,w82,w3,w4,w67,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_25 : LevelN true s13_T 6 s13_d_6_25 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 124 [6557248882619715601,4342608524393250907,9307619663548673,364837692127300086,4628285637557083931,5888592006004481520,827390525445289909,2159027099929132943,8874938965493840679,4187775596322847573,8205288005584412539,17670469029060982046,17704247659091155485,15705740990751263261,7348689575417]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_26 : List (List Nat) := [[w125,w13,w82,w3,w4,w2,w21],[w3,w45,w312,w2,w21,w62],[w13,w3,w45,w53,w2,w21,w62],[w13,w3,w53,w2,w21,w62],[w13,w3,w161,w2,w21,w62],[w13,w3,w45,w2,w21,w62,w119],[w13,w58,w3,w45,w2,w21,w62],[w13,w58,w3,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_26 : LevelN true s13_T 6 s13_d_6_26 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 82 [1157849377942470660,9358217683472093713,5769475383906054418,13092310537421869136,7787762886687175605,7404313740277285343,8655345233968393233,18415745615978130540,2159372526490966557,138]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_27 : List (List Nat) := [[w3,w149,w313,w2,w21,w62],[w13,w3,w297,w2,w21,w62],[w13,w84,w3,w2,w21,w62],[w13,w3,w149,w67,w2,w21,w62],[w158,w13,w3,w149,w2,w21,w62],[w3,w4,w2,w172,w21,w62],[w13,w3,w4,w2,w66,w21,w62],[w3,w4,w314,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_27 : LevelN true s13_T 6 s13_d_6_27 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 118 [3319759903591043329,12761014562817315072,6033277448179544803,4268226202317165493,2399154021997862907,13583383220260560699,4256943663119315903,4774865234339017234,17785596945968050354,3432338309649322525,12732295317954958104,13309201991782675122,8]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_28 : List (List Nat) := [[w13,w3,w169,w2,w21,w62],[w315,w3,w4,w2,w21,w62],[w13,w3,w130,w4,w2,w21,w62],[w13,w130,w4,w2,w21,w62],[w13,w3,w170,w2,w21,w62],[w173,w3,w4,w2,w21,w62],[w13,w3,w171,w2,w21,w62],[w3,w316,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_28 : LevelN true s13_T 6 s13_d_6_28 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 164 [9358211375659423249,2454818116296856654,3684140975727780465,17878726173563872178,6535762907972440661,656945775270475637,11605210686477914436,1734233556608891707,4724802723421817719,2383302646603781396,2957505044169306642,6996545116360007538,6454381604476986161,16237026230747795985,8205983700025881345,2200]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_29 : List (List Nat) := [[w317,w3,w4,w2,w21,w62],[w3,w318,w4,w2,w21,w62],[w3,w319,w4,w2,w62],[w320,w3,w4,w2,w21,w62],[w20,w3,w4,w2,w74,w62],[w20,w87,w3,w4,w2,w62],[w3,w4,w67,w2,w321,w21,w62],[w322,w3,w4,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_29 : LevelN true s13_T 6 s13_d_6_29 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 139 [12877501285991002115,6152290183629635762,8147067827500315617,6365369810544185526,830926871745126744,1306396058964104673,9646731504926242816,817039820120759128,13077141088695059845,6162478335667164496,156178357]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_30 : List (List Nat) := [[w20,w4,w67,w2,w66,w21,w62],[w20,w4,w2,w66,w21,w62],[w110,w20,w4,w67,w2,w21,w62],[w20,w300,w4,w2,w21,w62],[w12,w323,w3,w4,w21,w62],[w323,w324,w3,w4,w2,w21,w62],[w323,w3,w4,w15,w21,w62],[w323,w3,w45,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_30 : LevelN true s13_T 6 s13_d_6_30 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 86 [17664562867649972085,2531151986259520029,7287479783933584675,1323498872573736552,432352593825706464,7428268607502549088,40656]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_31 : List (List Nat) := [[w323,w3,w4,w67,w2,w21],[w125,w323,w3,w4,w2,w21],[w325,w3,w4,w21,w62],[w326,w3,w4,w2,w21,w62],[w14,w3,w167,w2,w21,w62],[w3,w4,w2,w327,w21,w62],[w14,w87,w3,w4,w2,w62],[w14,w4,w53,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_31 : LevelN true s13_T 6 s13_d_6_31 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 165 [8097581213644697668,5076084989744316518,11999461237309062708,1388294751214645216,3143690142044450,5769217777006936883,16167923076258881632,4612268828410524723,4841478119031726915,8892276540539188032,6922409095788475734,700084383880972720]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_32 : List (List Nat) := [[w58,w14,w3,w4,w2,w21,w62],[w3,w4,w328,w2,w21,w62],[w329,w3,w4,w2,w21,w62],[w14,w4,w2,w66,w21,w62],[w14,w130,w4,w2,w21,w62],[w330,w3,w4,w2,w21,w62],[w331,w3,w93,w2,w21,w62],[w331,w3,w4,w2,w74,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_32 : LevelN true s13_T 6 s13_d_6_32 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 167 [85902677165213282,12875990420882067984,1590370113073463906,432382974116957009,3703761437354977054,3775761706481186406,3134508858229268803,1155318304717736747,599120039885411512,12153148870230048896,13306594663826765875,2287502720]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_33 : List (List Nat) := [[w3,w93,w4,w2,w21,w62,w73],[w3,w93,w2,w21,w62,w73],[w10,w3,w2,w21,w62,w73],[w3,w167,w4,w2,w15,w21,w62],[w3,w167,w2,w15,w21,w62],[w177,w3,w2,w15,w21,w62],[w3,w4,w67,w15,w21,w73],[w3,w4,w137,w15,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_33 : LevelN true s13_T 6 s13_d_6_33 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 210 [50066348400828224,456359449193656576,3106904649510886904,1215748932172979701,17654675697899582812,3834364627878169373,12817015869889851615,16068861131367322389,17751436375221450417,12817068279697865501,6463192180042236040,12834778813415404981,13022916845252004644,6232987403397955588,5214815104678354699,7377119519081074516,7396735907904513692,5995210529519558411,13056874669012638149,293499248112]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_34 : List (List Nat) := [[w3,w4,w2,w74,w62,w73],[w3,w4,w2,w129,w21,w73],[w3,w4,w179,w15,w21,w62],[w3,w4,w2,w332,w21,w62],[w333,w3,w93,w2,w21,w62],[w333,w3,w4,w2,w74,w62],[w181,w3,w4,w2,w15,w21,w62],[w86,w3,w4,w15,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_34 : LevelN true s13_T 6 s13_d_6_34 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 192 [16093245892701840773,17900596716740368817,3836699505351645981,24000517958339381,9259544733937779797,1130930723558752256,13224833628505649998,577379127452256385,13294683498009927966,2157505920958116528,12817139206228888348,9223460487645129487,9454050321687414784,6365006295829585402,4256766696678066309,13020809993826271488,2158715287947445604,92398940]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_35 : List (List Nat) := [[w87,w3,w4,w2,w15,w62],[w82,w3,w93,w4,w2,w21,w62],[w82,w3,w93,w2,w21,w62],[w10,w82,w3,w2,w21,w62],[w82,w3,w4,w67,w15,w21],[w82,w3,w4,w2,w74,w62],[w82,w3,w4,w2,w129,w21],[w3,w4,w157,w15,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_35 : LevelN true s13_T 6 s13_d_6_35 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 237 [17693615260529898909,2159395219658078493,2158767203478795628,1248554106896275084,2159111816136969035,1535728108683875692,16097328747196826079,2159992064710104513,361868339291947132,9049439215779944,15372675268027306064,16573334933260213753,7707460251112649473,17753197004193460320,6227847025885891613,6152820048235171157,2158778570365037419,17900357721342564009,3113204730951031837,12701277233563850051,15329324266789994500,17056456411471471795,1]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_36 : List (List Nat) := [[w16,w3,w93,w21,w62],[w91,w3,w4,w2,w21,w62],[w3,w93,w2,w21,w62,w232],[w160,w3,w93,w2,w21,w62],[w3,w93,w53,w2,w21,w62],[w3,w93,w2,w21,w62,w334],[w91,w3,w93,w2,w21,w62],[w84,w3,w149,w4,w15,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_36 : LevelN true s13_T 6 s13_d_6_36 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 196 [16149369385766690379,2689329967880953365,1021068835566051713,13339082730619400377,10793177230161715679,5411093713966006281,1636131257132464975,6643736427530749105,16094540480635423563,1444266865954201537,6365479330525563665,7734568091915457713,9430912231199311237,9634126745985306497,12790316722635376731,2157477889622524724,10511138823539219213,6562055552029629947,1230427571151966593]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_37 : List (List Nat) := [[w84,w3,w4,w15,w21,w62],[w150,w3,w4,w2,w21,w62],[w3,w149,w4,w67,w15,w21,w62],[w3,w149,w4,w2,w74,w62],[w3,w4,w187,w15,w21,w62],[w3,w4,w2,w74,w62,w232],[w3,w4,w2,w335,w21,w62],[w188,w4,w2,w15,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_37 : LevelN true s13_T 6 s13_d_6_37 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 204 [17632925917273600768,14633272536718237463,5879954862275152657,798035513103751189,13051958537352850219,12919486750175245279,17640417609052452031,7713482210120620317,9839532904299694955,578712606673592205,9453058139575596208,9622086050877923083,17921222081765738709,9275304941063458077,5425430725892188168,12908201330927018369,5860701751547703984,2163154235617297681,19234156838958440]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_38 : List (List Nat) := [[w189,w4,w2,w15,w21,w62],[w3,w4,w190,w15,w21,w62],[w3,w4,w2,w336,w21,w62],[w337,w3,w4,w2,w74,w62],[w338,w4,w2,w15,w21,w62],[w192,w4,w2,w15,w21,w62],[w3,w194,w4,w2,w21,w62],[w3,w185,w4,w2,w15,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_38 : LevelN true s13_T 6 s13_d_6_38 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 239 [9228298950614745088,5226095173511446528,1261346037508343556,9835050080966772680,2891636521915470148,2465768259856707976,15122955975908087939,15122891299634072454,614896511284153223,5426927868545335371,397819249926743371,7610857368285259,15122806231341353803,16162011845364394665,3689769786362893761,13533843596467106379,1382898840624106994,16106196883455560523,4251413243278773457,8210269038789653424,5412326166648050143,5414649447910416142,795895922538967042,9]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_39 : List (List Nat) := [[w160,w3,w4,w67,w15,w21,w62],[w160,w3,w4,w2,w74,w62],[w178,w3,w4,w67,w15,w21,w62],[w110,w3,w4,w67,w15,w21,w62],[w3,w161,w4,w67,w15,w21,w62],[w3,w4,w67,w15,w197,w21,w62],[w198,w3,w4,w67,w15,w21,w62],[w162,w3,w4,w67,w15,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_39 : LevelN true s13_T 6 s13_d_6_39 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 74 [13605901360667893240,6174384371129982454,12902233170941167754,13320471078780079723,9858573900896066268,6981106487877564557,9238644123975228912,4476002653807016695,16275810638526275420,10240613677196327814,2159118550652820984,14164253461438]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_40 : List (List Nat) := [[w183,w3,w4,w67,w21,w62],[w3,w4,w67,w74,w62],[w12,w3,w4,w200,w21,w62],[w3,w4,w2,w200,w21,w73],[w82,w3,w4,w2,w200,w21],[w339,w3,w4,w2,w200,w21,w62],[w3,w149,w4,w2,w200,w21],[w337,w3,w4,w2,w200,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_40 : LevelN true s13_T 6 s13_d_6_40 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 189 [7131592822084023108,17645630882783413807,10273237990808714781,13261837434351641055,15861106750127048838,2159724371065567407,9498618329240898510,3678151628184952312,7530923134529798323,16171168537417484392,16095865482155917410,1945614645724057057,7349983676220205926,6917790840146783083,10381641781908365312,3616967414627538912,3317227691630311682,7740416725303393289,2363020543535]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_41 : List (List Nat) := [[w12,w3,w4,w200,w21],[w3,w340,w4,w2,w200,w21],[w339,w3,w4,w2,w200,w21],[w12,w325,w3,w4,w21,w62],[w11,w3,w167,w2,w21,w62],[w11,w87,w3,w4,w2,w62],[w3,w4,w341,w2,w21,w62],[w342,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_41 : LevelN true s13_T 6 s13_d_6_41 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 199 [749487214871577395,10871719648644760830,678754435281926409,347682896475099280,950505173838663152,16357083763105128192,2177587564858646017,12704673219334931968,16275863936102828805,7353086677751300109,10838695795066890166,7373913998011326943,4404838194698256507,2356142027025092608,3535924945888490288,3468338009532467987,103743491]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_42 : List (List Nat) := [[w11,w188,w4,w2,w21,w62],[w12,w4,w53,w2,w21,w62],[w310,w3,w49,w2,w21,w62],[w12,w3,w149,w49,w2,w21,w62],[w12,w3,w4,w202,w2,w21,w62],[w12,w3,w4,w202,w2,w62],[w12,w3,w4,w343,w2,w21,w62],[w12,w54,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_42 : LevelN true s13_T 6 s13_d_6_42 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 135 [7351075261524218208,3103878535811458607,9440477228912964864,9583939411584005531,13425496431172845585,340711168672402194,809240606288162850,1089292631148202507,2826467581865180064,398375075021238835,27917484800]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_43 : List (List Nat) := [[w344,w19,w3,w2,w21,w62],[w16,w12,w19,w3,w21,w62],[w12,w19,w3,w149,w2,w21,w62],[w204,w3,w4,w2,w21,w62],[w19,w3,w4,w2,w21,w62,w73],[w82,w19,w3,w4,w2,w21,w62],[w16,w19,w3,w2,w21,w62],[w160,w19,w3,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_43 : LevelN true s13_T 6 s13_d_6_43 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 121 [155380784480509856,8070997947305034000,16223463896498270208,17345911020068479601,11101817223483830045,1157490061654220608,5700982855589500219,6853898163733924160,8070468126330921249,352604217479424]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_44 : List (List Nat) := [[w12,w4,w2,w66,w21,w62],[w12,w86,w3,w4,w21,w62],[w12,w3,w153,w4,w2,w62],[w296,w3,w4,w2,w21,w345],[w296,w3,w346,w4,w2,w21],[w296,w4,w2,w66,w21,w62],[w296,w86,w3,w4,w21,w62],[w296,w3,w153,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_44 : LevelN true s13_T 6 s13_d_6_44 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 129 [6149474754401555381,5960011102591211368,16156192545363940691,6220514776801826129,6220973599819651160,3136006622562613333,6148175823690356069,6137110335208758775,8466518764066001845,146669833532715]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_45 : List (List Nat) := [[w3,w153,w4,w2,w62],[w16,w12,w3,w4,w21,w62,w345],[w12,w3,w347,w4,w2,w21,w62],[w12,w3,w4,w67,w21,w345],[w12,w3,w4,w179,w21,w62],[w12,w130,w4,w2,w21,w62],[w12,w3,w348,w2,w21,w62],[w12,w3,w349,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_45 : LevelN true s13_T 6 s13_d_6_45 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 152 [6220515493098648843,8531911950548359254,9689926257104881675,3576185865734392486,605227764252166272,3738128996357404750,5005017971047019331,339292204381320532,362614911921029154,6293306949196146750,1837723448525911]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_46 : List (List Nat) := [[w12,w3,w4,w137,w21,w62],[w350,w3,w346,w4,w2,w21],[w16,w12,w3,w346,w4,w21,w62],[w12,w3,w346,w4,w67,w21],[w3,w346,w4,w2,w21,w73],[w82,w3,w346,w4,w2,w21],[w3,w346,w45,w4,w2,w21,w62],[w16,w3,w346,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_46 : LevelN true s13_T 6 s13_d_6_46 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 94 [6004500572880454485,6265034320402120803,9831895072388900437,6349518384102081335,7301818424057222741,10960215443734025301,118040609]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_47 : List (List Nat) := [[w3,w346,w4,w67,w2,w21],[w125,w3,w346,w4,w2,w21],[w12,w3,w167,w4,w2,w21,w62],[w12,w3,w167,w2,w21,w62],[w177,w12,w3,w2,w21,w62],[w12,w3,w4,w67,w21,w73],[w12,w181,w3,w4,w2,w21,w62],[w12,w87,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_47 : LevelN true s13_T 6 s13_d_6_47 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 153 [4058635210996544819,11665299840735611011,5899842024430209815,4975164449239726869,621248217482285188,16956057773257392744,461196770953941173,16070535911728088132,1552359400390683377,8887098180504679169,7301889178827955701,427958]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_48 : List (List Nat) := [[w12,w82,w3,w4,w67,w21],[w8,w12,w4,w2,w21,w62],[w58,w12,w3,w4,w2,w21,w62],[w12,w3,w351,w4,w21,w62],[w12,w3,w4,w352,w21,w62],[w12,w213,w4,w2,w21,w62],[w12,w3,w4,w157,w2,w21,w62],[w12,w213,w4,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_48 : LevelN true s13_T 6 s13_d_6_48 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 125 [17428754929201591363,6945253651475793515,8070571417857367536,3461476628750668083,3939066385316409708,8301787910319284227,217017733026423371,11628045690925672270,341976561931766677,8192135548490671902,1819]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_49 : List (List Nat) := [[w12,w3,w4,w157,w21,w62],[w3,w4,w353,w2,w21,w62],[w354,w3,w4,w2,w21,w62],[w12,w3,w149,w4,w355,w21,w62],[w84,w12,w3,w149,w4,w21,w62],[w84,w12,w3,w4,w21,w62],[w12,w3,w149,w4,w67,w21,w62],[w158,w12,w3,w149,w4,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_49 : LevelN true s13_T 6 s13_d_6_49 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 101 [3594059553264651211,1302405689045360115,4909120074372092162,6219775797513007026,1231318136509639467,3677030835063493399,4286575211074860800,29839646121327479]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_50 : List (List Nat) := [[w356,w3,w4,w2,w21,w62],[w3,w357,w4,w2,w21,w62],[w12,w358,w4,w2,w21,w62],[w12,w359,w4,w2,w21,w62],[w12,w3,w4,w187,w21,w62],[w360,w3,w4,w2,w21,w62],[w361,w3,w4,w2,w21,w62],[w12,w3,w4,w190,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_50 : LevelN true s13_T 6 s13_d_6_50 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 165 [6281161727914677429,81645348906338321,22826422736302114,3477917456656545800,2464069572194590768,9691746617215988992,577665267864183371,76581126930510654,6380061503087882936,2474493985395122709,4933694564328834648,31682688]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_51 : List (List Nat) := [[w362,w3,w4,w2,w21,w62],[w363,w3,w4,w2,w21,w62],[w12,w3,w185,w4,w2,w62],[w158,w160,w12,w3,w4,w21,w62],[w110,w12,w4,w2,w21,w62],[w12,w4,w67,w66,w21,w62],[w110,w12,w3,w4,w67,w21,w62],[w110,w12,w4,w67,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_51 : LevelN true s13_T 6 s13_d_6_51 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 146 [12691178934606308146,4470386971968189104,5764979304015026747,2163135201458727723,153135139277978472,1004306773780248832,13513956672945123,229807001224309610,3713402022319847246,16077402586633439352,2160304913505280225,18082479755973812175,754198674824765485]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_52 : List (List Nat) := [[w12,w364,w4,w2,w21,w62],[w12,w365,w3,w4,w21,w62],[w366,w3,w4,w67,w2,w21,w62],[w158,w366,w3,w4,w2,w21,w62],[w367,w82,w3,w4,w2,w21],[w367,w3,w4,w2,w21,w73],[w367,w3,w149,w4,w2,w21,w62],[w367,w3,w4,w67,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_52 : LevelN true s13_T 6 s13_d_6_52 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 90 [7053481661584387592,74310498161735786,534388924343315,27022036354482182,3112043942005270022,38404294092290051,135]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_53 : List (List Nat) := [[w158,w367,w3,w4,w21,w62],[w86,w331,w3,w4,w2,w21,w62],[w87,w331,w3,w4,w2,w62],[w82,w87,w331,w3,w4,w2],[w208,w3,w4,w2,w21],[w3,w45,w4,w368,w2,w21,w62],[w3,w4,w368,w2,w21,w62],[w331,w45,w4,w53,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_53 : LevelN true s13_T 6 s13_d_6_53 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 108 [4626053900455239817,13294828103059136563,6162727182147238023,9618375216326858885,17755474524383902597,12695612283325788205,36050873654582113,3110592213420089633,18157960]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_54 : List (List Nat) := [[w331,w4,w53,w2,w21,w62],[w3,w369,w4,w2,w21,w62],[w331,w4,w297,w2,w21,w62],[w84,w331,w3,w4,w2,w21,w62],[w331,w4,w2,w66,w21,w62],[w198,w331,w3,w4,w2,w21,w62],[w331,w275,w4,w2,w21,w62],[w331,w3,w171,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_54 : LevelN true s13_T 6 s13_d_6_54 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 96 [792642676263518225,2450277124402136136,1225068264358588592,12719894089395884160,831008180439320956,9274410509771740232,2433777988]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_55 : List (List Nat) := [[w58,w3,w45,w4,w2,w21,w73],[w58,w3,w4,w2,w21,w73],[w95,w3,w45,w4,w2,w21,w62],[w95,w3,w4,w2,w21,w62],[w3,w45,w4,w67,w2,w21,w73],[w3,w167,w2,w17,w21,w62],[w3,w4,w2,w211,w62,w73],[w3,w4,w2,w352,w21,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_55 : LevelN true s13_T 6 s13_d_6_55 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 128 [12971175069014298900,2215412161711152381,7067515519625794011,2536109527633630545,3593613297257753355,16999794312898813431,361096387417670367,206896210580169038,7052712861385469958,144783888548234848,5620692861401130594,56367689916422]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_56 : List (List Nat) := [[w3,w4,w2,w370,w21,w62],[w3,w4,w2,w371,w21,w73],[w3,w4,w2,w372,w21,w62],[w54,w4,w2,w21,w62,w73],[w213,w4,w2,w21,w62,w73],[w3,w4,w214,w2,w21,w62],[w16,w3,w167,w2,w21,w62],[w16,w3,w4,w67,w2,w21,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_56 : LevelN true s13_T 6 s13_d_6_56 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 181 [2387295957491515904,4783582226178719744,3766717247799033892,2747519125299730083,91222267115807780,7062247848978425134,11167042538501436774,9236304502010679216,9044445665916923,1445081535872089104,2356142027025092608,3317966564659053632,2430892668622668049,577269310325592832,151183172]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_57 : List (List Nat) := [[w3,w113,w4,w2,w21,w73],[w160,w3,w167,w2,w21],[w90,w3,w4,w2,w21,w62],[w3,w167,w297,w2,w21,w62],[w3,w167,w2,w373,w21,w62],[w90,w3,w167,w2,w21,w62],[w178,w3,w4,w67,w2,w21,w73],[w110,w3,w4,w67,w2,w21,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_57 : LevelN true s13_T 6 s13_d_6_57 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 153 [12686004289056650464,90386511890012942,2442558352467812734,4788085854207087189,1231197228244381988,1225357403928771703,7351080024722331222,8048461817444388944,13140196834115711158,6560356068471342159,12817028054962408283,13913221312041393655,7832286465359842251,665482911796]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_58 : List (List Nat) := [[w3,w161,w4,w67,w2,w21,w73],[w3,w4,w67,w2,w197,w21,w73],[w198,w3,w4,w67,w2,w21,w73],[w162,w3,w4,w67,w2,w21,w73],[w374,w3,w4,w67,w2,w21],[w82,w3,w4,w179,w2,w21],[w3,w45,w4,w179,w21,w62],[w18,w3,w4,w179,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_58 : LevelN true s13_T 6 s13_d_6_58 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 79 [15823386298874198976,4841633679749079019,4948246848308785988,16168404365468370406,12989198272177504373,8119990621540872237,37384389697719]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_59 : List (List Nat) := [[w82,w3,w4,w179,w21],[w3,w375,w4,w179,w21,w62],[w376,w3,w4,w179,w21,w62],[w82,w208,w3,w4,w2,w21],[w333,w82,w87,w3,w4,w2],[w3,w45,w377,w4,w2,w21,w62],[w3,w377,w4,w2,w21,w62],[w378,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_59 : LevelN true s13_T 6 s13_d_6_59 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 156 [13114814127251784772,215611012724515249,3346175029416147483,2020932554120004,31529270262855435,6221249958280954352,16438470631031419317,8887890345892143105,4994972547120793192,1306566357545976368,1203220522431886082,1306326535391674692,1203220522469433860,1966404]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_60 : List (List Nat) := [[w82,w4,w297,w2,w21,w62],[w82,w181,w3,w4,w2,w21,w62],[w82,w3,w319,w4,w2,w62],[w311,w3,w219,w2,w21,w62],[w311,w87,w3,w4,w2,w62],[w3,w4,w219,w2,w114,w21,w62],[w379,w3,w4,w219,w2,w21,w62],[w380,w3,w4,w219,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_60 : LevelN true s13_T 6 s13_d_6_60 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 106 [6124989136735638865,6557564743439420160,816606813049866927,5816493847480873292,1359811133241526302,6147916316335756884,16103611507045456559,17541852542620529938,1359965239008957074,135633744818634]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_61 : List (List Nat) := [[w82,w3,w4,w219,w2,w256,w62],[w82,w87,w3,w4,w219,w2,w62],[w87,w3,w4,w219,w2,w21,w62],[w87,w3,w4,w219,w2,w62],[w35,w82,w4,w219,w2,w21,w62],[w82,w3,w45,w219,w2,w21,w62],[w82,w3,w4,w221,w2,w21,w62],[w82,w3,w4,w381,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_61 : LevelN true s13_T 6 s13_d_6_61 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 87 [12318842281778699093,8866341005212235899,13067488416895578297,13365488722285787991,14391403772361387511,13047736353075825409,1410459656860332483,10666161287852397279,666544887194366405]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_62 : List (List Nat) := [[w82,w3,w4,w219,w67,w2,w21],[w125,w82,w3,w4,w219,w2,w21],[w82,w338,w4,w2,w21,w62],[w82,w3,w4,w226,w21,w62],[w82,w3,w4,w227,w21,w62],[w82,w3,w4,w382,w2,w62],[w383,w181,w3,w2,w21,w62],[w383,w87,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_62 : LevelN true s13_T 6 s13_d_6_62 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 148 [6220069405016081376,388998693771206741,6155131330212725280,7052725321004559865,6850783196324298838,157055705972823638,2450053175664726752,7306329582035768656,2512734134540980224,1086176075911867889,8887103694085171200,157052410738374229,21893]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_63 : List (List Nat) := [[w296,w181,w3,w4,w2,w21,w62],[w181,w3,w4,w2,w114,w21,w62],[w379,w181,w3,w4,w2,w21,w62],[w181,w86,w3,w4,w2,w21,w62],[w380,w181,w3,w4,w2,w21,w62],[w82,w181,w3,w4,w2,w256,w62],[w82,w181,w87,w3,w4,w2,w62],[w181,w87,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_63 : LevelN true s13_T 6 s13_d_6_63 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 62 [16094458939650478815,18014716552581190434,3311747730396762669,16073601020261833058,12318842282340108066,3098926816555415960,71147557042]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_64 : List (List Nat) := [[w181,w87,w3,w4,w2,w62],[w82,w228,w3,w4,w2,w21,w62],[w82,w109,w3,w4,w2,w21,w62],[w82,w115,w3,w4,w2,w21,w62],[w82,w384,w3,w4,w2,w21,w62],[w82,w65,w181,w3,w4,w2,w21],[w82,w181,w48,w4,w2,w21,w62],[w35,w82,w181,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_64 : LevelN true s13_T 6 s13_d_6_64 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 80 [16092904450545129739,9834590079060174882,3311651609290351327,10590631769569157042,16078700609456451063,2512808009281270818,3100043005188747725,11686266744637273522,689209853003979524]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_65 : List (List Nat) := [[w82,w181,w3,w45,w2,w21,w62],[w16,w82,w181,w3,w2,w21,w62],[w160,w82,w181,w3,w2,w21],[w82,w181,w3,w4,w67,w2,w21],[w125,w82,w181,w3,w4,w2,w21],[w109,w3,w4,w2,w21,w62],[w16,w181,w3,w2,w21,w62],[w160,w181,w3,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_65 : LevelN true s13_T 6 s13_d_6_65 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 105 [17705658802582189330,3311748835702059565,16204564918056260034,2512737053771927697,2689443022336426143,2159795391521584097,1224997235342776108,72058786714689936,797718844418481920,4385]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_66 : List (List Nat) := [[w181,w3,w4,w67,w2,w21,w62],[w158,w181,w3,w4,w2,w21,w62],[w82,w4,w2,w66,w21,w62],[w82,w230,w3,w4,w2,w21,w62],[w82,w3,w153,w4,w2,w62],[w296,w3,w4,w114,w21,w62],[w296,w87,w3,w4,w2,w62],[w87,w3,w4,w2,w114,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_66 : LevelN true s13_T 6 s13_d_6_66 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 149 [1157462685088068849,6148014783981425467,1382034805527757910,1464889286256514437,16094522715619529042,816606675620938546,6221251344499717452,16092863854733578424,7387404510793454130,17688821240364886933,6969714725066453805,3665757431852848534,8299562051084410725,2159870099158741727,6842094]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_67 : List (List Nat) := [[w82,w3,w45,w4,w114,w21,w62],[w82,w3,w220,w4,w2,w21,w62],[w82,w3,w4,w2,w114,w21,w232],[w160,w82,w3,w4,w2,w114,w21],[w82,w3,w4,w67,w114,w21],[w82,w275,w4,w2,w21,w62],[w82,w3,w234,w2,w21,w62],[w82,w3,w223,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_67 : LevelN true s13_T 6 s13_d_6_67 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 116 [17777768411406982997,1359826034816799533,3310216465082182422,16115184784488193907,7386798375026232114,10685184182251316787,16515635188394792582,24322865068575617,10760989249599918114,7358324360203809503,3311013864332662049,2684248039320547]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_68 : List (List Nat) := [[w82,w3,w223,w2,w21,w62],[w82,w3,w4,w2,w225,w62],[w379,w86,w3,w4,w21,w62],[w379,w87,w3,w4,w2,w62],[w86,w87,w3,w4,w2,w62],[w82,w86,w3,w45,w4,w21,w62],[w82,w86,w3,w4,w2,w21,w232],[w160,w82,w86,w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_68 : LevelN true s13_T 6 s13_d_6_68 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 141 [5995229080078643541,17966384397196471798,6226657623748711469,3699182486632456021,13282453086031754582,4840796025491299920,6147487020717306597,3665783991971699080,6219826090000381277,6226614296387278232,7472974244719288165,6010443217056929384,5774791162991604661,16642000049714421641,641072099568]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_69 : List (List Nat) := [[w82,w86,w3,w4,w67,w21],[w86,w3,w45,w4,w21,w62],[w18,w86,w3,w4,w21,w62],[w86,w3,w149,w4,w2,w21,w62],[w86,w3,w4,w67,w21,w62],[w158,w86,w3,w4,w21,w62],[w82,w115,w87,w3,w4,w2,w62],[w245,w82,w87,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_69 : LevelN true s13_T 6 s13_d_6_69 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 100 [7608384199240094182,2158762808221966886,8521619286574644163,8175742142575367783,6211422064133497926,16097362492387648887,17959004429504440130,10677464119761404973,31516]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_70 : List (List Nat) := [[w82,w247,w87,w3,w4,w2,w62],[w82,w87,w3,w45,w4,w2,w62],[w16,w82,w87,w3,w4,w2,w62],[w82,w87,w3,w4,w2,w232],[w160,w82,w87,w3,w4,w2],[w82,w87,w3,w4,w67,w2],[w125,w82,w87,w3,w4,w2],[w115,w87,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_70 : LevelN true s13_T 6 s13_d_6_70 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 134 [17700322966510811037,16118996576984072749,11003470320470193458,17849884861641534965,3665784448143114797,4818719352935909511,8901468547951721357,17850314522080723679,7593323756047139629,16615630495276726630,8891909312247195281,1012008858474473096,17594990214488226645,5971503775117478667,1012037828635602416,16083812156003472095,11580498]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_71 : List (List Nat) := [[w87,w3,w4,w385,w2,w62],[w245,w87,w3,w4,w2,w62],[w154,w87,w3,w4,w2,w62],[w247,w87,w3,w4,w2,w62],[w87,w3,w4,w2,w386,w62],[w387,w87,w3,w4,w2,w62],[w242,w87,w3,w4,w2,w62],[w388,w87,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_71 : LevelN true s13_T 6 s13_d_6_71 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 186 [8886138323598015243,9906624321360539829,13236281294215755704,2164973628405184096,16695038121763594107,5971604402542720336,8866272710405884056,3593759911464368907,827348463999655421,9803088143830682491,7353134841157061387,3311664592285212171,3311970257302582965,7373906301441107669,7398431116550338171,7353077153280483083,5511162422791346102,9874998797828339641,819858701517556888,12733840804585453702,9803785697439932599,11]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_72 : List (List Nat) := [[w87,w3,w45,w4,w2,w62],[w87,w3,w4,w2,w17,w62],[w18,w87,w3,w4,w2,w62],[w16,w87,w3,w4,w2,w62],[w87,w3,w149,w4,w2,w62],[w160,w87,w3,w4,w2,w62],[w87,w3,w4,w67,w2,w62],[w158,w87,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_72 : LevelN true s13_T 6 s13_d_6_72 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 211 [8443672413653219595,17848999934002328955,2160548416187225645,14444783404379235898,7474113769071894410,17768506352723867574,13143328173274347053,6152117848101185127,13149216333724273766,8891930121356409744,4502268316249258828,8866193007616681910,7604409463471036341,827404552340123126,6322421347191732603,8923370248006567861,12432107874880106681,6321242640684388537,9648449801222827513,7532199333177562728,13143005694563616870,7377100038988816231,140929452]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_73 : List (List Nat) := [[w82,w3,w4,w222,w2,w21,w62],[w3,w45,w4,w222,w2,w21,w62],[w3,w4,w222,w2,w21,w62],[w389,w3,w45,w4,w2,w21,w62],[w389,w3,w4,w2,w21,w62],[w82,w45,w4,w53,w2,w21,w62],[w82,w4,w53,w2,w21,w62],[w8,w82,w45,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_73 : LevelN true s13_T 6 s13_d_6_73 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 122 [5782703572614852081,3310834979268797202,3110592213422252343,6281945829456547851,6153937936488409391,6134557130085442129,6162462704322022955,9224325173612734041,6129755409060754143,316060764273464677,6225193309168338256,16115900323517657361,2930]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_74 : List (List Nat) := [[w8,w82,w4,w2,w21,w62],[w82,w3,w45,w4,w2,w21,w119],[w58,w82,w3,w45,w4,w2,w21],[w58,w82,w3,w4,w2,w21],[w82,w3,w45,w4,w67,w2,w21],[w125,w82,w3,w45,w4,w2,w21],[w390,w3,w4,w2,w21,w62],[w391,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_74 : LevelN true s13_T 6 s13_d_6_74 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 132 [8148142026832424432,7124443596202291639,1290050384842137094,4727217063253434225,16106893137147818257,19150812765756274,7218698016152690105,6493625305757774313,15505319805089346025,16096821037194543108,13066650409023594098,4764262441847312610,3310346185496207652,2162326379368426406,7686]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_75 : List (List Nat) := [[w82,w9,w4,w2,w21,w62],[w392,w82,w4,w2,w21,w62],[w82,w3,w4,w2,w211,w62],[w82,w3,w4,w2,w352,w21],[w393,w3,w4,w2,w21,w62],[w394,w3,w4,w2,w21,w62],[w82,w3,w4,w2,w371,w21],[w82,w238,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_75 : LevelN true s13_T 6 s13_d_6_75 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 172 [4629809132863693318,4900006839114399750,2307644138198348320,821462091065144834,27028220604474079,7350474938943301216,1459522522646077440,50299042254885409,2460461978256564241,589391786672870757,6922332120540079749,3314563693871171078,17385578264]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_76 : List (List Nat) := [[w238,w3,w4,w2,w21,w62],[w395,w3,w4,w2,w21,w62],[w16,w82,w3,w4,w67,w2,w21],[w125,w16,w82,w3,w4,w2,w21],[w396,w82,w4,w2,w21,w62],[w84,w82,w3,w4,w2,w21,w62],[w82,w3,w397,w4,w2,w21],[w82,w3,w4,w187,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_76 : LevelN true s13_T 6 s13_d_6_76 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 129 [3101593869853205570,3310673629674474283,9430317914736622376,6130297484617977940,5971870060228447787,234296594368167941,4661384177142067204,1419760307052056852,9799866091364546455,16088128092106686532,3312734935142234674,469182559249480516,3302607617571630]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_77 : List (List Nat) := [[w82,w192,w4,w2,w21,w62],[w82,w3,w113,w4,w2,w21,w62],[w82,w3,w185,w4,w2,w62],[w82,w3,w113,w4,w2,w21],[w110,w82,w4,w2,w21,w62],[w198,w82,w3,w4,w2,w21,w62],[w82,w4,w67,w2,w66,w21],[w110,w82,w3,w4,w67,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_77 : LevelN true s13_T 6 s13_d_6_77 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 147 [4900113072298533385,3310838012999077888,11046693693363280899,990995953556172811,49539851839574050,18018264087432593419,3313297888014889200,17645354226114813780,42834713332975661,16822914951320109065,115260231459941873,8026223068857590865,7522870114453439518,318351357229229673,889561001824]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_78 : List (List Nat) := [[w110,w82,w4,w67,w2,w21],[w82,w3,w4,w67,w2,w197,w21],[w198,w82,w3,w4,w67,w2,w21],[w82,w398,w3,w4,w2,w21],[w82,w399,w4,w2,w21,w62],[w82,w3,w171,w4,w2,w21,w62],[w58,w3,w4,w53,w2,w21,w62],[w3,w45,w4,w400,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_78 : LevelN true s13_T 6 s13_d_6_78 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 74 [14424457514250371807,137778221560692889,2189281913243075295,3316447235136413764,8371614561409700934,17317466850479759211,10953037811380487981]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_79 : List (List Nat) := [[w3,w4,w400,w2,w21,w62],[w3,w4,w53,w67,w2,w21,w62],[w3,w45,w4,w263,w2,w21,w62],[w8,w3,w4,w2,w21,w62,w119],[w8,w58,w3,w4,w2,w21,w62],[w3,w4,w263,w2,w21,w62],[w8,w3,w4,w67,w2,w21,w62],[w125,w8,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_79 : LevelN true s13_T 6 s13_d_6_79 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 114 [3972492997573219464,3928552126190128003,17661199186372576439,973585966325946413,16730292791572770628,1117701526010547632,2378059213201419761,804784286593384481,10697017243737127168,17312279929826762608,3310307213683206445,231]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_80 : List (List Nat) := [[w3,w4,w401,w2,w21,w62],[w264,w3,w45,w4,w2,w21,w62],[w3,w265,w45,w4,w2,w21,w62],[w58,w3,w265,w4,w2,w21,w62],[w3,w265,w4,w2,w21,w62],[w58,w402,w3,w4,w2,w21,w62],[w58,w3,w113,w4,w2,w21,w62],[w58,w3,w4,w67,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_80 : LevelN true s13_T 6 s13_d_6_80 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 115 [4473628432194934033,6073195024931435365,16730297584288371441,401402950191689205,2401973509771979801,1525360225093161509,12939650268040421700,3653288356270455069,8400021703471084433,29646853980]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_81 : List (List Nat) := [[w125,w58,w3,w4,w2,w21],[w3,w45,w4,w2,w66,w21,w62],[w3,w130,w45,w4,w2,w21,w62],[w403,w3,w4,w2,w21,w62],[w3,w4,w2,w404,w21,w62],[w3,w405,w4,w2,w21,w62],[w406,w3,w4,w2,w21,w62],[w3,w4,w2,w371,w407,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_81 : LevelN true s13_T 6 s13_d_6_81 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 144 [16650219670549900791,13098503998834701921,16104895018891026035,5409863921283765394,3311320524997992720,7377798966544712297,7341018223018905131,144698019785539590,2612741661250503488,793530813774107668,5846254250393873195,10836751466957071923,369340773]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_82 : List (List Nat) := [[w3,w4,w2,w407,w21,w62],[w408,w3,w4,w2,w371,w21,w62],[w3,w54,w4,w67,w2,w21,w62],[w212,w3,w4,w2,w21,w62],[w212,w3,w4,w2,w21],[w213,w3,w4,w67,w2,w21,w62],[w125,w213,w3,w4,w2,w21,w62],[w3,w4,w409,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_82 : LevelN true s13_T 6 s13_d_6_82 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 158 [3761672412984334421,7294478189939337995,7219557189839853825,13201019323899987090,16184017247852702608,3313124168278016146,11138774734450387369,14496517179855049439,583947444518239456,207008185963857719,10583220531615686424,360305251681432703,816055331146831125,7019119848235]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_83 : List (List Nat) := [[w3,w4,w157,w67,w2,w21],[w125,w3,w4,w157,w2,w21],[w16,w3,w4,w2,w66,w21,w62],[w198,w16,w3,w2,w21,w62],[w16,w3,w130,w4,w2,w21,w62],[w16,w3,w170,w2,w21,w62],[w3,w149,w4,w410,w2,w21,w62],[w3,w4,w410,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_83 : LevelN true s13_T 6 s13_d_6_83 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 120 [8585957094566638751,17807846948991085362,3996491375253092226,17339666866101215059,8147576261550003229,4258766916419032849,17955279361126904343,103884063059153175,2387282817901295105,9684819781444876117]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_84 : List (List Nat) := [[w3,w4,w297,w67,w2,w21,w62],[w3,w149,w4,w411,w2,w21,w62],[w3,w4,w411,w2,w21,w62],[w396,w3,w4,w67,w2,w21,w62],[w412,w3,w149,w4,w2,w21,w62],[w3,w274,w149,w4,w2,w21,w62],[w84,w3,w274,w4,w2,w21,w62],[w3,w274,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_84 : LevelN true s13_T 6 s13_d_6_84 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 111 [2856718214038685510,13194986234843435793,8318256983640076978,2287746856305140116,12706787201386618035,16534019211126878579,2402764247008633778,7651036002474070565,29276903658665259]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_85 : List (List Nat) := [[w84,w413,w3,w4,w2,w21,w62],[w84,w3,w4,w67,w21,w62],[w158,w84,w3,w4,w21,w62],[w3,w149,w4,w2,w66,w21,w62],[w3,w275,w149,w4,w2,w21,w62],[w414,w3,w4,w2,w21,w62],[w3,w4,w187,w2,w262,w21,w62],[w3,w4,w2,w262,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_85 : LevelN true s13_T 6 s13_d_6_85 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 138 [8338312317168826117,9183745049700807048,8174486079973225396,8579807689939065118,12777239046066473830,16096799512874695071,3607664854079379618,9223690973394608863,5802956325094107947,5414646352068488696,5857858548642369611,12875988298132824353,3425106]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_86 : List (List Nat) := [[w415,w3,w4,w2,w21,w62],[w416,w3,w4,w2,w21,w62],[w3,w4,w190,w2,w417,w21,w62],[w3,w4,w2,w417,w21,w62],[w418,w3,w4,w190,w2,w21,w62],[w3,w338,w4,w67,w2,w21,w62],[w191,w3,w4,w2,w21,w62],[w191,w3,w4,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_86 : LevelN true s13_T 6 s13_d_6_86 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 154 [3131498322701914467,231958909987063339,5004258639306957073,266140605613113476,5913812443252217368,3765944640834048786,5784451884438602117,1306362764119540496,17798388761956103936,17296771658851323165,18305577975348759837,1907825412]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_87 : List (List Nat) := [[w192,w3,w4,w67,w2,w21,w62],[w3,w113,w4,w419,w2,w21,w62],[w3,w4,w419,w2,w21,w62],[w3,w113,w4,w67,w21,w62],[w158,w3,w113,w4,w21,w62],[w195,w3,w185,w4,w2,w62],[w3,w420,w185,w4,w2,w62],[w421,w3,w185,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_87 : LevelN true s13_T 6 s13_d_6_87 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 167 [16071837301377036385,17303494195508451793,5787125866027268653,2522897729762435409,5959024456644817077,12683180534959461176,8246996327476179613,8584567845689980711,13372085254131982182,13132741707493944832,49572629485154800,3310145773376445936,12835505992052551898,16191479386125078709,2453910944789749505,49737185346784091]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_88 : List (List Nat) := [[w3,w422,w185,w4,w2,w62],[w3,w185,w4,w67,w2,w62],[w158,w3,w185,w4,w2,w62],[w160,w3,w4,w2,w66,w21,w62],[w198,w160,w3,w2,w21,w62],[w160,w3,w275,w4,w2,w21,w62],[w160,w3,w171,w2,w21,w62],[w110,w3,w4,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_88 : LevelN true s13_T 6 s13_d_6_88 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 130 [13742085416590913008,3310213944073482736,836459787953606667,12732339328366907577,1958485917206559120,7823353543415892745,16100924542661341919,17657271684894339074,16112818635349862957,12754635332771246258,17778563303091958048,16803802849398561581,5845866934468029937,2540713027]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_89 : List (List Nat) := [[w178,w3,w4,w2,w66,w21,w62],[w178,w4,w2,w66,w21,w62],[w110,w3,w4,w2,w66,w21,w62],[w3,w161,w4,w2,w66,w21,w62],[w3,w4,w2,w66,w197,w21,w62],[w198,w3,w4,w2,w66,w21,w62],[w162,w3,w4,w2,w66,w21,w62],[w3,w75,w4,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_89 : LevelN true s13_T 6 s13_d_6_89 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 83 [8070550785215476447,8625201887793612859,8674925997053572711,16107675403662601718,16085515453633333410,12878938113356815026,1418951896228572116,18000239959925978427,12896952507363748653,12889048452131705092,263380763]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_90 : List (List Nat) := [[w3,w75,w67,w2,w66,w21,w62],[w3,w75,w67,w2,w21,w62],[w77,w3,w67,w2,w66,w21,w62],[w77,w3,w67,w2,w21,w62],[w3,w75,w4,w2,w66,w21,w62],[w3,w75,w2,w66,w21,w62],[w3,w75,w2,w21,w62],[w77,w3,w4,w2,w66,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_90 : LevelN true s13_T 6 s13_d_6_90 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 158 [9922238375297331935,9627339160254543464,3314564522056816232,14041990739005726476,14042042610842728579,9829038976607843941,4280258057448690934,9822439084224918075,7548841370396100710,17684906239108969398,3312444542390982173,7302056817266202044,14042053788763551061,6267935325202165246,1550792273943519077,6365932310698022430,13152363547598372321,2102611210210228357,1456590365811167]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_91 : List (List Nat) := [[w77,w3,w2,w66,w21,w62],[w3,w423,w4,w67,w2,w21,w62],[w110,w3,w4,w67,w179,w21,w62],[w424,w3,w4,w67,w2,w21,w62],[w3,w4,w67,w2,w425,w21,w62],[w110,w3,w4,w67,w2,w200,w21],[w110,w296,w3,w4,w2,w21,w62],[w110,w296,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_91 : LevelN true s13_T 6 s13_d_6_91 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 86 [3310529193135447541,5561370861968219949,2041769861390755205,16087844139757273221,4916185330718541522,8120470799874853779,2318783180572586851,9787130249036377593,10842551540251438582,2667221385900983]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_92 : List (List Nat) := [[w110,w48,w4,w67,w2,w21,w62],[w110,w35,w4,w67,w2,w21,w62],[w110,w3,w161,w4,w2,w21,w62],[w110,w198,w3,w4,w2,w21,w62],[w110,w3,w4,w282,w2,w21,w62],[w110,w283,w3,w4,w2,w21,w62],[w110,w3,w4,w36,w67,w21,w62],[w110,w163,w3,w4,w67,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_92 : LevelN true s13_T 6 s13_d_6_92 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 70 [3310631121958910407,16102469526873104301,12788427922817621426,14100835636186689827,12733775300843826041,824360404903653494,3906728076399271795,151]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_93 : List (List Nat) := [[w3,w153,w4,w67,w2,w62],[w3,w4,w401,w67,w2,w21,w62],[w426,w3,w4,w67,w2,w21,w62],[w3,w161,w2,w197,w21,w62],[w281,w3,w4,w67,w2,w21,w62],[w427,w3,w4,w67,w2,w21,w62],[w283,w3,w4,w2,w197,w21,w62],[w163,w3,w4,w67,w197,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_93 : LevelN true s13_T 6 s13_d_6_93 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 87 [16102570850038708055,8337206241143577042,8741320126374504072,668563564944437765,17561636370683656567,5203095526670064941,1176228049892093430,1982909814087760]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_94 : List (List Nat) := [[w3,w4,w67,w2,w428,w21,w62],[w429,w3,w4,w67,w2,w21,w62],[w198,w162,w3,w2,w21,w62],[w198,w283,w3,w4,w2,w21,w62],[w198,w163,w3,w4,w67,w21,w62],[w3,w430,w4,w2,w21,w62],[w3,w165,w4,w67,w2,w21,w62],[w165,w4,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_94 : LevelN true s13_T 6 s13_d_6_94 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 90 [2020721073006429991,16645547412252461937,7290790184686940566,2905581181630308833,267516148399644498,5787191122338525445,7358451341903488648,6850167]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_95 : List (List Nat) := [[w111,w3,w4,w67,w2,w21,w62],[w111,w4,w67,w2,w21,w62],[w3,w4,w121,w67,w2,w62],[w3,w4,w431,w2,w21,w62],[w287,w3,w130,w4,w2,w21,w62],[w288,w3,w130,w4,w2,w21,w62],[w76,w3,w130,w4,w2,w62],[w76,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_95 : LevelN true s13_T 6 s13_d_6_95 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 167 [8127640463826186321,14640622505710707167,4262544345114206064,12889028876834524786,8782069815442274062,5843262975349564338,12732295331578216721,3311873832586990258,6628504741106742509,800530424314270779,6258347571717824181,6219720534411894661,858873661427832918,7353021591459062495,15428752573665108703,17691693381740797429,14450576359160183085,2892521706]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_96 : List (List Nat) := [[w3,w4,w432,w2,w21,w62],[w3,w4,w433,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_96 : LevelN true s13_T 6 s13_d_6_96 := levelStep_fast (nl := 579) (nx := s13_x_5) (decHints s13_P 41 [12875990493987476753,1543346079484101202,2905581181581075774,82]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_6 : List (List Nat) := ((((((s13_d_6_0 ++ (s13_d_6_1 ++ s13_d_6_2)) ++ (s13_d_6_3 ++ (s13_d_6_4 ++ s13_d_6_5))) ++ ((s13_d_6_6 ++ (s13_d_6_7 ++ s13_d_6_8)) ++ (s13_d_6_9 ++ (s13_d_6_10 ++ s13_d_6_11)))) ++ (((s13_d_6_12 ++ (s13_d_6_13 ++ s13_d_6_14)) ++ (s13_d_6_15 ++ (s13_d_6_16 ++ s13_d_6_17))) ++ ((s13_d_6_18 ++ (s13_d_6_19 ++ s13_d_6_20)) ++ (s13_d_6_21 ++ (s13_d_6_22 ++ s13_d_6_23))))) ++ ((((s13_d_6_24 ++ (s13_d_6_25 ++ s13_d_6_26)) ++ (s13_d_6_27 ++ (s13_d_6_28 ++ s13_d_6_29))) ++ ((s13_d_6_30 ++ (s13_d_6_31 ++ s13_d_6_32)) ++ (s13_d_6_33 ++ (s13_d_6_34 ++ s13_d_6_35)))) ++ (((s13_d_6_36 ++ (s13_d_6_37 ++ s13_d_6_38)) ++ (s13_d_6_39 ++ (s13_d_6_40 ++ s13_d_6_41))) ++ ((s13_d_6_42 ++ (s13_d_6_43 ++ s13_d_6_44)) ++ (s13_d_6_45 ++ (s13_d_6_46 ++ s13_d_6_47)))))) ++ (((((s13_d_6_48 ++ (s13_d_6_49 ++ s13_d_6_50)) ++ (s13_d_6_51 ++ (s13_d_6_52 ++ s13_d_6_53))) ++ ((s13_d_6_54 ++ (s13_d_6_55 ++ s13_d_6_56)) ++ (s13_d_6_57 ++ (s13_d_6_58 ++ s13_d_6_59)))) ++ (((s13_d_6_60 ++ (s13_d_6_61 ++ s13_d_6_62)) ++ (s13_d_6_63 ++ (s13_d_6_64 ++ s13_d_6_65))) ++ ((s13_d_6_66 ++ (s13_d_6_67 ++ s13_d_6_68)) ++ (s13_d_6_69 ++ (s13_d_6_70 ++ s13_d_6_71))))) ++ ((((s13_d_6_72 ++ (s13_d_6_73 ++ s13_d_6_74)) ++ (s13_d_6_75 ++ (s13_d_6_76 ++ s13_d_6_77))) ++ ((s13_d_6_78 ++ (s13_d_6_79 ++ s13_d_6_80)) ++ (s13_d_6_81 ++ (s13_d_6_82 ++ s13_d_6_83)))) ++ (((s13_d_6_84 ++ (s13_d_6_85 ++ s13_d_6_86)) ++ (s13_d_6_87 ++ (s13_d_6_88 ++ s13_d_6_89))) ++ ((s13_d_6_90 ++ (s13_d_6_91 ++ s13_d_6_92)) ++ ((s13_d_6_93 ++ s13_d_6_94) ++ (s13_d_6_95 ++ s13_d_6_96)))))))
set_option maxRecDepth 16384 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 (LevelN_append s13_l_6_1 s13_l_6_2)) (LevelN_append s13_l_6_3 (LevelN_append s13_l_6_4 s13_l_6_5))) (LevelN_append (LevelN_append s13_l_6_6 (LevelN_append s13_l_6_7 s13_l_6_8)) (LevelN_append s13_l_6_9 (LevelN_append s13_l_6_10 s13_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_12 (LevelN_append s13_l_6_13 s13_l_6_14)) (LevelN_append s13_l_6_15 (LevelN_append s13_l_6_16 s13_l_6_17))) (LevelN_append (LevelN_append s13_l_6_18 (LevelN_append s13_l_6_19 s13_l_6_20)) (LevelN_append s13_l_6_21 (LevelN_append s13_l_6_22 s13_l_6_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_24 (LevelN_append s13_l_6_25 s13_l_6_26)) (LevelN_append s13_l_6_27 (LevelN_append s13_l_6_28 s13_l_6_29))) (LevelN_append (LevelN_append s13_l_6_30 (LevelN_append s13_l_6_31 s13_l_6_32)) (LevelN_append s13_l_6_33 (LevelN_append s13_l_6_34 s13_l_6_35)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_36 (LevelN_append s13_l_6_37 s13_l_6_38)) (LevelN_append s13_l_6_39 (LevelN_append s13_l_6_40 s13_l_6_41))) (LevelN_append (LevelN_append s13_l_6_42 (LevelN_append s13_l_6_43 s13_l_6_44)) (LevelN_append s13_l_6_45 (LevelN_append s13_l_6_46 s13_l_6_47)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_48 (LevelN_append s13_l_6_49 s13_l_6_50)) (LevelN_append s13_l_6_51 (LevelN_append s13_l_6_52 s13_l_6_53))) (LevelN_append (LevelN_append s13_l_6_54 (LevelN_append s13_l_6_55 s13_l_6_56)) (LevelN_append s13_l_6_57 (LevelN_append s13_l_6_58 s13_l_6_59)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_60 (LevelN_append s13_l_6_61 s13_l_6_62)) (LevelN_append s13_l_6_63 (LevelN_append s13_l_6_64 s13_l_6_65))) (LevelN_append (LevelN_append s13_l_6_66 (LevelN_append s13_l_6_67 s13_l_6_68)) (LevelN_append s13_l_6_69 (LevelN_append s13_l_6_70 s13_l_6_71))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_72 (LevelN_append s13_l_6_73 s13_l_6_74)) (LevelN_append s13_l_6_75 (LevelN_append s13_l_6_76 s13_l_6_77))) (LevelN_append (LevelN_append s13_l_6_78 (LevelN_append s13_l_6_79 s13_l_6_80)) (LevelN_append s13_l_6_81 (LevelN_append s13_l_6_82 s13_l_6_83)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_84 (LevelN_append s13_l_6_85 s13_l_6_86)) (LevelN_append s13_l_6_87 (LevelN_append s13_l_6_88 s13_l_6_89))) (LevelN_append (LevelN_append s13_l_6_90 (LevelN_append s13_l_6_91 s13_l_6_92)) (LevelN_append (LevelN_append s13_l_6_93 s13_l_6_94) (LevelN_append s13_l_6_95 s13_l_6_96)))))))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 770 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := [[w20,w0,w3,w2,w21,w62],[w434,w3,w4,w2,w21,w62],[w0,w3,w4,w2,w61,w21,w62],[w0,w3,w4,w61,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 183 [495680599933235473,15428032399457260049,3319171735317342304,1274847528802680189,135426846419403806,1977566745320874398,1718713762810252055,15064610185745117547,1161965950104273403,11651111380544716862,9159101188362336795,1921821735358937774,7714973857692390577,16258550041827979537,5404370199536203761,1437123742872245984,1991822123510903226,30]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w3,w4,w61,w21,w62],[w23,w0,w3,w4,w2,w21,w62],[w23,w0,w3,w4,w21,w62],[w23,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 231 [121714845787927729,1491029109169259071,14317162994441957707,2378429605820343984,12302216775065514257,1952062056473813249,387148015996190481,11650829844855259409,1805690854864976411,18022176115465985539,1275610514324191994,2169362090909834001,16239420471759993887,1234047020685990662,3130766440402067488,1193353247188809687,364633296507764992,4932342387841799,8635371914329653265,9510020179224016667,33732457890747895]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w23,w3,w4,w21,w62],[w435,w3,w4,w2,w21,w62],[w0,w3,w4,w2,w21,w62,w71],[w0,w3,w4,w2,w21,w71],[w3,w4,w2,w21,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 208 [1980757007678820848,14265503345494949147,17361922037273071617,9014936522377462179,15416350609935175963,1232599475157015359,10500672074943683804,6853933356320270761,1274892473722835442,993801294142824715,279505760010764561,14121788290342338064,17645386882472454842,1275077311382298371,2143765173143409073,12713116588302151184,2169515361768709025,121642202302517249,4904437655381599259,26541874373964865]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := [[w65,w0,w3,w4,w2,w21,w62],[w65,w0,w3,w4,w2,w21],[w65,w3,w4,w2,w21,w62],[w65,w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelN true s13_T 7 s13_d_7_3 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 249 [17375170903788372395,1968621563331717696,2269740674034242095,12330312284139288273,1157952943099547695,2169519371341201470,10308772609176699633,78407471715646116,17680883759358014689,16213269893635707253,1991068090248551938,2314869038834692618,18234856360592537873,10572529067613866464,17298328236639241007,18063939963227729947,72340173944848390,18004434580493369361,2808301108831693779,499929923135970761,8067059015886111791,5754505056046810356,1947365958012174353,12807604090533056944,3521]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := [[w0,w3,w1,w2,w21,w62],[w0,w3,w4,w2,w15,w21,w62],[w12,w0,w3,w4,w2,w21,w62],[w0,w3,w4,w2,w21,w62,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelN true s13_T 7 s13_d_7_4 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 223 [72075191138779618,17482411976025964801,1973053698283594292,13020390864957372150,8043659806209416708,17294983103654161160,11574779131304701723,11601355428289900976,12614301103553519905,4321796598055498170,148988955617569466,13426631385682018594,505827507718840490,7418201543640875035,8006848577527653088,17294455217259835147,4917931549456801651,17429049282363062960,12325630535592435780,13370941145357160928,33104177325818]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := [[w82,w0,w3,w4,w2,w21,w62],[w0,w3,w45,w2,w21,w62],[w16,w0,w3,w2,w21,w62],[w0,w3,w149,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelN true s13_T 7 s13_d_7_5 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 198 [2315154819238528959,16081821676125638418,57814385807179009,4917932650941118559,12689742693715423120,17429202072604897290,3810381602725019563,16226783874279208673,8000414970947439106,2159160603741118221,13811290630483554113,2459002789098368940,81670700962554129,4674456038014128944,18040193876332970009,16094620481103854299,13610231984068868416,3321987325656043797,12707757030097572592,12843738093280259850,16550956966815003109,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := [[w160,w0,w3,w2,w21,w62],[w0,w3,w4,w67,w2,w21,w62],[w0,w3,w4,w2,w21,w62,w136],[w125,w0,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelN true s13_T 7 s13_d_7_6 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 267 [1432739473841594402,72075190520128017,18293693446693994719,573717330590917645,6605473565792775083,17496228478583651131,4572296089509400380,17730520409233891190,2252997386314938290,17297546870385360790,6696978118886773277,12392093934532121840,18126751345512903921,13488188160059674587,13453091219054981553,12264210696656038586,4920922249465215039,11615121683264043706,11574427421666340090,2387367036174657786,12806729631141640746,2440900549259891882,770818128953518926,13488187501371861681,4268192830887932346,10806180542710609800,16569944433102649099,13545341393811107755,48319201008155839]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_7 : List (List Nat) := [[w158,w0,w3,w4,w2,w21,w62],[w3,w4,w1,w2,w15,w21,w62],[w12,w3,w4,w1,w2,w21,w62],[w3,w4,w1,w2,w21,w62,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_7 : LevelN true s13_T 7 s13_d_7_7 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 246 [11534180043244347667,11653813978485924106,12278655001427787999,1006192480535356211,12017335509329422804,12484223791700844198,12682219017884183326,17992195295140682505,3593761774705447564,3611213223907511090,5434520298901869330,17778445203951813816,9923852325277637624,716444121732717467,13042477512710566165,11190891299710492502,4674458443791164640,5789061108447315727,6945115854324699616,320632949464301744,149764765558046788,6130821833879676514,107]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_8 : List (List Nat) := [[w82,w3,w4,w1,w2,w21,w62],[w3,w4,w43,w2,w21,w62],[w3,w4,w295,w2,w21,w62],[w3,w4,w1,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_8 : LevelN true s13_T 7 s13_d_7_8 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 250 [1550115619047866629,7618319532265841217,12462112039023438677,434102605367498208,4630157264169357535,2117538320856802820,9178374652231161392,2387507199653316099,3130765029959729662,17746230002731781622,17994021488352019229,13616584124075029773,17470396300142895003,109225689181446792,9255774610300340232,3024692858643882399,13278034442908612920,1004903346839497618,9843048631188298053,361337106384779001,8336745736044963973,8276758168315044511,5276942595584897906,13065188171455367316,11207378462320081337]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_9 : List (List Nat) := [[w3,w4,w1,w2,w21,w62,w136],[w125,w3,w4,w1,w2,w21,w62],[w158,w3,w4,w1,w2,w21,w62],[w3,w4,w44,w2,w21,w62],[w3,w4,w94,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_9 : LevelN true s13_T 7 s13_d_7_9 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 256 [1624480717279232758,3718633201738670610,17993679623329024923,12869919090851058717,13288886217306184585,2454470946302416905,4746662212991993921,13381972263746157443,14949843782406257545,9819123136745125947,12903412207945554843,13749324401199979321,7810290373241516265,13381102374033666534,9361214194417298278,10016066045362635234,2157502329686263552,16100403723676815972,8597617372442621776,3348498751742583711,1005604038185140703,121630344755410805,17349024584189210651,6481492283122308125,1951498938255667938,16076501697554436575,7635148746827871313,545247]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_10 : List (List Nat) := [[w3,w4,w100,w2,w21,w62],[w13,w20,w3,w2,w21,w62],[w13,w3,w4,w2,w15,w21,w62],[w13,w12,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_10 : LevelN true s13_T 7 s13_d_7_10 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 220 [8786603138485387746,270217835494841840,12943237448378487440,5827547218793150783,2461306117527514008,2159903791369441503,17303443954305088709,4684958616588580,13537839124831076609,9346805437484637025,12913143042986521016,7740363172862276792,5441680141360778059,626000670405998495,1289358496415985803,3899539256865357707,17417874643731021899,16107998297339942429,16178893626658043489,17415422881490481204,5443626122614981661,13410312393274838805,11531663523771464609,703042548192]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_11 : List (List Nat) := [[w13,w3,w4,w2,w21,w62,w73],[w13,w82,w3,w4,w2,w21,w62],[w13,w3,w45,w2,w21,w62],[w13,w3,w149,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_11 : LevelN true s13_T 7 s13_d_7_11 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 229 [66176310584566496,4342600338960932619,11474050094748922816,2981909877386918922,13309179005616726049,18114004367385409715,14483686481373356139,4629701396691791876,2450790656194395284,2158035333478396849,621283500797926342,7052368319017124272,2382907712395484687,17834111738772397554,5697310804128424537,11459267439282391818,17391518236547981066,9736202604231385081,12950298334407997311,2454767149753530360,5183696907824361951,16073376755576087586,6559949169117564753,2261333695116021232,6564966088627437471,17705251234025448881,16085437041217569549,24490916368]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_12 : List (List Nat) := [[w13,w3,w4,w67,w2,w21,w62],[w13,w3,w4,w2,w21,w62,w136],[w125,w13,w3,w4,w2,w21,w62],[w158,w13,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_12 : LevelN true s13_T 7 s13_d_7_12 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 278 [4268048106156404539,8331505044992979423,12950454631455208251,5899633108406750323,13569872977721572245,17806652637989172147,18041947027895350192,2572139201926596381,17415896825531939643,13497533530066629901,3714233200096293832,11925263123993987979,11687460655756098628,10018309488911703947,16107995083379018656,16767966506794426753,10032642881054903793,4878568405456892452,13294406326314607163,16074387355104969651,11605197560282854785,825064216866818955,12949712649142056763,13295674274891908163,4268071296967504835,9358384033747995531,12756650462962486070,1048063408295584296,7684188508174387995,11862353476577889179,9592100205648471738,10055316096001152073,4332053570036089775]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_13 : List (List Nat) := [[w310,w3,w4,w2,w21,w62],[w3,w6,w4,w2,w21,w62],[w311,w3,w4,w2,w21,w62],[w3,w436,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_13 : LevelN true s13_T 7 s13_d_7_13 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 234 [3103737779832560913,9808260619891229937,361700864133755361,5721937020394018053,2162044687185115276,810478046658049,288246116653379627,1157443800654798596,1006121817929158672,16267829888945092581,12876320921802051891,79800214714657554,361700851038679521,9698104168364180741,16145972020780828822,301274794549265,12694240028392358659,1157442825794674434,16112178582105686288,10482296069968]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_14 : List (List Nat) := [[w20,w3,w4,w2,w15,w21,w62],[w20,w12,w3,w4,w2,w21,w62],[w20,w3,w4,w2,w21,w62,w73],[w20,w82,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_14 : LevelN true s13_T 7 s13_d_7_14 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 255 [5836668634734283595,361700980627153697,5787213483359907845,9043626236267269,13068744488578315624,1311133623696868593,900522001433107,5918293981388932357,6363974260716011537,2163557430464949768,1200688256582917,5899750839054246225,2315168315226477024,123095140840855142,2162293056320181520,1200688256582917,6153435590938460421,9358257984278122267,28743454532390414]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_15 : List (List Nat) := [[w20,w3,w4,w67,w2,w21,w62],[w20,w3,w4,w2,w21,w62,w136],[w125,w20,w3,w4,w2,w21,w62],[w158,w20,w3,w4,w2,w21,w62],[w437,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_15 : LevelN true s13_T 7 s13_d_7_15 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 276 [2157249627031419707,3706585709795021048,12743292049633551095,17406939570444312051,7388243394946935069,11741361116751077665,7617390747212984166,1748628891928769386,3415523333160251414,1302826580875478536,9346768443876993122,6125203632431829318,1006584797033734672,9765830987870660182,9685103402761340939,382825085276283155,7377141800397836833,7401212124004575791,7380386491658559711,1230064443512479967,12766316329415360019,1161383419445317650,7040915526996859360,7699997426693691]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_16 : List (List Nat) := [[w12,w14,w3,w4,w2,w21,w62],[w12,w14,w3,w4,w21,w62],[w178,w3,w4,w2,w21,w62],[w14,w3,w4,w2,w21,w62,w438],[w323,w14,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_16 : LevelN true s13_T 7 s13_d_7_16 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 172 [3721845169786323763,3476275361875373571,3687073946726250243,230674814173781507,542713454763749326,59936582181978398,16205341249227129520,5622629345231007983,16498381174549644806,7162523171423379552,216229982495990195,17757132263950333470,16168450840164589642,1635]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_17 : List (List Nat) := [[w323,w3,w4,w2,w21,w62],[w14,w3,w4,w15,w21,w62],[w14,w3,w4,w2,w21,w62,w73],[w82,w14,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_17 : LevelN true s13_T 7 s13_d_7_17 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 199 [16077885949383951920,6993918024940394129,6777441980779306575,434039565372169718,10440734132785250400,17972017073595678864,3683547198332524138,10511173039281188867,217050224904859147,13295109762137187166,4901042320356756998,6945360281654392326,3919871161489383424,16797846480393476918,13141986838022860294,27127524022099441,6944551037728735296,418272]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_18 : List (List Nat) := [[w14,w3,w45,w4,w2,w21,w62],[w14,w3,w149,w4,w2,w21,w62],[w337,w14,w3,w4,w2,w21,w62],[w14,w3,w4,w67,w2,w21,w62],[w125,w14,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_18 : LevelN true s13_T 7 s13_d_7_18 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 272 [76845005674713139,12714438828716261922,4467748811380731661,16104541207911400243,2026882848731553,1230010644745400337,819900362150314274,3706723080992590148,17297025306748915191,1067635749794395661,3967342380567470559,2386358462758514035,1068549427677921298,13203273382577897549,4002704203327080195,481768905131327311,7436346813489209206,3707361787386245238,524177941047821171,31533330480457472,4283969010873612091,10511381070205871928,900995930927930]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_19 : List (List Nat) := [[w331,w3,w4,w2,w15,w21,w62],[w3,w4,w2,w15,w21,w62,w73],[w333,w3,w4,w2,w15,w21,w62],[w82,w3,w4,w2,w15,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_19 : LevelN true s13_T 7 s13_d_7_19 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 270 [590819403578519552,9430626132554292728,549966382721171584,13369087355063404622,6147519406588315777,11105296161857602972,838196541711326709,13063774966330826224,18022834375252631380,13057401177889527398,17894467197051018736,3764944783514282781,12889420148971484229,4259835714209842356,360763418853105536,17870292117633894446,12816975745492474653,13066495340833781894,17749586998628054196,6067284608156011293,11177364544881603924,404573345238611200,13483202974707615749,16106594157209800784,10763235733437574577,379521706122302796]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_20 : List (List Nat) := [[w16,w3,w4,w15,w21,w62],[w3,w93,w4,w2,w21,w62],[w3,w93,w2,w21,w62],[w10,w3,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_20 : LevelN true s13_T 7 s13_d_7_20 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 168 [17790541563230694987,16154466721657981981,13969938659423948274,16482999673354916657,17730098609851956789,1787698232232579435,17319444145473918591,1383979110567549469,1250613873666495006,16226998511989756225,12759096940373860145,13969903345681240341,2157623736874524212,14318826412056149852,6565679404922052080,1279549171553776095,13969909591053807979,4459244282129964599,17346209831602008094,482103622665227037]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_21 : List (List Nat) := [[w3,w149,w4,w2,w15,w21,w62],[w3,w4,w2,w15,w21,w62,w232],[w337,w3,w4,w2,w15,w21,w62],[w160,w3,w4,w2,w15,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_21 : LevelN true s13_T 7 s13_d_7_21 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 295 [914290226651680848,13598764020809936843,11249425314698179388,18212470242990038193,2182905975961136157,5421556788599332017,17572127343193901960,10685295185245096989,339089388162023424,5413647542661499723,13497156142342309042,829589446094233076,9532025522466243039,3613208668681401528,9244630770792383307,13266792996164935157,9308128942281144460,13275800229714670465,14449804697081191558,13269892729833999241,5556862190591444148,339098476444605320,13173555596340089311,5414648761073480420,5439536866337632819,17325593280975170379,4251403205609229597,1492010892506629040,1004948272579731292,6673523139598502663,10793348326069690204,2487835676]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_22 : List (List Nat) := [[w3,w4,w67,w15,w21,w62],[w3,w4,w2,w74,w62],[w3,w4,w2,w129,w21,w62],[w3,w439,w4,w2,w21,w62],[w3,w4,w2,w21,w440]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_22 : LevelN true s13_T 7 s13_d_7_22 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 228 [851707564220452623,12102285950349811192,11664191814921587327,2161114155591792783,5408293187093482477,8861535316149269475,9165355065539682184,16116116851158070970,17778111000537346785,4432069069272747926,17915846037091322910,16423253411519994653,16126297285670121665,3331205631395626689,7713657961569247711,9548162851309323199,14441778195584272636,4589695271199176832,7740293755204802846,13262133400616601868,7748605006353446578,16149399206526787857,12766316338005360149,16226768597929758738,7735894825105481989,3595028118087021024,16455644943892921118,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_23 : List (List Nat) := [[w3,w4,w2,w200,w21,w62],[w3,w4,w2,w200,w21],[w11,w12,w3,w4,w21,w62],[w11,w3,w4,w2,w21,w62,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_23 : LevelN true s13_T 7 s13_d_7_23 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 182 [5170136640868200928,3407415269673216,2177683452925697916,12685549533046710297,16275863919897999622,12877674561897639944,7740294210922517174,2158036889565049033,12736332510911131806,17342832139783904006,891203012398202397,2160850269981404011,4476010557105779641,11919710862140105183,484279554196669829,13854268725397226830,3318750363998100983,2158913097241200134,13141982427144708318,6]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_24 : List (List Nat) := [[w11,w82,w3,w4,w2,w21,w62],[w11,w3,w149,w4,w2,w21,w62],[w337,w11,w3,w4,w2,w21,w62],[w310,w12,w3,w4,w2,w21,w62],[w12,w3,w4,w49,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_24 : LevelN true s13_T 7 s13_d_7_24 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 259 [1948094146590924640,3904065120929858560,16275757705043076707,28743458844200462,1166502542846918931,4612759763657237009,15045239960294625348,7740348327522928579,13920916444398026813,8936038931195092743,3709848722316664304,2386351653288377421,307370721908129810,7129282872671854460,743922829977903228,16070344877299561728,6365652599438640113,6104829955873768792,12682429029899247088,216184033380023203,5700978649606425347,16095616517931217008,9259152276288702193,41904]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_25 : List (List Nat) := [[w344,w12,w3,w4,w2,w21,w62],[w12,w19,w3,w4,w2,w21,w62],[w19,w3,w4,w2,w21,w62],[w296,w12,w3,w4,w2,w21,w62],[w296,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_25 : LevelN true s13_T 7 s13_d_7_25 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 289 [9178336655263662416,2307173109180335875,9616721224849551442,11673444712365162629,4251572999172395354,6125793397916280250,11797032237090943744,16100377054315625352,1232362575834774257,9042416690797875475,1445960806038679825,76853599819390737,1004829407406918154,7935327009840755167,4297483372226151135,5837473624353793466,3275614476273269504,6031821306459977557,6053646613433640251,6235064725802246021,4261851867099038431,3138015828159082337,3312617440595326251,4275410477295466640,7446799116031845733,7451091823683406966,2022271079]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_26 : List (List Nat) := [[w12,w3,w4,w2,w21,w62,w345],[w350,w12,w3,w4,w2,w21,w62],[w12,w3,w346,w4,w2,w21,w62],[w3,w346,w4,w2,w21,w62],[w12,w331,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_26 : LevelN true s13_T 7 s13_d_7_26 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 280 [17893004354066622600,12144006459562475565,207060227213766741,17904214262579398667,6307334219005887383,16070354211771354142,16097273739979591426,13059125382401708306,3312490182725817939,12124227207218681121,9584468722150058152,6523608109189095301,8694255718381387941,9818179207877862744,9982943850274502728,3312543842037172618,4123055458232047969,3279387075209188600,18061425581933735416,11037645976697908626,11070179904528244634,10974718460666349960,9260298271057004712,16177070601150681216,2177]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_27 : List (List Nat) := [[w12,w3,w4,w2,w21,w62,w73],[w333,w12,w3,w4,w2,w21,w62],[w12,w82,w3,w4,w2,w21,w62],[w12,w3,w45,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_27 : LevelN true s13_T 7 s13_d_7_27 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 244 [5887613046136767829,6147745510926341387,433756595274597260,16094478442829272328,16106791112651639826,6004161617303334418,2159476052818595315,507076552928125034,4936148224601247771,4090773143452256264,2157230085033444660,4923919892879835375,3310151590378076244,6133953228459693553,9815645478015703,380288043833449456,3918451494212208645,2815048980334317907,15814157185954420514,8083712804197051895,8084029709866902239,8606435182626441262,3]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_28 : List (List Nat) := [[w12,w3,w4,w17,w21,w62],[w16,w12,w3,w4,w2,w21,w62],[w16,w12,w3,w4,w21,w62],[w12,w3,w149,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_28 : LevelN true s13_T 7 s13_d_7_28 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 216 [3756810440726872883,16357951301623637686,3311521618941140481,2316733425744208722,2157224312006933872,8084017827900555407,2450296237756285040,8917944409771602290,8102788281130813743,564373821037179763,16155318010735624448,16077288833020997110,12319491424904485617,6272940199878982880,13407599531258220023,1923650567127838207,2013635846153035537,667831472527437825,10137826003405698309,9017014815094398840,2165439187522560735,18384501856493829423,813]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_29 : List (List Nat) := [[w12,w3,w4,w2,w21,w62,w232],[w337,w12,w3,w4,w2,w21,w62],[w160,w12,w3,w4,w2,w21,w62],[w12,w3,w4,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_29 : LevelN true s13_T 7 s13_d_7_29 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 243 [9275264037902488760,2450556413990164548,3665716825820421896,2163979638984875523,16082407274384918408,3312539710964893296,382932609556119907,9452483335797920504,1306474902492936312,15024153801873799168,16113914825184149508,7929206028642560306,8133219647207453443,93233994458672632,10642005931809026594,265713014903606777,3311192590177591102,5155624571637281731,8377889872344532052,8075004672107163129,4253480721758106335,3978705001685398384,3356702]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_30 : List (List Nat) := [[w12,w3,w4,w67,w21,w62],[w125,w12,w3,w4,w2,w21,w62],[w158,w12,w3,w4,w21,w62],[w366,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_30 : LevelN true s13_T 7 s13_d_7_30 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 242 [4942691261166093107,9868784846778140488,8016739356084273887,3314142311305722764,9833879132422664435,4283243064075562488,2512792503492572080,9868780084355381391,10112903664051438919,1454082712492963200,16390983837267767304,5226294891507104641,3919032768857606212,3675749990416966535,17773075718499954224,5217825749157517069,7523376112188434502,16111361545219961055,9903661609970597938,1386567798826800824,1229503250413195281,12545304596845695250,9814520021218604464,1892028793567]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_31 : List (List Nat) := [[w331,w3,w4,w2,w441,w21,w62],[w367,w331,w3,w4,w2,w21,w62],[w367,w3,w4,w2,w21,w62],[w82,w331,w3,w4,w2,w21,w62],[w82,w331,w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_31 : LevelN true s13_T 7 s13_d_7_31 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 229 [578727187226769376,9835307466680713222,4612865280157718555,607432090216661984,9223464593266313246,9512591441038270592,13246485082914554369,9476568437065460610,17872543951681216557,720704870457304109,8106607069923169520,17961164178840543022,16107829817462196436,12983307663752858178,5190407401100936260,4941655386202849342,13354956654668694196,16108817610546477393,7593550420869252418]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_32 : List (List Nat) := [[w331,w3,w4,w2,w21,w73],[w331,w3,w45,w4,w2,w21,w62],[w18,w331,w3,w4,w2,w21,w62],[w331,w3,w149,w4,w2,w21,w62],[w331,w3,w4,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_32 : LevelN true s13_T 7 s13_d_7_32 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 254 [296681509741265988,5035095069449006580,1224985577094781758,1233440127844625904,1005079798679081505,5971497325775077543,720816778269117953,5307226051568525056,11601565594977697940,2900515988254192,2378063647576291738,824403951635083282,45036129609637638,1229520090795410496,8371612037038481952,16155869785735860368,4984914867954926740,4293127006676320745,9453112244581969401,10971577349576358087,6137836197222062455,16071539767602872464,10683832728690099794]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_33 : List (List Nat) := [[w158,w331,w3,w4,w2,w21,w62],[w3,w45,w4,w2,w21,w62,w73],[w3,w4,w2,w17,w21,w62,w73],[w18,w3,w4,w2,w21,w62,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_33 : LevelN true s13_T 7 s13_d_7_33 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 250 [9871900520172000003,5971492249551721183,3312798384962573384,13372363747536111940,11053034811681052342,12729984476270052425,1948651705533782797,10749516462186760987,1463021008562872283,6973030165845827348,12831350934393842438,14894375376528793389,4469266305433914802,7351598768612106081,1945824616684467766,306315568069935339,2316046632298405728,6941454429491917023,7225011901279109339,4702990980761907231,2188751550114821729,7377566969405376000,118089707287395]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_34 : List (List Nat) := [[w16,w3,w4,w2,w21,w62,w73],[w160,w3,w4,w2,w21,w73],[w3,w167,w4,w2,w21,w62],[w3,w167,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_34 : LevelN true s13_T 7 s13_d_7_34 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 211 [6209883345181863936,288231132519837696,13547463488942816324,3308139739243231,7124619912445103606,8321465063472898343,4919584990212591091,16158990094876668640,17587715480383144011,13744629495644857901,17501306748090277451,14564060728309707164,1289255473332170224,3103291729698165566,1305503215170294449,1685154475206172433,2167390399185902353,16075005264006622708,16129956463847013474,13527708133427641761,17426166321775359413,17587754304250439213,424670265935111725]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_35 : List (List Nat) := [[w177,w3,w2,w21,w62],[w3,w4,w67,w2,w21,w73],[w3,w4,w137,w2,w21,w62],[w3,w442,w4,w2,w21,w62],[w3,w4,w443,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_35 : LevelN true s13_T 7 s13_d_7_35 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 215 [1359821700883025890,16999886957233367821,17772925924429653179,17754879074328704557,13166271392651868701,8277360126272271470,3310223988800806658,16999883495878649557,13258244065531415423,16963792849476201972,8006910984767977462,7549782282960517998,7760004383635086838,7382087406569251943,3128795912910371767,7761728438514967223,4472094294603512679,76899710610563088,1243293668846252305,1971188039787405601,7710693755122375451,4641816699582955952,507896606]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_36 : List (List Nat) := [[w3,w4,w179,w2,w21,w62],[w3,w4,w179,w21,w62],[w333,w82,w3,w4,w2,w21],[w333,w3,w45,w4,w2,w21,w62],[w333,w18,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_36 : LevelN true s13_T 7 s13_d_7_36 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 235 [12817139001144353760,17502143768906657795,3312151347533932333,8123086933484765303,13507059629824626240,8194048265192399924,9152354439855203515,17974674452552620809,1948845564564121389,17862607747161988672,4630831046724667181,352572894505787262,16076533118523499806,27503299871509874,357805266271404308,17799126227695505668,16202560245329852205,12732152993978297782,77703245334426701,2377919312196808186,12720186224350003218,2847760910966534,34379614788363,40991]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_37 : List (List Nat) := [[w311,w82,w3,w4,w2,w21,w62],[w82,w3,w4,w219,w2,w21,w62],[w383,w82,w3,w4,w2,w21,w62],[w82,w181,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_37 : LevelN true s13_T 7 s13_d_7_37 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 234 [2895239619668169216,9430420336124716389,1514479269082103811,3312772852743558737,7350015674453131352,16069441914791809084,9430370691308388994,16269679025426658231,14424461721054227952,270453669458100960,9430289168984104734,4902459567438235151,5776198512653828100,10583285265003835393,21550451843358724,2305932754709720569,14507613261143076946,361745959431935313,5769492355535103518,12190674175571602928,18271912693348405983,3314529337484241197,17676703304247336714,5345196213616912941,11736174195713957785,11736233491758854038,11736268676220889864,18204358634513170586,55853]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_38 : List (List Nat) := [[w181,w3,w4,w2,w21,w62],[w296,w82,w3,w4,w2,w21,w62],[w82,w3,w4,w2,w114,w21,w62],[w379,w82,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_38 : LevelN true s13_T 7 s13_d_7_38 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 234 [17370722279760150801,1563077904954419757,3593610667948380702,17378810948666528024,1333873676656510384,12732484898038931246,12889209409941402085,6031128408062289330,6146451789474619136,6149123092445343225,6247301260570916155,3312773062660304741,16081907352732271995,7723099804881872514,7401303565616440117,4629794590724848086,3312005197710091933,6679647192366473387,7392268903464696165,17679097285778377465,16091637643319044909,6109508262257619138,6195578664755847061,3699066275997691381,10760989249558994789,7392801611431854815]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_39 : List (List Nat) := [[w82,w86,w3,w4,w2,w21,w62],[w86,w3,w4,w2,w21,w62],[w82,w87,w3,w4,w2,w62],[w87,w3,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_39 : LevelN true s13_T 7 s13_d_7_39 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 259 [7334444003731333990,1114187646443547055,4818682013950211681,17678317568448807946,17678392583583602192,3311953520782075408,7393835237463220092,1596286474062808630,3130764874964835062,13827447472924332278,16097706878886624105,15466537556863152642,8917935844215355246,17094481308349329679,17759624270564517691,5497936291172445229,3311696996813423915,3312559013958442920,16098032065276207097,9638511776385423538,6151175694504968927,17946050641842272684,14996416699298094381,4818716796855393781,15195053707960560732,9570957938645661282,16106681161561746937,15194947970955831250,13631827430722055672,18361984771795243743,17715688416934362413,18339185268348342184,16135867473183373597,16095210501049282594,3311239599227793890,7939277466934370126,40020001860084447]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_40 : List (List Nat) := [[w82,w3,w45,w4,w2,w21,w62],[w82,w3,w4,w2,w17,w21,w62],[w18,w82,w3,w4,w2,w21,w62],[w16,w82,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_40 : LevelN true s13_T 7 s13_d_7_40 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 280 [16347959092533648347,16348011869169921530,2515310905284767229,3718616456499965426,5497958558537100787,2174663312688483884,17365367785938440192,18375213497708384045,28951299463335097,17601245118173321548,5478171889932779309,463639821007388748,572765316861792801,7739030437152038946,16086298092451489387,434046452329482738,3312908137517680128,5544739900895068351,7052406077703390272,343968266708710753,3312789245849856352,17754090669508486911,16113147653350931501,432891336087045090,17294912193756004448,16149976386260570173,288234228184319172,12262723588260088132,17546269834188828145,1005378998962173965,252447105315168056,16068847322496426172,1077801731]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_41 : List (List Nat) := [[w82,w3,w149,w4,w2,w21,w62],[w82,w3,w4,w2,w21,w232],[w160,w82,w3,w4,w2,w21,w62],[w160,w82,w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_41 : LevelN true s13_T 7 s13_d_7_41 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 238 [10453138547145774404,11295836679611453986,5782725473097833369,8022322569960500729,17755773860880719359,307538917059027005,13487709206648725065,16121632942358015480,5456920494125040850,16999887103164685888,10385342404050678971,4120213117258040028,4463173078318182400,793723768995905696,10426641386355823684,3312847349022439772,4614270148046504046,4823355837803415854,17501063218864324828,17428948443306442813,14042114455233477165,419643564730743192,324504561907720142,20281563912658718]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_42 : List (List Nat) := [[w82,w3,w4,w67,w2,w21,w62],[w82,w3,w4,w67,w2,w21],[w125,w82,w3,w4,w2,w21],[w158,w82,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_42 : LevelN true s13_T 7 s13_d_7_42 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 277 [11008857642827495748,17839659272695395635,16347953933581933613,4465604572304704663,4463228741251270096,11044548758405943520,10583287895052346340,3905618105734455137,3311894214599468553,13793731782904878748,17311263062815268714,16097660656056013791,8139991422250413489,4463103780785813142,3476205405126723889,1089471181544331023,1431938458491187447,16460923699176943172,3921969930824769380,3313663529817171510,18194312063666077565,7381168876776502983,18194520417504592863,280619983265773255,459000884329235811,7225484500667798495,16097771915337558377,7981187119692800690,7235282251299600054,19217717649499798]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_43 : List (List Nat) := [[w3,w45,w4,w53,w2,w21,w62],[w3,w4,w53,w2,w21,w62],[w8,w3,w45,w4,w2,w21,w62],[w8,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_43 : LevelN true s13_T 7 s13_d_7_43 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 261 [15524209018319995153,1233672795438576081,1734397254345994496,1851311083790734303,2102103629731339537,17423914576175961055,207704295048556829,15001241822061175263,17655541201222062161,1318206422723460653,13020270783713191089,12854594172450065172,2101863612716625977,6090090538000831787,4465796054064685791,15060338290621717409,14033255136844848657,1232600771744243954,3310181943161667088,17375152486180000015,76844666841055549,217019410664260321,579454173380610,76562422359327748,3315228965976858414,1157442765409350367,4465529122606424304,8087636738]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_44 : List (List Nat) := [[w3,w161,w4,w2,w21,w62],[w3,w45,w4,w2,w21,w62,w119],[w58,w3,w45,w4,w2,w21,w62],[w58,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_44 : LevelN true s13_T 7 s13_d_7_44 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 234 [18010986729502011665,15822754582058748785,12766316363743369691,16238693909550684946,16105287305599331953,17500947912915491859,1999898548294966018,3530173238125572443,3636443487010927857,17298656413799570226,16231495380412346941,1231086622765888289,17343100280412509151,10478769210361091373,1231103248942831025,2584794999115157851,2585029000171765236,3873818138444042502,10572535446890602297,7800548954284816683,14249848675536854892,13344440105909235189,13929402723635375613,1373435266822401046,16111004875446359745,1124090376952858659,154204563]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_45 : List (List Nat) := [[w3,w45,w4,w67,w2,w21,w62],[w125,w3,w45,w4,w2,w21,w62],[w9,w3,w4,w2,w21,w62],[w392,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_45 : LevelN true s13_T 7 s13_d_7_45 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 213 [13515160730095140343,15361205719796014851,1446291097213334239,4465728341968908914,2194153662184890754,248598974375406707,2468578500802192351,3203028104161726743,14697499849108174636,8319053353449109307,3691020813973341246,16362388962627760615,1946311687707755284,3738764211950469120,4170951864150909006,16290050276825176926,12694240800164471570,2306973341306519554,11397188848451838782,28865250787]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_46 : List (List Nat) := [[w3,w4,w2,w211,w62],[w3,w4,w2,w352,w21,w62],[w3,w444,w4,w2,w21,w62],[w445,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_46 : LevelN true s13_T 7 s13_d_7_46 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 204 [3310158948981420514,6789706620821434613,16081846167914965772,17942572079168619810,3314561416466300717,2459297642109177862,7713707263342648865,10860749500590025515,5787193901614031211,2536389844814352464,13164784325431538467,9538100503808892754,1157479199866543956,13297301071634370576,2531923564158791190,475173751881779,3535326940743271428,1157446206265614398,30147969342648336]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_47 : List (List Nat) := [[w3,w4,w2,w371,w21,w62],[w3,w54,w4,w2,w21,w62],[w213,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_47 : LevelN true s13_T 7 s13_d_7_47 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 194 [233607265063777201,17500865158022509535,11133143931320536574,17500865140443967519,12765753463750726431,3617297671876860694,3128779144112779827,7750995847167945579,2158033728895329977,7124413926031417487,216174217186639876,9286143912320172291,11394674263580737547,9670140952142643423,16290049939356519926,565148989612101650,306772656251742976,4478042438488682500,3316939468378600672,13394268264886894619,8304068592089570209,123322]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_48 : List (List Nat) := [[w3,w4,w157,w2,w21,w62],[w16,w3,w4,w67,w2,w21,w62],[w125,w16,w3,w4,w2,w21,w62],[w3,w149,w4,w297,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_48 : LevelN true s13_T 7 s13_d_7_48 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 242 [4467482877515341298,2160795573756166275,651089964220411916,1306627254730391775,4373443713428223202,3142528337815010105,11042019435918365369,3737913798275496395,7151143582789217946,3969661672375874099,15850757398915728359,7124540063404126267,3737830628615273976,8300669813629597484,1245262301318312755,2460953851308474919,9742163900319915799,4919029442291121656,14354026167646682055,2177340006710918651,1268063597941031185,97695671084519425,16073770773222473232,2718368500832583475,580]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_49 : List (List Nat) := [[w3,w4,w297,w2,w21,w62],[w396,w3,w149,w4,w2,w21,w62],[w396,w3,w4,w2,w21,w62],[w3,w149,w4,w2,w355,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_49 : LevelN true s13_T 7 s13_d_7_49 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 236 [207476675957562865,5788061063916619013,1298380493209830111,72340172839776769,17669368480370393104,13092726915778720301,14047294604333297490,10101407256175142326,2378430305611617720,2715829060636822273,1265529354034680388,1157448954642674081,3472275386256084496,12694242929614798320,76562370553709057,1157442765492314030,14574842438492467216,18212470144966204323,6779399439345828397,13932754823829828043,6600339850356542997,608328601]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_50 : List (List Nat) := [[w84,w3,w149,w4,w2,w21,w62],[w84,w3,w4,w2,w21,w62],[w3,w149,w4,w67,w2,w21,w62],[w158,w3,w149,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_50 : LevelN true s13_T 7 s13_d_7_50 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 254 [4472950401366506992,2287741905017739611,3322850443593121713,12759044183674708427,17817329774533655573,667623126149334077,13222840283209808657,12930902325638671218,1977607156894789935,16297955080393325751,14682951805029545999,1087356780425526779,16661932899481006456,12987814766732131826,16074541111662573583,14140722472429786179,8161812192576384912,10606987741704037153,2963730944716193271,4821460279673561489,1371860924005368985,10530138383397888657,17352204889608504337,3691144373059177274,5302626519984503993,4690617320601]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_51 : List (List Nat) := [[w358,w3,w4,w2,w21,w62],[w359,w3,w4,w2,w21,w62],[w3,w4,w187,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_51 : LevelN true s13_T 7 s13_d_7_51 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 150 [17307386144859754978,4733330498909168701,3665699215918514510,16304968011576192515,16290050221773922737,12682189533713657874,2612420111309482763,5454668677837414462,16311552877321118270,8070542753588441089,8132407992323748575,4463881672605381343,13506330338311410304,4702957903356326583,138863665724275]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_52 : List (List Nat) := [[w3,w188,w4,w2,w21,w62],[w189,w3,w4,w2,w21,w62],[w3,w4,w190,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_52 : LevelN true s13_T 7 s13_d_7_52 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 211 [17297514681921962721,4488880489821970205,3825031585579671569,12877405123301471542,91237630644802229,13167122420584218881,4820397188310117,193654943929872432,77759945952571435,4734936998910886160,4905617366680928574,8159180115127941659,6142334107867495920,15191168541902692208,2183040186390339444,8148050843607907089,8914612765337170289,3757167798035593003,8678979107767]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_53 : List (List Nat) := [[w3,w338,w4,w2,w21,w62],[w192,w3,w4,w2,w21,w62],[w3,w113,w4,w2,w21,w62],[w3,w185,w4,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_53 : LevelN true s13_T 7 s13_d_7_53 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 208 [16167111154024448482,367378654899705,12694240018477024003,2379030901431525122,7295257573366751134,1288623817447306886,4463070542980715234,193702063116640117,3300505225411956763,279150638420394046,12201341701181906473,16115354942648203947,2436212321416121171,9286148683313446942,18015488165818653454,16100969082300579901,9115531329590230656,16298798784894678465,6043600308807405044,15816287109299074508,16069374419649174535,4463272887496673489,7196502569193169584,16293103281226248640,244284802199862773]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_54 : List (List Nat) := [[w160,w3,w4,w67,w2,w21,w62],[w158,w160,w3,w4,w2,w21,w62],[w178,w3,w4,w67,w2,w21,w62],[w3,w4,w67,w2,w66,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_54 : LevelN true s13_T 7 s13_d_7_54 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 249 [8233870112149814777,10606987672732971922,16112046338614836727,5061465692561511011,1338159817953501072,3355996020580695545,3679327792853698964,2959030310869805329,10677634800881178914,4464695827454249574,10620578194734684629,16810867443976922356,4465117949993763905,16102493436412934022,8747080551823734850,17851457444778763231,8616765990098302509,7196498346013325207,16101976420043186041,18192259006352356866,14284853985190242812,18402798682341467103,4262443679569872701,8349452973389156831,18161719733982722180,3784211384615345308,7204765429855091964,3368004]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_55 : List (List Nat) := [[w3,w4,w2,w66,w21,w62],[w110,w3,w4,w67,w2,w21,w62],[w110,w3,w4,w2,w21,w62],[w296,w3,w4,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_55 : LevelN true s13_T 7 s13_d_7_55 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 267 [17806658372170490335,17682621004484517365,18229551142252384301,17691640367134038469,12915750242097249069,8592294641617171423,2986976342712456485,17909764447440510204,14338394984515257917,11253193439908920425,9926870930969052459,8349457359159392712,14780238919508573690,8967756769249850163,17601201137616633335,8086527547500914493,9502453874426265072,3312383429794979696,3312723247417777924,4463370556616728327,4465257184220803128,4466065065805290328,2164679445749948280,13563592637022721,216647955865665604,15217094556790046784,11388763290311176928,12089852055978621467,13203287225703103515,14733382981892114291,8724281270357325687,4465309401053585269,16683712035307292680,28058285665]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_56 : List (List Nat) := [[w3,w161,w4,w67,w2,w21,w62],[w3,w4,w67,w2,w197,w21,w62],[w198,w3,w4,w67,w2,w21,w62],[w198,w3,w4,w2,w21,w62],[w162,w3,w4,w67,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_56 : LevelN true s13_T 7 s13_d_7_56 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 254 [13208912038424231415,2159256385226006387,8248126633818322909,13268694749208133111,8617610498445401971,2158263080649258903,4464109282196929517,17814869300938465256,4294497196566104125,4321271959330730270,12948011515670443116,4844596774464369599,8591470738386550580,8586462283599854395,4467117690820248379,3976102051223386952,4465102680537371615,16094557810026182457,4276517438085117075,1626889154848862239,3103283681788039185,16226769766115381937,3310679761089778609,3323097831391108965,16552245816746324959,17830284964545221553,11042253958631356733,4465162312474072031,8904706592529151941,7196474819705257465,8739004141052753679,8750058204973740658,489847]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_57 : List (List Nat) := [[w446,w3,w4,w2,w21,w62],[w300,w3,w4,w2,w21,w62],[w3,w169,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_57 : LevelN true s13_T 7 s13_d_7_57 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 153 [26512532504118067,3738091326939005616,2162259152644268094,3032386213481689572,13168385532161628709,10350931072618474322,1007185862177282654,16374612710087112184,5728824378481184241,17370698510374265630,3537610440588773693,4472606986250967838,6562502405560340755,6583720669552394513,33285511123985]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_58 : List (List Nat) := [[w3,w130,w4,w2,w21,w62],[w364,w3,w4,w2,w21,w62],[w3,w170,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_58 : LevelN true s13_T 7 s13_d_7_58 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 183 [9358238261784867908,16093144472181114867,16354236411628682754,16806855817767547876,3426205102548934994,13045307432567913982,4963799305084403378,4464873882398241844,17430306041580367827,144679284323038946,3098491176635006977,4630618723426435760,5638984883925547232,1577563590177474272,9358266789435531025,16437676002329180949,3103288071224966673,16222266235207488177,1243298830169095666,1581376945]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_59 : List (List Nat) := [[w3,w275,w4,w2,w21,w62],[w399,w3,w4,w2,w21,w62],[w3,w171,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_59 : LevelN true s13_T 7 s13_d_7_59 := levelStep_fast (nl := 770) (nx := s13_x_6) (decHints s13_P 167 [9613877052786975539,5885838435349385951,13049476764255998626,4984782821791020722,13164462473739814216,4465474353183133174,3705204759632274278,13631955648250115,289356283309130416,1432001765982473807,1975702952976850485,17573328501915849067,6587476919052236829,16240329891293713119,12766318120417694003,16226771887824441621,6583760607347873205,7035755]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_7 : List (List Nat) := (((((s13_d_7_0 ++ (s13_d_7_1 ++ s13_d_7_2)) ++ ((s13_d_7_3 ++ s13_d_7_4) ++ (s13_d_7_5 ++ s13_d_7_6))) ++ (((s13_d_7_7 ++ s13_d_7_8) ++ (s13_d_7_9 ++ s13_d_7_10)) ++ ((s13_d_7_11 ++ s13_d_7_12) ++ (s13_d_7_13 ++ s13_d_7_14)))) ++ (((s13_d_7_15 ++ (s13_d_7_16 ++ s13_d_7_17)) ++ ((s13_d_7_18 ++ s13_d_7_19) ++ (s13_d_7_20 ++ s13_d_7_21))) ++ (((s13_d_7_22 ++ s13_d_7_23) ++ (s13_d_7_24 ++ s13_d_7_25)) ++ ((s13_d_7_26 ++ s13_d_7_27) ++ (s13_d_7_28 ++ s13_d_7_29))))) ++ ((((s13_d_7_30 ++ (s13_d_7_31 ++ s13_d_7_32)) ++ ((s13_d_7_33 ++ s13_d_7_34) ++ (s13_d_7_35 ++ s13_d_7_36))) ++ (((s13_d_7_37 ++ s13_d_7_38) ++ (s13_d_7_39 ++ s13_d_7_40)) ++ ((s13_d_7_41 ++ s13_d_7_42) ++ (s13_d_7_43 ++ s13_d_7_44)))) ++ (((s13_d_7_45 ++ (s13_d_7_46 ++ s13_d_7_47)) ++ ((s13_d_7_48 ++ s13_d_7_49) ++ (s13_d_7_50 ++ s13_d_7_51))) ++ (((s13_d_7_52 ++ s13_d_7_53) ++ (s13_d_7_54 ++ s13_d_7_55)) ++ ((s13_d_7_56 ++ s13_d_7_57) ++ (s13_d_7_58 ++ s13_d_7_59))))))
set_option maxRecDepth 16384 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_0 (LevelN_append s13_l_7_1 s13_l_7_2)) (LevelN_append (LevelN_append s13_l_7_3 s13_l_7_4) (LevelN_append s13_l_7_5 s13_l_7_6))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_7 s13_l_7_8) (LevelN_append s13_l_7_9 s13_l_7_10)) (LevelN_append (LevelN_append s13_l_7_11 s13_l_7_12) (LevelN_append s13_l_7_13 s13_l_7_14)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_15 (LevelN_append s13_l_7_16 s13_l_7_17)) (LevelN_append (LevelN_append s13_l_7_18 s13_l_7_19) (LevelN_append s13_l_7_20 s13_l_7_21))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_22 s13_l_7_23) (LevelN_append s13_l_7_24 s13_l_7_25)) (LevelN_append (LevelN_append s13_l_7_26 s13_l_7_27) (LevelN_append s13_l_7_28 s13_l_7_29))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_30 (LevelN_append s13_l_7_31 s13_l_7_32)) (LevelN_append (LevelN_append s13_l_7_33 s13_l_7_34) (LevelN_append s13_l_7_35 s13_l_7_36))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_37 s13_l_7_38) (LevelN_append s13_l_7_39 s13_l_7_40)) (LevelN_append (LevelN_append s13_l_7_41 s13_l_7_42) (LevelN_append s13_l_7_43 s13_l_7_44)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_45 (LevelN_append s13_l_7_46 s13_l_7_47)) (LevelN_append (LevelN_append s13_l_7_48 s13_l_7_49) (LevelN_append s13_l_7_50 s13_l_7_51))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_52 s13_l_7_53) (LevelN_append s13_l_7_54 s13_l_7_55)) (LevelN_append (LevelN_append s13_l_7_56 s13_l_7_57) (LevelN_append s13_l_7_58 s13_l_7_59))))))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 248 = s13_d_7.length := by decide +kernel
def s13_d_8_0 : List (List Nat) := [[w0,w3,w4,w2,w21,w62],[w3,w4,w1,w2,w21,w62],[w13,w3,w4,w2,w21,w62],[w20,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelN true s13_T 8 s13_d_8_0 := levelStep_fast (nl := 248) (nx := s13_x_7) (decHints s13_P 276 [17446941728212587042,9366308819873166224,1957679017620345631,2255933874059025791,2395810546002818073,4540858781409618703,17384159324937394946,2797053272428515891,18266348420039270177,2006336866356576101,2332651486659591551,10439064388398765040,2756165757653753604,12838395367387177762,1004905395850781218,1139961083757075529,16076805094156235765,2464562838209938576,2462099772172034290,17447580622396952799,6848390649355625109,3197284426672249611,10439095628069744415,12969627337987568053,1004783825702809647,4547930892829596505,3098581072649327372,293864407151084209,10305047327446733455,3386811426252594947,1302123111085645570,16568848328747320818,18180756777243047055,806661]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := [[w14,w3,w4,w2,w21,w62],[w3,w4,w2,w15,w21,w62],[w11,w3,w4,w2,w21,w62],[w12,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelN true s13_T 8 s13_d_8_1 := levelStep_fast (nl := 248) (nx := s13_x_7) (decHints s13_P 276 [1150089300646101811,194142619266179325,322274756742028075,3676893456015236084,3387182025005846771,12734755002002521860,3581219333281509121,13470754321796641647,17526033237249646363,13164233654856311558,8004286661027479750,3697229134891527733,14318826440713450290,6788383986603226864,3687103869042441999,3693852451950242603,3691736954934422284,3653311268995936818,17707905474155897612,12736246194417819830,16417573838005213958,3523768298123231425,8931539020868684894,14996409085816732735,17374811487768476303,1292848838333902097,5458163461739446751,12822380637985116639,17524597952517110623,13326467051256148934,17576420969421864127,3247654501648408861,5694786125410934573,10318818963201274054,202977736643411773]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_2 : List (List Nat) := [[w331,w3,w4,w2,w21,w62],[w3,w4,w2,w21,w62,w73],[w333,w3,w4,w2,w21,w62],[w82,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_2 : LevelN true s13_T 8 s13_d_8_2 := levelStep_fast (nl := 248) (nx := s13_x_7) (decHints s13_P 278 [2440671730672272452,8222995690149850885,1957661425230874063,8011347213742829919,6853073119289773828,10341662564169469761,17301423901227736846,6853101039013650973,15110785902563305457,356962097726210556,17634948163599857343,2530452134765519980,16482026658980298639,2626475944129607666,16999887390257718340,4914581624377373883,4806541655055459380,4800628580180647726,3593666021067453214,5455032614144752893,12713976140024438852,17356016225064590081,13483284819298227229,2243951469163911963,16140042264078720500,17547183031062230593,15409982977252496413,17713419032716498117,5725479485656908829,7060623276020536824,6727775299902569791,4937343011745778764,5185226348090936564,2158865537991528927,16088298178551346213,11481916069187540305,14144600950448190534,4]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_3 : List (List Nat) := [[w3,w45,w4,w2,w21,w62],[w3,w4,w2,w17,w21,w62],[w18,w3,w4,w2,w21,w62],[w16,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_3 : LevelN true s13_T 8 s13_d_8_3 := levelStep_fast (nl := 248) (nx := s13_x_7) (decHints s13_P 251 [2160410467244048337,17447858771913691077,17429720828481892849,3683453974976450536,14033974187822682658,2158373164419796754,2504320462484971270,9165602785954180129,3594468627784523574,3324890036017684270,17336903566778261983,2584541866602013469,2765737494639158755,2493290097293337131,11028742339360137794,10817069274644033899,3652748271121738801,7052411703335227615,13166995748529709594,16138927586610318838,2387244125042241857,16099147170390941985,2462169232266672784,2500098316292612575,17447580623287743019,7418275084620715549,13334578074974419955,17452541561315265008,3585913197928036621,14668469449663658911,481889777]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_4 : List (List Nat) := [[w3,w149,w4,w2,w21,w62],[w3,w4,w2,w21,w62,w232],[w337,w3,w4,w2,w21,w62],[w160,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_4 : LevelN true s13_T 8 s13_d_8_4 := levelStep_fast (nl := 248) (nx := s13_x_7) (decHints s13_P 251 [8205499080632107249,11813547452742621682,17505720007482349297,16088232387337476955,3548449087185752657,3124357885142630303,1302123183577871025,2468326841197342511,17600260801803173679,7998923294809753373,16081874542615711496,2427209479714972497,16482026658984764542,12834769853628931873,17600388550176680747,4908694076065595690,12766372466261967635,5703511106746760002,5455466341353907956,4747428567747469598,16078455283992189883,2539502982049967985,12838402571160903458,17447650704805982754,5694008989018616562,4863677423569345542,1005114522059690463,17420430855750804185,13513037777727379725,7236]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_5 : List (List Nat) := [[w3,w4,w67,w2,w21,w62],[w3,w4,w2,w21,w62,w136],[w125,w3,w4,w2,w21,w62],[w158,w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_5 : LevelN true s13_T 8 s13_d_8_5 := levelStep_fast (nl := 248) (nx := s13_x_7) (decHints s13_P 250 [9358451427096262239,16102653412241257205,17796679674837727361,14716904654270051183,7635148702558093086,16081371166978834911,9164686565394218369,17600259890582516534,13601628355563894813,4378568440139271362,18213767194272347084,16077345511563398979,3595254648731516560,2175680482735329759,16494730463500210399,4481700869876866865,3116087280476114484,4115714208257192755,17592225920119075908,17594229711268758602,213709854378031373,17946278881635071375,5899484956146527211,1008632452819066360,16077375203409914873,3667089206413049744,4004226954760937267,12910481157081150003,17897036624428838706,7767286035892309778,2177384061360451435,5220199505914674351,5525714311494993908,1716]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := ((s13_d_8_0 ++ (s13_d_8_1 ++ s13_d_8_2)) ++ (s13_d_8_3 ++ (s13_d_8_4 ++ s13_d_8_5)))
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := (LevelN_append (LevelN_append s13_l_8_0 (LevelN_append s13_l_8_1 s13_l_8_2)) (LevelN_append s13_l_8_3 (LevelN_append s13_l_8_4 s13_l_8_5)))
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 24 = s13_d_8.length := rfl
def s13_d_9 : List (List Nat) := [[w3,w4,w2,w21,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := levelStep_fast (nl := 24) (nx := s13_x_8) (decHints s13_P 32 [284394802619874573,17298099608713961405,1150663243316768743,4559326239960195770,13903526022974923442,7723]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def stop_T : Nat := 17041375248259874816
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,24,26),(2,35,39),(3,17,25),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,10,[3,1,0,4,5],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,10,[3,1,0,4,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[17,21,27,31,33,34,35,37,38,48,58,61],[1,2,5,11,16,25,29,39,42,56,57,60])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [131072,2097152,134217728,2147483648,8589934592,17179869184,34359738368,137438953472,274877906944,281474976710656,288230376151711744,2305843009213693952]
def stop_QM : List Nat := [2,4,32,2048,65536,33554432,536870912,549755813888,4398046511104,72057594037927936,144115188075855872,1152921504606846976]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 4095 12 12 4096 (ofL [281543712968705,281543712968705,4097]) (ofL [1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w21,w62,w447]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [192480]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17041375248259874816
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 9]⟩, ⟨.not, [3]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 40) (p2 := 45) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127203__k13

theorem PEqualNP.Outside.V_meta_127203__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17041375248259874816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17041375248259874816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127203__k13.upper, PEqualNP.Outside.V_meta_127203__k13.lower⟩
