import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127138__k13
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
def w0:=0xf0f0f0f0f0f0f0f0
def w1:=0xff00ff00ff00ff00
def w2:=0xcccccccccccccccc
def w3:=0xffff0000ffff0000
def w4:=0xaaaaaaaaaaaaaaaa
def w5:=0x3333000033330000
def w6:=0xff000000ff000000
def w7:=0xcc00cc00cc00cc00
def w8:=0xfcf0fcf0fcf0fcf0
def w9:=0x3300330033003300
def w10:=0xbbbbaaaabbbbaaaa
def w11:=0xffaaaaaaffaaaaaa
def w12:=0xffffaaaaffffaaaa
def w13:=0xff00cc00ff00cc00
def w14:=0x8888aaaa8888aaaa
def w15:=0xc0c0c0c0c0c0c0c0
def w16:=0xf000f000f000f00
def w17:=0xcc00cc00cc00cc
def w18:=0xffccccccffcccccc
def w19:=0xcc00ff00cc00ff00
def w20:=0x3300000033000000
def w21:=0xaaaaaa00aaaaaa
def w22:=0x5555000055550000
def w23:=0xff000000ff0000
def w24:=0xffffccccffffcccc
def w25:=0xcccc0000cccc0000
def w26:=0xf0fff0f0f0fff0f0
def w27:=0x22aa22aa22aa22aa
def w28:=0x8888888888888888
def w29:=0xeeaaeeaaeeaaeeaa
def w30:=0xfcfcf0f0fcfcf0f0
def w31:=0x2222222222222222
def w32:=0xff000000ff00
def w33:=0xc0c0c0c0c0c0c0c
def w34:=0xeeeeeeeeeeeeeeee
def w35:=0xf000f000f000f000
def w36:=0xff33cc00ff33cc00
def w37:=0x33ff000033ff0000
def w38:=0xf0faf0faf0faf0fa
def w39:=0xaa00aa00aa00aa
def w40:=0xffaaffaaffaaffaa
def w41:=0xffccffccffccffcc
def w42:=0x3333222233332222
def w43:=0x4444444444444444
def w44:=0xff330000ff330000
def w45:=0xcc88cc88cc88cc88
def w46:=0xffcc0000ffcc0000
def w47:=0xeaeaeaeaeaeaeaea
def w48:=0x5500550055005500
def w49:=0xa0aaa0aaa0aaa0aa
def w50:=0xddddccccddddcccc
def w51:=0xff00aa00ff00aa00
def w52:=0x7777000077770000
def w53:=0xaa00aa00aa00aa00
def w54:=0xfffffcf0fffffcf0
def w55:=0xa0a0a0a0a0a0a0a
def w56:=0xaa00ff00aa00ff00
def w57:=0xf8f8fafaf8f8fafa
def w58:=0xaa22aa00aa22aa
def w59:=0x3030303030303030
def w60:=0xf0f0fafaf0f0fafa
def w61:=0xa0a0a0a0a0a0a0a0
def w62:=0xccc0ccc0ccc0ccc0
def w63:=0xcf00cf00cf00cf00
def w64:=0xfff0fff0fff0fff0
def w65:=0xf8f8f8f8f8f8f8f8
def w66:=0x30f0000030f0000
def w67:=0x5050505050505050
def w68:=0xe0e0e0e0e0e0e0e0
def w69:=0xfcfff0f0fcfff0f0
def w70:=0xf0fafafaf0fafafa
def w71:=0xfafafafafafafafa
def w72:=0xff33ff00ff33ff00
def w73:=0xcc44cc44cc44cc44
def w74:=0xcccccc00cccccc
def w75:=0x300030003000300
def w76:=0xee00ee00ee00ee00
def w77:=0xff550000ff550000
def w78:=0xafaaafaaafaaafaa
def w79:=0xfcf00000fcf00000
def w80:=0xfcf8fcf8fcf8fcf8
def w81:=0xffffcc00ffffcc00
def w82:=0x2a2a2a2a2a2a2a2a
def w83:=0x3322222233222222
def w84:=0x3333cccc3333cccc
def w85:=0xcccceeeecccceeee
def w86:=0xfefafefafefafefa
def w87:=0xfcf00000fcf0
def w88:=0xffff0000ffff00
def w89:=0xcccccc00cccccc00
def w90:=0xe0eae0eae0eae0ea
def w91:=0xfcff0000fcff0000
def w92:=0xffffff00ffffff00
def w93:=0xaaaa0000aaaa
def w94:=0xbb00aa00bb00aa00
def w95:=0xff005500ff005500
def w96:=0xcccc0000cccc
def w97:=0xbbaaaaaabbaaaaaa
def w98:=0xdddd0000dddd0000
def w99:=0xffbbaaaaffbbaaaa
def w100:=0xf000f000f000f0
def w101:=0xccccffccccccffcc
def w102:=0xfcfcfcfcfcfcfcfc
def w103:=0xffcc00ccffcc00cc
def w104:=0xaaaa0000aaaa0000
def w105:=0xaaaafefaaaaafefa
def w106:=0xccc0ccc0ccc0ccc
def w107:=0x30f030f030f030f0
def w108:=0x33bb22aa33bb22aa
def w109:=0x55ff000055ff0000
def w110:=0xccff0000ccff0000
def w111:=0xf0faf2faf0faf2fa
def w112:=0xf300f300f300f300
def w113:=0xff00fc00ff00fc00
def w114:=0xaaffaa00aaffaa
def w115:=0xff00cc00ff00cc
def w116:=0x3377000033770000
def w117:=0x3f003f003f003f00
def w118:=0xc0ccc0ccc0ccc0cc
def w119:=0xdd00cc00dd00cc00
def w120:=0xdd00dd00dd00dd00
def w121:=0xfcfcfcf0fcfcfcf0
def w122:=0xff00aa00ff00aa
def w123:=0x8888cccc8888cccc
def w124:=0x88aaaaaa88aaaaaa
def w125:=0xbb00bb00bb00bb00
def w126:=0xcc00dd00cc00dd00
def w127:=0xdd55cc00dd55cc00
def w128:=0xff222222ff222222
def w129:=0xff55ff00ff55ff00
def w130:=0xffaaeeaaffaaeeaa
def w131:=0xffbbeeaaffbbeeaa
def w132:=0xffcceeccffcceecc
def w133:=0xfefa0000fefa
def w134:=0x303000003030000
def w135:=0x1111000011110000
def w136:=0x20aa20aa20aa20aa
def w137:=0x3322332233223322
def w138:=0x7700770077007700
def w139:=0x7777444477774444
def w140:=0x88cc88cc88cc88cc
def w141:=0xaaaaffaaaaaaffaa
def w142:=0xeecceecceecceecc
def w143:=0xeeeaeeeaeeeaeeea
def w144:=0xf0fff0faf0fff0fa
def w145:=0xff88aaaaff88aaaa
def w146:=0xfff0fcf0fff0fcf0
def w147:=0x33000000330000
def w148:=0xe0e0e0e0e0e0e0e
def w149:=0xf0005000f000500
def w150:=0xf0c0f0c0f0c0f0c
def w151:=0x3333330033333300
def w152:=0x33cc00cc33cc00cc
def w153:=0x33ff00cc33ff00cc
def w154:=0x44cc44cc44cc44cc
def w155:=0x5450545054505450
def w156:=0x5500000055000000
def w157:=0x5f005f005f005f00
def w158:=0x8c8c8c8c8c8c8c8c
def w159:=0xc8c8c8c8c8c8c8c8
def w160:=0xccffccccccffcccc
def w161:=0xcfc0cfc0cfc0cfc0
def w162:=0xf050f050f050f050
def w163:=0xf0c0f0c0f0c0f0c0
def w164:=0xf0f3f0f0f0f3f0f0
def w165:=0xf500f500f500f500
def w166:=0xfcf0f0f0fcf0f0f0
def w167:=0xfcfcf8f8fcfcf8f8
def w168:=0xff888888ff888888
def w169:=0xff88ff88ff88ff88
def w170:=0xff88ffaaff88ffaa
def w171:=0xffcccc00ffcccc00
def w172:=0xbb00aa00bb00aa
def w173:=0xc000c000c000c00
def w174:=0x3300ff003300ff00
def w175:=0x33aaaaaa33aaaaaa
def w176:=0x33bb00aa33bb00aa
def w177:=0xb0b0b0b0b0b0b0b0
def w178:=0xbb88aaaabb88aaaa
def w179:=0xc000c000c000c000
def w180:=0xcc000000cc000000
def w181:=0xcc888888cc888888
def w182:=0xcccc8888cccc8888
def w183:=0xcceeeeeecceeeeee
def w184:=0xcfcccfcccfcccfcc
def w185:=0xfc00fc00fc00fc00
def w186:=0xfcfcfefefcfcfefe
def w187:=0xff003300ff003300
def w188:=0xff88cc88ff88cc88
def w189:=0xffc0ffc0ffc0ffc0
def w190:=0x330000003300
def w191:=0xffcc0000ffcc
def w192:=0xbbaaaa00bbaaaa
def w193:=0xccffcc00ccffcc
def w194:=0x3000f0003000f00
def w195:=0xf0000000f000000
def w196:=0x2222332222223322
def w197:=0x222a222a222a222a
def w198:=0x3300110033001100
def w199:=0x3300cc003300cc00
def w200:=0x3333303033333030
def w201:=0x33bbaaaa33bbaaaa
def w202:=0x33ff22aa33ff22aa
def w203:=0x5555444455554444
def w204:=0x7700550077005500
def w205:=0x7777222277772222
def w206:=0x8800ff008800ff00
def w207:=0xbb33aa00bb33aa00
def w208:=0xc0f0c0f0c0f0c0f0
def w209:=0xcc0ccc0ccc0ccc0c
def w210:=0xcc444444cc444444
def w211:=0xcc88eeaacc88eeaa
def w212:=0xcc88ffaacc88ffaa
def w213:=0xcccc00cccccc00cc
def w214:=0xcccc4444cccc4444
def w215:=0xcfcccccccfcccccc
def w216:=0xeeccffcceeccffcc
def w217:=0xefaaefaaefaaefaa
def w218:=0xf0fbf0faf0fbf0fa
def w219:=0xf0fcf0fcf0fcf0fc
def w220:=0xfaf0faf0faf0faf0
def w221:=0xfcfffcfcfcfffcfc
def w222:=0xff000300ff000300
def w223:=0xff004400ff004400
def w224:=0xff00ffaaff00ffaa
def w225:=0xff22ff22ff22ff22
def w226:=0xff440000ff440000
def w227:=0xff444444ff444444
def w228:=0xfff3fcf0fff3fcf0
def w229:=0xffff00ccffff00cc
def w230:=0x8822aa008822aa
def w231:=0xee00ee00ee00ee
def w232:=0x300000003000000
def w233:=0x700070007000700
def w234:=0xf0a0f0a0f0a0f0a
def w235:=0x1f001f001f001f00
def w236:=0x2200330022003300
def w237:=0x2222000022220000
def w238:=0x3300cccc3300cccc
def w239:=0x3330333033303330
def w240:=0x3333aaaa3333aaaa
def w241:=0x33aa22aa33aa22aa
def w242:=0x33bb000033bb0000
def w243:=0x4400440044004400
def w244:=0x4c4c4c4c4c4c4c4c
def w245:=0x55dd00cc55dd00cc
def w246:=0x7070707070707070
def w247:=0x7700000077000000
def w248:=0xa0f0a0f0a0f0a0f0
def w249:=0xaa000000aa000000
def w250:=0xaa88ffccaa88ffcc
def w251:=0xab00af00ab00af00
def w252:=0xababaaaaababaaaa
def w253:=0xaf00af00af00af00
def w254:=0xafaaaaaaafaaaaaa
def w255:=0xbb88bbaabb88bbaa
def w256:=0xc0c8c0c8c0c8c0c8
def w257:=0xc4c4c4c4c4c4c4c4
def w258:=0xcc003300cc003300
def w259:=0xcc00cccccc00cccc
def w260:=0xccccff00ccccff00
def w261:=0xcceecceecceeccee
def w262:=0xccffff00ccffff00
def w263:=0xd0d0d0d0d0d0d0d0
def w264:=0xddccccccddcccccc
def w265:=0xe0aae0aae0aae0aa
def w266:=0xe2eae2eae2eae2ea
def w267:=0xee00ff00ee00ff00
def w268:=0xf030f030f030f030
def w269:=0xf2f2f2f2f2f2f2f2
def w270:=0xf3f0f3f0f3f0f3f0
def w271:=0xf5f0f5f0f5f0f5f0
def w272:=0xf8fafafaf8fafafa
def w273:=0xfa00fa00fa00fa00
def w274:=0xfafffafafafffafa
def w275:=0xfc00ff00fc00ff00
def w276:=0xfc0cfc0cfc0cfc0c
def w277:=0xfcf8f8f8fcf8f8f8
def w278:=0xfcfefcfefcfefcfe
def w279:=0xfefa0000fefa0000
def w280:=0xfefefafafefefafa
def w281:=0xff00ccccff00cccc
def w282:=0xff00ee00ff00ee00
def w283:=0xff30ff30ff30ff30
def w284:=0xff33aa22ff33aa22
def w285:=0xff55cc44ff55cc44
def w286:=0xff880000ff880000
def w287:=0xff88eeaaff88eeaa
def w288:=0xffccff00ffccff00
def w289:=0xffddccccffddcccc
def w290:=0xffff2222ffff2222
def w291:=0xffffaa00ffffaa00
def w292:=0xffffeeeeffffeeee
def w293:=0xfffff8f8fffff8f8
def w294:=0x550000005500
def w295:=0xeeee0000eeee
def w296:=0xcc33cc00cc33cc
def w297:=0x3030c0c03030c0c
def w298:=0x307000003070000
def w299:=0x30f020a030f020a
def w300:=0x707000007070000
def w301:=0xafa0afa0afa0afa
def w302:=0xc8c0c8c0c8c0c8c
def w303:=0xf0500000f050000
def w304:=0xfcc0fcc0fcc0fcc
def w305:=0x1100110011001100
def w306:=0x1133000011330000
def w307:=0x1155000011550000
def w308:=0x2200ff002200ff00
def w309:=0x3032303230323032
def w310:=0x30ba30ba30ba30ba
def w311:=0x3233323232333232
def w312:=0x32fa32fa32fa32fa
def w313:=0x3300220033002200
def w314:=0x3311000033110000
def w315:=0x3322000033220000
def w316:=0x3333110033331100
def w317:=0x3333fcf03333fcf0
def w318:=0x3377222233772222
def w319:=0x33cc33cc33cc33cc
def w320:=0x33cccccc33cccccc
def w321:=0x33f033f033f033f0
def w322:=0x3f303f303f303f30
def w323:=0x4f444f444f444f44
def w324:=0x50f050f050f050f0
def w325:=0x5454505054545050
def w326:=0x5555aaaa5555aaaa
def w327:=0x55cc00cc55cc00cc
def w328:=0x5f505f505f505f50
def w329:=0x8800880088008800
def w330:=0x88888a8a88888a8a
def w331:=0x8888fefa8888fefa
def w332:=0xaabbaaaaaabbaaaa
def w333:=0xab00ab00ab00ab00
def w334:=0xabafaaaaabafaaaa
def w335:=0xacacacacacacacac
def w336:=0xafafaaaaafafaaaa
def w337:=0xba30ba30ba30ba30
def w338:=0xbb330000bb330000
def w339:=0xbb88aa88bb88aa88
def w340:=0xbbb0bbb0bbb0bbb0
def w341:=0xc0eac0eac0eac0ea
def w342:=0xcacacacacacacaca
def w343:=0xcc33ff00cc33ff00
def w344:=0xcc88aaaacc88aaaa
def w345:=0xccaaeeaaccaaeeaa
def w346:=0xccccccc0ccccccc0
def w347:=0xdd000000dd000000
def w348:=0xdd00ff00dd00ff00
def w349:=0xddffccccddffcccc
def w350:=0xe0eee0eee0eee0ee
def w351:=0xeac0eac0eac0eac0
def w352:=0xeca0eca0eca0eca0
def w353:=0xeeaaaaaaeeaaaaaa
def w354:=0xeecccccceecccccc
def w355:=0xeee0eee0eee0eee0
def w356:=0xeeee0000eeee0000
def w357:=0xf0a0f0a0f0a0f0a0
def w358:=0xf100f100f100f100
def w359:=0xf3c0f3c0f3c0f3c0
def w360:=0xf4f4f4f4f4f4f4f4
def w361:=0xf8ff0000f8ff0000
def w362:=0xfc00f000fc00f000
def w363:=0xfc30fc30fc30fc30
def w364:=0xff00aaaaff00aaaa
def w365:=0xff220000ff220000
def w366:=0xff22ee22ff22ee22
def w367:=0xff44ff44ff44ff44
def w368:=0xff88aa88ff88aa88
def w369:=0xffccaa88ffccaa88
def w370:=0xffe0ffe0ffe0ffe0
def w371:=0xffff00aaffff00aa
def w372:=0xffff0300ffff0300
def w373:=0xffff4444ffff4444
def w374:=0xffff8888ffff8888
def w375:=0xfffff0fafffff0fa
def w376:=0xfffffefafffffefa
def w377:=0xcc000000cc
def w378:=0x444400004444
def w379:=0xcc000000cc00
def w380:=0xfefe0000fefe
def w381:=0xffaa0000ffaa
def w382:=0xffee0000ffee
def w383:=0x22ff220022ff22
def w384:=0x33330000333300
def w385:=0x33ff000033ff00
def w386:=0x44004400440044
def w387:=0x55000000550000
def w388:=0x88aaaa0088aaaa
def w389:=0x88ff880088ff88
def w390:=0xaa55aa00aa55aa
def w391:=0xaaeeaa00aaeeaa
def w392:=0xcc000000cc0000
def w393:=0xcc44cc00cc44cc
def w394:=0xccff0000ccff00
def w395:=0xdd00cc00dd00cc
def w396:=0xeeeeee00eeeeee
def w397:=0xf0fcf000f0fcf0
def w398:=0xff004400ff0044
def w399:=0xff00ee00ff00ee
def w400:=0xff00f000ff00f0
def w401:=0xfffcf000fffcf0
def w402:=0x105000001050000
def w403:=0x2000a0a02000a0a
def w404:=0x300010003000100
def w405:=0x301000003010000
def w406:=0x303020203030202
def w407:=0x3030a0a03030a0a
def w408:=0x307020203070202
def w409:=0x30f000c030f000c
def w410:=0x30ffcf0030ffcf0
def w411:=0x3ff000003ff0000
def w412:=0x4cc04cc04cc04cc
def w413:=0x700000007000000
def w414:=0x707040407070404
def w415:=0x8cc08cc08cc08cc
def w416:=0xa2a0a2a0a2a0a2a
def w417:=0xaaa0aaa0aaa0aaa
def w418:=0xace0ace0ace0ace
def w419:=0xc040c040c040c04
def w420:=0xc4c0c4c0c4c0c4c
def w421:=0xcae0cae0cae0cae
def w422:=0xcfc0cfc0cfc0cfc
def w423:=0xe000e000e000e00
def w424:=0xe000e0e0e000e0e
def w425:=0xe0a0e0a0e0a0e0a
def w426:=0xeee0eee0eee0eee
def w427:=0xf000a000f000a00
def w428:=0xf000a0a0f000a0a
def w429:=0xf000c0c0f000c0c
def w430:=0xf050c040f050c04
def w431:=0xfaaafaa0faaafaa
def w432:=0xff00ff00ff00ff0
def w433:=0x10f010f010f010f0
def w434:=0x11dd00cc11dd00cc
def w435:=0x11ff000011ff0000
def w436:=0x2200220022002200
def w437:=0x2222323222223232
def w438:=0x2222fef22222fef2
def w439:=0x2222ff222222ff22
def w440:=0x22aa00aa22aa00aa
def w441:=0x22aa33aa22aa33aa
def w442:=0x22aaaaaa22aaaaaa
def w443:=0x22ee22ee22ee22ee
def w444:=0x22f222f222f222f2
def w445:=0x2323222223232222
def w446:=0x2aaa2aaa2aaa2aaa
def w447:=0x2e2a2e2a2e2a2e2a
def w448:=0x2eaa2eaa2eaa2eaa
def w449:=0x2f002f002f002f00
def w450:=0x2f222f222f222f22
def w451:=0x2f2a2f2a2f2a2f2a
def w452:=0x2faa2faa2faa2faa
def w453:=0x30b030b030b030b0
def w454:=0x3232323232323232
def w455:=0x3272327232723272
def w456:=0x3300770033007700
def w457:=0x3300aaaa3300aaaa
def w458:=0x3311330033113300
def w459:=0x3322330033223300
def w460:=0x3333002233330022
def w461:=0x3333220033332200
def w462:=0x3333303233333032
def w463:=0x3333323233333232
def w464:=0x3333332233333322
def w465:=0x338822aa338822aa
def w466:=0x33ff30f033ff30f0
def w467:=0x33ffcccc33ffcccc
def w468:=0x3700370037003700
def w469:=0x3a3a3a3a3a3a3a3a
def w470:=0x3b003b003b003b00
def w471:=0x3b0a3b0a3b0a3b0a
def w472:=0x3c3c3c3c3c3c3c3c
def w473:=0x3cf03cf03cf03cf0
def w474:=0x3f2a3f2a3f2a3f2a
def w475:=0x40cc40cc40cc40cc
def w476:=0x4440444044404440
def w477:=0x4444000044440000
def w478:=0x4444cccc4444cccc
def w479:=0x44cc00cc44cc00cc
def w480:=0x44cc55cc44cc55cc
def w481:=0x44f444f444f444f4
def w482:=0x4500450045004500
def w483:=0x4c004c004c004c00
def w484:=0x4c0c4c0c4c0c4c0c
def w485:=0x4f004f004f004f00
def w486:=0x4f4445444f444544
def w487:=0x50dc50dc50dc50dc
def w488:=0x5454545454545454
def w489:=0x5455505054555050
def w490:=0x54fc54fc54fc54fc
def w491:=0x54ff000054ff0000
def w492:=0x54ff545054ff5450
def w493:=0x5500ff005500ff00
def w494:=0x5511000055110000
def w495:=0x5544000055440000
def w496:=0x5544444455444444
def w497:=0x5544554455445544
def w498:=0x5555545055555450
def w499:=0x5555550055555500
def w500:=0x55aa55aa55aa55aa
def w501:=0x55aaaaaa55aaaaaa
def w502:=0x55cc44cc55cc44cc
def w503:=0x55cccccc55cccccc
def w504:=0x55ff44cc55ff44cc
def w505:=0x5a5a5a5a5a5a5a5a
def w506:=0x5c5c5c5c5c5c5c5c
def w507:=0x5d0c5d0c5d0c5d0c
def w508:=0x5f4c5f4c5f4c5f4c
def w509:=0x6666666666666666
def w510:=0x66aa66aa66aa66aa
def w511:=0x7300730073007300
def w512:=0x7350735073507350
def w513:=0x7474545474745454
def w514:=0x7530753075307530
def w515:=0x7672767276727672
def w516:=0x7700330077003300
def w517:=0x7700440077004400
def w518:=0x7733000077330000
def w519:=0x7733550077335500
def w520:=0x7744444477444444
def w521:=0x7755330077553300
def w522:=0x7770777077707770
def w523:=0x7773545077735450
def w524:=0x7777666677776666
def w525:=0x7777747077777470
def w526:=0x77ff44cc77ff44cc
def w527:=0x80cc80cc80cc80cc
def w528:=0x8800bb008800bb00
def w529:=0x8880888088808880
def w530:=0x8888aa888888aa88
def w531:=0x8888ff888888ff88
def w532:=0x88bbaaaa88bbaaaa
def w533:=0x88f888f888f888f8
def w534:=0x8a008a008a008a00
def w535:=0x8c008c008c008c00
def w536:=0x8c0c8c0c8c0c8c0c
def w537:=0x8c888c888c888c88
def w538:=0x8f008f008f008f00
def w539:=0x8f888f888f888f88
def w540:=0x9999aaaa9999aaaa
def w541:=0xa0a2a0a2a0a2a0a2
def w542:=0xa0aaaaaaa0aaaaaa
def w543:=0xa0eca0eca0eca0ec
def w544:=0xa2a2a2a2a2a2a2a2
def w545:=0xa2aaa2aaa2aaa2aa
def w546:=0xa8a8aaaaa8a8aaaa
def w547:=0xa8aaa0a0a8aaa0a0
def w548:=0xa8aaaaaaa8aaaaaa
def w549:=0xa8fca8fca8fca8fc
def w550:=0xaa008800aa008800
def w551:=0xaa00bb00aa00bb00
def w552:=0xaa888888aa888888
def w553:=0xaa88aaaaaa88aaaa
def w554:=0xaa88bb88aa88bb88
def w555:=0xaaaabbaaaaaabbaa
def w556:=0xaaaaeeaaaaaaeeaa
def w557:=0xaaaaeeeeaaaaeeee
def w558:=0xaaeeaaeeaaeeaaee
def w559:=0xaaff0000aaff0000
def w560:=0xaaffaaaaaaffaaaa
def w561:=0xabaaaaaaabaaaaaa
def w562:=0xabaaabaaabaaabaa
def w563:=0xabaf0000abaf0000
def w564:=0xae0cae0cae0cae0c
def w565:=0xaeaaaeaaaeaaaeaa
def w566:=0xaeaeaeaeaeaeaeae
def w567:=0xaf8caf8caf8caf8c
def w568:=0xafa0afa0afa0afa0
def w569:=0xafaeafaeafaeafae
def w570:=0xb300b300b300b300
def w571:=0xb3a0b3a0b3a0b3a0
def w572:=0xbb000000bb000000
def w573:=0xbb00ff00bb00ff00
def w574:=0xbb33aa22bb33aa22
def w575:=0xbbaabbaabbaabbaa
def w576:=0xbbbb0000bbbb0000
def w577:=0xbbffaaaabbffaaaa
def w578:=0xc040c040c040c040
def w579:=0xc0c4c0c4c0c4c0c4
def w580:=0xc400c400c400c400
def w581:=0xc4c0c4c0c4c0c4c0
def w582:=0xc800c800c800c800
def w583:=0xc8c0c8c0c8c0c8c0
def w584:=0xc8fac8fac8fac8fa
def w585:=0xcc33cc00cc33cc00
def w586:=0xcc88cc00cc88cc00
def w587:=0xcc88cccccc88cccc
def w588:=0xcc88dd88cc88dd88
def w589:=0xccaaaaaaccaaaaaa
def w590:=0xccaaccaaccaaccaa
def w591:=0xccaaffaaccaaffaa
def w592:=0xccbbeeaaccbbeeaa
def w593:=0xccc8fefaccc8fefa
def w594:=0xcccc4400cccc4400
def w595:=0xcccccc88cccccc88
def w596:=0xccccddccccccddcc
def w597:=0xccccfefeccccfefe
def w598:=0xccccffeeccccffee
def w599:=0xccddccccccddcccc
def w600:=0xccff88aaccff88aa
def w601:=0xccffaaaaccffaaaa
def w602:=0xccffcceeccffccee
def w603:=0xccffffccccffffcc
def w604:=0xcd00cd00cd00cd00
def w605:=0xcdcdcccccdcdcccc
def w606:=0xce0ace0ace0ace0a
def w607:=0xcecccecececccece
def w608:=0xcececececececece
def w609:=0xcf00cc00cf00cc00
def w610:=0xcf0fcc00cf0fcc00
def w611:=0xcf8acf8acf8acf8a
def w612:=0xcf8fcc88cf8fcc88
def w613:=0xcfcccdcccfcccdcc
def w614:=0xcfcdcccccfcdcccc
def w615:=0xcfcfcccccfcfcccc
def w616:=0xd050d050d050d050
def w617:=0xd5c0d5c0d5c0d5c0
def w618:=0xdc50dc50dc50dc50
def w619:=0xdcdcdcdcdcdcdcdc
def w620:=0xdcdddcdcdcdddcdc
def w621:=0xdd00ccccdd00cccc
def w622:=0xdd11cc00dd11cc00
def w623:=0xddcc0000ddcc0000
def w624:=0xddccddccddccddcc
def w625:=0xddd0ddd0ddd0ddd0
def w626:=0xdddddcd0dddddcd0
def w627:=0xdddddcdcdddddcdc
def w628:=0xddff0000ddff0000
def w629:=0xe000e000e000e000
def w630:=0xe2aae2aae2aae2aa
def w631:=0xeaaaeaaaeaaaeaaa
def w632:=0xee0eee0eee0eee0e
def w633:=0xee22ff00ee22ff00
def w634:=0xee22ff22ee22ff22
def w635:=0xeeaaffaaeeaaffaa
def w636:=0xeeccff00eeccff00
def w637:=0xeeeeaaaaeeeeaaaa
def w638:=0xeeeecccceeeecccc
def w639:=0xeeff0000eeff0000
def w640:=0xf0f0fcf0f0f0fcf0
def w641:=0xf0f5f0f0f0f5f0f0
def w642:=0xf0fcf0f0f0fcf0f0
def w643:=0xf200f200f200f200
def w644:=0xf222f222f222f222
def w645:=0xf3a2f3a2f3a2f3a2
def w646:=0xf3f0fbfaf3f0fbfa
def w647:=0xf3fbf0faf3fbf0fa
def w648:=0xf3fff0f0f3fff0f0
def w649:=0xf400f400f400f400
def w650:=0xf444f444f444f444
def w651:=0xf4f0f4f0f4f0f4f0
def w652:=0xf4f4f0f0f4f4f0f0
def w653:=0xf5c4f5c4f5c4f5c4
def w654:=0xf5fff0f0f5fff0f0
def w655:=0xf800f800f800f800
def w656:=0xf800ff00f800ff00
def w657:=0xf888f888f888f888
def w658:=0xf8f8faf8f8f8faf8
def w659:=0xf8f8fff8f8f8fff8
def w660:=0xf8fbfafaf8fbfafa
def w661:=0xfa0afa0afa0afa0a
def w662:=0xfa32fa32fa32fa32
def w663:=0xfaaafaaafaaafaaa
def w664:=0xfac8fac8fac8fac8
def w665:=0xfaeafaeafaeafaea
def w666:=0xfbfbfafafbfbfafa
def w667:=0xfc00fe00fc00fe00
def w668:=0xfc54fc54fc54fc54
def w669:=0xfca8fca8fca8fca8
def w670:=0xfca8feaafca8feaa
def w671:=0xfcccfcccfcccfccc
def w672:=0xfcdcfcdcfcdcfcdc
def w673:=0xfcf0fff0fcf0fff0
def w674:=0xfcf4fcf4fcf4fcf4
def w675:=0xfcfafafafcfafafa
def w676:=0xfcfcfff0fcfcfff0
def w677:=0xfcfe0000fcfe0000
def w678:=0xfcfff8fafcfff8fa
def w679:=0xfcfffafafcfffafa
def w680:=0xfd00f500fd00f500
def w681:=0xfdf5fcf0fdf5fcf0
def w682:=0xfdfcf5f0fdfcf5f0
def w683:=0xfdfdf0f0fdfdf0f0
def w684:=0xfdff0000fdff0000
def w685:=0xfe00fa00fe00fa00
def w686:=0xfeaafaaafeaafaaa
def w687:=0xfeccfeccfeccfecc
def w688:=0xfef0fef0fef0fef0
def w689:=0xfefaaaaafefaaaaa
def w690:=0xfefffafafefffafa
def w691:=0xff001100ff001100
def w692:=0xff002200ff002200
def w693:=0xff008800ff008800
def w694:=0xff00eeeeff00eeee
def w695:=0xff00f800ff00f800
def w696:=0xff00fcf0ff00fcf0
def w697:=0xff00ffccff00ffcc
def w698:=0xff0cff0cff0cff0c
def w699:=0xff0eff0eff0eff0e
def w700:=0xff110000ff110000
def w701:=0xff22aa22ff22aa22
def w702:=0xff33ccccff33cccc
def w703:=0xff33ee00ff33ee00
def w704:=0xff33ee22ff33ee22
def w705:=0xff33fc30ff33fc30
def w706:=0xff33ff22ff33ff22
def w707:=0xff44ff00ff44ff00
def w708:=0xff505450ff505450
def w709:=0xff55aa00ff55aa00
def w710:=0xff77cc44ff77cc44
def w711:=0xffaa0000ffaa0000
def w712:=0xffaaff00ffaaff00
def w713:=0xffcc030cffcc030c
def w714:=0xffcc88ccffcc88cc
def w715:=0xffccaaccffccaacc
def w716:=0xffccfcc0ffccfcc0
def w717:=0xffee0000ffee0000
def w718:=0xffeeaaaaffeeaaaa
def w719:=0xffeeffeeffeeffee
def w720:=0xfff8f8f8fff8f8f8
def w721:=0xfffafafafffafafa
def w722:=0xfffcf0f0fffcf0f0
def w723:=0xffff0a0affff0a0a
def w724:=0xffff1100ffff1100
def w725:=0xffff2200ffff2200
def w726:=0xffff3300ffff3300
def w727:=0xffff5450ffff5450
def w728:=0xffff5500ffff5500
def w729:=0xffffeeaaffffeeaa
def w730:=0xffffffaaffffffaa
def w731:=0xffffffccffffffcc
def w732:=0xffffffff00000000

def s0_T : Nat := 1880844493789993498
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
def s0_d_1:=[[w4,w177],[w47,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w59,w4,w0],[w43,w4,w0],[w4,w15,w0],[w4,w34,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [531]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 9404222468949967490
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,128]
def s1_QM : List Nat := [1,4,8,16,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w55,w28],[w31,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w55,w4,w2],[w31,w4,w0],[w28,w4,w0],[w61,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 4 [0x1010]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [786]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1:=[[w2,w68],[w619,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w31,w2,w0],[w67,w2,w0],[w61,w2,w0],[w2,w34,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x1203]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2:=[[w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 2170205185142300190
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16]
def s4_QM : List Nat := [1,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_1:=[[w34,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2:=[[w31,w2,w0],[w43,w4,w0],[w4,w34,w0],[w2,w34,w0],[w34,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3:=[[w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [0x10432]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2:=[[w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 4485090715960753726
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32]
def s6_QM : List Nat := [1,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1:=[[w2,w269],[w608,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2:=[[w55,w2,w0],[w31,w2,w0],[w2,w34,w0],[w2,w0,w71]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [1]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3:=[[w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [786]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 2893606913523066920
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32]
def s7_QM : List Nat := [1,2,4,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1:=[[w55,w31],[w28,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2:=[[w55,w4,w2],[w31,w4,w0],[w28,w4,w0],[w61,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [0x1100]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3:=[[w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [786]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3236448666506636522
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (1085102592571150095,3,[1,0,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[3,2,1],true),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(1085102592571150095,3,[1,0,3],false),(17361641481138401520,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[]),(5,[]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(0,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2),(0,0,1)]),(1,[(2,0,1),(0,0,2)]),(2,[(2,0,2)]),(2,[(1,0,2)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(1,[(0,0,1)]),(1,[(2,0,2)]),(2,[(2,0,1)]),(3,[(3,0,2)]),(2,[(1,0,1)]),(3,[(0,0,2)]),(2,[(2,0,2),(1,3,1)]),(3,[(1,0,1),(0,3,2)]),(0,[(2,0,2),(2,0,1)]),(1,[(0,0,1),(2,0,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6,7,10,11,13],[0,2,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64,128,1024,2048,8192]
def s8_QM : List Nat := [1,4,16,256,512,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 28 28 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14],[16,18,44,20,21,17,19,22,23,36,91,29,33,34,37,140],[28,30,38,39,31,32,35,80,108,112,42,61,62,69,40,41],[43,47,48,49,50,51,79,83,93,97,103,107,109,122,128,144],[24,45,46,52,53,54,65,67,68,75,81,85,87,92,110,111],[113,120,121,124,130,134,150,247,55,56,57,63,64,71,72,73],[74,76,77,78,82,84,86,89,90,94,95,98,105,106,114,118],[119,131,133,189,201,332,354,417,25,58,66,88,96,99,100,101],[104,117,123,125,126,127,132,138,139,145,177,192,212,338,59,60],[70,102,115,116,129,135,136,137,141,142,143,148,152,153,154,157],[158,159,160,161,163,164,165,166,181,182,183,186,187,190,191,195],[197,199,200,202,208,209,211,214,215,216,226,229,231,232,234,236],[237,238,246,253,256,259,266,302,446,146,147,149,151,155,156,162],[169,171,172,173,174,176,178,179,180,184,185,188,193,194,196,198],[203,204,205,207,210,213,220,221,223,224,225,227,228,230,233,235],[239,241,244,245,248,250,254,255,257,260,261,264,265,281,288,292],[298,301,309,313,326,331,334,347,353,356,359]]
def s8_d_2:=[[w17,w2,w90],[w16,w7,w90],[w16,w7,w266],[w9,w90,w1],[w15,w7,w265],[w15,w7,w90],[w7,w2,w90],[w7,w68,w90],[w7,w90],[w7,w90,w0],[w7,w90,w38],[w7,w90,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [490]) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 12 = s8_d_2.length := rfl
def s8_d_3:=[[w39,w7,w68],[w39,w7,w68,w0],[w17,w33,w49,w2],[w17,w16,w158,w4],[w17,w16,w2,w47],[w17,w49,w15,w2],[w55,w7,w68,w1],[w33,w49,w7,w2],[w106,w27,w0,w1],[w425,w62,w143,w1],[w16,w27,w107,w2],[w16,w27,w15,w7],[w16,w82,w15,w7],[w16,w312,w4,w2],[w16,w9,w47,w1],[w16,w49,w15,w7],[w16,w4,w15,w7],[w16,w4,w159,w7],[w16,w4,w7,w161],[w16,w4,w7,w68],[w16,w78,w15,w7],[w16,w15,w7,w47],[w16,w15,w7,w29],[w16,w7,w2,w47],[w16,w7,w47],[w16,w7,w47,w0],[w16,w7,w47,w1],[w16,w2,w90,w1],[w304,w78,w2,w0],[w235,w4,w7,w68],[w136,w73,w63,w0],[w136,w2,w63,w616],[w136,w2,w63,w38],[w136,w2,w217,w0],[w197,w143,w0,w1],[w27,w7,w68,w1],[w27,w0,w363,w1],[w82,w62,w0,w1],[w82,w0,w359,w1],[w447,w2,w0,w1],[w448,w2,w0,w1],[w451,w2,w0,w1],[w452,w2,w0,w1],[w59,w49,w7,w0],[w59,w4,w7,w38],[w309,w4,w7,w38],[w310,w4,w7,w0],[w9,w49,w15,w1],[w9,w4,w15,w165],[w9,w47,w35,w1],[w321,w2,w29,w0],[w473,w4,w2,w1],[w117,w7,w47,w0],[w322,w4,w7,w0],[w323,w4,w7,w0],[w67,w7,w2,w38],[w157,w4,w15,w7],[w510,w2,w0,w1],[w49,w15,w7],[w49,w15,w7,w2],[w49,w15,w7,w0],[w49,w15,w7,w1],[w49,w118,w7,w0],[w49,w208,w2,w1],[w49,w7,w184,w0],[w49,w2,w63,w0],[w4,w337,w7,w0],[w4,w340,w7,w0],[w4,w15,w7,w161],[w4,w15,w7,w38],[w4,w15,w352,w1],[w4,w256,w7,w38],[w4,w341,w7,w0],[w4,w7,w161,w0],[w4,w7,w68,w370],[w4,w7,w68,w64],[w4,w7,w350,w0],[w4,w7,w351,w0],[w4,w7,w355,w0],[w4,w73,w63,w0],[w4,w62,w63,w0],[w4,w62,w68,w1],[w4,w62,w76,w0],[w4,w2,w63,w38],[w78,w2,w63,w0],[w15,w2,w90,w1],[w15,w29,w8,w1],[w7,w2,w265,w0],[w7,w2,w29,w38],[w7,w266,w0,w1],[w7,w47,w35,w1],[w7,w47,w0,w189],[w7,w47,w0,w64],[w7,w34,w0,w38],[w7,w34,w38],[w62,w68,w143,w1],[w62,w47,w0,w1],[w62,w76,w143,w0],[w2,w265,w0,w1],[w2,w68,w90,w1],[w2,w90,w0,w1],[w2,w90,w38,w1],[w2,w90,w1],[w2,w630,w0,w1],[w2,w266,w0,w1],[w2,w47,w219,w1],[w2,w29,w0,w112]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 12) (nx := s8_x_2) (decHints s8_P 101 [0xdfa3caaebbca2ba,0xba6c0ea5ca5c0ba1,0xba0e0ba0c0b9c0b0,0xba3b2c0bac1c0ba0,0xc8c3c3b0beb0b0c0,0x9ca0b0ba750f0ba0,0xaeb1caa0b0bb10df,0xb0ea2b8c3c2ca2ba,0xc6ac1c0b1ea0baa0,0xb7c0b0b3b3c1e0b6,0xf7c3cbcd3f0b0be,0x50f50febd3f5]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 107 = s8_d_3.length := by decide +kernel
def s8_d_4_0:=[[w39,w59,w4,w7,w0],[w39,w67,w7,w2,w0],[w39,w4,w15,w7,w0],[w39,w4,w2,w63,w0],[w39,w4,w2,w0,w185],[w39,w7,w2,w29,w0],[w39,w7,w34,w0],[w39,w2,w68,w0,w1],[w39,w2,w68,w1],[w39,w2,w76,w0],[w17,w33,w16,w4,w2],[w17,w16,w67,w4,w2],[w17,w16,w49,w2,w0],[w17,w16,w4,w15,w2],[w17,w16,w4,w2,w71],[w17,w16,w78,w2,w0],[w17,w82,w2,w0,w1],[w17,w117,w4,w2,w0],[w17,w157,w4,w2,w0],[w17,w138,w4,w2,w0],[w17,w158,w4,w0,w1],[w17,w49,w2,w0],[w17,w4,w253,w2,w0],[w17,w4,w125,w2,w0],[w17,w4,w2,w0,w112],[w17,w4,w2,w0,w273],[w17,w4,w2,w0,w220],[w17,w2,w47,w0,w1],[w100,w148,w4,w2,w1],[w100,w138,w4,w2,w0],[w100,w4,w2,w76,w0],[w412,w4,w2,w0,w1],[w415,w4,w2,w0,w1],[w55,w9,w4,w15,w1],[w55,w4,w15,w7,w1],[w55,w4,w208,w2,w1],[w55,w4,w2,w63,w0],[w55,w4,w2,w163,w1],[w55,w4,w2,w0,w283],[w55,w15,w2,w47,w1],[w55,w7,w34,w0,w1],[w55,w2,w68,w1],[w416,w4,w2,w163,w1],[w418,w4,w2,w0,w1],[w301,w4,w2,w35,w1],[w301,w4,w2,w0,w1],[w173,w27,w2,w0,w1],[w173,w107,w4,w2,w1],[w173,w2,w29,w0,w1],[w419,w4,w73,w0,w1],[w33,w16,w4,w7,w2],[w33,w27,w2,w0,w1],[w33,w82,w2,w0,w1],[w33,w107,w4,w2,w1],[w33,w157,w4,w2,w1],[w33,w246,w4,w2,w1],[w33,w140,w4,w0,w1],[w33,w61,w2,w1,w40],[w33,w49,w2,w1],[w33,w248,w4,w2,w1],[w33,w4,w335,w2,w1],[w33,w4,w177,w2,w1],[w33,w4,w73,w0,w1],[w33,w4,w2,w35,w1],[w33,w4,w2,w268,w1],[w33,w4,w2,w162,w1],[w33,w4,w2,w357,w1],[w33,w4,w2,w165,w1],[w33,w4,w2,w276,w1],[w33,w2,w47,w0,w1],[w33,w2,w29,w0,w1],[w420,w4,w2,w0,w1],[w302,w4,w2,w162,w1],[w302,w4,w2,w0,w1],[w421,w4,w2,w0,w1],[w106,w16,w4,w2,w0],[w106,w31,w4,w0,w1],[w106,w9,w4,w0,w1],[w106,w28,w4,w0,w1],[w106,w4,w7,w0,w1],[w106,w4,w2,w0,w1],[w106,w4,w2,w0,w64],[w422,w4,w2,w0,w1],[w423,w4,w2,w76,w0],[w148,w4,w2,w35,w1],[w148,w4,w2,w358,w1],[w148,w4,w2,w1,w699],[w426,w4,w2,w0,w1],[w16,w304,w4,w2,w0],[w16,w31,w2,w71,w1],[w16,w27,w7,w2,w0],[w16,w27,w2,w0,w1],[w16,w82,w15,w2,w1],[w16,w82,w2,w0,w1],[w16,w59,w4,w7,w0],[w16,w107,w4,w7,w2],[w16,w107,w4,w2,w1],[w16,w9,w4,w15,w1],[w16,w43,w4,w7,w0],[w16,w67,w49,w2,w1],[w16,w67,w4,w7,w2],[w16,w324,w4,w2,w1],[w16,w328,w4,w2,w1],[w16,w246,w4,w2,w1],[w16,w158,w4,w2,w1],[w16,w49,w15,w2,w1],[w16,w49,w7,w2,w0],[w16,w248,w4,w2,w1],[w16,w4,w15,w7],[w16,w4,w15,w7,w2],[w16,w4,w15,w7,w0],[w16,w4,w15,w7,w1],[w16,w4,w15,w2,w1],[w16,w4,w118,w7,w0],[w16,w4,w208,w2,w1],[w16,w4,w159,w2,w1],[w16,w4,w7,w2,w0],[w16,w4,w7,w2,w71],[w16,w4,w7,w2,w8],[w16,w4,w7,w184,w0],[w16,w4,w7,w34,w0],[w16,w4,w209,w2,w0],[w16,w4,w2,w63,w0],[w16,w4,w2,w161,w1],[w16,w4,w2,w263,w1],[w16,w4,w2,w120,w0],[w16,w4,w2,w68,w1],[w16,w4,w2,w76,w0],[w16,w78,w15,w2,w1],[w16,w78,w7,w2,w0],[w16,w15,w2,w47,w1],[w16,w7,w2,w29,w0],[w16,w2,w47,w0,w1],[w16,w2,w47,w1],[w16,w2,w29,w0,w1],[w234,w31,w2,w0,w1],[w234,w4,w15,w2,w1],[w150,w67,w4,w2,w1],[w150,w61,w4,w2,w1],[w150,w541,w4,w2,w1],[w150,w4,w569,w2,w1],[w432,w4,w2,w0],[w433,w4,w2,w76,w0],[w235,w4,w2,w68,w1],[w235,w4,w2,w0,w1],[w136,w4,w2,w63,w0],[w136,w2,w63,w0],[w136,w2,w63,w0,w1],[w31,w4,w62,w0,w1],[w31,w2,w35,w71,w1],[w197,w4,w62,w0,w1],[w197,w62,w2,w0,w1],[w197,w62,w0,w1],[w27,w59,w7,w0,w1],[w27,w107,w2,w0,w1],[w27,w243,w2,w0,w1],[w27,w43,w7,w0,w1],[w27,w179,w2,w0,w1],[w27,w15,w7,w0,w1],[w27,w15,w2,w0,w1],[w27,w7,w73,w0,w1],[w27,w7,w2,w0,w1],[w27,w7,w2,w0,w64],[w27,w7,w34,w0,w1],[w27,w2,w29,w0,w1],[w27,w2,w35,w0,w1],[w27,w2,w0,w8,w1],[w443,w4,w7,w0,w1],[w444,w4,w2,w0,w1],[w82,w9,w15,w0,w1],[w82,w117,w2,w0,w1],[w82,w15,w7,w0,w1],[w82,w7,w2,w0,w1],[w82,w2,w47,w0,w1],[w82,w2,w0,w1,w189],[w82,w2,w0,w1,w64],[w446,w7,w2,w0,w1],[w449,w4,w2,w0,w1],[w450,w4,w2,w0,w1],[w59,w49,w2,w0,w1],[w59,w53,w4,w7,w0],[w59,w4,w7,w0,w64],[w59,w4,w73,w0,w1],[w59,w4,w45,w0,w1],[w59,w4,w62,w0,w1],[w59,w4,w2,w38,w1],[w59,w4,w0,w112,w1],[w59,w78,w2,w0,w1],[w59,w7,w29,w0,w1],[w309,w4,w2,w38,w1],[w453,w4,w73,w0,w1],[w310,w4,w2,w0,w1],[w107,w4,w15,w7,w1],[w107,w2,w29,w0,w1],[w312,w4,w2,w0,w1],[w9,w154,w4,w0,w1],[w9,w244,w4,w0,w1],[w9,w140,w4,w0,w1],[w9,w61,w4,w15,w1],[w9,w49,w2,w0,w1],[w9,w4,w177,w0,w1],[w9,w4,w15,w35,w1],[w9,w4,w118,w0,w1],[w9,w4,w257,w0,w1],[w9,w4,w159,w0,w1],[w9,w4,w2,w0,w165],[w9,w78,w2,w0,w1],[w9,w15,w47,w0,w1],[w9,w47,w0,w1],[w239,w67,w4,w0,w1],[w239,w61,w4,w0,w1],[w321,w4,w7,w2,w0],[w468,w4,w2,w0,w1],[w469,w4,w2,w0,w1],[w470,w4,w2,w0,w1],[w471,w4,w2,w0,w1],[w472,w4,w0,w1],[w117,w4,w15,w7,w0],[w117,w4,w7,w2,w0],[w117,w4,w2,w0,w1],[w117,w2,w47,w0,w1],[w474,w4,w2,w0,w1],[w322,w4,w2,w0,w1],[w475,w4,w2,w0,w1],[w476,w4,w62,w0,w1],[w43,w4,w7,w0,w64],[w43,w4,w209,w0,w1],[w43,w4,w62,w0,w1],[w154,w4,w7,w0,w1],[w481,w4,w2,w0,w1],[w482,w4,w2,w63,w0],[w483,w4,w2,w0,w1],[w484,w4,w2,w0,w1],[w244,w4,w7,w0,w1],[w485,w4,w2,w0,w1],[w323,w4,w2,w0,w1],[w67,w4,w62,w0,w1],[w67,w4,w2,w219,w1],[w67,w2,w38,w1],[w487,w4,w2,w0,w1],[w490,w4,w2,w0,w1],[w48,w4,w2,w63,w0],[w48,w4,w2,w0,w112],[w505,w2,w0,w1],[w506,w4,w2,w0,w1],[w507,w4,w2,w0,w1],[w157,w4,w15,w2,w1],[w157,w4,w7,w2,w0],[w508,w4,w2,w0,w1],[w328,w4,w2,w0,w1],[w511,w4,w2,w0,w1],[w512,w4,w2,w0,w1],[w514,w4,w2,w0,w1],[w138,w4,w7,w2,w0],[w138,w4,w2,w35,w0],[w522,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0 : LevelN true s8_T 4 s8_d_4_0 := levelStep_fast (nl := 107) (nx := s8_x_3) (decHints s8_P 470 [0x7ed34f7cd732f52f,0x5f2b512441f00f1a,0x6620f71f6762b668,0xc830f775c0c773b,0xf1b228891fa4f0e8,0xc16622661b1b5cd3,0x1f33ac1c7b9cab16,0xcabab6db9c2ababe,0xbb62f0ac473f76c1,0x18b2c8d3f222c67a,0x107a1f63fbdd0f55,0xbc8555b21511bc7b,0x240e0a1f4b40746c,0x3e1f1162434eb04,0x83b055f8c7c1b63b,0x7b22ff0f402d3d49,0xb692ffc7be0f7c3,0xdd1f59c5b04900b6,0xd7da25dd2f21fdd5,0xd0b1114f70fb2fa5,0x1f338c9d0b3d80f8,0x2f90f44f04fad111,0xb7bd2f7b9833a0fc,0xf4d0b37b1660f39f,0x6d0b54f67b21f360,0x20e070f3945ddec4,0x7dec67d958166d98,0xf29d75f2b8d451f,0x4491f9d1f98490f3,0xf299fcac80fa0fad,0x110f1f9825422d94,0xde3f1b0d441f00f,0xd220e1b635f45f2b,0xb3b12f3b3b4b1d21,0xb64feb63f001f7c1,0xb02f61b270b4f8c3,0xb3b713beb1b60273,0xf4204b3db0f7f3fb,0xdb822028bb0f44b0,0x300f344fe2f22fdd,0xc9b5132f41f39dc3,0xf342f41f3904be,0x114d702b152f10e0,0xf0bb3172fe0f6fb5,0xf1fc72fbbbb7cb62,0x4cc9bb0cc7b45082,0x2b0e0f2f4bf0f110,0x950f92f30020e02,0xf06a2f180509bcd0,0x100112401a2]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1:=[[w527,w4,w2,w0,w1],[w329,w2,w29,w0,w1],[w529,w4,w62,w0,w1],[w28,w4,w62,w0,w1],[w140,w4,w7,w0,w1],[w140,w4,w0,w102,w1],[w533,w4,w2,w0,w1],[w534,w4,w2,w63,w0],[w535,w4,w2,w0,w1],[w536,w4,w2,w0,w1],[w158,w4,w2,w35,w1],[w158,w4,w0,w1,w41],[w538,w4,w2,w0,w1],[w539,w4,w2,w0,w1],[w61,w4,w15,w7,w1],[w61,w4,w62,w0,w1],[w61,w4,w2,w270,w1],[w61,w15,w2,w1,w40],[w49,w78,w2,w0,w1],[w49,w15,w2,w0,w1],[w49,w15,w2,w1],[w49,w118,w2,w0,w1],[w49,w7,w2,w0],[w49,w7,w2,w0,w1],[w49,w2,w184,w0,w1],[w49,w2,w35,w0,w1],[w543,w4,w2,w0,w1],[w545,w7,w2,w0,w1],[w549,w4,w2,w0,w1],[w53,w4,w15,w7,w0],[w53,w4,w2,w63,w0],[w53,w4,w2,w0,w185],[w53,w7,w2,w29,w0],[w4,w335,w2,w0,w1],[w4,w564,w2,w0,w1],[w4,w253,w7,w2,w0],[w4,w567,w2,w0,w1],[w4,w568,w2,w0,w1],[w4,w177,w7,w0,w1],[w4,w570,w2,w0,w1],[w4,w571,w2,w0,w1],[w4,w337,w2,w0,w1],[w4,w125,w7,w2,w0],[w4,w340,w2,w0,w1],[w4,w179,w2,w8,w1],[w4,w578,w73,w0,w1],[w4,w15,w342,w2,w1],[w4,w15,w7,w35,w1],[w4,w15,w7,w0,w1],[w4,w15,w7,w0,w189],[w4,w15,w7,w0,w64],[w4,w15,w7,w8,w1],[w4,w15,w73,w0,w1],[w4,w15,w45,w0,w1],[w4,w15,w62,w0,w1],[w4,w15,w2,w161,w1],[w4,w15,w2,w38,w1],[w4,w15,w2,w219,w1],[w4,w15,w2,w360,w1],[w4,w15,w2,w165,w1],[w4,w15,w2,w271,w1],[w4,w15,w2,w65,w1],[w4,w15,w2,w8,w1],[w4,w15,w0,w112,w1],[w4,w15,w0,w359,w1],[w4,w15,w0,w185,w1],[w4,w579,w2,w0,w1],[w4,w256,w2,w0,w1],[w4,w256,w2,w38,w1],[w4,w118,w7,w0,w1],[w4,w118,w2,w0,w1],[w4,w341,w2,w0,w1],[w4,w580,w2,w0,w1],[w4,w581,w2,w0,w1],[w4,w257,w7,w0,w1],[w4,w582,w2,w0,w1],[w4,w583,w2,w0,w1],[w4,w159,w7,w0,w1],[w4,w159,w2,w35,w1],[w4,w584,w2,w0,w1],[w4,w342,w2,w0,w1],[w4,w7,w590,w2,w0],[w4,w7,w2,w0,w38],[w4,w7,w2,w0,w112],[w4,w7,w2,w0,w273],[w4,w7,w2,w0,w220],[w4,w7,w2,w38],[w4,w7,w68,w0,w1],[w4,w7,w68,w1],[w4,w7,w34,w0,w64],[w4,w7,w0,w363,w1],[w4,w209,w34,w0,w1],[w4,w73,w0,w674,w1],[w4,w73,w0,w102,w1],[w4,w62,w143,w0,w1],[w4,w62,w34,w0,w1],[w4,w2,w606,w0,w1],[w4,w2,w63,w217,w0],[w4,w2,w63,w0,w71],[w4,w2,w63,w0,w40],[w4,w2,w63,w0,w64],[w4,w2,w611,w0,w1],[w4,w2,w161,w0,w1],[w4,w2,w617,w0,w1],[w4,w2,w618,w0,w1],[w4,w2,w120,w0,w64],[w4,w2,w625,w0,w1],[w4,w2,w629,w76,w0],[w4,w2,w68,w1,w370],[w4,w2,w68,w1,w64],[w4,w2,w350,w0,w1],[w4,w2,w351,w0,w1],[w4,w2,w352,w0,w1],[w4,w2,w76,w35,w0],[w4,w2,w76,w0,w688],[w4,w2,w76,w0,w64],[w4,w2,w632,w0,w1],[w4,w2,w355,w0,w1],[w4,w2,w35,w269,w1],[w4,w2,w35,w270,w1],[w4,w2,w35,w271,w1],[w4,w2,w35,w65,w1],[w4,w2,w35,w220,w1],[w4,w2,w35,w276,w1],[w4,w2,w35,w8,w1],[w4,w2,w268,w71,w1],[w4,w2,w162,w672,w1],[w4,w2,w162,w102,w1],[w4,w2,w163,w665,w1],[w4,w2,w163,w71,w1],[w4,w2,w0,w358,w1],[w4,w2,w0,w643,w1],[w4,w2,w0,w644,w1],[w4,w2,w0,w112,w1],[w4,w2,w0,w112,w40],[w4,w2,w0,w645,w1],[w4,w2,w0,w649,w1],[w4,w2,w0,w650,w1],[w4,w2,w0,w165,w41],[w4,w2,w0,w653,w1],[w4,w2,w0,w655,w1],[w4,w2,w0,w657,w1],[w4,w2,w0,w661,w1],[w4,w2,w0,w662,w1],[w4,w2,w0,w664,w1],[w4,w2,w0,w71,w283],[w4,w2,w0,w276,w1],[w4,w2,w0,w668,w1],[w4,w2,w0,w669,w1],[w565,w7,w2,w0,w1],[w78,w15,w2,w0,w1],[w78,w118,w2,w0,w1],[w78,w7,w2,w0,w1],[w78,w2,w184,w0,w1],[w78,w2,w35,w0,w1],[w179,w2,w29,w0,w1],[w15,w7,w47,w0,w1],[w15,w7,w29,w0,w1],[w15,w2,w29,w0,w1],[w7,w2,w631,w0,w1],[w7,w2,w47,w0,w1],[w7,w2,w76,w29,w0],[w7,w2,w29,w0,w1],[w7,w2,w29,w0,w64],[w7,w47,w0,w1],[w73,w34,w0,w1],[w62,w2,w143,w0,w1],[w62,w143,w0,w1],[w2,w63,w217,w0],[w2,w63,w217,w0,w1],[w2,w263,w0,w1,w40],[w2,w47,w35,w1],[w2,w47,w0,w1,w189],[w2,w47,w0,w1,w64],[w2,w29,w35,w0,w1],[w2,w29,w0,w8,w1],[w2,w34,w0,w38,w1],[w2,w34,w38,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1 : LevelN true s8_T 4 s8_d_4_1 := levelStep_fast (nl := 107) (nx := s8_x_3) (decHints s8_P 372 [0x24bb021b023b01f,0xf052b2aa2f03f12,0x1e891f51f804f503,0xe0f1cb2fc2f11f55,0xabdb2e62bd2f5ab8,0x2b22fbcb2f04f11f,0xabdd5821f5dbc2f0,0x20e142117a13f025,0x5807bdf2f10e2f13,0x7b53f7b377b1343f,0x2207133f7bf0f61f,0x809114f458b0f81f,0x3f50262f6b273fed,0x82024f80902051f,0xf2702020020234f0,0x6cd71f12b6523460,0x85f11205a1f32fed,0xf33cd0e620f50f66,0xf76dfd0c2c742f24,0xf115cd3f0e72c702,0x4112f23ffd6f1f65,0x510f0331f510f1d3,0x2121dc00d12331f,0x2623013004144f53,0x110ffd8110f65f8,0x3f62113f21154f9,0x3f320e131f131f16,0x2020011ab5313112,0x81fd0fec551b252d,0x29d33f74b8dcc53f,0x6adcb3b2022bc0f,0xf1e7bbcb3b72b82f,0x80fa0f90f61f43,0x3c74f4b71d3b01e7,0xd1b2b2b0e4b84f,0x53f946b472f43f2d,0xcb81f61f944bb81f,0xf0030f971f4b33f9,0xf95f94b4b20f4b50,0x1e991]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4 : List (List Nat) := (s8_d_4_0 ++ s8_d_4_1)
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := (LevelN_append s8_l_4_0 s8_l_4_1)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 434 = s8_d_4.length := by decide +kernel
def s8_d_5:=[[w39,w33,w4,w2,w0,w1],[w39,w59,w4,w2,w0,w1],[w39,w67,w2,w0,w1],[w39,w4,w15,w2,w0,w1],[w39,w4,w7,w2,w0],[w39,w4,w2,w0,w102,w1],[w39,w2,w34,w0,w1],[w17,w55,w4,w2,w0,w1],[w17,w33,w4,w2,w0,w1],[w17,w16,w4,w2,w0],[w17,w43,w4,w2,w0,w1],[w17,w67,w4,w2,w0,w1],[w17,w28,w4,w2,w0,w1],[w17,w61,w4,w2,w0,w1],[w17,w53,w4,w2,w0],[w17,w4,w15,w2,w0,w1],[w17,w4,w2,w0,w71,w1],[w231,w4,w2,w0],[w100,w55,w4,w2,w0,w1],[w100,w33,w4,w2,w0,w1],[w100,w16,w4,w2,w0],[w100,w31,w4,w2,w0,w1],[w100,w43,w4,w2,w0,w1],[w100,w28,w4,w2,w0,w1],[w100,w4,w2,w34,w0,w1],[w100,w4,w2,w0,w71,w1],[w100,w4,w2,w0,w102,w1],[w55,w33,w4,w2,w1],[w55,w59,w4,w2,w0,w1],[w55,w9,w4,w2,w0,w1],[w55,w67,w2,w0,w1],[w55,w4,w15,w2,w0,w1],[w55,w4,w15,w2,w1],[w55,w4,w7,w2,w0,w1],[w55,w4,w2,w35,w0,w1],[w55,w4,w2,w0,w1,w41],[w55,w2,w34,w0,w1],[w417,w4,w2,w35,w0,w1],[w173,w4,w7,w2,w0,w1],[w173,w4,w2,w0,w1],[w33,w16,w4,w2,w1],[w33,w59,w4,w0,w1],[w33,w43,w4,w2,w0,w1],[w33,w67,w4,w2,w0,w1],[w33,w48,w4,w2,w0,w1],[w33,w28,w4,w2,w0,w1],[w33,w61,w4,w2,w0,w1],[w33,w61,w4,w2,w1],[w33,w544,w4,w2,w0,w1],[w33,w53,w4,w2,w0,w1],[w33,w4,w566,w2,w0,w1],[w33,w4,w15,w2,w0,w1],[w33,w4,w15,w0,w1],[w33,w4,w7,w2,w0,w1],[w33,w4,w2,w35,w0,w1],[w33,w4,w2,w35,w1],[w33,w4,w2,w0,w112,w1],[w33,w4,w2,w0,w1],[w33,w4,w2,w0,w1,w698],[w33,w4,w2,w0,w1,w40],[w106,w4,w2,w35,w0,w1],[w106,w4,w2,w0,w1],[w148,w4,w2,w0,w1],[w148,w4,w2,w1],[w16,w31,w4,w2,w0,w1],[w16,w59,w4,w2,w0,w1],[w16,w9,w4,w2,w0,w1],[w16,w43,w4,w2,w0,w1],[w16,w67,w4,w2,w0,w1],[w16,w67,w4,w2,w1],[w16,w48,w4,w2,w0,w1],[w16,w28,w4,w2,w0,w1],[w16,w61,w4,w2,w0,w1],[w16,w49,w4,w2,w0,w1],[w16,w49,w2,w0,w1],[w16,w53,w4,w2,w0,w1],[w16,w4,w78,w2,w0,w1],[w16,w4,w15,w2,w0,w1],[w16,w4,w15,w2,w1],[w16,w4,w118,w2,w0,w1],[w16,w4,w7,w2,w0],[w16,w4,w7,w2,w0,w1],[w16,w4,w2,w184,w0,w1],[w16,w4,w2,w34,w0,w1],[w16,w4,w2,w35,w0],[w16,w4,w2,w35,w0,w1],[w16,w4,w2,w0,w1],[w16,w4,w2,w71,w1],[w16,w78,w2,w0,w1],[w234,w4,w2,w0,w1],[w150,w4,w2,w0,w1],[w150,w4,w2,w1],[w31,w4,w2,w35,w0,w1],[w31,w4,w2,w0,w1,w64],[w31,w2,w0,w71,w1],[w31,w2,w0,w1,w40],[w27,w4,w7,w2,w0,w1],[w27,w7,w2,w0,w1],[w27,w2,w0,w1],[w82,w4,w15,w2,w0,w1],[w82,w15,w2,w0,w1],[w82,w2,w0,w1],[w59,w48,w4,w2,w0,w1],[w59,w53,w4,w2,w0,w1],[w59,w4,w7,w0,w1],[w59,w4,w2,w0,w71,w1],[w59,w4,w2,w0,w1,w40],[w59,w4,w2,w0,w1,w64],[w107,w4,w7,w2,w0,w1],[w107,w4,w2,w0,w1],[w9,w43,w4,w0,w1],[w9,w67,w4,w2,w0,w1],[w9,w48,w4,w2,w0,w1],[w9,w61,w4,w2,w0,w1],[w9,w53,w4,w2,w0,w1],[w9,w4,w15,w0,w1],[w9,w4,w2,w35,w0,w1],[w9,w4,w2,w0,w71,w1],[w239,w4,w0,w1],[w117,w4,w15,w2,w0,w1],[w117,w4,w2,w0,w1],[w243,w4,w7,w2,w0,w1],[w43,w4,w15,w2,w0,w1],[w43,w4,w7,w2,w0,w1],[w43,w4,w7,w0,w1],[w43,w4,w2,w35,w0,w1],[w43,w4,w2,w0,w1,w64],[w154,w4,w2,w0,w1],[w244,w4,w2,w0,w1],[w67,w4,w7,w2,w0,w1],[w67,w4,w2,w35,w1],[w67,w4,w2,w0,w102,w1],[w67,w4,w2,w0,w1,w41],[w67,w4,w2,w0,w1,w64],[w324,w4,w2,w0,w1],[w48,w4,w15,w2,w0,w1],[w48,w4,w7,w2,w0,w1],[w48,w4,w2,w35,w0,w1],[w48,w4,w2,w0,w102,w1],[w157,w4,w2,w0,w1],[w246,w4,w2,w0,w1],[w138,w4,w2,w0,w1],[w329,w4,w7,w2,w0,w1],[w28,w4,w15,w2,w0,w1],[w28,w4,w7,w2,w0,w1],[w28,w4,w2,w35,w0,w1],[w28,w4,w2,w0,w1,w64],[w140,w4,w2,w0,w1],[w158,w4,w2,w0,w1],[w61,w4,w15,w2,w1],[w61,w4,w7,w2,w0,w1],[w61,w4,w2,w0,w102,w1],[w61,w4,w2,w0,w1,w41],[w61,w4,w2,w0,w1,w64],[w61,w2,w0,w71,w1],[w61,w2,w0,w1,w40],[w49,w2,w0,w1],[w248,w4,w2,w0,w1],[w53,w4,w15,w2,w0,w1],[w53,w4,w7,w2,w0],[w53,w4,w7,w2,w0,w1],[w53,w4,w2,w35,w0,w1],[w53,w4,w2,w0,w102,w1],[w4,w253,w2,w0,w1],[w4,w177,w2,w0,w1],[w4,w125,w2,w0,w1],[w4,w179,w7,w2,w0,w1],[w4,w179,w2,w0,w1],[w4,w15,w7,w2,w0,w1],[w4,w15,w7,w0,w1],[w4,w15,w2,w47,w0,w1],[w4,w15,w2,w35,w1],[w4,w15,w2,w0,w71,w1],[w4,w15,w2,w0,w1],[w4,w15,w2,w0,w1,w40],[w4,w15,w2,w0,w1,w189],[w4,w15,w2,w0,w1,w64],[w4,w15,w0,w102,w1],[w4,w118,w2,w0,w1],[w4,w208,w2,w0,w1],[w4,w257,w2,w0,w1],[w4,w159,w2,w0,w1],[w4,w7,w2,w29,w0,w1],[w4,w7,w2,w35,w0,w1],[w4,w7,w2,w0,w71,w1],[w4,w7,w2,w0,w8,w1],[w4,w7,w2,w0,w1],[w4,w7,w2,w0,w64],[w4,w7,w34,w0,w1],[w4,w209,w2,w0,w1],[w4,w73,w2,w0,w1],[w4,w73,w0,w1],[w4,w45,w2,w0,w1],[w4,w62,w2,w0,w1],[w4,w62,w0,w1],[w4,w2,w63,w0],[w4,w2,w63,w0,w1],[w4,w2,w263,w0,w1],[w4,w2,w120,w0,w1],[w4,w2,w68,w0,w1],[w4,w2,w68,w1],[w4,w2,w76,w0],[w4,w2,w76,w0,w1],[w4,w2,w34,w35,w0,w1],[w4,w2,w34,w0,w1,w64],[w4,w2,w35,w0,w663,w1],[w4,w2,w35,w0,w71,w1],[w4,w2,w35,w0,w671,w1],[w4,w2,w35,w0,w102,w1],[w4,w2,w35,w0,w1],[w4,w2,w35,w0,w64],[w4,w2,w35,w71,w1],[w4,w2,w268,w0,w1],[w4,w2,w162,w0,w1],[w4,w2,w162,w1],[w4,w2,w357,w0,w1],[w4,w2,w163,w0,w1],[w4,w2,w163,w1],[w4,w2,w0,w38,w1],[w4,w2,w0,w219,w1],[w4,w2,w0,w269,w1],[w4,w2,w0,w112,w1],[w4,w2,w0,w270,w1],[w4,w2,w0,w360,w1],[w4,w2,w0,w165,w1],[w4,w2,w0,w271,w1],[w4,w2,w0,w65,w1],[w4,w2,w0,w273,w1],[w4,w2,w0,w220,w1],[w4,w2,w0,w71,w1,w41],[w4,w2,w0,w185,w1],[w4,w2,w0,w8,w1],[w4,w2,w0,w102,w1,w40],[w4,w2,w0,w283],[w4,w2,w38,w1],[w4,w261,w0,w1],[w78,w2,w0,w1],[w15,w2,w47,w0,w1],[w7,w2,w29,w0,w1],[w2,w47,w0,w1],[w2,w29,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 434) (nx := s8_x_4) (decHints s8_P 3218 [0xb02dd5d2f15065f0,0xaaf9af110bd0df05,0x8f50e0205c9c3204,0xb0c9b20021b20e0b,0x51df140361df00e9,0xf3636c8024451df0,0xfe61df330e13d61d,0xc1b62621c233271d,0x1df15c6c330c0e62,0xfa1df010b91df597,0x1c1df1b0e03ac20,0x20e0dc1dfcc1df02,0xbbc21b1b2c4b1b00,0x322f0223c4b0e2e,0xf321f553dc33ab02,0xe340f385f37c180,0xc33118dab3d5dab4,0xd370220027c4d8cf,0x7d141cf23b01df2a,0x6d30202208c9b9d3,0xb3ab70f303631df0,0xf3aba0f11336322a,0xd1f4551dfa3f43b3,0x991df5024d60f37b,0xe2390ffcba1df223,0x1e11e21e12e32e11,0x59f5354fb31f542f,0xf0545433554309f3,0xbbf123dbf202033a,0xf102f1f303221df0,0xe1f4091df113771d,0xea1dfaa1df6b3e3f,0x2f550e155b520e12,0x206bf5b8b855225f,0x1103f0df012ff3f8,0xd8b02f53bf318f,0x28b09b20f01df2,0x41df8445402c61df,0x282c0f2751df811a,0xc71df00d1d5588b,0xd0f0236661df1ecf,0x6a1df356baa1df1d,0x8b05b0f7a1df010,0xbd0f8b8b0e04b202,0xdf44036b2e22d428,0x61dfdcf4731df1b1,0xe250e0f552f62ff,0x155c3f0e5b3f5005,0xb1e53354c5591313,0xc82ffb550e15b2f5,0x1141c7f5117bf157,0xf1c2f50220024545,0x325111df245b011d,0x22011f5a2f1e01df,0x4f45d31dfcd5020,0xf92f5b115544225b,0x31df0515b5025b01,0xed115b502555b05e,0x50e4ccf51102e1cc,0x61df3a3f43355411,0x1df82ff0f5bd03ff,0x1df14f446b6b54ea,0x3ccf55115b5b3379,0x350e14022051fb55,0x355fb0e1455bc3f3,0x52a1df3021fb5c3f,0x315e2f01f3a1df22,0x113440220fd0e4fb,0xf4454f23fc3f1153,0x10220fd10f13f00,0x11e2e91df3350e10,0x51e11e25e1f5ec1e,0x1e11e21e151f533f,0xf316f50205ec0df0,0x158afd7fabf64f26,0xf15c1f120fb1f34c,0x40fe5f52bf10bf38,0xf590225701df284f,0x991f4502511df94,0x33b4f9554400a4f9,0xf50220028c30f9b9,0x63f50205921df0a5,0x35c8f024902141df,0x431df52c8f5a4f59,0xa4f57cf0e5131df5,0x20db0e53da1f573f,0x50c8f25395f50202,0x1dff21df2b1df939,0x4f553471f76f1528,0x31df873f39f844c,0xf9441515351df19f,0xf343455961f86f56,0x1df84f4db5fd4fc5,0x53434c551131df3b,0x231df6a1f46f6d5f,0x3d5f11f8f40e1b1f,0xe4f94f06f43f66f3,0xc5f474fe8f43330f,0xb1df20f82fb5fc4f,0x9fdcf14115331df4,0xdf0e3d4f81f553f4,0x8f5b3f15431df5b1,0x1df115023b1f34cf,0x55329f536f06f9a8,0xdf3354fd44533033,0x50e2501e37cf6b1,0x54c953433b3f1150,0x33005500e34340f,0x4f5f5f5964f96b50,0xdf50c8f533535fce,0xb1df0e53b1df55b1,0xb0e55d46f539f956,0x2e51df115051e209,0xa6f0e2596f230032,0xc6f1e33e10220335,0xa0df51e33e1b6f55,0x1e11e31e17a0df58,0xdf400a1df03e11e3,0xdf354f1f4f024291,0xa9f02681df030581,0xff4f002cb2040201,0x3b06c1df0203b264,0x313120096f222b20,0xf66e9f37ff6f05f0,0x3b660af37f2d8f05,0x1be6f52f2aff9f3b,0x1b3b3b1bd6f07f1b,0xbd1b17fbe043f27f,0x3b1af1b3b1b83f1b,0xf84493f081253f3b,0x487f0e4cc4842493,0xf457f67f0e48b4af,0x8b77f4cc8b49e061,0x1df171f45af48b7b,0x541df0d01df32181,0xdf11797fa31df301,0xfe7f11331a3f1671,0xfa7f11555c97fd6,0x1dfda1dfc61df202,0xdf121f71df3205e7,0x1df081df31b7f181,0x131354115fa7f528,0x74fbafe0f4e6fcaf,0x1433414431130220,0xbb181f0e4f0f41,0x11df1331bfbb1171,0xf10220011bb02217,0x21df0201441df0fa,0x6020120f7feaf14c,0xf0e151c51df1daf1,0xfbb57f48f4bfbba3,0xf184f08f33110df7,0x8f13f14391df41c3,0x128fbbb61df12130,0x1156e358f5568fce,0x2048bf444af9bf4c,0x8f441331b3f11502,0x9cf3cf0d8f4460f7,0x24651df0202f6f2,0x301e1029cf302021,0x707337241df7030,0xdf294f88f1166e9f,0x741df2326b4425a1,0x1245543e01cbf88f,0x1123e0daf98f0021,0xf4400341df33a8f2,0x74cf2481df2eaffb,0xb430f0c02f31df31,0xe3403030621df46,0xd31df949b6b40404,0x4041df112721df14,0x58f0cf02141dfb6f,0x3200521df1141e09,0x81df295f409b0023,0x10102024851df423,0x4491df02020263cf,0x831df112121df102,0xc11df11a8f2e0db0,0x211df00db2e02332,0x1e04470f311df92f,0x821df334002112,0x5421121e063f4cd4,0xfa11df6d2cf3e045,0x11df2cf98f283ff1,0x20024951df20200d,0x9a1df0022cf3720,0x3f1a11df34591df4,0x1f11dfb11df0302,0x1e20110455422022,0x20faf3cfa2f121df,0x1df334cf01102202,0xdf7d721df441e261,0xe1420e1284b4f621,0x86cf2442211df440,0xc81df0f7f5cf5b4,0x602311df3fbf1a8f,0x1df0105b011df5cf,0x1df02511dfc6f441,0x1df20200cb468fb2,0xdb02002bdb200f0,0x21dfde05201f6cf2,0xdf8afb2f55031dff,0xbf8ddbdb231df331,0xf11402205db57cf0,0x1f4db0e2033022eb,0x28440b81df0a5f41,0xf611620e12338cf0,0x36626c31df26171d,0x298f1201097f8cf3,0x3024691df2020330,0x203b31dfc01df010,0x114cf29b0e29b00e,0xf31df220330bf0df,0x220110221010449d,0x41dfc2f4601df334,0x5401102210101bf2,0xafbb1dfad9cf2245,0x78f00f5f9f7b1df6,0xc4204024204841df,0x7fcb1df44c1f0e4d,0x8f3533417fab1df7,0xdf7c5f0e14a51df7,0xb1df767f0c1df8b1,0x5f6c8cf1d5cf07f9,0xbf33d41df1150e32,0xacf11baf55f41df8,0x93f4b5fd4fc4fbcf,0x7c1df46b810c0f42,0xe3413131fb480e4,0x24c408facf14414,0x48420402420856bf,0xa3f1411c1f3340e1,0xf0df2246cf024c41,0x8c1dfa6f41151df9,0x25fd41dfc1f3487f,0xf345af9c1df4c141,0x145444c125fbcfab,0x1d51df54147bf141,0xc1f1141331552020,0x2f420202bfdcf55,0xe5f411c1f3343e1,0xf12211e08b2e08b0,0x661df552f0df33ec,0x2cb0e2cb00e2018f,0xf0df33fcf10012e,0xfa61df28f961df55,0x1df77205fd11dff5,0xafac1df313101cc3,0xf00f14891df15141,0xdf22fcf70240fac,0x71dfe4f1961dfed,0x45841df2afbc1df3,0x8f2013e8f13f41df,0x541336712083f02d,0x40f3130e1a3f1145,0x88f571df27ffb1df,0xa7fbcf35bf440e36,0x37f070340f13113,0x47f2c4b676d0f717,0x2e1471df371df1e1,0xdf202006f571df33,0x1331411433bbf771,0x3e01b00309f1e344,0x2145542e01c1df1b,0xfd2f971df051df12,0xf8e01c1df001e39a,0xd0df72f871df941d,0x2b0e22b00e205e3a,0x151df100145542e2,0x9f022c1df2033b7f,0xa9fb71dff11df20c,0x25f1331155133cbf,0x1dfe11df3e315f55,0xdfd9fb9f3c1dfa7,0xf1e30cf55b21dfcf,0x1df1e17e315f5525,0xf89f4c1dfd71df32,0x12fe71df4201df99,0x204b1f081df47e14,0xdf20fa0df025c1df,0x1d01df9cf71dfa31,0xf4081df41143347e,0x6c1df0042e0400b1,0x16f47af334003e10,0x43e1003b2e03b1e0,0xe2026f581df00455,0x101bc222d42e2400,0xf3340e1371df1e10,0x21e136f4981df479,0x1df2e12eb2e22d1e,0x169f4881df41e147,0x1df5e12e23c1e21e,0xaa0df41fe81df78,0x123c4b2e24b00e2,0xd81df1145541e101,0x46b0229fe3ff81df,0x23d81dfec4175f1,0x981df1b71df571df,0x4131191df3f81df5,0xdc414542f436b042,0x6b20205fb31f4fb3,0x41e3433fb41dc144,0x59f341e34510f454,0xa61df4400f4f6b34,0xf202033556b32f6b,0xe321f41dc144991d,0x4f145e042e340e13,0x223004ddb91df414,0x434fa91df49e02e3,0x4124f140e20205e3,0x420200e300322e2f,0xe135e14b0fd91df,0x455fc91df41e15e3,0x1df1e31e132e11e3,0x1df53e0b8f53e0cc,0xf151f51dfaaf5545,0xcf53222e3003e61d,0x51b3f5551df20201,0xf003e13e03112e31,0x20533f91df5291d,0x7fccfe01df2a1df2,0x1380ff61df1dc14c,0x520205c21df1e513,0xc3f5391df6e152e1,0x51df1010228b2533,0x5334a1df22101056,0xf1ecff2f751df5e0,0x523233bf6a1df145,0xf5851df202022005,0x5491df22151561d,0x125951df4e0cb033,0x38a1df5591df0012,0x135f1fcf0e202053,0x2255030390f071df,0x171df151861df3e0,0xf23325691df00a0f,0x20211ca1df5d91d,0xe1d51df1acb31df2,0x1df2020110e53535,0xdf0e51313530e5a5,0x10b1df2013315891,0xe34f3fda1df42e12,0x1df001e31e132e11,0x61df1e0b8f5e0dc,0x5e3271df39d0df55,0xb1df9e21e37e19e0,0xf9b9b4b1dfd7f552,0xf4ed459b56b1df38,0xb9bf48c1df0e4093,0xc0f44bf8b1df0e4c,0xf005f83f4b4b56f4,0xbcaf62fbc1df7b1d,0xb2be7f9b1df772b2,0xb1df1cdb1df2b4b4,0x1df4edcb41e266ff,0x8fcbd1fcb0c1dfcb,0x49c1df7c1df47e24,0x2bab1df1e286f76f,0xe22b4b2bd8f2b03f,0x49f4b4bac1df7]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 241 = s8_d_5.length := by decide +kernel
def s8_d_6:=[[w39,w4,w2,w0,w1],[w17,w4,w2,w0,w1],[w100,w4,w2,w0,w1],[w55,w4,w2,w0,w1],[w33,w4,w2,w0,w1],[w16,w4,w2,w0,w1],[w31,w4,w2,w0,w1],[w59,w4,w2,w0,w1],[w9,w4,w2,w0,w1],[w43,w4,w2,w0,w1],[w67,w4,w2,w0,w1],[w48,w4,w2,w0,w1],[w28,w4,w2,w0,w1],[w61,w4,w2,w0,w1],[w53,w4,w2,w0,w1],[w4,w15,w2,w0,w1],[w4,w7,w2,w0,w1],[w4,w2,w34,w0,w1],[w4,w2,w35,w0,w1],[w4,w2,w0,w71,w1],[w4,w2,w0,w102,w1],[w4,w2,w0,w1,w40],[w4,w2,w0,w1,w41],[w4,w2,w0,w1,w64]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 241) (nx := s8_x_5) (decHints s8_P 1015 [0xd0df1e0701df14e0,0x1df78f1e0bd0dfa,0x2002f0df6bf1e06,0x1c9c33e06c5e02c0,0x3232306e3ac30c5c,0xf0e3c1f0e3c7f330,0xb4d7c113d0e10f0d,0xeb15d1e3fc38cbc7,0x323033c3e31e1331,0x39d0df31310e3032,0x9d8d80fad0e358f3,0xda0f41e3470f90f4,0xf0e013e037d6e346,0xf0df0e030e020097,0xf1e0e3f6e012f00c,0xf0de1fd1f5545f35,0x5570f51df1fbc02,0x3fccbd062f25282f,0x2f353b2fc0f50e19,0x2f55f1142f9f0dfa,0xf72f22fd1f55e0f5,0x2d1e1ccbd32f5c11,0x56d5cd92f1eb1f0f,0x50cf285f54f05d0f,0xfc0f5e9f065f44f2,0xe3ec0df00f15131,0x1f41f24f58fec51f,0xd14f575f534ff2f2,0x5523f13f03f33fde,0x2f3c33dc10fddd0f,0x12e037d0e3ec51fe,0x30e0faf0e09bf0e0,0x20f0013e0f7f0e0,0x1f61f5e10e074f2e,0xe100e1210121f8d7,0xaf1e1fbf31e193f2,0xf4e1f73f41e1dafe,0x12d3e191f0ca1f63,0x101dd4a5f41e1b4f,0xaf0e1abf3e100e12,0xfd5fc4f2e1c7f118,0x14c33e5fd4ff1fe4,0x1e2f3340f37e1f5f,0xe2bf0df0e20e00e,0x1001af0e230e205f,0x1b1f202020201001,0x4f17c116f19f155f,0x13e2f2f9d36f26fc,0xe230e20e0a9f212,0xe3f002200202037f,0xf422f66f426c0220,0x6f56f4d4f8c76f46,0xdf21213e2ed14f48,0xf9f0e288f0e2fa0,0x300220020202021e,0x3a6f91f32fc6f96f,0x22e003f33b6f4c3,0xe08a0df0e0bbf0e,0x69f9e010059f0e03,0xf89f13d179f142f1,0x9f0e013e024fad99,0x7a0df0e030e02003,0x40e0f6f3e0e6f3e0,0xb9f4e0f52fc9ff4f,0x34f4d6f4d5f4dd9f,0x98f0e029f0e013e0,0x1e037e020049f0e0,0xf0af63f72f27f07f,0xfd3383fe5ffc3317,0x4fb01df1cf24af04,0xf1169f2495f30f0a,0x445f35f77ff4f4b1,0xfccbd96f9c87f07f,0xf3435af47f40e101,0x11ccbd7af1106ff8,0x7f4f5f15d157f3af,0xaa0df23f13f46af6,0x81fc01dfb8f29af0,0xf179f209f94f84f0,0xd15fb9f16f19f1e7,0x6fac3317f0af46f0,0xa8faaf47f2af0e3a,0xf0e1c5fb5fc0ff3f,0x311b4f1f0f157f3a,0xc10f3d7f3b7f110e,0xf0220120e100100d,0x2e10e022c0220212,0xf1e11bf0bf3e1e7f,0x1e108f2bf1e1fbd2,0xf80f28f18f1160f3,0x426f61f18f89f41,0xbf38f4240b0f23bf,0x4b6f3383f56f41d5,0x414c2f04f14bf47f,0x3b7f4cd92f48f67f,0x333fec51f0e340f3,0xf0220ec51f0e368f,0x202e200e6f00220,0x212a7f273f5577f2,0xe0e4f7bdbf15f10e,0x275f590f55bf38f0,0x5c9f1e12230e2cbf,0xf27f2100e10166f5,0xf9e17af11c6f1ceb,0x1df15a0f548f101,0x274f02201130e12,0xf2e2003002202f6f,0xf21e3a1f11febf87,0xf0df21e310e212ba,0xd9f1e10e064f2e23,0xe1011e376f02fdbf,0xf11e34e133e12100,0x53f143f2e18bf17b,0xf36f71f28f99f131,0x3032302e386f55d6,0x2e3d7f3a5f556af2,0x310e313ed0df3caf,0x1e333f3e368f3e8f]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
theorem s8_n_6 : 24 = s8_d_6.length := rfl
def s8_d_7:=[[w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 24) (nx := s8_x_6) (decHints s8_P 24 [0xc9c6d4d3c2c60f3d,0xcac7d5d8c5c8dfc7,0x6cad70feb0c9d7bb,28]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 8 := lowSearch s8_B s8_l_7 (by decide +kernel)

def s9_T : Nat := 792082670686178046
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s9_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3:=[[w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 9870352142957185274
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s10_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3:=[[w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 254457261656114056
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,128,256,512]
def s11_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x5e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 210546495264129772
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,512]
def s12_QM : List Nat := [1,2,16,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2]]
def s12_d_5:=[[w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 9 [0x1e27e18e011e0]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 9845581967043758242
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,5,7,11,15],[0,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,32,128,2048,32768]
def s13_QM : List Nat := [1,4,8,16,64,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4:=[[w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x7e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 254733728701021946
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,8,[0,3,1,4],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (6148914691236517205,6,[3,2,1,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (12297829382473034410,5,[4,3,2,1],true) := mkSlice (w := 1) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (723401728380766730,4,[4,3,1],true) := mkSlice (w := 1) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (217020518514230019,3,[3,0,4],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,8,[0,3,1,4],false),(6148914691236517205,6,[3,2,1,4],false),(12297829382473034410,5,[4,3,2,1],true),(18446462603027742720,5,[0,1,2,3],false),(14757395258967641292,4,[0,2,3,4],false),(71777214294589695,4,[0,1,2,4],false),(1229782938247303441,4,[3,2,4],false),(361700864190383365,4,[3,1,4],false),(723401728380766730,4,[4,3,1],true),(6124988953138320640,4,[1,2,4],false),(3674993371882992384,4,[0,2,4],false),(1080880403494997760,4,[0,1,4],false),(12297641735351828480,4,[1,2,3],false),(1085086035472220160,4,[0,3,1],false),(217020518514230019,3,[3,0,4],false),(868082074056920076,3,[0,3,4],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(2,[]),(10,[]),(9,[]),(1,[]),(3,[]),(4,[]),(5,[]),(12,[]),(8,[]),(11,[]),(13,[]),(7,[]),(0,[]),(6,[(0,0,2)]),(10,[(1,0,2)]),(14,[]),(15,[]),(12,[(1,0,1)]),(9,[(1,0,1)]),(12,[(3,1,2)]),(0,[(3,2,3),(0,1,2)]),(0,[(0,1,3)]),(0,[(3,2,3)]),(13,[(2,0,1)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,1,3),(1,0,4)]),(0,[(0,1,3),(0,1,2)]),(0,[(0,2,3)]),(0,[(3,2,3),(3,4,1)]),(11,[(1,0,2)]),(0,[(0,1,2)]),(0,[(0,2,1),(3,4,3)]),(0,[(3,2,3),(3,4,0)]),(0,[(0,1,3),(3,2,3),(0,1,2)]),(0,[(3,1,2),(0,1,3)]),(0,[(3,2,3),(1,4,0)]),(0,[(2,1,2)]),(6,[(2,0,1)]),(7,[(0,0,2)]),(0,[(0,1,3),(1,2,4)]),(7,[(0,0,1)]),(0,[(0,2,1),(3,2,3),(1,5,4)]),(6,[(3,0,2)]),(10,[(2,0,2)]),(0,[(0,1,3),(3,2,3)]),(0,[(3,2,1),(3,4,3)]),(0,[(1,2,3),(0,1,4),(2,0,5)]),(13,[(0,0,2)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(8,[(2,0,2)]),(0,[(1,2,1),(0,4,3)]),(0,[(1,2,3),(0,1,4)]),(0,[(2,2,1),(3,4,3)]),(0,[(3,0,3)]),(0,[(0,2,1),(2,0,4)]),(0,[(2,0,1),(3,4,3)]),(0,[(2,1,2),(3,2,3)]),(0,[(0,2,1),(3,2,3),(3,5,0)]),(0,[(1,1,2)]),(0,[(0,0,2),(3,4,3)]),(0,[(0,1,3),(2,2,4)]),(0,[(2,1,2),(3,0,3)]),(0,[(0,0,2)]),(0,[(1,2,3)]),(0,[(2,1,3)]),(0,[(3,0,2)]),(0,[(0,0,1),(3,4,3)]),(0,[(0,2,1),(1,0,4)]),(0,[(0,2,3),(3,4,1)]),(0,[(1,0,1),(0,2,4)]),(0,[(2,0,2),(3,4,3)]),(0,[(3,2,3),(0,0,2)]),(0,[(3,2,3),(0,2,3)]),(0,[(3,2,3),(3,0,2)]),(0,[(0,2,1),(1,0,4),(3,2,3)]),(0,[(0,2,1),(3,2,3),(1,5,0)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(3,0,1)]),(0,[(1,0,3),(2,1,2)]),(0,[(3,0,3),(3,4,1)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,1,3),(3,0,3)]),(0,[(1,0,3),(0,0,2)]),(0,[(1,0,3),(0,1,4)]),(0,[(1,2,3),(0,1,2)]),(0,[(2,1,2),(0,2,3)]),(0,[(3,0,3),(1,4,2)]),(0,[(3,1,3),(0,1,2)]),(0,[(0,1,3),(2,0,4),(1,2,4)]),(0,[(1,0,1),(0,2,4),(0,1,3)]),(0,[(2,2,1),(0,1,3),(1,0,5)]),(0,[(2,2,1),(3,4,3),(1,0,5)]),(0,[(3,2,3),(3,4,0),(3,4,1)]),(0,[(2,2,3)]),(7,[(2,0,1)]),(8,[(0,0,1)]),(8,[(2,0,1)]),(10,[(1,0,1)]),(0,[(0,1,2),(3,0,3)]),(0,[(0,1,3),(0,0,2)]),(0,[(0,1,3),(2,0,2)]),(0,[(0,2,1),(1,4,3)]),(0,[(1,0,3),(2,0,1)]),(0,[(1,0,3),(3,2,4)]),(0,[(1,1,2),(3,0,3)]),(0,[(2,0,1),(3,2,3)]),(0,[(2,1,3),(1,4,2)]),(0,[(3,1,2),(3,0,3)]),(0,[(3,2,1),(0,4,3)]),(0,[(3,2,3),(0,0,1)]),(0,[(3,2,3),(3,0,3)]),(0,[(0,2,1),(1,0,4),(0,1,3)]),(0,[(0,2,1),(2,0,4),(3,2,3)]),(0,[(1,0,1),(0,2,4),(3,5,3)]),(0,[(3,1,3),(3,2,3),(0,1,2)]),(0,[(0,0,3)]),(0,[(1,1,3)]),(13,[(1,0,1)]),(0,[(0,0,1),(1,4,2)]),(0,[(0,0,1),(3,4,2)]),(0,[(0,1,2),(0,0,2)]),(0,[(0,1,3),(1,0,2)]),(0,[(0,1,3),(3,0,1)]),(0,[(0,1,3),(3,0,2)]),(0,[(0,2,1),(0,4,3)]),(0,[(1,0,1),(0,1,3)]),(0,[(1,0,1),(3,2,3)]),(0,[(1,0,1),(3,2,4)]),(0,[(1,0,3),(0,1,2)]),(0,[(1,0,3),(1,1,2)]),(0,[(1,0,3),(3,1,2)]),(0,[(1,2,3),(3,1,2)]),(0,[(2,0,1),(3,4,2)]),(0,[(2,0,2),(0,1,2)]),(0,[(2,0,2),(3,4,1)]),(0,[(2,0,3),(1,4,2)]),(0,[(2,0,3),(3,4,1)]),(0,[(3,1,2),(3,2,3)]),(0,[(3,1,3),(3,2,3)]),(0,[(3,2,3),(1,4,1)]),(0,[(3,2,3),(3,0,1)]),(0,[(0,0,1),(3,2,3),(1,5,4)]),(0,[(1,0,1),(0,1,3),(3,5,4)]),(0,[(1,2,3),(0,1,4),(1,0,5)]),(0,[(2,0,1),(3,4,3),(3,2,3)]),(0,[(2,0,2),(0,1,3),(1,4,5)]),(0,[(2,2,1),(0,1,3),(1,4,5)]),(0,[(3,0,2),(3,2,3),(1,5,4)]),(0,[(3,0,3),(0,2,1),(1,4,5)]),(0,[(3,0,3),(1,2,1),(3,4,5)]),(0,[(3,2,3),(0,1,3),(2,0,5)]),(0,[(3,2,3),(3,4,0),(0,1,3)]),(0,[(0,2,3),(0,1,2)]),(0,[(1,0,2),(0,4,1)]),(0,[(1,1,3),(0,2,4)]),(0,[(1,2,3),(0,0,1)]),(0,[(1,2,3),(0,0,2)]),(0,[(2,0,2),(2,1,2)]),(0,[(2,0,3),(3,4,2)]),(0,[(2,1,2),(0,0,2)]),(0,[(2,1,2),(0,0,3)]),(0,[(2,1,3),(2,0,2)]),(0,[(3,0,1),(1,4,2)]),(0,[(3,0,2),(3,4,3)]),(0,[(3,0,3),(3,4,2)]),(0,[(3,1,2),(2,1,2)]),(0,[(3,1,3),(1,4,2)]),(0,[(3,1,3),(3,4,2)]),(0,[(0,0,1),(1,2,3),(3,4,5)]),(0,[(0,0,1),(3,4,2),(3,2,3)]),(0,[(0,0,1),(3,4,2),(3,5,3)]),(0,[(0,0,2),(0,1,3),(1,4,5)]),(0,[(0,1,3),(0,1,2),(0,0,2)]),(0,[(0,1,3),(1,0,4),(1,2,4)]),(0,[(0,1,3),(2,0,2),(0,1,2)]),(0,[(1,0,1),(0,1,3),(2,0,5)]),(0,[(1,0,1),(3,2,3),(3,5,4)]),(0,[(1,0,2),(0,4,1),(3,5,3)]),(0,[(1,0,3),(0,1,2),(0,0,2)]),(0,[(1,0,3),(0,2,1),(3,5,4)]),(0,[(1,0,3),(1,2,1),(0,5,4)]),(0,[(1,0,3),(2,2,1),(0,1,4)]),(0,[(1,0,3),(2,2,1),(3,5,4)]),(0,[(2,0,1),(1,0,3),(3,2,5)]),(0,[(2,0,1),(3,2,3),(1,4,5)]),(0,[(2,0,1),(3,4,2),(3,5,3)]),(0,[(2,0,2),(2,1,3),(1,5,4)]),(0,[(2,2,1),(0,1,3),(2,0,5)]),(0,[(2,2,1),(1,2,3),(0,1,5)]),(0,[(2,2,1),(3,4,3),(2,0,5)]),(0,[(3,0,1),(1,4,2),(0,5,3)]),(0,[(3,0,2),(0,1,3),(1,4,5)]),(0,[(3,0,2),(3,2,3),(3,5,0)]),(0,[(3,0,3),(2,2,1),(1,5,4)]),(0,[(3,2,1),(3,2,3),(3,5,0)]),(0,[(3,2,3),(0,1,3),(1,0,5)]),(0,[(3,2,3),(0,1,3),(2,2,5)]),(0,[(3,2,3),(1,4,0),(0,1,3)]),(0,[(3,2,3),(1,4,0),(3,4,1)]),(0,[(2,0,3)]),(6,[(2,0,2)]),(11,[(2,0,2)]),(0,[(0,0,2),(3,4,1)]),(0,[(0,1,3),(0,0,3)]),(0,[(0,1,3),(0,2,4)]),(0,[(0,1,3),(3,0,4)]),(0,[(0,1,3),(3,2,4)]),(0,[(0,2,3),(3,0,1)]),(0,[(0,2,3),(3,0,3)]),(0,[(1,0,1),(0,4,3)]),(0,[(1,0,1),(2,0,2)]),(0,[(1,0,2),(0,0,2)]),(0,[(1,0,2),(3,2,3)]),(0,[(1,1,2),(0,1,2)]),(0,[(1,1,3),(3,2,4)]),(0,[(1,2,3),(2,0,1)]),(0,[(2,0,1),(1,0,2)]),(0,[(2,0,1),(1,4,2)]),(0,[(2,0,2),(3,0,2)]),(0,[(2,0,3),(2,1,2)]),(0,[(2,1,2),(0,1,2)]),(0,[(2,1,3),(0,0,2)]),(0,[(3,0,1),(3,4,2)]),(0,[(3,0,2),(3,4,1)]),(0,[(3,1,3),(1,0,2)]),(0,[(3,1,3),(3,0,3)]),(0,[(3,2,3),(0,0,3)]),(0,[(0,0,2),(2,1,3),(1,5,4)]),(0,[(0,0,2),(3,4,3),(0,1,3)]),(0,[(0,0,2),(3,4,3),(0,2,1)]),(0,[(0,1,3),(0,2,3),(0,1,2)]),(0,[(0,1,3),(1,0,4),(2,0,4)]),(0,[(0,1,3),(1,0,4),(2,2,4)]),(0,[(0,1,3),(2,0,4),(3,2,4)]),(0,[(0,2,1),(0,1,3),(1,0,5)]),(0,[(0,2,1),(1,0,4),(3,4,3)]),(0,[(0,2,1),(1,2,3),(3,4,5)]),(0,[(0,2,1),(2,0,4),(0,1,3)]),(0,[(0,2,1),(2,0,4),(1,2,3)]),(0,[(0,2,1),(2,0,4),(1,4,3)]),(0,[(0,2,1),(2,0,4),(3,4,3)]),(0,[(0,2,3),(0,1,3),(1,2,5)]),(0,[(1,0,1),(0,2,4),(3,2,3)]),(0,[(1,0,1),(2,0,3),(1,5,2)]),(0,[(1,0,2),(3,2,3),(0,4,1)]),(0,[(1,0,3),(0,2,1),(3,2,4)]),(0,[(1,0,3),(2,1,2),(0,0,2)]),(0,[(2,0,1),(1,2,3),(0,1,5)]),(0,[(2,0,1),(1,2,3),(3,4,5)]),(0,[(2,0,1),(3,4,2),(1,0,3)]),(0,[(2,0,1),(3,4,2),(3,2,3)]),(0,[(2,2,1),(3,2,3),(1,5,0)]),(0,[(3,0,1),(3,4,2),(3,5,3)]),(0,[(3,0,3),(1,4,2),(0,2,1)]),(0,[(3,0,3),(1,4,2),(0,2,3)]),(0,[(3,0,3),(2,2,1),(3,5,3)]),(0,[(3,0,3),(3,4,1),(1,2,1)]),(0,[(3,0,3),(3,4,1),(3,1,3)]),(0,[(3,0,3),(3,4,2),(3,2,3)]),(0,[(3,2,3),(1,4,0),(1,4,1)]),(0,[(3,2,3),(1,4,0),(3,4,0)]),(0,[(3,2,3),(3,4,1),(3,1,3)]),(0,[(0,2,1),(3,2,3),(3,5,0),(0,1,3)]),(0,[(1,0,1),(0,2,4),(0,1,3),(2,0,6)]),(0,[(2,2,1),(0,1,3),(1,4,5),(2,0,5)]),(8,[(0,0,2)]),(11,[(3,0,2)]),(0,[(0,1,3),(0,0,1)]),(0,[(0,1,3),(0,0,4)]),(0,[(1,0,2),(0,4,3)]),(0,[(1,0,3),(0,2,4)]),(0,[(2,0,3),(1,0,1)]),(0,[(2,0,3),(3,0,2)]),(0,[(2,1,3),(0,0,1)]),(0,[(2,1,3),(0,1,2)]),(0,[(2,1,3),(3,4,2)]),(0,[(2,2,3),(3,4,1)]),(0,[(3,0,1),(3,4,3)]),(10,[(2,0,2),(1,3,1)]),(0,[(0,0,1),(1,2,3),(0,1,5)]),(0,[(0,0,2),(1,0,2),(3,4,5)]),(0,[(0,0,2),(1,2,3),(0,1,5)]),(0,[(0,0,2),(3,4,3),(3,2,1)]),(0,[(0,1,3),(3,2,4),(1,5,0)]),(0,[(0,2,1),(0,1,3),(1,2,5)]),(0,[(0,2,1),(0,1,3),(2,0,5)]),(0,[(0,2,1),(0,1,3),(2,2,5)]),(0,[(0,2,1),(1,2,1),(0,5,3)]),(0,[(0,2,1),(1,2,1),(3,4,5)]),(0,[(0,2,1),(1,4,3),(0,1,5)]),(0,[(0,2,3),(0,1,3),(1,0,5)]),(0,[(0,2,3),(1,2,3),(3,4,5)]),(0,[(0,2,3),(3,4,3),(1,5,0)]),(0,[(1,0,1),(0,1,3),(2,0,2)]),(0,[(1,0,2),(0,4,1),(0,1,3)]),(0,[(1,0,2),(0,4,1),(3,1,3)]),(0,[(1,0,2),(0,4,3),(0,1,3)]),(0,[(1,0,3),(0,2,1),(0,1,4)]),(0,[(1,0,3),(2,2,1),(3,5,3)]),(0,[(1,0,3),(3,2,4),(3,5,1)]),(0,[(1,2,3),(0,1,4),(0,0,5)]),(0,[(2,0,1),(3,4,3),(1,2,3)]),(0,[(2,0,2),(1,0,1),(0,2,5)]),(0,[(2,0,2),(3,4,3),(0,2,1)]),(0,[(2,0,2),(3,4,3),(3,2,1)]),(0,[(3,0,1),(3,4,2),(0,1,3)]),(0,[(3,0,2),(3,4,1),(3,2,3)]),(0,[(3,0,3),(1,4,2),(0,5,1)]),(0,[(3,0,3),(3,4,1),(0,1,3)]),(0,[(3,2,3),(1,4,0),(3,1,3)]),(0,[(3,2,3),(3,1,3),(3,5,2)]),(0,[(3,2,3),(3,4,1),(0,1,3)]),(0,[(0,0,2),(3,4,3),(0,2,1),(0,1,3)]),(0,[(0,2,1),(1,0,4),(3,2,3),(3,6,5)]),(13,[(3,0,2)]),(0,[(0,0,3),(1,4,2)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,0,3),(3,4,2)]),(0,[(0,1,2),(3,0,1)]),(0,[(0,1,3),(2,1,2)]),(0,[(0,2,3),(3,0,2)]),(0,[(1,0,2),(0,2,3)]),(0,[(1,2,3),(3,1,4)]),(0,[(2,0,3),(1,4,1)]),(0,[(2,1,2),(0,0,1)]),(0,[(2,1,3),(2,1,2)]),(0,[(3,1,3),(3,0,1)]),(0,[(0,0,2),(3,4,1),(0,5,3)]),(0,[(0,0,2),(3,4,3),(2,1,3)]),(0,[(0,0,2),(3,4,3),(3,5,1)]),(0,[(0,1,3),(0,0,4),(1,0,4)]),(0,[(0,1,3),(0,2,4),(1,0,5)]),(0,[(0,1,3),(0,2,4),(1,2,4)]),(0,[(0,1,3),(0,2,4),(2,0,5)]),(0,[(0,1,3),(1,0,4),(0,2,4)]),(0,[(0,1,3),(1,0,4),(3,2,4)]),(0,[(0,1,3),(2,0,4),(3,0,4)]),(0,[(0,1,3),(2,0,4),(3,5,1)]),(0,[(0,1,3),(2,2,4),(3,2,4)]),(0,[(0,1,3),(3,2,4),(3,5,0)]),(0,[(0,2,1),(1,4,3),(0,1,3)]),(0,[(0,2,1),(2,0,4),(2,1,3)]),(0,[(0,2,1),(2,1,3),(1,5,2)]),(0,[(0,2,1),(3,4,3),(0,1,3)]),(0,[(1,0,1),(2,0,3),(0,2,4)]),(0,[(1,0,1),(2,0,3),(3,5,1)]),(0,[(2,0,1),(1,0,2),(3,2,3)]),(0,[(2,0,2),(3,4,1),(0,1,3)]),(0,[(2,0,2),(3,4,1),(0,5,3)]),(0,[(2,0,2),(3,4,3),(3,5,1)]),(0,[(2,0,3),(3,4,1),(3,2,1)]),(0,[(2,0,3),(3,4,1),(3,2,5)]),(0,[(3,0,1),(0,1,3),(2,0,5)]),(0,[(3,0,2),(2,0,3),(1,5,2)]),(0,[(3,0,2),(3,4,1),(0,5,3)]),(0,[(3,0,3),(3,4,1),(3,2,1)]),(0,[(3,1,3),(2,0,2),(0,1,2)]),(0,[(0,1,3),(2,0,4),(3,2,4),(1,5,6)]),(0,[(0,2,1),(1,0,4),(3,2,3),(0,1,3)]),(0,[(0,2,1),(2,0,4),(1,4,3),(0,1,6)]),(0,[(1,0,1),(0,2,4),(3,5,3),(0,1,3)]),(0,[(2,0,1),(3,4,2),(1,0,3),(3,5,6)]),(0,[(2,0,2),(1,0,1),(0,2,5),(0,1,3)]),(0,[(3,2,3),(0,1,3),(2,0,5),(1,6,4)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,6,9,10,12,13,15,19,23,24,25],[0,2,8,16,17,18,21,22,26,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,64,512,1024,4096,8192,32768,524288,8388608,16777216,33554432]
def s14_QM : List Nat := [1,4,256,65536,131072,262144,2097152,4194304,67108864,134217728,268435456,536870912,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 371 371 8191 13 13 8192 (ofL [4504149450301441,144132782409646112,68727866368]) (ofL [1152921504606846975,1152921504606846975,562949953421311]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,3,1,8,5,6,7,9,10,11,4,14,15,16,17],[12,21,18,19,13,20,22,24,25,26,27,29,30,28,32,34],[634,33,35,36,37,40,371,23,42,46,373,385,390,393,31,44],[374,375,384,387,432,47,48,372,386,407,437,627,41,380,383,388],[457,477,488,489,544,555,699,39,45,49,50,51,52,53,54,376],[377,378,394,469,484,595,632,635,55,56,57,58,59,379,382,389],[391,396,397,404,405,412,430,435,446,456,463,464,481,486,492,497],[534,539,587,592,637,639,644,38,60,61,62,63,381,392,398,406],[416,418,426,433,438,451,458,467,483,487,495,498,499,500,510,513],[541,546,554,584,586,605,624,628,642,742,1158,64,65,66,67,68],[69,70,71,72,73,74,75,76,77,399,400,411,413,417,420,424],[427,431,436,441,445,447,455,460,462,465,471,478,482,485,490,496],[501,507,511,515,517,518,521,524,526,535,536,537,542,543,547,552],[576,577,583,590,602,614,671,794,827,875,1131,1167,78,79,80,81],[82,83,154,395,401,409,414,415,419,425,428,442,448,449,450,461],[468,470,472,474,480,491,506,508,509,516,530,531,533,540,545,548],[553,572,574,588,593,601,606,607,611,616,619]]
def s14_d_2:=[[w331,w8,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := rfl
def s14_d_3:=[[w87,w14,w8,w6],[w133,w66,w28,w1],[w133,w28,w8,w6],[w192,w5,w8,w3],[w17,w4,w91,w54],[w27,w5,w8,w91],[w27,w2,w91,w54],[w5,w105,w8,w6],[w5,w10,w8,w226],[w5,w111,w13,w77],[w116,w8,w6,w11],[w465,w0,w36,w3],[w52,w8,w86,w6],[w52,w8,w6,w11],[w52,w8,w6,w12],[w330,w8,w113,w3],[w14,w79,w8,w6],[w14,w8,w222,w3],[w14,w8,w113,w3],[w331,w8,w1,w3],[w4,w8,w91,w44],[w4,w8,w91,w36],[w592,w0,w36,w3],[w8,w6,w145,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 1) (nx := s14_x_2) (decHints s14_P 2 [0x2ebc]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 24 = s14_d_3.length := rfl
def s14_d_4_0:=[[w87,w23,w5,w4,w8],[w87,w75,w5,w4,w1],[w87,w5,w14,w8,w1],[w87,w5,w4,w8,w6],[w87,w5,w10,w8,w1],[w87,w14,w8,w1,w3],[w133,w66,w4,w2,w1],[w133,w5,w4,w8,w1],[w133,w28,w8,w1,w3],[w133,w4,w2,w8,w6],[w380,w5,w14,w57,w1],[w230,w20,w0,w36,w3],[w230,w5,w0,w13,w3],[w58,w5,w0,w13,w77],[w58,w5,w111,w13,w3],[w58,w2,w26,w13,w3],[w21,w5,w8,w6,w3],[w21,w2,w262,w0,w3],[w21,w2,w8,w146,w3],[w21,w30,w1,w18,w3],[w114,w2,w0,w128,w3],[w114,w2,w70,w6,w3],[w172,w5,w10,w8,w3],[w192,w5,w7,w0,w3],[w192,w19,w2,w0,w3],[w17,w75,w4,w3,w54],[w17,w4,w8,w91,w3],[w17,w4,w8,w146,w3],[w74,w4,w8,w146,w3],[w23,w5,w14,w8,w3],[w23,w5,w4,w79,w8],[w23,w5,w10,w8,w3],[w23,w42,w4,w8,w3],[w23,w4,w2,w79,w54],[w23,w4,w50,w8,w3],[w23,w105,w2,w8,w3],[w122,w42,w4,w8,w3],[w401,w4,w2,w8,w3],[w75,w27,w5,w8,w3],[w75,w27,w2,w3,w54],[w75,w4,w8,w44,w3],[w75,w4,w8,w36,w3],[w75,w105,w2,w1,w3],[w408,w45,w80,w1,w3],[w66,w28,w86,w1,w3],[w66,w14,w8,w1,w3],[w66,w4,w8,w1,w46],[w66,w105,w2,w1,w3],[w299,w28,w8,w1,w3],[w410,w4,w2,w1,w3],[w149,w537,w60,w1,w3],[w431,w2,w70,w6,w3],[w31,w4,w8,w222,w3],[w31,w4,w8,w113,w3],[w31,w105,w8,w1,w3],[w31,w8,w6,w11,w3],[w437,w105,w8,w1,w3],[w196,w4,w8,w1,w3],[w438,w4,w8,w1,w3],[w27,w20,w5,w8,w3],[w27,w20,w0,w36,w3],[w27,w5,w0,w13,w3],[w27,w5,w8,w6,w3],[w27,w200,w8,w1,w3],[w27,w2,w8,w91,w3],[w27,w2,w8,w146,w3],[w445,w4,w8,w1,w3],[w311,w4,w7,w26,w3],[w455,w80,w1,w3],[w20,w14,w8,w1,w3],[w20,w4,w8,w36,w3],[w20,w211,w0,w1,w3],[w20,w29,w0,w36,w3],[w20,w0,w36,w131,w3],[w9,w14,w19,w57,w3],[w9,w0,w36,w131,w3],[w199,w14,w0,w1,w3],[w238,w14,w0,w1,w3],[w83,w4,w8,w6,w3],[w83,w4,w8,w1,w3],[w83,w8,w6,w11,w3],[w83,w8,w1,w11,w3],[w5,w317,w4,w8,w1],[w5,w108,w0,w13,w3],[w5,w108,w8,w1,w3],[w5,w37,w4,w8,w6],[w5,w37,w29,w0,w6],[w5,w22,w4,w8,w6],[w5,w513,w57,w1,w3],[w5,w139,w57,w1,w3],[w5,w14,w7,w26,w3],[w5,w14,w57,w13,w3],[w5,w14,w79,w8,w1],[w5,w14,w8,w6,w3],[w5,w4,w333,w8,w3],[w5,w4,w94,w8,w3],[w5,w4,w7,w8,w91],[w5,w4,w26,w36,w3],[w5,w4,w79,w8,w6],[w5,w4,w79,w86,w1],[w5,w4,w79,w1,w228],[w5,w4,w8,w91,w1],[w5,w4,w8,w279,w1],[w5,w4,w8,w6,w12],[w5,w4,w8,w222,w3],[w5,w4,w8,w51,w3],[w5,w4,w8,w13,w3],[w5,w4,w8,w113,w3],[w5,w4,w8,w1,w372],[w5,w105,w8,w1,w3],[w5,w94,w10,w8,w3],[w5,w255,w57,w1,w3],[w5,w97,w8,w1,w3],[w5,w10,w7,w0,w226],[w5,w10,w7,w218,w3],[w5,w10,w7,w26,w3],[w5,w10,w79,w8,w1],[w5,w10,w8,w6,w3],[w5,w10,w8,w1,w3],[w5,w7,w0,w145,w3],[w5,w345,w0,w6,w3],[w5,w29,w8,w6,w3],[w5,w0,w13,w287,w3],[w5,w0,w1,w287,w3],[w5,w8,w6,w11,w3],[w5,w8,w1,w11,w3],[w5,w8,w1,w131,w3],[w42,w4,w7,w26,w3],[w42,w4,w7,w144,w3],[w42,w4,w8,w6,w3],[w42,w4,w8,w51,w3],[w42,w10,w8,w1,w3],[w200,w4,w8,w113,w3],[w200,w29,w8,w1,w3],[w463,w4,w8,w1,w3],[w317,w4,w8,w1,w3],[w116,w4,w0,w6,w188],[w116,w4,w80,w6],[w116,w7,w0,w6,w11],[w318,w80,w1,w3],[w175,w2,w70,w1,w3],[w108,w2,w0,w13,w3],[w108,w0,w1,w36,w3],[w201,w0,w1,w18,w3],[w152,w2,w0,w11,w3],[w37,w4,w2,w8,w91],[w37,w4,w0,w6,w36],[w486,w2,w60,w1,w3],[w491,w4,w2,w8,w3],[w492,w4,w2,w8,w3],[w515,w8,w86,w1,w3],[w523,w4,w8,w1,w3],[w52,w4,w8,w6],[w52,w4,w8,w6,w3],[w52,w7,w0,w6,w11],[w52,w7,w0,w6,w12],[w52,w8,w86,w1,w3],[w52,w8,w1,w3,w12],[w205,w8,w1,w3,w12],[w525,w4,w8,w1,w3],[w28,w4,w8,w113,w3],[w28,w334,w8,w1,w3],[w28,w8,w86,w6,w3],[w28,w8,w6,w11,w3],[w28,w8,w6,w3,w12],[w28,w8,w51,w3,w12],[w28,w8,w1,w3,w376],[w330,w8,w1,w3,w54],[w14,w125,w19,w0,w3],[w14,w255,w19,w0,w3],[w14,w258,w0,w1,w3],[w14,w19,w2,w26,w3],[w14,w19,w0,w187,w3],[w14,w19,w0,w13,w3],[w14,w19,w8,w1,w3],[w14,w79,w8,w1,w3],[w14,w8,w6,w3],[w14,w8,w1,w228,w3],[w14,w8,w1,w3,w54],[w548,w2,w69,w1,w3],[w56,w4,w2,w69,w3],[w4,w251,w2,w69,w3],[w4,w7,w2,w91,w54],[w4,w7,w215,w26,w3],[w4,w7,w50,w26,w3],[w4,w126,w2,w26,w3],[w4,w126,w2,w144,w3],[w4,w593,w8,w1,w3],[w4,w25,w8,w113,w3],[w4,w346,w8,w113,w3],[w4,w2,w604,w26,w3],[w4,w2,w609,w38,w3],[w4,w2,w119,w26,w3],[w4,w2,w127,w26,w3],[w4,w2,w26,w275,w3],[w4,w2,w361,w1,w293],[w4,w2,w275,w69,w3],[w4,w2,w8,w279,w6],[w4,w2,w8,w696,w3],[w4,w2,w8,w708,w3],[w4,w2,w91,w1,w54],[w4,w2,w69,w680,w3],[w4,w2,w69,w684,w1],[w4,w2,w69,w95,w3],[w4,w2,w69,w1,w723],[w4,w2,w679,w1,w3],[w4,w85,w69,w1,w3],[w4,w597,w8,w1,w3],[w4,w605,w8,w1,w3],[w4,w607,w69,w1,w3],[w4,w612,w80,w1,w3],[w4,w215,w30,w1,w3],[w4,w215,w69,w1,w3],[w4,w615,w80,w1,w3],[w4,w620,w69,w1,w3],[w4,w98,w8,w6,w3],[w4,w50,w8,w6,w3],[w4,w50,w69,w1,w3],[w4,w626,w8,w1,w3],[w4,w627,w8,w1,w3],[w4,w8,w6,w128,w3],[w4,w8,w6,w44,w3],[w4,w8,w6,w36,w3],[w4,w8,w6,w168,w3],[w4,w8,w6,w46,w3],[w4,w8,w13,w36,w3],[w4,w8,w1,w705,w3],[w4,w8,w1,w46,w54],[w4,w8,w1,w713,w3],[w4,w8,w1,w716,w3],[w4,w80,w6,w188,w3],[w4,w80,w6,w18,w3],[w4,w30,w687,w1,w3],[w4,w30,w13,w171,w3],[w4,w30,w13,w18,w3],[w4,w30,w1,w132,w3],[w4,w167,w1,w132,w3],[w4,w121,w6,w171,w3],[w4,w121,w6,w18,w3],[w105,w2,w8,w6,w3],[w105,w8,w1,w41,w3],[w561,w2,w69,w1,w3],[w254,w7,w2,w26,w3],[w94,w10,w2,w8,w3],[w178,w2,w57,w1,w3],[w97,w2,w272,w1,w3],[w10,w19,w2,w218,w3],[w10,w19,w2,w26,w3],[w10,w2,w660,w1,w3],[w10,w2,w8,w6,w3],[w10,w8,w1,w36,w3],[w7,w0,w6,w145,w3],[w19,w211,w0,w1,w3],[w19,w2,w0,w145,w3],[w19,w2,w57,w170,w3],[w19,w85,w0,w170,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 24) (nx := s14_x_3) (decHints s14_P 178 [0xdbc40f8b01dbc61f,0x20f32ffcfccd01dc,0x2f16d5d22f1b20f4,0x51f3b8b41f8b6d15,0xb3b8b24f3b8b52f1,0xb11bc0f5b1bcd083,0xb2b7b7b51f141f01,0x5b11b1b01e1b2d1,0x1b1b8d41f24f1b8b,0x1f3b1d42f1b1b40f,0x205d1b222f4021b6,0xb400dd2b001b041b,0x14f1b7b1b7b111b7,0xb30f111b0d02b7b4,0xb1d0d7d0d1b1b7d1,0xdfc30f02b0d030f3,0x1b1b8d28bdd8b0d7,0xf8b8bbc8d0e1b71f,0x6d06d51f8b42f042,0x1b111b1b11b1b110,0xf08b61f0e1b11b10,113]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1:=[[w210,w70,w1,w18,w3],[w181,w8,w6,w11,w3],[w344,w0,w1,w18,w3],[w45,w0,w6,w128,w3],[w45,w70,w6,w3],[w212,w2,w57,w1,w3],[w25,w8,w6,w11,w3],[w2,w0,w13,w287,w3],[w2,w60,w670,w1,w3],[w2,w111,w13,w77,w3],[w2,w111,w13,w77,w24],[w2,w111,w13,w285,w3],[w2,w70,w1,w227,w3],[w2,w675,w1,w11,w3],[w8,w1,w44,w99,w3],[w8,w1,w36,w131,w3],[w277,w1,w11,w18,w3],[w30,w1,w11,w18,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 24) (nx := s14_x_3) (decHints s14_P 17 [0x2ab0d0df1e1b414f,0x2b1b220f20f002]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := (s14_d_4_0 ++ s14_d_4_1)
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append s14_l_4_0 s14_l_4_1)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 274 = s14_d_4.length := by decide +kernel
def s14_d_5_0:=[[w190,w14,w19,w0,w1,w3],[w93,w4,w2,w69,w1,w3],[w96,w20,w14,w0,w1,w3],[w96,w14,w19,w0,w1,w3],[w87,w23,w4,w2,w8,w3],[w87,w75,w4,w2,w1,w3],[w87,w66,w4,w2,w1,w3],[w87,w31,w4,w8,w1,w3],[w87,w5,w4,w8,w1],[w87,w5,w4,w8,w1,w3],[w87,w4,w2,w8,w6,w3],[w87,w4,w8,w1,w41,w3],[w133,w4,w2,w8,w1,w3],[w32,w21,w2,w0,w18,w3],[w32,w21,w2,w70,w6,w3],[w32,w9,w4,w0,w44,w3],[w32,w5,w4,w8,w1,w3],[w383,w4,w2,w0,w6,w3],[w384,w88,w4,w2,w0,w3],[w385,w4,w2,w0,w6,w3],[w230,w5,w0,w1,w36,w3],[w389,w4,w2,w0,w6,w3],[w39,w2,w0,w282,w3],[w58,w23,w2,w0,w13,w3],[w58,w115,w2,w0,w13,w3],[w58,w5,w2,w0,w13,w3],[w58,w5,w0,w13,w1,w3],[w58,w5,w0,w13,w3],[w58,w25,w0,w13,w1,w3],[w58,w25,w0,w13,w3],[w58,w2,w0,w13,w77,w3],[w58,w2,w0,w13,w77,w24],[w58,w2,w0,w13,w285,w3],[w58,w2,w0,w13,w18,w3],[w58,w2,w0,w13,w41,w3],[w58,w2,w0,w13,w3],[w58,w2,w0,w1,w18,w3],[w58,w2,w111,w13,w1,w3],[w58,w2,w111,w13,w3],[w58,w2,w111,w13,w3,w24],[w390,w2,w0,w1,w3],[w21,w114,w2,w0,w6,w3],[w21,w88,w2,w0,w6,w3],[w21,w88,w2,w0,w3],[w21,w149,w2,w70,w6,w3],[w21,w20,w2,w0,w40,w3],[w21,w20,w2,w0,w3,w92],[w21,w20,w2,w70,w1,w3],[w21,w9,w5,w0,w1,w3],[w21,w83,w2,w0,w1,w3],[w21,w5,w7,w0,w6,w3],[w21,w5,w0,w1,w18,w3],[w21,w175,w2,w0,w1,w3],[w21,w48,w2,w0,w18,w3],[w21,w210,w0,w1,w18,w3],[w21,w45,w0,w6,w3],[w21,w25,w0,w1,w18,w3],[w21,w89,w0,w6,w3],[w21,w2,w101,w0,w1,w3],[w21,w2,w264,w0,w1,w3],[w21,w2,w0,w6,w103,w3],[w21,w2,w0,w223,w3],[w21,w2,w0,w95,w18,w3],[w21,w2,w0,w13,w18,w3],[w21,w2,w0,w13,w3],[w21,w2,w0,w281,w1,w3],[w21,w2,w0,w1,w227,w3],[w21,w2,w0,w1,w18,w3],[w21,w2,w0,w40,w18,w3],[w21,w2,w0,w103,w3],[w21,w2,w0,w18,w3,w92],[w21,w2,w70,w1,w18,w3],[w21,w2,w70,w1,w721,w3],[w21,w2,w8,w6,w3],[w21,w2,w30,w6,w1,w3],[w21,w183,w0,w1,w18,w3],[w391,w2,w0,w6,w3],[w114,w31,w2,w0,w6,w3],[w114,w20,w4,w2,w0,w3],[w114,w4,w2,w0,w18,w3],[w172,w5,w10,w7,w0,w3],[w172,w10,w19,w2,w0,w3],[w192,w5,w2,w0,w1,w3],[w17,w75,w4,w8,w3],[w17,w66,w4,w8,w1,w3],[w17,w20,w2,w0,w11,w3],[w17,w5,w4,w0,w13,w3],[w17,w4,w8,w6,w3],[w17,w4,w8,w1,w3,w54],[w17,w94,w10,w2,w0,w3],[w17,w97,w2,w0,w6,w3],[w17,w10,w2,w0,w6,w3],[w17,w2,w0,w6,w11,w3],[w17,w2,w0,w6,w99,w3],[w17,w2,w0,w51,w11,w3],[w17,w2,w0,w51,w99,w3],[w17,w2,w0,w13,w130,w3],[w17,w2,w0,w11,w103,w3],[w17,w2,w0,w11,w18,w3],[w296,w4,w2,w0,w13,w3],[w296,w4,w101,w0,w1,w3],[w74,w83,w4,w0,w1,w3],[w74,w83,w0,w1,w11,w3],[w74,w5,w10,w0,w1,w3],[w74,w5,w0,w1,w11,w3],[w74,w4,w8,w6,w3],[w394,w4,w2,w0,w6,w3],[w193,w2,w0,w1,w11,w3],[w397,w4,w2,w8,w6,w3],[w23,w66,w4,w2,w8,w3],[w23,w5,w14,w7,w0,w3],[w23,w5,w4,w0,w36,w3],[w23,w5,w4,w8,w3],[w23,w5,w10,w7,w0,w3],[w23,w42,w4,w7,w0,w3],[w23,w155,w4,w2,w8,w3],[w23,w22,w4,w2,w8,w3],[w23,w14,w19,w2,w0,w3],[w23,w4,w7,w50,w0,w3],[w23,w4,w126,w2,w0,w3],[w23,w4,w2,w119,w0,w3],[w23,w4,w2,w127,w0,w3],[w23,w4,w2,w79,w8,w3],[w23,w4,w2,w8,w86,w3],[w23,w4,w2,w8,w3,w12],[w23,w4,w2,w8,w3,w54],[w23,w10,w19,w2,w0,w3],[w122,w42,w4,w7,w0,w3],[w122,w4,w126,w2,w0,w3],[w122,w4,w2,w8,w3,w12],[w400,w4,w2,w8,w3,w54],[w88,w20,w4,w2,w0,w3],[w88,w4,w2,w603,w0,w3],[w88,w4,w2,w0,w18,w3],[w88,w4,w2,w26,w3],[w88,w2,w0,w1,w11],[w402,w4,w2,w8,w1,w3],[w403,w4,w2,w69,w1,w3],[w232,w4,w2,w26,w1,w3],[w232,w4,w2,w30,w1,w3],[w232,w4,w2,w69,w1,w3],[w404,w4,w2,w60,w1,w3],[w75,w27,w2,w8,w3],[w75,w5,w4,w7,w8,w3],[w75,w5,w4,w8,w1,w3],[w75,w37,w4,w2,w8,w3],[w75,w155,w4,w2,w1,w3],[w75,w4,w7,w2,w3,w54],[w75,w4,w2,w86,w1,w3],[w75,w4,w2,w1,w3,w54],[w194,w325,w4,w2,w1,w3],[w194,w4,w2,w30,w6,w3],[w194,w4,w2,w280,w1,w3],[w405,w4,w2,w38,w1,w3],[w134,w546,w2,w30,w1,w3],[w134,w4,w89,w121,w1,w3],[w134,w4,w2,w167,w1,w3],[w134,w4,w2,w121,w1,w3],[w134,w252,w2,w30,w1,w3],[w406,w4,w2,w167,w1,w3],[w407,w4,w2,w30,w1,w3],[w297,w4,w25,w30,w1,w3],[w297,w4,w2,w30,w1,w3],[w298,w4,w45,w80,w1,w3],[w298,w4,w2,w80,w1,w3],[w66,w31,w4,w8,w1,w3],[w66,w27,w2,w8,w1,w3],[w66,w5,w4,w8,w1,w3],[w66,w155,w4,w2,w1,w3],[w66,w28,w4,w8,w1,w3],[w66,w4,w25,w8,w1,w3],[w66,w4,w2,w166,w1,w3],[w66,w4,w2,w8,w6,w3],[w66,w4,w2,w8,w1,w3],[w66,w4,w2,w86,w1,w3],[w66,w4,w2,w1,w3,w54],[w66,w4,w8,w1,w41,w3],[w66,w2,w29,w8,w1,w3],[w409,w4,w2,w8,w1,w3],[w299,w4,w2,w8,w1,w3],[w411,w4,w2,w30,w1,w3],[w413,w4,w2,w65,w1,w3],[w233,w4,w2,w65,w6,w3],[w233,w4,w2,w1,w3,w293],[w300,w336,w2,w65,w1,w3],[w414,w4,w2,w65,w1,w3],[w424,w4,w2,w26,w1,w3],[w195,w542,w2,w26,w1,w3],[w195,w4,w7,w2,w26,w3],[w195,w254,w2,w26,w1,w3],[w149,w43,w2,w60,w1,w3],[w149,w4,w2,w70,w6,w3],[w149,w78,w2,w60,w1,w3],[w427,w4,w2,w144,w1,w3],[w428,w4,w2,w26,w1,w3],[w429,w4,w2,w26,w1,w3],[w303,w336,w2,w38,w1,w3],[w430,w4,w2,w38,w1,w3],[w135,w5,w4,w8,w1,w3],[w307,w202,w2,w0,w1,w3],[w434,w4,w50,w0,w1,w3],[w236,w4,w25,w0,w1,w3],[w31,w4,w79,w8,w1,w3],[w31,w4,w8,w6,w3],[w31,w4,w8,w1,w3,w54],[w31,w7,w0,w6,w11,w3],[w31,w45,w0,w6,w3],[w196,w4,w7,w0,w1,w3],[w196,w4,w19,w0,w1,w3],[w27,w20,w5,w7,w0,w3],[w27,w5,w7,w0,w6,w3],[w27,w5,w0,w1,w36,w3],[w27,w5,w0,w1,w3,w81],[w27,w5,w0,w1,w3,w24],[w27,w5,w8,w1,w3],[w27,w2,w0,w6,w3,w81],[w27,w2,w0,w13,w3],[w27,w2,w0,w13,w3,w81],[w27,w2,w0,w13,w3,w24],[w27,w2,w8,w6,w3],[w27,w2,w8,w1,w3,w54],[w441,w4,w2,w0,w1,w3],[w454,w4,w8,w86,w1,w3],[w311,w4,w2,w26,w1,w3],[w20,w5,w4,w7,w8,w3],[w20,w5,w4,w8,w1,w3],[w20,w5,w7,w29,w0,w3],[w20,w5,w29,w0,w1,w3],[w20,w84,w4,w0,w1,w3],[w20,w37,w4,w2,w8,w3],[w20,w37,w2,w29,w0,w3],[w20,w43,w14,w0,w1,w3],[w20,w139,w4,w0,w1,w3],[w20,w28,w4,w0,w13,w3],[w20,w14,w7,w0,w1,w3],[w20,w14,w7,w0,w3],[w20,w14,w2,w57,w1,w3],[w20,w124,w2,w272,w1,w3],[w20,w4,w7,w0,w36,w3],[w20,w4,w7,w0,w46,w3],[w20,w4,w45,w0,w6,w3],[w20,w4,w25,w0,w13,w3],[w20,w4,w89,w0,w6,w3],[w20,w4,w2,w60,w1,w3],[w20,w4,w2,w70,w1,w3],[w20,w4,w2,w57,w1,w3],[w20,w4,w2,w272,w1,w3],[w20,w4,w0,w1,w36,w3],[w20,w4,w0,w36,w3],[w198,w5,w4,w0,w95,w3],[w9,w83,w0,w1,w11,w3],[w9,w5,w14,w57,w1,w3],[w9,w5,w56,w4,w0,w3],[w9,w5,w4,w0,w95,w3],[w9,w5,w4,w60,w1,w3],[w9,w5,w4,w57,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 274) (nx := s14_x_4) (decHints s14_P 806 [0xcf1ec59f169f90f0,0xf891df29f55f1bf7,0xcd3b117fbc198b44,0xeaf0da1df64f37f,0xe3b5c1df3b7a1df1,0x9bfbbfcd3bfc6d3,0xfbc5d3b41fbd1df1,0x5d932df1fb1b262d,0xdf3b752df1710dcf,0x51f61f22f7100242,0xb4c121024f21b20f,0x81b30f032f445f28,0x2df4cbdd4784433,0xd30f6c1df41b1b0,0xb4cbcb41b7d0e4cb,0xdfcbcb42e1b441b1,0xf1b27d493f7d4c72,0xcb44741b1b24e72d,0xab1bcb1e1babab77,0xfadab0d1bc72df1b,0x727220de72df1b93,0x1dfcbcb1e240424f,0x40f1bc0f5bab5b6a,0xabf21b0722078f1b,0x1df78f40202df48d,0xe01df221b00f07c6,0x41e1b2440e2772df,0x1d22e01dfe01df1b,0x22cbcb1e1b40e247,0x1b1b77cb44741b1b,0xb77a3f77cb440e74,0xf01df1bf01df3e21,0xa3f000f1b1bf01df,0x2e1b22c0fabdb81b,0xb7742f8d1b0e71b7,0x71b740e1b001d2b8,0x8f414152f477cb44,0xf200962df2d491f2,0x1107f18b17171f8a,0xf173b62f3b8b72f7,0x34f7783f1711b188,0x221762f552df0117,0x7783f1711b105577,0xf6f6f44bf6117e6f,0x291df8b4c2e1455b,0x3fbc9af118b8bf6f,0x91df405f291df422,0x9f6192f191802df3,0xdfc22df92f4a0f21,0xb82f9af432df4332,0x91df12b1bb61df18,0xf82f970df1932df3,0x7d22dfed315fa62d,0x1241970df17ed12b,0xf11442df0342df1e,0xf2abd32dff32df6c,0x62df642df07b532d,0x4732df79f622df4,0xc3f8b1c2f70e178b,0xf6b3ba91dfaaf13b,0xf993baafa2fc3fc4,0xebf9cd18b7bffd1d,0x91df15cfa3b113b1,0x32df8bc3f8b062fa,0x3f03b1c3fa162f1b,0x7ba08a07bbd7b08c,0xea0a7b88141df0a0,0x85f087b542df0800,0xaf0412df54f3b170,0xdaf027f051fcaf0c,0x801632df5b25b081,0x75f1a2562dfcbab0,0xab20a8f1cc70df21,0x28825a1df0a5b25b,0x80f0085b0a2a1aba,0x5f1b1bf42df111e0,0x7fd42df0111b74f9,0x2df2171df1274f14,0x9d1bfaf33e124267,0x5f9d84f42b2f67f1,0x7f09d09d09d67f44,0xaaf1000e1b2f2e0b,0xf9d1770e184f3b3b,0x771b119d9d17e61d,0xf011777f84f0e171,0x190e017a91df2b1d,0x7f1b160f94f132df,0x18b1df10d4f1b2f8,0x10bf1041bbb1df14,0xdf0bf2b14145e104,0xdf664b1b61b68b1,0xecf1b762df3e1bb2,0x4b87f1b67fbb1df1,0x11b1241b411b1241,0xb6610ecf07b0ab04,0x54232fcb1df1e164,0x22197f218f223320,0x207b220422054]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1:=[[w9,w5,w0,w1,w11,w3],[w9,w240,w4,w0,w1,w3],[w9,w22,w2,w60,w1,w3],[w9,w326,w2,w0,w1,w3],[w9,w52,w206,w4,w0,w3],[w9,w52,w0,w1,w3,w12],[w9,w205,w0,w1,w3,w12],[w9,w14,w4,w19,w0,w3],[w9,w14,w10,w0,w1,w3],[w9,w14,w19,w0,w1,w3],[w9,w14,w19,w0,w3],[w9,w123,w56,w4,w0,w3],[w9,w56,w4,w25,w0,w3],[w9,w56,w4,w50,w0,w3],[w9,w4,w207,w0,w1,w3],[w9,w4,w10,w0,w72,w3],[w9,w4,w50,w0,w129,w3],[w9,w4,w0,w36,w3],[w9,w10,w0,w72,w3],[w9,w0,w1,w44,w99,w3],[w457,w4,w2,w0,w1,w3],[w199,w5,w4,w0,w1,w3],[w199,w84,w4,w0,w1,w3],[w199,w4,w25,w0,w13,w3],[w238,w5,w4,w0,w1,w3],[w238,w4,w0,w1,w18,w3],[w174,w4,w50,w0,w1,w3],[w83,w4,w7,w0,w6,w3],[w83,w4,w7,w0,w1,w3],[w83,w7,w0,w6,w11,w3],[w83,w7,w0,w1,w11,w3],[w83,w0,w1,w11,w18,w3],[w5,w84,w14,w0,w1,w3],[w5,w176,w34,w0,w1,w3],[w5,w108,w7,w0,w1,w3],[w5,w108,w2,w0,w1,w3],[w5,w201,w2,w0,w1,w3],[w5,w37,w4,w7,w0,w6],[w5,w37,w4,w8,w1,w3],[w5,w37,w29,w0,w1,w3],[w5,w467,w4,w0,w1,w3],[w5,w43,w57,w1,w3],[w5,w154,w10,w0,w1,w3],[w5,w155,w4,w8,w1,w3],[w5,w48,w4,w8,w1,w3],[w5,w22,w4,w7,w0,w6],[w5,w22,w4,w8,w1,w3],[w5,w22,w2,w57,w1,w3],[w5,w517,w4,w0,w1,w3],[w5,w520,w4,w0,w1,w3],[w5,w52,w2,w57,w1,w3],[w5,w139,w14,w0,w1,w3],[w5,w526,w4,w0,w1,w3],[w5,w528,w4,w0,w1,w3],[w5,w14,w125,w0,w1,w3],[w5,w14,w255,w0,w1,w3],[w5,w14,w7,w0,w6,w3],[w5,w14,w2,w26,w1,w3],[w5,w14,w0,w187,w1,w3],[w5,w14,w0,w13,w1,w3],[w5,w14,w0,w13,w3],[w5,w14,w0,w1,w36,w3],[w5,w14,w57,w186,w1,w3],[w5,w14,w57,w1,w3,w24],[w5,w14,w8,w1,w3],[w5,w4,w94,w7,w0,w3],[w5,w4,w125,w19,w0,w3],[w5,w4,w10,w8,w1,w3],[w5,w4,w258,w0,w1,w3],[w5,w4,w7,w0,w6,w12],[w5,w4,w7,w0,w6,w81],[w5,w4,w7,w0,w51,w3],[w5,w4,w7,w0,w13,w3],[w5,w4,w7,w0,w46],[w5,w4,w7,w0,w46,w3],[w5,w4,w7,w164,w3],[w5,w4,w7,w26,w3],[w5,w4,w7,w8,w6,w3],[w5,w4,w19,w2,w26,w3],[w5,w4,w19,w0,w187,w3],[w5,w4,w19,w0,w13,w3],[w5,w4,w19,w8,w1,w3],[w5,w4,w585,w0,w3],[w5,w4,w25,w0,w13],[w5,w4,w2,w8,w6,w3],[w5,w4,w119,w0,w1,w3],[w5,w4,w622,w0,w1,w3],[w5,w4,w127,w0,w1,w3],[w5,w4,w0,w6,w36,w3],[w5,w4,w0,w13,w36,w3],[w5,w4,w0,w13,w72,w3],[w5,w4,w0,w1,w36,w3],[w5,w4,w0,w1,w702,w3],[w5,w4,w0,w1,w703,w3],[w5,w4,w0,w1,w77,w289],[w5,w4,w0,w1,w710,w3],[w5,w4,w38,w278,w1,w3],[w5,w4,w26,w221,w1,w3],[w5,w4,w57,w186,w1,w3],[w5,w4,w79,w8,w1],[w5,w4,w79,w8,w1,w3],[w5,w4,w8,w86,w1,w3],[w5,w4,w8,w6,w1,w3],[w5,w4,w8,w6,w3],[w5,w4,w8,w1,w36,w3],[w5,w4,w8,w1,w228,w3],[w5,w4,w8,w1,w3,w12],[w5,w4,w8,w1,w3,w81],[w5,w4,w8,w1,w3,w24],[w5,w4,w8,w1,w3,w54],[w5,w4,w80,w1,w3],[w5,w4,w121,w1,w3],[w5,w94,w10,w7,w0,w3],[w5,w97,w7,w0,w1,w3],[w5,w10,w7,w0,w6,w3],[w5,w10,w7,w0,w1,w3],[w5,w10,w7,w8,w1,w3],[w5,w10,w259,w0,w1,w3],[w5,w10,w73,w0,w1,w3],[w5,w10,w2,w0,w1,w226],[w5,w10,w2,w0,w1,w77],[w5,w10,w2,w38,w1,w3],[w5,w10,w2,w218,w1,w3],[w5,w10,w2,w26,w1,w3],[w5,w10,w2,w65,w1,w3],[w5,w10,w2,w57,w1,w3],[w5,w10,w2,w8,w1,w3],[w5,w10,w2,w30,w1,w3],[w5,w10,w0,w1,w36,w3],[w5,w10,w8,w1,w3],[w5,w7,w29,w0,w6,w3],[w5,w7,w0,w6,w11,w3],[w5,w7,w0,w1,w11,w3],[w5,w7,w0,w1,w131,w3],[w5,w19,w29,w0,w1,w3],[w5,w73,w0,w1,w3,w12],[w5,w211,w0,w1,w3],[w5,w2,w0,w1,w77,w12],[w5,w2,w0,w1,w145,w3],[w5,w2,w57,w1,w170,w3],[w5,w2,w57,w1,w40,w3],[w5,w85,w0,w1,w170,w3],[w5,w29,w0,w1,w36,w3],[w5,w29,w8,w1,w3],[w5,w0,w1,w36,w131,w3],[w5,w0,w1,w11,w18,w3],[w42,w108,w2,w0,w1,w3],[w42,w4,w7,w0,w6,w3],[w42,w4,w7,w0,w51,w3],[w42,w4,w2,w26,w1,w3],[w42,w4,w2,w144,w1,w3],[w42,w4,w0,w1,w704,w3],[w42,w4,w8,w1,w3],[w42,w4,w8,w1,w3,w12],[w42,w10,w7,w0,w1,w3],[w42,w73,w0,w1,w3,w12],[w42,w45,w0,w1,w3],[w42,w588,w2,w0,w1,w3],[w200,w4,w8,w1,w3,w54],[w462,w4,w2,w38,w1,w3],[w84,w14,w0,w1,w3],[w84,w4,w258,w0,w1,w3],[w84,w4,w19,w0,w1,w3],[w84,w4,w2,w0,w13],[w84,w4,w30,w1,w3],[w84,w10,w2,w0,w1],[w116,w4,w45,w0,w6],[w116,w4,w80,w1,w3],[w116,w2,w0,w6,w1,w11],[w318,w45,w0,w1,w3],[w241,w4,w2,w0,w1,w3],[w241,w2,w0,w1,w11,w3],[w241,w2,w0,w1,w3],[w175,w4,w2,w0,w1,w3],[w175,w2,w0,w1,w11,w3],[w175,w2,w0,w1,w3],[w242,w10,w2,w0,w1,w3],[w242,w2,w0,w1,w3,w12],[w176,w10,w2,w0,w1,w3],[w176,w2,w0,w1,w3,w12],[w108,w10,w2,w0,w1,w3],[w108,w2,w0,w1,w3],[w108,w2,w0,w1,w3,w12],[w201,w2,w0,w6,w1,w3],[w201,w2,w0,w1,w3],[w152,w4,w19,w2,w0,w3],[w152,w4,w2,w0,w6,w3],[w152,w4,w2,w0,w3],[w152,w4,w0,w6,w18,w3],[w152,w4,w0,w1,w18,w3],[w320,w4,w0,w1,w18,w3],[w320,w4,w0,w1,w3],[w37,w4,w2,w0,w6,w81],[w37,w4,w2,w0,w13,w3],[w37,w4,w2,w8,w6],[w37,w4,w2,w8,w6,w3],[w37,w4,w50,w0,w1,w3],[w37,w4,w0,w1,w36,w3],[w37,w4,w0,w1,w18,w3],[w37,w97,w2,w0,w1,w3],[w37,w10,w2,w0,w1,w3],[w37,w2,w29,w0,w6],[w37,w2,w29,w0,w6,w3],[w37,w2,w0,w1,w11,w3],[w153,w4,w2,w0,w6,w3],[w153,w4,w2,w0,w13,w3],[w153,w10,w2,w0,w1,w3],[w202,w22,w2,w0,w1,w3],[w466,w4,w2,w8,w1,w3],[w43,w14,w19,w0,w1,w3],[w43,w2,w70,w6,w1,w3],[w480,w4,w2,w0,w1,w3],[w155,w4,w2,w8,w6,w3],[w488,w2,w60,w186,w1,w3],[w489,w4,w2,w69,w1,w3],[w22,w4,w7,w2,w26,w3],[w22,w4,w2,w8,w6,w3],[w22,w4,w2,w69,w1,w3],[w22,w4,w50,w8,w1,w3],[w22,w2,w0,w1,w44,w99],[w22,w2,w0,w1,w44,w12],[w22,w2,w70,w6,w1,w3],[w22,w2,w8,w86,w1,w3],[w22,w2,w8,w1,w3,w12],[w498,w4,w2,w8,w1,w3],[w501,w2,w0,w1,w3],[w327,w56,w4,w2,w0,w3],[w327,w4,w2,w0,w6,w3],[w502,w4,w2,w0,w1,w3],[w503,w4,w2,w0,w1,w3],[w245,w4,w2,w0,w6,w3],[w109,w4,w2,w119,w0,w3],[w247,w52,w4,w7,w0,w3],[w204,w14,w19,w2,w0,w3],[w204,w10,w2,w0,w1,w3],[w52,w206,w4,w2,w0,w6],[w52,w4,w7,w0,w6],[w52,w4,w7,w0,w6,w3],[w52,w4,w8,w1,w3],[w52,w7,w0,w1,w3,w12],[w52,w2,w0,w6,w1,w11],[w52,w2,w0,w6,w1,w12],[w205,w7,w0,w1,w3,w12],[w139,w4,w19,w0,w1,w3],[w524,w2,w0,w1,w3],[w28,w4,w8,w6,w3],[w28,w4,w8,w1,w3,w54],[w28,w7,w0,w6,w11,w3],[w28,w7,w0,w6,w3,w12],[w28,w7,w0,w51,w3,w12],[w28,w8,w86,w1,w3],[w28,w8,w1,w3,w12],[w14,w94,w2,w0,w1,w3],[w14,w178,w2,w0,w1,w3],[w14,w7,w19,w0,w1,w3],[w14,w7,w0,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 274) (nx := s14_x_4) (decHints s14_P 898 [0x21204d11df141022,0xe64b0062cf02202,0xe1661313004b97f,0x22b662b0d2f0e16,0xb1b41041a7f40e03,0x362bf1b4111bf011,0xc1df1b44a4f3bf1b,0xb7f445f004431b34,0xe0e2f50f98f1b00,0xb0c7f050f100e2f1,0x6ba02df0e0225b5,0xb4f4108b8b3be7f1,0x7f41e040e0b4f0e0,0x4618f2cf2263f22c,0x4bf19f22b603f38f,0xee1df90f6029f55f,0xf4bd7f461b664b46,0x5b7b6400630fde1d,0x7fc7f014fbc1df5b,0x2f12f4cf10f080fd,0x1e03cf8b8b8b1df1,0xdf51bf6f03ffcf2f,0x5f12d1df0063f2d1,0xdf42141b8bf41b25,0xe6a60f9d41b5cd1,0x4bf23f24e10e62e1,0x9cf1b3e19915bf22,0x62dfe2f60f84f33f,0x13cf90f29f1119fa,0x111b41540e65e166,0xf46464411bc62df,0x98b9905454655463,0x7b7b5b5b0970df19,0x6bf3bf7f00f2fe4f,0x9af81f3b65f0e3b,0x9d1df6bfe22df10f,0x1b1048f0e108b61f,0xe183f39f1b03f70f,0xd81fb4f8bf8df4f0,0x43f187f0d62df115,0xb0108ff7f4cf60f0,0xf001cd1df8bf003,0x8f9522df160f0016,0x11880e07b03b10,0x1990e07b017b3b3b,0x4013f61b1aa3b001,0xf40670f71f42d4f,0xe0b7f43fd62df08,0x28f962df2b20091f,0x463e023fa62df2b2,0xf2d13f002b2b0e06,0x3f1b291df70f6de4,0xf4f1b50f44d61df3,0xdf01f43f0448f044,0xdf041df10f040f62,0xf62df220bf10f041,0x238f00b5f20441e0,0xb1f200b1f2172df,0x4bb1df0042272df2,0x3b3b00110e043f04,0x572df40cb1df133f,0xf12b358f3525f443,0xf8d22df1805fc22d,0x11006f1df033615,0x8f00391df25f02b0,0x88036f1df2b3ed5,0x7f1df0a12df0441e,0xfbdbd0e083b970df,0xe141b41b40055fa7,0x1df11b41b4114140,0xe07b0168f11cbff6,0xb3b07b07b0011880,0x803dbf211cbf7b13,0x3044040035f80e08,0x71df2b072b3072b,0xf271df2b0202df20,0xf115117177111b88,0x114c110e71b0e1e2,0x1b0e150f198f6e2f,0xe0615150f1147717,0xfb20a3f63f0106b0,0x11942df007a32df1,0x73f1a0f1432df49f,0xe0722df118cfb4f1,0x2172089f003b0221,0xf0e121e12d8f2060,0x31df12d02df2f31d,0xc8fd8f211b02dff,0x2df00110e0012df,0xf13b3b00012df00f,0xf012df011b02dfc8,0x12dfd8f0d02df2d8,0xe1252df111b10621,0x3f1b1cfb02dfc8f1,0x9ffbf0111be8f1b5,0x453fd02df410cf00,0x8f0e0f8f32e8fd8f,0x8b3b00f02df008bb,0x8b1cf22f09fcaf3b,0x12df0012df002b00,0xbf8f2be8fdaf09f1,0x4b762df61b06002,0x41b2663cff62df1b,0x1df1b1e2e62df2e2,0xdf1b1b60e1b39fd0,0x221ed01]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2:=[[w14,w19,w2,w0,w6,w3],[w14,w19,w2,w0,w1,w3],[w14,w19,w2,w0,w170,w3],[w14,w19,w2,w57,w1,w3],[w14,w19,w85,w0,w1,w3],[w14,w19,w34,w0,w1,w3],[w14,w19,w0,w1,w3,w24],[w14,w212,w2,w0,w1,w3],[w14,w2,w260,w0,w1,w3],[w14,w2,w267,w0,w1,w3],[w14,w2,w0,w13,w1,w3],[w14,w2,w0,w13,w3],[w14,w2,w57,w666,w1,w3],[w14,w8,w1,w3],[w123,w4,w216,w0,w1,w3],[w124,w97,w2,w0,w1,w3],[w124,w2,w0,w13,w3],[w532,w10,w2,w0,w1,w3],[w540,w2,w0,w1,w3],[w547,w4,w2,w69,w1,w3],[w56,w4,w2,w110,w0,w3],[w56,w4,w2,w160,w0,w3],[w56,w4,w2,w0,w46,w3],[w56,w4,w2,w0,w18,w3],[w56,w4,w2,w26,w3],[w56,w4,w2,w30,w1,w3],[w554,w4,w2,w0,w1,w3],[w250,w2,w0,w1,w3,w12],[w104,w4,w2,w69,w1,w3],[w4,w105,w2,w8,w1,w3],[w4,w141,w2,w8,w1,w3],[w4,w333,w2,w8,w3],[w4,w251,w2,w30,w1,w3],[w4,w251,w2,w30,w3],[w4,w562,w2,w8,w1,w3],[w4,w563,w2,w8,w1,w3],[w4,w334,w2,w8,w1,w3],[w4,w94,w2,w0,w72,w3],[w4,w339,w2,w0,w1,w3],[w4,w178,w2,w0,w1,w3],[w4,w10,w2,w164,w1,w3],[w4,w7,w2,w26,w274,w3],[w4,w7,w2,w26,w3,w12],[w4,w7,w2,w144,w3,w12],[w4,w7,w2,w8,w91,w3],[w4,w7,w2,w8,w146,w3],[w4,w7,w98,w0,w6,w3],[w4,w7,w50,w0,w6,w3],[w4,w7,w0,w6,w128,w3],[w4,w7,w0,w6,w44,w3],[w4,w7,w0,w6,w36,w3],[w4,w7,w0,w6,w168,w3],[w4,w7,w0,w6,w46,w3],[w4,w7,w0,w13,w36,w3],[w4,w19,w343,w2,w0,w3],[w4,w19,w2,w262,w0,w3],[w4,w19,w2,w0,w46,w3],[w4,w19,w2,w60,w1,w3],[w4,w19,w2,w164,w3],[w4,w19,w2,w26,w3],[w4,w19,w2,w57,w1,w3],[w4,w19,w85,w0,w1,w3],[w4,w19,w50,w0,w1,w3],[w4,w19,w0,w1,w36,w3],[w4,w343,w2,w0,w3],[w4,w45,w0,w6,w188,w3],[w4,w45,w0,w6,w18,w3],[w4,w45,w80,w6,w3],[w4,w591,w2,w0,w6,w3],[w4,w25,w119,w0,w1,w3],[w4,w25,w0,w13,w171,w3],[w4,w25,w0,w13,w18,w3],[w4,w25,w0,w1,w132,w3],[w4,w25,w8,w6,w3],[w4,w25,w8,w1,w3,w54],[w4,w25,w30,w13,w3],[w4,w213,w0,w6,w18,w3],[w4,w182,w0,w1,w132,w3],[w4,w89,w0,w6,w171,w3],[w4,w89,w0,w6,w18,w3],[w4,w89,w121,w6,w3],[w4,w346,w8,w1,w3,w54],[w4,w2,w101,w658,w1,w3],[w4,w2,w110,w0,w95,w3],[w4,w2,w110,w60,w1,w3],[w4,w2,w601,w0,w1,w3],[w4,w2,w262,w0,w6,w3],[w4,w2,w610,w8,w1,w3],[w4,w2,w215,w26,w1,w3],[w4,w2,w613,w60,w1,w3],[w4,w2,w614,w38,w1,w3],[w4,w2,w119,w0,w129,w3],[w4,w2,w621,w0,w1,w3],[w4,w2,w127,w0,w6,w3],[w4,w2,w50,w26,w1,w3],[w4,w2,w76,w26,w3],[w4,w2,w633,w0,w1,w3],[w4,w2,w634,w0,w1,w3],[w4,w2,w636,w0,w1,w3],[w4,w2,w0,w6,w694,w1],[w4,w2,w0,w6,w36,w3],[w4,w2,w0,w6,w188,w3],[w4,w2,w0,w6,w103,w3],[w4,w2,w0,w6,w714,w3],[w4,w2,w0,w6,w171,w3],[w4,w2,w0,w223,w18,w3],[w4,w2,w0,w95,w18,w3],[w4,w2,w0,w51,w715,w3],[w4,w2,w0,w13,w366,w3],[w4,w2,w0,w13,w44,w3],[w4,w2,w0,w13,w36,w3],[w4,w2,w0,w13,w188,w3],[w4,w2,w0,w13,w46,w3],[w4,w2,w0,w13,w171,w3],[w4,w2,w0,w1,w366,w3],[w4,w2,w0,w44,w103,w3],[w4,w2,w60,w646,w1,w3],[w4,w2,w60,w667,w1,w3],[w4,w2,w60,w1,w18,w3],[w4,w2,w38,w647,w1,w3],[w4,w2,w38,w677,w1,w3],[w4,w2,w38,w13,w3],[w4,w2,w111,w13,w1,w3],[w4,w2,w111,w13,w3],[w4,w2,w70,w1,w18,w3],[w4,w2,w26,w648,w1,w3],[w4,w2,w26,w654,w1,w3],[w4,w2,w26,w185,w221,w3],[w4,w2,w26,w91,w1,w3],[w4,w2,w26,w13,w3],[w4,w2,w656,w65,w1,w3],[w4,w2,w65,w659,w1,w3],[w4,w2,w65,w361,w1,w3],[w4,w2,w65,w13,w3],[w4,w2,w65,w695,w1,w3],[w4,w2,w65,w1,w720,w3],[w4,w2,w274,w221,w1,w3],[w4,w2,w362,w280,w1,w3],[w4,w2,w275,w30,w1,w3],[w4,w2,w79,w8,w6,w3],[w4,w2,w79,w86,w1,w3],[w4,w2,w79,w1,w3,w54],[w4,w2,w166,w1,w11,w3],[w4,w2,w8,w673,w1,w3],[w4,w2,w8,w91,w1,w3],[w4,w2,w8,w681,w1,w3],[w4,w2,w8,w279,w1,w3],[w4,w2,w8,w689,w1,w3],[w4,w2,w8,w86,w6,w3],[w4,w2,w8,w6,w11,w3],[w4,w2,w8,w6,w18,w3],[w4,w2,w8,w6,w146,w3],[w4,w2,w8,w6,w3,w12],[w4,w2,w8,w6,w3,w81],[w4,w2,w8,w6,w3,w24],[w4,w2,w8,w6,w3,w54],[w4,w2,w8,w222,w3],[w4,w2,w8,w51,w3],[w4,w2,w8,w51,w3,w12],[w4,w2,w8,w13,w3],[w4,w2,w8,w13,w3,w81],[w4,w2,w8,w13,w3,w24],[w4,w2,w8,w113,w3],[w4,w2,w8,w113,w3,w54],[w4,w2,w8,w1,w11,w3],[w4,w2,w8,w1,w146,w3],[w4,w2,w8,w1,w228,w3],[w4,w2,w8,w1,w3,w372],[w4,w2,w8,w1,w3,w727],[w4,w2,w8,w1,w3,w54],[w4,w2,w8,w1,w3,w376],[w4,w2,w80,w6,w3],[w4,w2,w30,w676,w1,w3],[w4,w2,w30,w91,w1,w3],[w4,w2,w30,w682,w1,w3],[w4,w2,w30,w683,w1,w3],[w4,w2,w30,w685,w1,w3],[w4,w2,w30,w51,w1,w3],[w4,w2,w30,w13,w3],[w4,w2,w30,w1,w722,w3],[w4,w2,w167,w51,w1,w3],[w4,w2,w121,w6,w3],[w4,w2,w278,w1,w3,w375],[w4,w2,w69,w690,w1,w3],[w4,w2,w69,w1,w3,w12],[w4,w2,w678,w1,w3,w12],[w4,w85,w110,w0,w1,w3],[w4,w101,w8,w1,w3],[w4,w110,w50,w0,w1,w3],[w4,w98,w8,w1,w3],[w4,w50,w8,w1,w3],[w4,w50,w30,w1,w3],[w4,w79,w8,w1,w41,w3],[w4,w166,w1,w18,w3],[w4,w8,w6,w18,w3],[w4,w8,w6,w41,w3],[w4,w8,w1,w44,w3],[w4,w8,w1,w36,w3],[w4,w8,w1,w46,w3],[w4,w8,w1,w18,w3],[w4,w8,w1,w41,w3,w54],[w4,w30,w6,w1,w18,w3],[w4,w30,w1,w18,w3],[w105,w2,w8,w1,w3],[w141,w2,w142,w0,w1,w3],[w252,w25,w2,w30,w1,w3],[w252,w2,w30,w1,w3],[w254,w2,w26,w1,w3],[w94,w10,w7,w2,w0,w3],[w94,w10,w19,w2,w0,w3],[w94,w10,w2,w0,w72,w3],[w338,w10,w2,w0,w1,w3],[w207,w10,w2,w0,w1,w3],[w574,w10,w2,w0,w1,w3],[w339,w10,w2,w0,w1,w3],[w178,w10,w2,w0,w1,w3],[w178,w2,w0,w1,w3],[w97,w2,w0,w1,w46,w3],[w10,w7,w2,w0,w6,w3],[w10,w7,w0,w1,w36,w3],[w10,w126,w2,w0,w1,w3],[w10,w19,w2,w0,w6,w3],[w10,w19,w2,w0,w1,w3],[w10,w2,w120,w0,w1,w3],[w10,w2,w348,w0,w1,w3],[w10,w2,w0,w6,w72,w3],[w10,w2,w0,w1,w44,w3],[w10,w2,w0,w1,w36,w3],[w10,w2,w0,w1,w46,w3],[w10,w2,w164,w1,w3],[w10,w2,w38,w1,w3],[w10,w2,w218,w1,w3],[w10,w2,w26,w1,w3],[w10,w2,w65,w1,w3],[w10,w2,w57,w1,w3],[w10,w2,w8,w1,w3],[w10,w2,w30,w1,w3],[w7,w181,w0,w6,w11,w3],[w7,w25,w0,w6,w11,w3],[w7,w2,w0,w11,w18,w3],[w7,w0,w1,w44,w99,w3],[w7,w0,w1,w36,w131,w3],[w210,w2,w70,w6,w1,w3],[w181,w0,w1,w11,w18,w3],[w344,w2,w0,w6,w1,w3],[w45,w60,w1,w3],[w45,w80,w86,w1,w3],[w45,w80,w1,w3,w12],[w211,w0,w1,w3],[w589,w2,w0,w1,w11,w3],[w345,w2,w0,w6,w3],[w25,w0,w1,w11,w18,w3],[w2,w183,w0,w6,w40,w3],[w2,w183,w0,w1,w11,w3],[w2,w127,w0,w1,w3,w12],[w2,w127,w0,w1,w3,w729]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 274) (nx := s14_x_4) (decHints s14_P 811 [0x72df272df6002b5f,0x97f0172df0b1f601,0x490f00160272df04,0x4661b002b60e0b1f,0x6461b1b61b5c1b1b,0xf65f1e8bce07b4b8,0xb39f8b54f41f522d,0x61b771b1b8ecf1e8,0x3b1e1722df068fcf,0xb3bfaf08b10f0eaf,0x8be7f3b702df0e78,0xfd0412df176b0790,0x5f1294f19230317,0xfebf972fc2f15f12,0x44ba34f77f5cf1c4,0x3f2f42df273f495f,0x252df298f69cf218,0x456452df1b1a1f1,0xacf241b60407b1e1,0x7b11b1199f21168f,0x1acf911b7b1b7b1b,0x2df1b40e1cbf7b1e,0x72df1b15bcfa5fc5,0x114c11a1f110e1b9,0x1b7b1b11f22dfbbf,0xf1ba11c52dfa1a1b,0x62df1b062df1b3cc,0x1062df911b7b1b11,0xa7cf1032df6b11a1,0xe140f859f0859f40,0x232dfa401a75f700,0x2e1211332dfa0f31,0x11b22171b64066ab,0x61b4151b46671b21,0x23631b11b61171b5,0xb05400a048b560df,0xb1e1bab0abab11ba,0xab0ab1bab1b1baba,0xabec11912111df1b,0x1b7b632df1a0e1dd,0x3b81f80198b087b1,0xbf72f9082f37f6bf,0x1df10f071b32df17,0x1cf10f03b832df9d,0x3f20f832df5b0df1,0x42f11b2bf11b74f5,0x18b25f18bfe8fe6f,0x3b891df4c114c14c,0x11bd1df3b777a1df,0x11cd1df1b1e71b1b,0x10e71b1158f1bf8f,0xf160f160f0e160f1,0x8ff22df1e747f0c,0xb2b17f1df032df11,0x176b734f73bf01b8,0x1706b01790fd1df0,0x179f1df009f176b0,0x7b1199f911b7b1b1,0xf3b011df0ec1a011,0x7b1b10bcf2b0b52d,0x10ccf8a11a5fa11b,0xa11162df911b7b1b,0x8cf173e0a69f011,0x11008b95f00111e,0x11b1b771792f73f0,0xf0e1711b771a1f1e,0x7f12e0182df01a1,0x1e183f0e183f3b3b,0xb3ba2f10e0d5f0e0,0x1e019cf0e1452df3,0xa1f27f652df1b1b,0x171007003e1a1f10,0xf1852df652df170e,0x8857f3b1a5f01db3,0xb17f3b9bf3b3bdcf,0x2df844f262df64f3,0xb600a9f3ab1c1c56,0x5f6c62df24662b62,0x2108af06d62df04,0x25b5b001e2b1e61e,0x2b2ba9f6f1df0e02,0xc5f42bc62dfd6f00,0x88f44972df4dbf44,0x5f4d2fd5f02182df,0x82df2000f20a3f04,0x2be01b0572df0243,0xdf80801e2421e41e,0xdf3b007b008b7b1,0x2b800e7b87b3b86,0x7bbaf835f80e07b0,0x2421e41e2de0882b,0x71b1b21b8082df1e,0x7004b3f22abf1b1e,0x3032]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3:=[[w2,w29,w0,w6,w18,w3],[w2,w29,w8,w6,w3],[w2,w29,w8,w1,w3,w54],[w2,w354,w0,w1,w11,w3],[w2,w142,w0,w1,w11,w3],[w2,w0,w6,w1,w145,w3],[w2,w0,w6,w128,w40,w3],[w2,w0,w6,w225,w11,w3],[w2,w0,w6,w72,w11,w3],[w2,w0,w6,w169,w11,w3],[w2,w0,w6,w169,w3,w12],[w2,w0,w6,w11,w103,w3],[w2,w0,w6,w11,w288,w3],[w2,w0,w6,w130,w18,w3],[w2,w0,w51,w169,w3,w12],[w2,w0,w13,w11,w18,w3],[w2,w0,w13,w130,w18,w3],[w2,w0,w13,w130,w41,w3],[w2,w0,w1,w365,w11,w3],[w2,w0,w1,w128,w11,w3],[w2,w0,w1,w701,w11,w3],[w2,w0,w1,w44,w11,w3],[w2,w0,w1,w44,w99,w3],[w2,w0,w1,w44,w99,w12],[w2,w0,w1,w284,w99,w3],[w2,w0,w1,w36,w131,w3],[w2,w0,w1,w286,w11,w3],[w2,w0,w1,w286,w3,w12],[w2,w0,w1,w168,w11,w3],[w2,w0,w1,w168,w3,w12],[w2,w0,w1,w368,w11,w3],[w2,w0,w1,w368,w3,w12],[w2,w0,w1,w145,w3],[w2,w0,w1,w11,w46,w3],[w2,w0,w1,w11,w103,w3],[w2,w0,w1,w11,w18,w3],[w2,w0,w1,w11,w132,w3],[w2,w0,w1,w130,w18,w3],[w2,w60,w186,w1,w40,w3],[w2,w38,w6,w1,w11,w3],[w2,w38,w1,w11,w3],[w2,w70,w6,w1,w77,w3],[w2,w70,w6,w1,w11,w3],[w2,w70,w6,w40,w3],[w2,w70,w1,w11,w3],[w2,w26,w6,w1,w11,w3],[w2,w26,w1,w11,w3],[w2,w65,w6,w1,w11,w3],[w2,w65,w1,w11,w3],[w2,w166,w1,w11,w3],[w2,w8,w6,w11,w3],[w2,w8,w1,w11,w3],[w2,w277,w6,w1,w11,w3],[w2,w277,w1,w11,w3],[w2,w30,w686,w1,w3],[w2,w30,w6,w1,w11,w3],[w2,w30,w1,w11,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 274) (nx := s14_x_4) (decHints s14_P 115 [0x117733f1171b11b,0x2df0e62df178f1df,0x31b0422404052f67,0x1b2b1c2044d2f3e0,0x2c1f07371c1c0e2,0x1b00200e2ab1c21b,0xbc0f5b5b22772df2,0x5b5b0021b0e224fa,0xb1c22b0e200abc0f,0xf972dfa4fc5f770a,0xc1df2b772b71b7f4,0x82df2b71b748f2b4,0x2bb3f02b3]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := ((s14_d_5_0 ++ s14_d_5_1) ++ (s14_d_5_2 ++ s14_d_5_3))
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append (LevelN_append s14_l_5_0 s14_l_5_1) (LevelN_append s14_l_5_2 s14_l_5_3))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 825 = s14_d_5.length := by decide +kernel
def s14_d_6_0:=[[w190,w5,w4,w19,w0,w1,w3],[w294,w39,w2,w0,w1,w3],[w93,w20,w4,w2,w0,w1,w3],[w93,w9,w5,w4,w0,w1,w3],[w93,w9,w22,w2,w0,w1,w3],[w93,w4,w19,w2,w0,w1,w3],[w93,w4,w2,w110,w0,w1,w3],[w93,w4,w2,w0,w1,w18,w3],[w93,w45,w0,w1,w3],[w96,w21,w2,w0,w6,w1,w3],[w96,w20,w5,w4,w0,w1,w3],[w96,w5,w14,w0,w1,w3],[w96,w5,w4,w19,w0,w1,w3],[w96,w5,w10,w2,w0,w1],[w295,w4,w2,w0,w6,w1],[w87,w4,w2,w8,w1,w3],[w32,w21,w2,w0,w6,w3],[w32,w21,w2,w0,w1,w3],[w32,w17,w9,w4,w0,w3],[w32,w17,w4,w2,w0,w6,w3],[w32,w74,w4,w2,w0,w6,w3],[w32,w193,w4,w2,w0,w1,w3],[w32,w23,w4,w2,w0,w6],[w32,w23,w4,w2,w26,w3],[w32,w88,w4,w2,w0,w1],[w32,w27,w2,w0,w1,w3],[w32,w9,w5,w4,w0,w1,w3],[w32,w5,w14,w2,w0,w1,w3],[w32,w5,w4,w7,w0,w1,w3],[w32,w37,w4,w2,w0,w1],[w32,w37,w4,w2,w0,w1,w3],[w32,w109,w4,w2,w0,w1],[w32,w52,w4,w2,w0,w1],[w32,w14,w2,w0,w1,w3],[w32,w4,w2,w142,w0,w1,w3],[w32,w4,w2,w0,w6,w18,w3],[w32,w4,w2,w0,w6,w41,w3],[w32,w4,w2,w0,w1,w44,w3],[w32,w4,w2,w0,w1,w46,w3],[w32,w4,w2,w0,w1,w103,w3],[w32,w4,w2,w0,w1,w18,w3],[w32,w4,w2,w38,w1,w3],[w32,w4,w2,w26,w1,w3],[w32,w4,w2,w65,w1,w3],[w32,w4,w2,w8,w1,w3],[w32,w4,w2,w30,w1,w3],[w191,w5,w4,w2,w0,w1],[w191,w4,w2,w0,w1,w46,w3],[w382,w4,w2,w0,w1],[w147,w5,w4,w7,w0,w3],[w147,w4,w10,w2,w0,w1,w3],[w147,w4,w19,w2,w0,w3],[w147,w10,w2,w0,w1,w3],[w388,w2,w0,w1,w44,w3],[w39,w5,w10,w2,w0,w1,w3],[w39,w5,w2,w0,w1,w3,w12],[w39,w5,w34,w0,w1,w3],[w39,w42,w2,w0,w1,w3],[w39,w42,w2,w0,w1,w3,w12],[w39,w4,w2,w0,w13,w3],[w39,w10,w2,w0,w1,w3],[w39,w2,w0,w6,w1,w11,w3],[w39,w2,w0,w6,w1,w3,w12],[w39,w2,w0,w51,w1,w3],[w39,w2,w0,w51,w1,w3,w12],[w39,w2,w0,w1,w11,w3],[w39,w2,w0,w1,w3,w292],[w58,w4,w2,w0,w13,w1,w3],[w58,w4,w2,w0,w13,w3],[w58,w2,w0,w13,w1,w3],[w58,w2,w0,w13,w1,w3,w24],[w58,w2,w0,w13,w3],[w58,w2,w0,w13,w3,w24],[w58,w2,w0,w1,w3,w24],[w21,w17,w2,w0,w6,w3],[w21,w74,w2,w0,w6,w1,w3],[w21,w20,w4,w2,w0,w1,w3],[w21,w20,w2,w0,w1,w3],[w21,w9,w2,w0,w1,w3],[w21,w5,w2,w0,w6,w1,w3],[w21,w5,w2,w0,w1,w3],[w21,w43,w2,w0,w6,w1,w3],[w21,w156,w2,w0,w1,w3],[w21,w48,w2,w0,w6,w3],[w21,w22,w2,w0,w6,w1,w3],[w21,w4,w2,w0,w1,w18,w3],[w21,w7,w2,w0,w6,w3],[w21,w210,w2,w0,w6,w1,w3],[w21,w25,w2,w0,w6,w1,w3],[w21,w2,w183,w0,w6,w1,w3],[w21,w2,w34,w0,w6,w1,w3],[w21,w2,w0,w6,w95,w3],[w21,w2,w0,w6,w1,w77,w3],[w21,w2,w0,w6,w1,w11,w3],[w21,w2,w0,w6,w1,w18,w3],[w21,w2,w0,w6,w1,w3],[w21,w2,w0,w6,w1,w3,w12],[w21,w2,w0,w6,w1,w3,w24],[w21,w2,w0,w6,w40,w3],[w21,w2,w0,w6,w3,w92],[w21,w2,w0,w1,w11,w3],[w21,w2,w0,w1,w18,w3],[w21,w2,w0,w1,w3,w24],[w21,w2,w70,w6,w1,w3],[w114,w4,w2,w0,w6,w1,w3],[w114,w4,w2,w0,w6,w3],[w114,w4,w2,w0,w1,w3],[w172,w5,w10,w2,w0,w1,w3],[w172,w10,w2,w0,w1,w3],[w17,w20,w4,w2,w0,w6,w3],[w17,w20,w4,w2,w0,w3],[w17,w9,w4,w0,w3,w24],[w17,w5,w4,w2,w0,w6,w3],[w17,w5,w4,w0,w1,w3,w24],[w17,w5,w10,w2,w0,w1,w3],[w17,w156,w4,w2,w0,w6,w3],[w17,w22,w4,w2,w0,w6,w3],[w17,w22,w2,w0,w1,w3,w12],[w17,w4,w7,w0,w6,w3],[w17,w4,w2,w0,w6,w44,w3],[w17,w4,w2,w0,w6,w11,w3],[w17,w4,w2,w0,w6,w103,w3],[w17,w4,w2,w0,w6,w18,w3],[w17,w4,w2,w0,w6,w3,w229],[w17,w4,w2,w0,w6,w3,w12],[w17,w4,w2,w0,w6,w3,w24],[w17,w4,w2,w0,w51,w3],[w17,w4,w2,w0,w51,w3,w12],[w17,w4,w2,w0,w13,w3],[w17,w4,w2,w0,w13,w3,w24],[w17,w4,w2,w0,w46,w3],[w17,w4,w2,w0,w103,w3],[w17,w4,w2,w0,w18,w3],[w17,w4,w2,w26,w3],[w17,w4,w160,w0,w3],[w17,w4,w8,w1,w3],[w17,w10,w2,w0,w1,w3],[w17,w2,w0,w6,w1,w11,w3],[w17,w2,w0,w6,w11,w3],[w17,w2,w0,w1,w44,w99,w3],[w17,w2,w0,w1,w11,w3],[w17,w2,w0,w1,w99,w3],[w393,w4,w2,w0,w51,w1,w3],[w74,w20,w4,w0,w1,w3],[w74,w5,w4,w0,w6,w1,w3],[w74,w5,w4,w0,w1,w3],[w74,w156,w4,w2,w0,w1,w3],[w74,w48,w4,w2,w0,w6,w3],[w74,w4,w7,w0,w6,w3],[w74,w4,w2,w0,w1,w11,w3],[w74,w2,w0,w6,w1,w11,w3],[w74,w2,w0,w1,w11,w3],[w193,w4,w2,w0,w6,w1,w3],[w193,w4,w2,w0,w1,w3],[w395,w4,w2,w50,w0,w1,w3],[w231,w4,w2,w0,w6,w3],[w396,w4,w2,w0,w6,w1,w3],[w23,w88,w4,w2,w0,w3],[w23,w5,w14,w2,w0,w1,w3],[w23,w5,w4,w7,w0,w3],[w23,w5,w4,w19,w2,w0,w3],[w23,w5,w10,w2,w0,w1,w3],[w23,w42,w4,w2,w0,w1,w3],[w23,w22,w4,w7,w2,w0,w3],[w23,w56,w4,w2,w0,w3],[w23,w4,w7,w2,w0,w3,w12],[w23,w4,w19,w2,w0,w3],[w23,w4,w45,w0,w3],[w23,w4,w89,w0,w3],[w23,w4,w2,w50,w0,w1,w3],[w23,w4,w2,w76,w0,w3],[w23,w4,w2,w0,w13,w3],[w23,w4,w2,w8,w3],[w23,w10,w2,w0,w1,w3],[w23,w2,w29,w0,w3],[w23,w2,w0,w6,w1,w11],[w23,w2,w0,w6,w1,w11,w3],[w23,w2,w0,w1,w11,w3],[w398,w4,w2,w0,w3],[w122,w42,w4,w2,w0,w1,w3],[w122,w4,w7,w2,w0,w3,w12],[w115,w5,w4,w2,w0,w3],[w115,w4,w2,w0,w6,w3],[w115,w4,w2,w0,w13,w3],[w115,w4,w2,w0,w3],[w399,w4,w2,w0,w3],[w88,w4,w2,w0,w6,w1],[w88,w4,w2,w0,w6,w1,w3],[w88,w4,w2,w0,w6,w3],[w88,w4,w2,w0,w1],[w88,w4,w2,w0,w1,w3],[w88,w4,w2,w0,w3],[w75,w4,w7,w2,w8,w3],[w75,w4,w2,w8,w1,w3],[w194,w4,w2,w30,w1,w3],[w134,w4,w25,w2,w30,w1,w3],[w134,w4,w2,w30,w1,w3],[w66,w4,w7,w2,w8,w1,w3],[w66,w4,w2,w8,w1,w3],[w233,w4,w2,w65,w1,w3],[w300,w4,w2,w65,w1,w3],[w195,w4,w2,w26,w1,w3],[w149,w4,w2,w60,w1,w3],[w303,w4,w2,w38,w1,w3],[w135,w5,w4,w7,w0,w1,w3],[w135,w14,w2,w0,w1,w3],[w135,w4,w19,w2,w0,w1,w3],[w135,w4,w2,w0,w1,w72,w3],[w306,w109,w4,w2,w0,w1,w3],[w306,w4,w2,w0,w1,w3],[w307,w37,w4,w2,w0,w1,w3],[w435,w4,w2,w0,w1,w3],[w236,w22,w4,w2,w0,w1,w3],[w236,w4,w2,w0,w1,w3],[w308,w4,w2,w98,w0,w1,w3],[w308,w4,w2,w0,w1,w3],[w237,w4,w19,w2,w0,w1,w3],[w237,w10,w2,w0,w1,w3],[w31,w203,w2,w0,w1,w3],[w31,w4,w7,w0,w6,w3],[w31,w4,w19,w2,w0,w1,w3],[w31,w4,w2,w0,w13,w1,w3],[w31,w4,w2,w0,w13,w3],[w31,w4,w8,w1,w3],[w31,w141,w2,w0,w1,w3],[w31,w10,w2,w0,w1,w3],[w31,w45,w0,w1,w3],[w31,w2,w0,w6,w1,w11,w3],[w31,w2,w0,w6,w40,w3],[w31,w2,w0,w1,w11,w3],[w31,w29,w0,w1,w3],[w196,w4,w2,w0,w1,w3],[w439,w4,w2,w0,w1,w3],[w440,w4,w19,w2,w0,w1,w3],[w27,w5,w7,w0,w1,w3],[w27,w5,w2,w0,w1,w3],[w27,w37,w2,w0,w1,w3],[w27,w7,w2,w0,w6,w3],[w27,w2,w0,w6,w1,w3],[w27,w2,w0,w1,w3,w81],[w27,w2,w0,w1,w3,w24],[w27,w2,w8,w1,w3],[w442,w2,w0,w6,w1,w3],[w20,w5,w43,w4,w0,w1,w3],[w20,w5,w4,w7,w0,w1,w3],[w20,w5,w4,w7,w0,w3],[w20,w37,w4,w7,w2,w0,w3],[w20,w37,w4,w2,w0,w1,w3],[w20,w22,w4,w2,w0,w1,w3],[w20,w14,w4,w2,w0,w1,w3],[w20,w14,w2,w0,w1,w3],[w20,w124,w4,w2,w0,w1,w3],[w20,w124,w2,w0,w1,w3],[w20,w104,w4,w2,w0,w1,w3],[w20,w4,w97,w2,w0,w1,w3],[w20,w4,w10,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 825) (nx := s14_x_5) (decHints s14_P 3946 [0x2b07f23bc3c2df01,0xf7272330e2323383,0x103714ba9f16782d,0x2b5f14b172dfc5f6,0x4d572df672df2054,0x3df10b3df7010203,0xdf1d24df03710cca,0x6c3df1ec7c3df8c3,0xf14b9e3df168cd30,0xe0251b301060dd3d,0x64dff51df4e0f9f1,0x421e41e2be039e08,0xdfb82df42777f1e2,0xf392df01fc104752,0xda2df00bd00313d,0xdf1e05dfcbdbd046,0x5d2c2df7b2df0513,0xf0e5061e0813df60,0x4431b34315156d3d,0x3b055aa1b1b6641b,0xe03b3be34df093df,0x3b3b003b96b3b3b0,0x3bf04df73b0e13b7,0xb32faa61f3bc14df,0x3b41f3b22f20f1e3,0xb77a2f6d14f51f0e,0xd74cb0d220227cb1,0xa1df00220227cb77,0x7275e275b7cb707d,0x22e1792200170e27,0x510700e101171dd1,0xa2752e1591122157,0x20e19911229f1df1,0x951e11e211a190e1,0x70110022051e1595,0xe1773e175b7c51df,0x5014604d120e1050,0x1e17000e158d424c,0x211275b700227117,0x21124145b41e0117,0x2200e1f41df241,0xdbd6e245b4bd4066,0xf34df0e244bd22b,0x3df11fb3df036006,0xd241129d3df07d9d,0x65109d3df151015d,0x9801100220511001,0xe20e1ab990e1ab0e,0x122120e1a1e91e11,0x11002200e1a99191,0xe17b5b7b6f3df5b0,0x7007193df00e17b0,0x204df70011e24df1,0xd0e18b0e1fb173b7,0xfa01100a7b00e178,0x2e1a0e1a3baf14d,0x11016116a1526620,0x19e31e11e51e11e3,0xdf4b15c2df1e16ae,0xcb2dfdb2df0e1eb2,0xfa93df03304e10e6,0x3df9a3df0e18b93d,0xf0e1da3df4b0e13b,0x44dfa44df611ba3d,0x68866854df4b1e6b,0x662b62b6754df62b,0x4c0df003984df4e0,0xdf5b4c0df23e0200,0x3e20e4c0df5b4c0,0xf9e2df660523df0e,0xdf40be2df44bce2d,0x40cf2dfaf2df0623,0x2e040e013e0492df,0xf0161df100401004,0xf0336e0823df503d,0xdf0077eb0dfeb0d,0xfeb0df2b042b00eb,0xe17103e03df0923d,0x1aa11ce3dfef0df3,0x31b3431b41141514,0x30ef0dfef0df4144,0x308800954df83e0,0x4df8800378300404,0x2e30e24400e4eba9,0x7200337271c2772b,0x94df8222b22b21e3,0x21b424232338822b,0x4e0420e3283822b3,0x32d3783883040303,0x4051153ade3df003,0xd1ba16610e71b477,0x5144aa1b1bee3dfa,0x4741b41b41b41b45,0xd891dfadad3e471e,0xf770ed071b47374a,0x5bad772fe6f71b92,0x74720020e7cbad77,0xe1b8af74272f471f,0xb0e4adcb1baafad2,0xf7cb1bad1b9af441,0xf62f44f6f1b71b82,0x44cbad7cbadad734,0x4cba91df71f747cb,0x391df441b291df0e,0xecb34f462f0e41b,0x4ae044248afcb44,0x2ad47cb445bcbcb4,0xdf72f2f4e2002427,0xf248b1df67f222c0,0xdf2c0df0e1b2c0d,0xdf7702794f2b222c,0xf074074b762df023,0x4f223df77a1df754,0xf794f7754f0f0df6,0xf1b74d0e75b70f0d,0xd7027e0727f70f0d,0xe0204d747005b74,0x742a23df7272daf,0x5a1df06a1df7202,0x49e0b23df792df0,0x275bd90dfd90df5b,0x40daf00d90df0072,0x43dfd90dfd90df00,0x453df722770fd035,0x7751df707b2f01e2,0x722772e271e275b,0x61df747f27220702,0x7202023053df2277,0x30dd3df4bfe3df16,0xb4404047f7b1df10,0x70e1b2277d64df71,0x1e7cb1df421df722,0x1b0e71b7740e7c2f,0x4df227421df5a1df,0x20eaf2770fd02b56,0x57f727020db97f4,0xd2ff64df074df1b,0x40131b1b2770402,0xf022470e21b1b277,0x275b851df7277084,0xe24c94df272e277,0xdf722474ebd94df7,0x2371e2707d0e7694,0x275bdb7277094f02,0x4d470e243272e277,0xdf6b0df22f64df27,0xb1df0242240e2e94,0xf5b2274f21b54f07,0xb0df26b0df5b6b0d,0x7f2240e241e2a2f6,0xcbcb22faf21b27f8,0xf227baf217f22cb2,0xdfee0df222b2074d,0x7242233228822f94,0xdf237f04021b4332,0x202ee0df445bee0,0xafd2f20022422042,0x4f7b1dff50df0bfe,0xf50dff50dffd0408,0x6a1df57f0e71b71b,0x50df5bf50dff50df,0x2f2b1df7f50df5bf,0x20027d87f1b070c,0x7cb445bcbcb404ae,0x64df20024272c2f4,0x2f94dfd94df2db25,0xf0c94df0e2e94df2,0xbb1df5b21b64f00b,0xdc0fc0fcaf2db5b,0xf11724150220d2e2,0x90df590df11575a2,0x4590df41bf450e15,0xdf2bf3bf0e4a2f0e,0x37300211590df590,0x140011899801100,0xe12412112411033,0xdf660523df60e149,0xae2df44bde2df9e2,0x32ba4f44c1df2b2,0x31e8a54df82b8066,0x21e32b832b340443,0x4bfd23df44882b2b,0xe23df61161be2f12,0x616161164b10e611,0x160e1661b3f60101,0x4cf33df004b6001e,0xf06ec2df16112d7f,0x3df660e5f143df50,0x50051953df2f2f65,0x3df170e1210f43df,0x793e1b4f9127114a,0x3f56e3df4a3df11,0x57125bf7210e4112,0xf215541e1611b81f,0x2cb0df7233167d3d,0xb0df2e7f25ed3df2,0x1cb0dfcb0df661bc,0xdf0e11b141133531,0xf0e3df15161a13c0,0xf171e13c0df1bc4,0x3df113c0df3c0df5,0x92e19224e150f61e,0xdf1990df0e120e19,0x16562e1990e196e3,0x15e203fe14b66161,0x5e201fe11e94e191,0x2e019e01e94e1911,0x6c1df2e19e0734df,0xb4f1b7f3bbc1df3b,0xdf0e0844df0301e1,0xf554df0406080201,0x2b2b1e0201df2bc7,0x7594df2bd7f201df,0xbf160df160df7720,0xdf160df1e4e74df5,0xdf160dfe2f81f160,0x3f004364df1e2160,0x330e2821c2720220,0xb1c884df242784df,0xdf2e7f1c222b222,0xf03020801c0e0216,0xe01c260df040b84d,0x6203f22d1df1c221,0x11233df717702b23,0x17171e177951df77,0x2df00bd1df701567,0xbf05100bc0df00b9,0x11bc0dfbc0df08,0x112b853dfbc0df1,0x7114a3df170e1217,0xf3e1cd1df521df17,0x20302332117521d,0xe7f2f7694df7bf,0x2722782bfe0df877,0xdf884df442f5f33,0xf2b9d1df2b772bfe,0x8f150fe0df2bbd1d,0x8998011003301720,0x31191e1901101001,0x15141190e1261670,0x1532119911323431,0xf93e121215140451,0x99112251a9119f1d,0x4bca2df0660021e1,0xf0e160e113f70f24,0xf24c0e1fb2df970d,0x4140e118f2213f91,0x150e1d4f970df0e1,0x170f43f1c2df660e,0x2df8e2df660d9f61,0x191f43f2b24bee,0xf438f148803df066,0x4180f133fa43df28,0xdf22883df3342e4f,0x112270e2b83df801,0x93df11801df801df,0xf128f115f4f241bd,0xa3dfc01df0e1aa3d,0xdfc01df114470e1e,0x24223e1402fe1c01,0x5de11e47e10e242e,0x1061e57e15e21e1,0xf80f81d3dffc3df0,0xfe21df140e1331ab,0xdf45e12170e12d3d,0xe1414155b20dfe21,0x45151aa114f3dfa3,0x4fe1aa52e1471f0e,0xee1df8b18b1e1fb0,0x1e4f8bf4f8b23f8b,0xf6d48fde1dfd4f6e,0x1df2b8066040349b,0xb44882b2bb54dfc3,0x42bc31df0e2b0e42,0xae46e122e14de10e,0x27721c72722370e2,0x272244eb0a4df71e,0x221a4df1c222b22b,0x1c222b724330e288,0x2fe12240e24241c,0x6060011e55e15e2,0x5f3315f138903df,0x5f13325f237e93df,0xa615226644623e10,0xe12115116161196,0x13e2442211515119,0xa2e14140e152e93e,0x8af20e42515151a1,0x206fe1a9a954e142,0xe39e11e31e55e15e,0x7220e15111e55e19,0x11579971e11e2bbf,0xaa11441515240e15,0xbaf17f20e42551e1,0x9a96f1df18f1df14,0x25e11e91e11e211a,0x99801100330de11e,0x12e21126e152e158,0x50e151955991195e,0x142f7f1df1244211,0x4242124155119aa9,0x172e515191a15252,0x3f11f93df70e176b,0x113bc3fc3f145f1c,0x2df1ebf13b16c1df,0x707593df03ba8f20,0x4df7a14df7171191,0xe1798f702df8b130,0xdf0e1788f16c1df2,0x1007b7b01741f802,0x24dfaa35f13b1101,0xb0e1c3fb8fb02df0,0x1a02df66f66f0e13,0xb112df00ea0044df,0xa00d02df7b144df7,0x3b3bdf3df1135f2e,0x7ac3dfa3ba3b7b7b,0x3df03cb7f09f4cf1,0xf06bb50df0068f79,0xf3b3b7117c14df65,0x7f39f63f3cff8f2c,0x3b65f3ba12df55fb,0x11002209bf29f51f,0x3df7b7b49f15b110,0x75f0e15b0e10e27f,0x950df8a0f015cf5b,0xb096f3a0df0e05b8,0xe5b5f3df1149f5b7,0xfab032df25b5b7b2,0xdf122e22dfab244d,0xab99a9a9a1dbfbc3,0x32df099a99f22df9,0x2dfcc3df0e022423,0x32df2a55a2a22000,0xe2a2c3fa25b3e21,0xd60df8732df020ea,0xb0c8fdc3df0e05b8,0x99ab995b0e91199a,0x32df4009c2dfe5f0,0x5b64b606583df069,0xf60063e0c73df226,0xbfc0df1b3df2154d,0x60060040663d3df2,0x3113864b6061e030,0x300733df0600600,0x1388b0df8b0df86e,0x78b0df8b0df1e031,0x76864b0e6033017,0x60033027166cf011,0x1102787461df706,0x40603d3df473df27,0x2b0804b0e0583df,0x763df300640354df,0xb21106310e050800,0x1b21a3df223a3df1,0xcf5b0df1b259f224,0xf5b0df1b1b60e1b7,0x3704d3df0115b0d,0x37116705e3df060,0x6a64b0e61161b011,0x41461455676fd3df,0xe016e06461b1b61b,0x18b4e013e0034df5,0x61ff32dfd32df8b1,0x328b18b17cf8bf8f,0x422881e0250e280e,0x4df02b08080e0302,0xdf3e061300404025,0x4481e1ee046e0531,0xf5f21e169f1531df,0xf121059f7a74df72,0xf24122974df2c21d,0x11bf1169f0e1c21d,0x424232e28282330e,0x1129e0402fe02288,0x3303302121421e42,0x8633011070068686,0x3300330646242df,0x200281c0df1c0df8,0x1c0df1c0df220110,0x2e0592df07032422,0xe1442df0642df004,0xe0942df770df0e00,0x42df770df1079f10,0xe0823df692df0015,0x70df770df5b085f5,0x100770df001e15b7,0xb7e0770df10085f0,0x1e15b7f0df7f0df5,0x1411b117f0df11e0,0xe189f4f0df0e1772,0x170e195f0e173f70,0x1174f0df542df0e,0x70e1010212020472,0x172e177175b4f0df,0xdf179f3e079f8e0,0x6f0df5b6f0df5b6f,0x1e173f8cf0e195f1,0x5f0df185f085f8e0,0xf15f0df5b5f0df5b,0x109fe02e173fd42d,0x3b45f2e1942df6e0,0xe189f109f3bf42df,0xe101021202037201,0x2e177175b451df70,0xfb52df1044a2df17,0xfa5f1504e2df1199,0x452df652df11a62d,0x60e164b5b0f0e611,0xfcf162df6bcf1b0e,0xba1f442df552df11,0x2dfacf611433df14,0x1933df0a33df1185,0xa93df71160330036,0x1b99f64becf60640,0x4b0e6b44df073df6,0x99f64d6473df65b6,0x6bcfa5f64b64bccf,0x62df6283df03fc0e,0x64b0e63283df64b9,0x664b062df4d6765b,0x300283df36030330,515]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1:=[[w20,w4,w7,w2,w0,w3],[w20,w4,w19,w2,w0,w3],[w20,w4,w2,w0,w6,w40,w3],[w20,w4,w2,w0,w6,w3,w92],[w20,w4,w2,w0,w13,w3],[w20,w4,w2,w0,w1,w11,w3],[w20,w4,w2,w0,w1,w46,w3],[w20,w4,w2,w0,w1,w3],[w20,w4,w2,w0,w1,w3,w12],[w20,w4,w2,w0,w72,w3],[w20,w4,w0,w1,w18,w3],[w20,w97,w2,w0,w1,w3],[w20,w10,w2,w0,w1,w3],[w20,w2,w0,w1,w11,w3],[w198,w4,w2,w0,w95,w3],[w198,w4,w2,w0,w1,w3],[w198,w4,w85,w0,w1,w3],[w313,w4,w2,w0,w1,w3],[w313,w4,w2,w0,w1,w3,w12],[w9,w5,w48,w4,w0,w1,w3],[w9,w5,w22,w4,w0,w1,w3],[w9,w5,w14,w4,w0,w1,w3],[w9,w5,w14,w0,w1,w3],[w9,w5,w53,w4,w0,w1,w3],[w9,w5,w104,w4,w0,w1,w3],[w9,w5,w4,w10,w0,w1,w3],[w9,w5,w4,w7,w0,w3],[w9,w5,w4,w19,w0,w1,w3],[w9,w5,w4,w19,w0,w3],[w9,w5,w4,w0,w6,w1,w3],[w9,w5,w4,w0,w1,w3,w12],[w9,w5,w4,w0,w72,w3],[w9,w5,w10,w0,w1,w3],[w9,w42,w4,w0,w1,w3],[w9,w42,w4,w0,w1,w3,w12],[w9,w22,w123,w4,w0,w1,w3],[w9,w22,w56,w4,w2,w0,w3],[w9,w22,w4,w25,w0,w1,w3],[w9,w22,w4,w2,w0,w129,w3],[w9,w22,w4,w50,w0,w1,w3],[w9,w22,w2,w0,w1,w3,w12],[w9,w203,w4,w2,w0,w1,w3],[w9,w109,w4,w2,w0,w1,w3],[w9,w52,w4,w0,w1,w3],[w9,w28,w0,w1,w3,w12],[w9,w14,w2,w0,w1,w3],[w9,w14,w0,w1,w3],[w9,w124,w2,w0,w1,w3],[w9,w56,w4,w2,w0,w3],[w9,w104,w2,w0,w1,w3,w12],[w9,w4,w555,w2,w0,w1,w3],[w9,w4,w141,w2,w0,w1,w3],[w9,w4,w97,w2,w0,w1,w3],[w9,w4,w10,w2,w0,w1,w3],[w9,w4,w19,w2,w0,w3],[w9,w4,w25,w0,w1,w3,w12],[w9,w4,w182,w0,w1,w3,w12],[w9,w4,w2,w120,w0,w3],[w9,w4,w2,w98,w0,w1,w3],[w9,w4,w2,w628,w0,w1,w3],[w9,w4,w2,w639,w0,w1,w3],[w9,w4,w2,w0,w95,w3],[w9,w4,w2,w0,w13,w3],[w9,w4,w2,w0,w1,w11,w3],[w9,w4,w2,w0,w1,w3,w724],[w9,w4,w2,w0,w1,w3,w725],[w9,w4,w2,w0,w1,w3,w290],[w9,w4,w2,w0,w1,w3,w291],[w9,w4,w2,w60,w1,w3],[w9,w4,w85,w0,w1,w3],[w9,w4,w101,w0,w1,w3],[w9,w4,w98,w0,w1,w3],[w9,w4,w50,w0,w1,w3],[w9,w4,w142,w0,w1,w3],[w9,w4,w0,w1,w44,w3],[w9,w4,w0,w1,w46,w3],[w9,w4,w0,w1,w18,w3],[w9,w4,w0,w225,w3],[w9,w4,w0,w72,w3],[w9,w97,w2,w0,w1,w3],[w9,w10,w2,w0,w1,w3],[w9,w2,w0,w1,w11,w3],[w456,w4,w2,w0,w1,w3,w12],[w174,w22,w4,w2,w0,w1,w3],[w174,w4,w2,w0,w6,w3],[w174,w4,w2,w0,w1,w3,w12],[w314,w4,w2,w0,w1,w77,w3],[w314,w4,w2,w0,w1,w3],[w458,w22,w4,w2,w0,w1,w3],[w315,w137,w4,w0,w1,w3],[w315,w4,w2,w0,w1,w3],[w83,w4,w2,w0,w6,w1,w3],[w83,w4,w2,w0,w1,w3],[w83,w2,w0,w6,w1,w11,w3],[w83,w2,w0,w1,w11,w3],[w459,w4,w0,w1,w3],[w137,w5,w4,w0,w1,w3],[w137,w4,w0,w6,w1,w3],[w137,w4,w0,w1,w3],[w5,w151,w4,w0,w1,w3],[w5,w240,w4,w2,w0,w1,w3],[w5,w84,w4,w2,w0,w1],[w5,w84,w4,w2,w0,w1,w3],[w5,w84,w4,w0,w1,w3],[w5,w176,w4,w2,w0,w1,w3],[w5,w37,w4,w7,w0,w1,w3],[w5,w37,w4,w2,w0,w1,w3],[w5,w153,w4,w2,w0,w1,w3],[w5,w43,w14,w0,w1,w3],[w5,w43,w4,w19,w0,w1,w3],[w5,w154,w4,w0,w1,w3],[w5,w48,w14,w2,w0,w1,w3],[w5,w48,w4,w7,w0,w1,w3],[w5,w22,w14,w2,w0,w1,w3],[w5,w22,w4,w7,w0,w1,w3],[w5,w22,w4,w2,w0,w6,w1],[w5,w109,w4,w2,w0,w1,w3],[w5,w204,w14,w2,w0,w1,w3],[w5,w204,w4,w2,w0,w1,w3],[w5,w519,w4,w2,w0,w1,w3],[w5,w52,w14,w2,w0,w1,w3],[w5,w52,w4,w2,w0,w1,w3],[w5,w139,w4,w2,w0,w1,w3],[w5,w139,w4,w0,w1,w3],[w5,w28,w10,w2,w0,w1,w3],[w5,w28,w2,w0,w1,w3,w12],[w5,w14,w10,w2,w0,w1,w3],[w5,w14,w7,w0,w1,w3],[w5,w14,w19,w2,w0,w1,w3],[w5,w14,w2,w0,w6,w1,w3],[w5,w14,w2,w0,w1,w72,w3],[w5,w14,w2,w0,w1,w170,w3],[w5,w14,w2,w0,w1,w40,w3],[w5,w14,w2,w0,w1,w3],[w5,w14,w2,w0,w1,w3,w12],[w5,w14,w2,w0,w1,w3,w92],[w5,w14,w2,w57,w1,w3],[w5,w14,w85,w0,w1,w3],[w5,w14,w34,w0,w1,w3],[w5,w14,w0,w1,w3,w24],[w5,w123,w4,w0,w1,w3],[w5,w124,w2,w0,w1,w3],[w5,w53,w10,w2,w0,w1,w3],[w5,w56,w4,w2,w0,w1,w3],[w5,w553,w2,w0,w1,w3],[w5,w4,w94,w2,w0,w1,w3],[w5,w4,w125,w0,w1,w3],[w5,w4,w207,w2,w0,w1,w3],[w5,w4,w10,w7,w0,w1,w3],[w5,w4,w7,w19,w0,w1,w3],[w5,w4,w7,w2,w0,w6,w3],[w5,w4,w7,w0,w6,w1,w3],[w5,w4,w7,w0,w6,w3],[w5,w4,w7,w0,w1,w36,w3],[w5,w4,w7,w0,w1,w3,w12],[w5,w4,w7,w0,w1,w3,w81],[w5,w4,w7,w0,w1,w3,w24],[w5,w4,w7,w0,w41,w3],[w5,w4,w7,w8,w1,w3],[w5,w4,w259,w0,w1,w3],[w5,w4,w19,w2,w0,w6,w3],[w5,w4,w19,w2,w0,w1,w3],[w5,w4,w19,w34,w0,w1,w3],[w5,w4,w19,w0,w1,w3,w24],[w5,w4,w73,w0,w1,w3],[w5,w4,w45,w0,w1,w3],[w5,w4,w212,w2,w0,w1,w3],[w5,w4,w25,w0,w1,w24],[w5,w4,w214,w0,w1,w3],[w5,w4,w89,w0,w1,w3],[w5,w4,w2,w260,w0,w1,w3],[w5,w4,w2,w120,w0,w1,w3],[w5,w4,w2,w348,w0,w1,w3],[w5,w4,w2,w98,w0,w1],[w5,w4,w2,w98,w0,w1,w3],[w5,w4,w2,w267,w0,w1,w3],[w5,w4,w2,w0,w6,w1,w12],[w5,w4,w2,w0,w6,w72,w3],[w5,w4,w2,w0,w95,w1,w3],[w5,w4,w2,w0,w95,w3],[w5,w4,w2,w0,w51,w1,w3],[w5,w4,w2,w0,w13,w1,w3],[w5,w4,w2,w0,w13,w3],[w5,w4,w2,w0,w1,w44,w3],[w5,w4,w2,w0,w1,w36,w3],[w5,w4,w2,w0,w1,w77],[w5,w4,w2,w0,w1,w77,w3],[w5,w4,w2,w0,w1,w46],[w5,w4,w2,w0,w1,w46,w3],[w5,w4,w2,w0,w1,w371],[w5,w4,w2,w0,w1,w290],[w5,w4,w2,w0,w224,w3],[w5,w4,w2,w60,w1,w3],[w5,w4,w2,w164,w1,w3],[w5,w4,w2,w38,w1,w3],[w5,w4,w2,w26,w1,w3],[w5,w4,w2,w65,w1,w3],[w5,w4,w2,w57,w1,w3],[w5,w4,w2,w8,w1,w3],[w5,w4,w2,w30,w1,w3],[w5,w4,w85,w0,w1,w3],[w5,w4,w261,w0,w1,w3],[w5,w4,w160,w0,w1,w3],[w5,w4,w50,w0,w1,w3],[w5,w4,w76,w0,w1,w3],[w5,w4,w142,w0,w1,w3],[w5,w4,w34,w0,w1,w72,w3],[w5,w4,w0,w6,w1,w18,w3],[w5,w4,w0,w187,w1,w3],[w5,w4,w0,w13,w1,w3],[w5,w4,w0,w13,w3],[w5,w4,w0,w1,w36,w3],[w5,w4,w0,w1,w72,w3,w24],[w5,w4,w0,w1,w18,w3],[w5,w4,w8,w1,w3],[w5,w332,w2,w0,w1,w3],[w5,w94,w10,w2,w0,w1,w3],[w5,w97,w2,w0,w1,w3],[w5,w10,w7,w2,w0,w1,w3],[w5,w10,w7,w0,w1,w3],[w5,w10,w19,w2,w0,w1,w3],[w5,w10,w25,w2,w0,w1],[w5,w10,w25,w2,w0,w1,w3],[w5,w10,w2,w0,w6,w1,w3],[w5,w10,w2,w0,w1,w72,w3],[w5,w10,w2,w0,w1,w3],[w5,w7,w29,w0,w1,w3],[w5,w2,w29,w0,w1,w3],[w5,w2,w0,w6,w1,w11,w3],[w5,w2,w0,w1,w11,w3],[w5,w29,w0,w1,w3],[w460,w4,w2,w0,w1,w3],[w316,w4,w2,w0,w1,w3],[w316,w4,w0,w1,w3],[w461,w4,w2,w0,w1,w3],[w42,w43,w2,w0,w1,w3],[w42,w28,w2,w0,w1,w3],[w42,w28,w2,w0,w1,w3,w12],[w42,w4,w7,w0,w1,w3],[w42,w4,w7,w0,w1,w3,w12],[w42,w4,w126,w2,w0,w1,w3],[w42,w4,w2,w0,w6,w1,w3],[w42,w4,w2,w0,w51,w1,w3],[w42,w4,w2,w0,w1,w706,w3],[w42,w4,w2,w0,w1,w3],[w42,w10,w2,w0,w1,w3],[w42,w2,w0,w1,w40,w3],[w151,w4,w0,w6,w1,w3],[w151,w4,w0,w1,w3],[w464,w4,w0,w1,w3],[w240,w4,w2,w0,w1,w3],[w84,w4,w25,w0,w1,w3],[w84,w4,w2,w0,w1],[w84,w4,w2,w0,w1,w3],[w84,w4,w2,w0,w1,w24],[w84,w4,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 825) (nx := s14_x_5) (decHints s14_P 4219 [0xe162e164b16510e6,0x41e164b660110e62,0xbfdcf154f17b3df2,0x2df127f9c3df1242,0xf1b6644666f1df56,0xdf2e1a64b0e6383d,0x6462df7161776c52,0xba3df2c44df02332,0x60e3606262df10,0x3df032e16864b616,0x3b3df1664b10e68c,0x664b66162e161611,0x60283df0e6110117,0xdf0e62b676864b0e,0x54df6864b0e62483,0x1df7694df7662b61,0x2b70c64df0e78765,0xdf7021e04070e2f7,0x6c3df55700a7661,0x60c62df0e020020,0x133100864b6022e,0x1e0406060e020020,0x24df55600a64b602,0x6060e0200200200d,0x176864b0e6060e3,0xe21061103667710,0x2f62df1220161211,0x72df5c26c1f06461,0x6aa2df26626264b2,0x4b6c1f0e6460064b,0x3fc72df60e2664b6,0xdf16114be62df009,0x4420e05612106182,0x101e16d5f0c1f516,0xb3f060e0601e166,0x4b03e1c72df0513e,0xc54e193f5c0e6116,0x5142daf00f0e1214,0x115c2df1162e1022,0xb62266582dfd5f62,0x4b64664660e16964,0xb62c1f0e646e5f66,0x10e312b0e6582df2,0x660550064b60e36,0x221e32b2b0160e16,0x1033e72df12b6330,0x26cf1e72df082df,0x71382df2b332a3f1,0x2b082df382df00e3,0x613006361302b2b3,0x121df120e17601,0x72df1e1202b1f011,0xf20b1f02121df007,0x2b22b11560df560d,0xdf2b1f2e200df0df,0x3e0df0dfdf0df972,0x4d646005b64b602,0x6060e020e06064e,0xdf69c0df4b601e2,0x2204d64d60e04b9c,0xf4b2e20202020220,0xe01e29c0df4b9c0d,0xd64d6005b64b6021,0x330303060e022e04,0x70783df77a61df22,0xf204f62dfa3f2207,0x632606030636672d,0x62b336276072030,0xb133603306062b03,0x1e1660e106010602,0xe3c5f25146101606,0x16613e010010620,0x60161360e020010,0x6610106606616136,0x1df7020e04070620,0x6c3df5574e0a756,0xe1616b5f0e020020,0x5116105010616160,0x23326110607761e1,0x10564d360220306,0x4606131656042061,0x131604606213160,0xfa021e040d11df06,0x5a9f00a002df7e3d,0xdf002002007c3df5,0x60172df0e020572,0x600a64b62e012e04,0x100200200d24df55,0x1e161010156110e0,0xdf11221001160015,0x300113e0731df731,0x24df60064b33110e,0x10e01002161600f,0xe01001001600610e,0x682df022e1009160,0xe1dd0e10e911e20,0x2001100e191001dd,0x10161162e101992,0x1100e1016000e16,0x20201e10e0191e1,0x9e11e91e12020101,0x1e11e21e11e25e19,0x2b0e62b3361e11e9,0xb71e62b2b6467686,0x862b0e62b33662,0x62b2b06062b2b646,0x472b330e7872b722,0xbd62df2b22b272b7,0x21317013360300f2,0x70e171710d82df3,0x700707015110501,0xe041701337031101,0x64b6061e03060061,0x16160610e013318,0x1011864b62060e36,0x60e360161e16161e,0x60e1001864b61600,0x371002171161e161,0xe30e82df7bf6437f,0x17006868633061,0x66f82df862b1e361,0x2df7a74df72f5f74,0x437f092df9d1df29,0x424432b72271e833,0xe32bd62df192df88,0x1003e101102b3440,0xe12020101020201e,0x1613513132e11e41,0xb620633601511016,0x301100e1001e1864,0x1491989821322034,0x1e1003e10330142e,0x41e1303030303030,0x622664462151e11e,0x1511016164e196a,0x3df060e040056504,0x1e1a64b6051e081,0xe050e05005040e05,0xa313df0392df1e40,0x513df11752df1e,0x557b2df882dfaa44,0xdf0e0560523df0e0,0xdf1650833df00492,0x9f0892df992dfa92,0x50160143df00500d,0xc0df5b0406a2df10,0x3df2299f5b7c0df7,0xa2df007c0df1e044,0xc92df7c0df0049,0x2df0443df663df04,0xdf007a2df5b2df8a,0xb0df0b0df0e0d92,0x1051000b0df1e011,0x2260342260b0df,0x2a2df0631e0b9f46,0xf1a2df40ac2df0e0,0x41e00a2df0010a2d,0x3df2d53df4226060,0x20d53df3121060c5,0x604050024306007,0xe040050e0405a2df,0xaf6a2df1e40e0651,0xe0663dfb52df7af7,0xf7af7af6a2df5560,0x47af4058a2df3a2d,0x44044bfe2df4400e,0xe5f064b0f2df460,0xf12f12f10f00b2df,0x73df262bcfa5f610,0xf12f4e0bf2df1e01,0x12f12f0460e03b2d,0xdf2154df13fba2df,0xdf20206466066973,0xba2df060df2df373,0xf22b606473df262b,0x3dfa73df226573d,0x3df2263600ef2df0,0x60630660ff2df4a7,0x3e0473df2265b64b,0xf406400300606006,0x54df00f2df60b73d,0x6cf73df5b02b2dfd,0xf3e0673df22ccf5b,0xdf00ef2df4b0c92d,0xe62df001b2df5a2,0x64b606406002b2df,0x3df3e0773df2265b,0x600600606006000,0x13e0873df664b0e,0xdf664b4600606006,0xdf64b2b2df2e0973,0xa2df6ea2df4b66a2,0x1df00304040066f,0x901df1e011901df9,0x306043b040405100,0x72265b64b6061e0,0x744df0e06060063e,0x7231010d92df6006,0x61e03060f62df602,0x10061e01e1964b60,0xdf0101f63df30060,0xdf404b2df0667893,0xb2df18a2df1209a2,0x100931df14161005,0x744df41931df15,0xf14b2df00e40e056,0xf12b3df173df6b2d,0x44df664c2df59f2d,0x7c2df4117d3df1bd,0x7f2df40e1021665,0xf5e2df215059d2df,0xfbc2df273df2ba2d,0xdf41e14a3df65a3d,0xf6f2df4542df45f2,0xdf0a2df8b2df5a1d,0xf4c4cad2df4c0c2,0x92df559b2df60e5b,0x2df0e44df111e4c8,0xdf642df103df0116,0x1b0f6dcbd2df08f2,0xf8b2df05dd2df400,0xd2df79f40e01ab2d,0x4001b0f9b2df00ae,0x6061b0fafd2df85f,0x2df14b114e00e160,0x7e2df011cb2dfdb,0xa1f834df0bd2df0e,0x2df00203df2e00e1,0xf0ed2df0106b0094,0xdf3b3b202df1992d,0x2df0e08e2df010c2,0x100d31df1e0110fc,0x3df054dfd31df105,0xdf154df604c16137,0xdf873df650161473,0xf501973df50040b3,0x2df0e09e2df03c2d,0xdf0101df3e01102d,0x50100101df0af2,0x8041e03040101df1,0xe01e189f0df9f0df,0xdf9f0df004040041,0x73df4140510e01e2,0x5e0500605040143a,0x4040116c2df51a55,0xa3e01e11ea051e0,0x9051e04040e05010,0x2e2dfa2e01e19aa,0x73df41151005010e,0x72230254df05015b,0x12130354df660016,0x66e06006066026,0x3df306061e046006,0x41b02660661010c7,0x7112454df8b2df40,0x4072277121044c6,0xea051e04040b5f06,0xf00a0e041e072271,0x720101230050c62d,0x1d73df4ab2df064,0xf6b0f6004711601,0x5e73df4664466165,0x641e11e3df6a6a65,0xf6b0f6a6a62f446,0x54df5156c2df5165,0x160654df05040e05,0xbe2df05050660400,0x11790df790df0400,0xcf2df0e0790df4e0,0x1d2df0100790df0,0xcf2df3e04790df10,0xe164b1626620406,0xb2df0e1616010106,0xdf12754df106011c,0x1606db2df011ba3,0xa1e011aa050e04,0x42e050e060e0501,0xaa9051e04040e060,0xe050100a1e01e19,0x2a9f0ea8051e0404,0xa500443e0ca3df2,0x93df620050172df0,0x64b6162266854dfb,0x61611da3df162e19,0xf01160e1eb2df0e1,0xab1e0954df0ce2d,0x1e01e19c8fae3df9,0xdf200ab01003d2df,0xa2dfabb54dfabee2,0x19dbf0f3df91a22c,0xb11ea3df11c2df2e,0x1fb2df0e14d2df1a,0x54df0fe2df011a0e,0x15b96f7b807b1e0c,0xe07b010096f1e01e,0xb1e0d54df00f2df0,0xf22ecf5b6c7b5b07,0xf4b0c92df3e0fa3d,0x5d2df2a2df00ff2d,0x2df0e07b0272df00,0xfd2df1e0e54df01f,0xe01e13b6b914df90,0x2df0e010106b06b4,0xf017c2df3b3b00fd,0xa0a1e0f54df02f2d,0xa6f1e01e13ba6fa,0xe040603b3b00a010,0xb3df226a6a6051,0xe060e0506006043e,0x5010061e0110e051,0x61e1010512266200,0x360150e101161611,0x1b3df664b0e05363,0x5668c2df4b65500,0x1e06600d2df0040e,0x5600bf0df0010e04,0x6044bf0dfbf0df0,0x11e07664b0e050e,0x1660016200506006,0xf4506a1df403df17,0x2c2df17b2df1da2d,0x515100a1a1414100,0x2df60ec2dfea2df4,0x72f0e4113c2df6dc,0x4461e500e53ea2e4,0xc2df6a6a6fa2df46,0xf5e456c2df5b0f6c,0xf2df5e51ea1e5434,0xa62df6dcdc0b2df3,0x3df41e02b3df6fcf,0xc2df51edc452f430,0x160518fbc2df655c,0x64b665ec2dfdc2df,0x54b646110105671e,0xf6b2df0e01566556,0x3b2df0932df4f2d,0x6b6bcd2df6b083df,0x1e04c2df1e1452df,0x9f010e92df08d2df,0x16b1a2df0dd2df0b,0xdf6d2df7d2df88f1,0xdfa12df22f20f0e2,0x2d4f18d1ad2df9d2,0xe1864b6160200e36,0x744df61161e16163,0x44df544dff63df06,0xe3663e2dfd92df64,0x762b6864b0e60400,0x41e64e2df4b64646,0xdf692df466654df0,0xf3f2df1e0664b1f2,0x2df4002b62b6e44d,0x4f3e2df4592df48f,0x6f4f2dfd6f7e2dfa,0xdfd6fd6f4466d6fd,0xf662b473df91f5e2,0x62e06063060066e5,0x2064b2f2df440600,0x4df454df06554df6,0xe2df8bf65c1df405,0xe06e5f6154df6625,0x54df62b6864b0e60,0x40606e5f4b646001,0xf0e08f2df00103df,0x3dfc6f3e00e1552d,0xf04010c6f01f0020,0x415f2dfc6f1a92d,0x18c6fc6f81e03040,0x101001f0c6f4e01e,0x72884df7140040e0,0x3df764df47b74df,0xf84406f2dfbd1df4,0x4472278ac0dfac0d,0xdfac0df42b0400e3,0x42b4400f7f2dfac0,0xf2df00e400401f0e,0x1fc6fc6f01ff9f0b,0x1e09f2df11652df0,0x1101f40404010404,0xe0306041413e4c6f,0x63e01e186a6050,0x86a6220023360051,0x26a6a3e203300110,0x2a6a60e24221e51e,0x1e21e500fe21e51e,0x11686a6050e03060,0xdf06056006043e07,0x60602b1e06803763,0x2b3e064b03303060,0x3df000e30660060,0x1e016160a03df00d,0x3dfcf0df002b003,0xf0dfcf0df0560e0b,0x3df30028f603dfc,0xf44df05f703df03c,0x3710201463003661,0x7201063603df0640,0x37162b703df06303,0x686030e030303060,0x56006035e071168,0x44df62b68686330e,0xdf862b30330e046f,0xdf33778833466d03,0xdf302b2b88023013,0x225e144004430f03,0x59911e90e211e244,0xe21e11e2ee152e15,0x9e11e31e11e51e11,0x30401e11e51e19e3,0x71178aa82e051e0,0xe05c5f00a500445e,0x713dfa9e011aa050,0xdfa5e0501010aa00,0x2fe01e1aa21dfa21,0xaa80e05053e01e10,0xe01010a0aee01e18,0x5001e1a55a50e050,0x1613df51a55a57e0,0x11982df1ea04402e,0x104040e055413df,0x1512e5a11a50504]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2:=[[w116,w4,w45,w0,w1,w3],[w116,w4,w2,w0,w1,w3],[w242,w4,w2,w0,w1,w3],[w176,w4,w2,w0,w1,w3],[w319,w4,w2,w0,w3],[w319,w4,w0,w1,w3],[w37,w48,w4,w2,w0,w1,w3],[w37,w22,w4,w2,w0,w1,w3],[w37,w4,w577,w2,w0,w1,w3],[w37,w4,w7,w2,w0,w6],[w37,w4,w7,w2,w0,w6,w3],[w37,w4,w19,w2,w0,w1,w3],[w37,w4,w2,w0,w6,w1],[w37,w4,w2,w0,w6,w1,w3],[w37,w4,w2,w0,w1,w3],[w37,w4,w2,w0,w1,w3,w12],[w37,w4,w2,w0,w1,w3,w81],[w37,w4,w2,w0,w1,w3,w24],[w37,w4,w2,w8,w1,w3],[w37,w2,w29,w0,w1,w3],[w153,w4,w2,w0,w1,w3],[w153,w4,w2,w0,w1,w3,w24],[w202,w4,w2,w0,w1,w3],[w202,w4,w2,w0,w1,w3,w12],[w43,w2,w60,w1,w3],[w43,w85,w0,w1,w3],[w479,w56,w4,w2,w0,w1,w3],[w155,w4,w2,w8,w1,w3],[w325,w4,w2,w30,w1,w3],[w156,w4,w2,w0,w1,w18,w3],[w48,w4,w2,w0,w6,w18,w3],[w48,w4,w2,w0,w1,w18,w3],[w48,w4,w2,w8,w1,w3],[w48,w4,w2,w30,w1,w3],[w494,w4,w2,w0,w1,w44,w3],[w495,w4,w2,w0,w1,w46,w3],[w496,w4,w2,w0,w1,w18,w3],[w22,w245,w4,w2,w0,w1,w3],[w22,w516,w4,w2,w0,w1,w3],[w22,w521,w4,w2,w0,w1,w3],[w22,w56,w4,w2,w0,w41,w3],[w22,w250,w4,w2,w0,w1,w3],[w22,w4,w7,w2,w0,w6,w3],[w22,w4,w7,w50,w0,w1,w3],[w22,w4,w19,w2,w0,w1,w3],[w22,w4,w2,w110,w0,w1,w3],[w22,w4,w2,w160,w0,w1,w3],[w22,w4,w2,w119,w0,w1,w3],[w22,w4,w2,w127,w0,w1,w3],[w22,w4,w2,w216,w0,w1,w3],[w22,w4,w2,w0,w1,w44],[w22,w4,w2,w0,w1,w44,w3],[w22,w4,w2,w0,w1,w46,w3],[w22,w4,w2,w0,w1,w18,w3],[w22,w4,w2,w26,w1,w3],[w22,w4,w2,w8,w1,w3],[w22,w4,w2,w30,w1,w3],[w22,w7,w2,w0,w1,w3,w12],[w22,w2,w0,w1,w41,w3,w12],[w22,w2,w60,w1,w3],[w203,w4,w2,w0,w1,w41,w3],[w326,w2,w0,w1,w3],[w500,w2,w0,w1,w3],[w245,w4,w2,w0,w1,w3],[w109,w56,w4,w2,w0,w1,w3],[w109,w4,w2,w349,w0,w1,w3],[w109,w4,w2,w0,w6,w1],[w109,w4,w2,w0,w6,w1,w3],[w504,w4,w2,w0,w1,w3],[w509,w2,w0,w1,w3],[w247,w52,w4,w2,w0,w1,w3],[w247,w4,w2,w0,w1,w3],[w138,w4,w2,w0,w6,w3],[w518,w4,w2,w0,w1,w3],[w52,w206,w4,w2,w0,w1,w3],[w52,w4,w7,w0,w1,w3],[w52,w4,w2,w0,w6,w1],[w52,w4,w2,w0,w6,w1,w3],[w52,w2,w0,w1,w3,w12],[w205,w2,w0,w1,w3,w12],[w139,w4,w2,w0,w1,w3],[w206,w4,w2,w0,w1,w3],[w28,w4,w7,w0,w6,w3],[w28,w4,w2,w0,w13,w3],[w28,w4,w8,w1,w3],[w28,w10,w2,w0,w1,w3],[w28,w7,w0,w1,w3,w12],[w28,w2,w0,w6,w1,w11,w3],[w28,w2,w0,w6,w1,w3,w12],[w28,w2,w0,w51,w1,w3,w12],[w28,w2,w0,w1,w11,w3],[w28,w2,w0,w1,w3,w292],[w530,w4,w2,w101,w0,w1,w3],[w14,w4,w19,w2,w0,w1,w3],[w14,w10,w2,w0,w1,w3],[w14,w7,w0,w1,w3],[w14,w19,w2,w0,w1,w3],[w14,w2,w0,w6,w1,w3],[w14,w2,w0,w1,w3,w24],[w123,w56,w4,w2,w0,w1,w3],[w123,w2,w0,w1,w3,w12],[w531,w4,w2,w0,w1,w3],[w124,w2,w0,w6,w1,w3],[w140,w4,w2,w0,w6,w3],[w249,w4,w2,w0,w1,w18,w3],[w249,w2,w0,w1,w11,w3],[w550,w4,w2,w0,w13,w3],[w53,w4,w2,w101,w0,w1,w3],[w53,w4,w2,w0,w13,w3],[w53,w4,w2,w0,w1,w18,w3],[w53,w141,w2,w0,w1,w3],[w53,w10,w2,w0,w1,w3],[w53,w2,w0,w1,w11,w3],[w551,w4,w2,w0,w1,w3],[w56,w4,w25,w2,w0,w1,w3],[w56,w4,w2,w50,w0,w1,w3],[w56,w4,w2,w216,w0,w1,w3],[w56,w4,w2,w0,w6,w3],[w56,w4,w2,w0,w1,w3],[w56,w4,w2,w0,w41,w3],[w552,w4,w2,w0,w1,w18,w3],[w250,w4,w2,w0,w1,w3],[w104,w4,w19,w2,w0,w1,w3],[w104,w4,w2,w110,w0,w1,w3],[w104,w4,w2,w0,w1,w18,w3],[w4,w141,w7,w2,w0,w1,w3],[w4,w572,w2,w0,w1,w3],[w4,w94,w2,w0,w1,w3],[w4,w573,w2,w0,w3],[w4,w338,w2,w0,w1,w3],[w4,w207,w2,w0,w1,w3],[w4,w10,w19,w2,w0,w1,w3],[w4,w10,w2,w0,w1,w72,w3],[w4,w10,w2,w0,w1,w41,w3],[w4,w180,w2,w0,w1,w11,w3],[w4,w180,w0,w1,w18,w3],[w4,w7,w25,w0,w6,w3],[w4,w7,w2,w0,w6,w11,w3],[w4,w7,w2,w0,w6,w18,w3],[w4,w7,w2,w0,w6,w3,w12],[w4,w7,w2,w0,w6,w3,w81],[w4,w7,w2,w0,w6,w3,w24],[w4,w7,w2,w0,w6,w81],[w4,w7,w2,w0,w51,w3],[w4,w7,w2,w0,w51,w3,w12],[w4,w7,w2,w0,w13,w3],[w4,w7,w2,w0,w13,w3,w81],[w4,w7,w2,w0,w13,w3,w24],[w4,w7,w2,w0,w1,w11,w3],[w4,w7,w2,w0,w46,w3],[w4,w7,w2,w0,w18,w3],[w4,w7,w2,w26,w3],[w4,w7,w2,w8,w6,w3],[w4,w7,w2,w8,w1,w3,w54],[w4,w7,w101,w0,w1,w3],[w4,w7,w98,w0,w1,w3],[w4,w7,w50,w0,w1,w3],[w4,w7,w0,w6,w18,w3],[w4,w7,w0,w6,w41,w3],[w4,w7,w0,w1,w44,w3],[w4,w7,w0,w1,w36,w3],[w4,w7,w0,w1,w46,w3],[w4,w7,w0,w1,w18,w3],[w4,w126,w2,w0,w1,w3],[w4,w126,w2,w0,w1,w3,w12],[w4,w19,w2,w101,w0,w1,w3],[w4,w19,w2,w635,w0,w1,w3],[w4,w19,w2,w34,w0,w1,w3],[w4,w19,w2,w0,w6,w3],[w4,w19,w2,w0,w1,w3],[w4,w19,w2,w0,w1,w3,w12],[w4,w19,w2,w0,w1,w3,w24],[w4,w19,w2,w0,w41,w3],[w4,w586,w0,w1,w3],[w4,w45,w2,w0,w6,w3],[w4,w45,w0,w6,w1,w3],[w4,w45,w0,w6,w3],[w4,w45,w0,w1,w3],[w4,w45,w80,w1,w3],[w4,w587,w0,w1,w3],[w4,w212,w2,w0,w1,w3],[w4,w25,w2,w0,w51,w1,w3],[w4,w25,w2,w0,w13,w3],[w4,w25,w2,w0,w13,w24],[w4,w25,w50,w0,w1,w3],[w4,w25,w0,w6,w1,w18,w3],[w4,w25,w0,w13,w1,w3],[w4,w25,w0,w13,w3],[w4,w25,w0,w1,w18,w3],[w4,w25,w0,w1,w373],[w4,w25,w8,w1,w3],[w4,w25,w30,w1,w3,w24],[w4,w213,w2,w0,w6,w3],[w4,w594,w0,w1,w3],[w4,w214,w0,w6,w1,w3],[w4,w182,w2,w0,w51,w1,w3],[w4,w89,w2,w0,w6,w3],[w4,w89,w0,w6,w1,w3],[w4,w89,w0,w6,w3],[w4,w89,w0,w1,w3],[w4,w89,w121,w1,w3],[w4,w595,w0,w1,w3],[w4,w2,w596,w0,w1,w3],[w4,w2,w85,w0,w6,w1,w3],[w4,w2,w260,w0,w1,w3],[w4,w2,w101,w0,w6,w1,w3],[w4,w2,w101,w0,w1,w3],[w4,w2,w598,w0,w1,w3],[w4,w2,w183,w0,w6,w1,w3],[w4,w2,w110,w0,w1,w3,w12],[w4,w2,w600,w0,w1,w3,w12],[w4,w2,w160,w0,w1,w3,w12],[w4,w2,w602,w0,w1,w3,w12],[w4,w2,w347,w98,w0,w1,w3],[w4,w2,w347,w0,w1,w3],[w4,w2,w119,w50,w0,w1,w3],[w4,w2,w119,w0,w1,w3],[w4,w2,w120,w0,w6,w3],[w4,w2,w120,w0,w1,w3,w24],[w4,w2,w127,w0,w1,w3],[w4,w2,w623,w0,w1,w3],[w4,w2,w264,w0,w6,w1,w3],[w4,w2,w264,w0,w1,w3],[w4,w2,w98,w50,w0,w1,w3],[w4,w2,w98,w0,w6,w1,w3],[w4,w2,w98,w0,w1,w24],[w4,w2,w50,w0,w6,w1,w3],[w4,w2,w50,w0,w1,w129,w3],[w4,w2,w50,w0,w1,w3],[w4,w2,w349,w0,w1,w3],[w4,w2,w76,w0,w6,w3],[w4,w2,w267,w0,w1,w3],[w4,w2,w354,w0,w6,w1,w3],[w4,w2,w142,w0,w6,w1,w3],[w4,w2,w216,w0,w1,w3],[w4,w2,w356,w0,w6,w1],[w4,w2,w34,w0,w1,w46,w3],[w4,w2,w34,w26,w1,w3],[w4,w2,w0,w6,w95,w3],[w4,w2,w0,w6,w364,w1,w3],[w4,w2,w0,w6,w13,w18,w3],[w4,w2,w0,w6,w13,w3],[w4,w2,w0,w6,w281,w1,w3],[w4,w2,w0,w6,w1,w128,w3],[w4,w2,w0,w6,w1,w44,w3],[w4,w2,w0,w6,w1,w227,w3],[w4,w2,w0,w6,w1,w77,w3],[w4,w2,w0,w6,w1,w168,w3],[w4,w2,w0,w6,w1,w46,w3],[w4,w2,w0,w6,w1,w103,w3],[w4,w2,w0,w6,w1,w18,w3],[w4,w2,w0,w6,w1,w374],[w4,w2,w0,w6,w1,w291],[w4,w2,w0,w6,w1,w81],[w4,w2,w0,w6,w224,w3],[w4,w2,w0,w6,w225,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 825) (nx := s14_x_5) (decHints s14_P 4306 [0xf870df8041e03040,0x40041e01e18870d,0x10e0c9f870df004,0xe04011913df41004,0x870df870df82e043,0x870df04041e01e18,0x323df0110040100,0x80c0df0c0df84e03,0x423df00c0df001e1,0x523df00c0df10e0,0x8fb0dffb0df84e03,0xf100fb0df3e01331,0xe15e0fb0df10623d,0x1df9721df902fe05,0x201e1003e1011072,0x1e91e12020101020,0xdf031e07132231e1,0xdf11333df0300733,0xe1c33df11b11892,0x33dfe51df0e1771b,0x3df114c151717115,0x33df433df633dfd3,0x10710161892df113,0xe1070710e70e1010,0xf0e33df7100e1771,0x83c3c85e0710933d,0x50030113c11e01e1,0x50433df333df1e01,0x992df6e01433df00,0xdf3b3cc14df906b0,0x2df3e012e03e1852,0x633df13b3bebf199,0xa92df0e011533df,0x82f0df2f0df82e04,0x2df3e012e03e1acf,0xd33df12f0df100a9,0x3f0df85e011c33df,0xdf15e03e1683f0df,0x43df0151f33df3f0,0xdf83e0a32df2e010,0x3e073368ab0dfab0,0xdfab0df243df002b,0x26e0243df030ab0,0x132df225b4ae045e,0xb01fe026e02422e4,0x262422e4861df225,0x3e06b03b003b7703,0x3b293df73b0e13b7,0xb0e0693df3bb14df,0xf3be92df008b1e03,0xb23f743df63f3b98,0x13b3b3e02c03b003,0x3b493df393df3b0e,0x3b0e07b003b07baa,0x83df694df7b3bb8f,0x30347f27dd3df70a,0x78b71e08b0700170,0x10e08b78b7003b,0xdf3b2e0117b9f001,0x7baa7b003b7b124,0x10300984df17b001,0xe046302320983df,0x3df13312b6716313,0x412a3df10d3df2e8,0x30300a2df55b43df,0xf11b3df1020d43df,0x3783df103031f24d,0xdf10303168c43df0,0x37ec3df030322883,0x183df6030174df0,0x11990e0f43df201,0xe43df00601df2e,0xe0601df2200601df,0x3983df1f43df031,0x50303a83df103203,0xf3df91ab1d3df12a,0x83df2ab0e1229ab1,0x2a43df22a22ab22b,0x253df22ab8e0df,0x3b1e0134df0d43df,0xe071173b68f404df,0xb00253df00153df1,0xe4fb43df1a2df008,0x3b1e0234df07b00a,0x3df117b3b7b224df,0x174df00a007b00c8,0x2243df38253df003,0x2e400440e0e83df3,0x2df020a0a1e041e2,0x2522e5a22a505057,0x22e40440d83df313,0x2df02080a0e03342,0x2522e5a228505067,0x101e200331e20110,0x44893e1010101010,0xdf8c0df85e01e19,0x8c0df1e0311388c,0x12953df8c0df221e,0x102a53df06072023,0x7270e20707112010,0x72047101327725b,0x348fa0dffa0df85e,0xdffa0df44e031141,0x8e0f11df00fe0fa0,0x42e1f11df4481e1,0x20e370b53df7121,0xe1787e41df70110e,0x15110501070e123,0x85e03040110e0207,0xe01e18301df301df,0x2143b00100301df1,0xf0e53df772df1017,0xe1b53df2e0263d,0xe0263df00ce0df3e,0x10e0163dfce0df0,0x63df13b3bce0df10,0x102463df11f53df0,0xdf12e53df0e1010,0xdf2120363df02be,0x5b11f53df11001be,0x10101214be0df15b,0x41063df463df047,0xf263dfbdbd2e0220,0x4463dfbd445b00b1,0x63df880e00b221e0,0x60e0238300972df5,0xe187af7af80045e0,0xe01007af04045e01,0x51df70110033041,0x211770e101101787,0xdf2e16a3df2e1411,0xb0df0e12f53df063,0xdf12e9f2a63df23,0xf3b0df3e1863df3b,0x21df1e160e13b0d,0x12e3df1aa118f3df,0x41b41b40e1441517,0x41c52df11021df4,0x3df00163df5e018e,0x1e10e0e63df6e0d6,0x3df12cf3b963df3b,0xc54df81e0301e186,0x340402b02b08800,0x30e042b00800830e,0x3df0263df0e022e0,0xe0e63df9b0df056,0xf2e9f0e9b0df2002,0xf2eb2a4df002c63d,0x363df47c74df720a,0x74df0094df0a63df,0x294df2e9f463dfd,0xf82233c63df184df,0x424232e288223a4d,0x3002b3e083632288,0x50033833006763df,0xf3010066a5c3df31,0x40710cfa3df0b3d,0x605c0443df873df4,0x54dfb01df2e040e0,0x30d53df02b08800d,0x4b01df45b2e04040,0xb01df1e0422f63df,0xfe0f9f3e040c1f00,0xe023e0083df12f05,0x10f12f10f12f2e21,0x3df01e2273df212f,0xdf443df773df40a7,0x3df573df360df673,0x5b06bc600173dfc5,0x20665b360df360df,0x73df360df360df02,0x973df93fc72df661,0x73df360df360df5d,0xdf874df201e270f3,0xdfe90df2e2020394,0x2273df21b6060e90,0x2e90df5be90df5b2,0x42e24c0fc0fe90df,0x5b6060e060065e02,0x2e73df6d73df4b66,0x83df726020e02626,0x300b00200e72df01,0x330e08330402b008,0xae0dfae0df801100,0x4240e12011010018,0x72022140e1ae0df2,0xdf72760600e20203,0x12272e277275ba51,0x151ad3df1831df0e,0xf94f0e1831df2412,0xf22b2674df27853d,0x2453df40e282151d,0x1df7166144f47724,0x440e744150e7a733,0x643df060167331df,0x37a7e11df71660e1,0xf443773455773535,0x327753df0607e11d,0x2533282f34df07f,0x308082e03072720,0x2b2774df28813404,0xe072424232338282,0x1033878706600330,0x25d3df078443301,0x6a3f728c83df6cf0,0x706727082df06100,0x50137b31df115532,0xf7a83df377375123,0x706600330227b31d,0x7727233011033878,0x701df332553df002,0x3df701df227701df,0x66003301b063298,0x30038c90dfc90df8,0xe83df22c90df0110,0x4022c90dfc90df22,0x108f83df03303010,0x83f30223251b40,0x37308193df242df,0x7961df7011071307,0xe3700e307173e178,0x13387870660370,0x5e102fe074781b71,0xe03644df001e45e0,0x1e181b0df1b0df87,0xdf1001001b0df00,0x2b0e03744df001b,0x138490df490df82e,0x82df00490df1e031,0x3030490df490df1,0x1893df303017303,0x993df30304d5f303,0x3df8104df3232313,0x1434df351df0e102,0x3df1233df133df2e,0x164df20e14141793,0xfde0df0e15110e1b,0x2e150e1550e1cb3d,0xfde0df4c0e17a3df,0x59fa63df7411de0d,0xe82df1144804df1b,0x4df1b264df374df,0x4dfe9f461d23df69,0x3df18b2df10e5b0,0xdf15ac04df95f426,0xdf414c19b2df1333,0x141414cf33df5d04,0x11b51df0e1771b0e,0x9b2df117333df115,0xdf72277223737311,0x560e30e7014df031,0x31dfab2df1b67765,0x3114dfc63df31170,0x1b41411703df1b0e,0x1df1e1771b1173f1,0x15161aa11214df82,0x1dfb0f0e171433df,0x1a314df8cf411782,0xdf411b0f11433df1,0xf043dfa414dfd42,0x8714df1b2232321b,0x17f82df0d13df030,0xdf0e1262df8e1221,0x1df621dfcb2dfdb2,0x66161e23df66e162,0x292c93df2129e14b,0xfe1a43df2d93df,0x9e50df9fb2df2e19,0x1b474df11b1f22df,0x1b4f11771b1189f1,0xf11711214df711fb,0x533df633df11c04d,0x70a3df0c2df0e171,0xc1dff42df574df11,0x417a8f6b0343dfab,0xd51df1f7f1001141,0x6001151e1e24df,0xf631df6e04001771,0xf200110020e0034d,0x2e030021a3df631d,0x134df401df0b32df,0xdf0011733df060e0,0x80f2a3df401df401,0x534df321df7221e7,0xf1e177f23df760e7,0x4df9112270e17a3d,0x17a3df0e175e163,0x734df93e0364df0e,0x4a3df0e911e010e0,0xdf2e01e14a3df0e1,0xe0834dfdc1e0464,0xdc1833df0dc0b3f1,0x15a3df0e18a3df,0x5e1934df91220011,0x17a3df1007a3df99,0x1a34df321df1005e,0x7933df1033df2e,0x307730707300e171,0x2206687231df703,0x300338f77231df66,0x103761605115f703,0xc0df0330603342df,0x31df110e74fc0dff,0xf67767511650117e,0x701103030117e31d,0x1770e1011016870c,0x170110517033003,0xb0e1e23df1c23df0,0x46e045e01ba3df4,0x4141e1411e41e1ee,0xb41b4169f12140e1,0xe14df060df0e1441,0xdf0e15118d3df11,0x41dcf15b3df19106,0x230203430241e141,0x8984e10101124211,0x2441e142e1491199,0x424060df2442169f,0xdf1442442474f24,0xf1060df916b3df06,0x3df41441dcf14b3d,0xe4060df9060df991,0x1ee036e035e00e11,0x4df7e01e1411e41e,0x82e0a64df6e096,0x3b7b3b1e1c9f5e01,0x33e01e16b3df153f,0x1e11e41e1ce036e0,0x1141443030a73df0,0x14100144117b0df4,0x187b0df7b0df80,0x1141e17b0df03301,0xf7270208424df414,0x4144114411b0bb3d,0xa11524dfa1e1541b,0x1a1a151714e3df1a,0x51151462df1ab3df,0xe1541b460e16c2df,0x116c2df51613df52,0x234df501df044e0,0xdf501df60d82df0e,0xdf1e06cf8b3df501,0x50761c34df57fe64,0x6e15441144e6f0e4,0x115150015a110ea5,0x11e5454f6f5e4144,0x19b3df1aa1eb3dfa,0x51ea56c2df5a82df,0x8f0df11b1b44113e,0xf61c82df2e1d34df,0x5ab3df18f0df8f0d,0x511e51e150cfe011,0xe16b2e0108fe01e1,0xdf155f3bdb3df3b1,0xa0a001a4e01e1cb3,0x3dfa1412dfa713df,0xa111b414140011eb,0xfb3df1a1519d3df1,0x1e51e10cfe00e151,0x21202044201e151,0x152e15a11ea0e101,0x3df7260208724df3,0xe11b41241141b00c,0x51bd3df11824dfa0,0x62df12c3df191a11,0x2202044201151515,0x2e94e1010110e211,0x1241e152e1595911,0x52524faf24424242,0x1c3df1a913c3dfa1,0xe5a9a95151562df1,0x11e51e10cfe00e11,0x5e0100902fe01e15,0x1d8faa3b1e12e2df,0x1e10cfe01e13c3df,0xb33030331e1511e5,0x76868556786332,0x1b60604042402206,0x3014517106051b2,0xa8150e1a51010103,0x1df415011010018a,0x3016171100716da,0x16a68150e16513,0x5163030601601101,0x110016a681151e16,0x4df0074df2033130,0xf3051171030206f6,0x24df30782df8b24d,0x26001261230268c,0x722104600136123,0x61df730303020373,0x6616300371e27873,0x630301b730703730,0x31df78c2df8b3df6,0x77a31df20026687a,0x2661120702211abf,0x7261df2522050207,0x274df00172327011,0xe0174df0b90df1e0,0x90dfb90df8ac2df5,0xdfb90df1e063378b,0x302233f0d3dfb90,0xc0df5c0df3030223,0x5c0df5c0df866225,0x12767b2f30e20028,0x67860e3030331700,0x3020026007686864,0x101021a3df040e06,0x3df6003660062e07,0xf60382df1701022a,0x634e060101ec3d,0x66e061176868606,0x1e0611617664b686,0x4661137731147422,0x7557353537d21df4,0x600e3030117d21df,0x7801103387870e60,0x730107600674df47,0x1730607600774df1,0x64b68674b0e63030,0x64431b4301103003,0xdf4114313131b1b6,0x11b6044f21dff21,0xe123e12111b1b303,0xf1ab9d22dfab9ab0,0x720abaaab2e12d3d,0xdd3df00e2120204,0x4252e25727aa7117,0x1df284df15150472,0x474711767084df2b,0x16161774747c2f74,0x11551e17a7aa7551,0x4df2f5f1155077f4,0x884df5103a3df797,0x2fd450e14a3df240,0x720af51132041504,0x2494df115106a3df,0x72594df51107a3df,0x76194f694df11510,0xaa11002102040150,0x72202070152e15a1,0xe1007177110e25a,0x44200e150e15715,0x1e92e10100e21202,0xa74df0152e155991,0x40f91994e1921020,0x51e1]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3:=[[w4,w2,w0,w6,w72,w3],[w4,w2,w0,w6,w129,w3],[w4,w2,w0,w6,w169,w3],[w4,w2,w0,w6,w40,w18,w3],[w4,w2,w0,w6,w103,w3],[w4,w2,w0,w6,w18,w3,w92],[w4,w2,w0,w6,w288,w3],[w4,w2,w0,w691,w1,w3],[w4,w2,w0,w692,w1,w3],[w4,w2,w0,w223,w1,w3],[w4,w2,w0,w223,w3],[w4,w2,w0,w693,w1,w3],[w4,w2,w0,w51,w1,w132,w3],[w4,w2,w0,w51,w1,w3],[w4,w2,w0,w364,w1,w3],[w4,w2,w0,w13,w1,w18,w3],[w4,w2,w0,w13,w1,w3],[w4,w2,w0,w13,w18,w3],[w4,w2,w0,w13,w41,w3],[w4,w2,w0,w13,w3],[w4,w2,w0,w281,w1,w3],[w4,w2,w0,w282,w1,w3],[w4,w2,w0,w282,w3],[w4,w2,w0,w1,w700,w3],[w4,w2,w0,w1,w365,w3],[w4,w2,w0,w1,w128,w3],[w4,w2,w0,w1,w44,w99,w3],[w4,w2,w0,w1,w44,w3],[w4,w2,w0,w1,w44,w3,w229],[w4,w2,w0,w1,w44,w3,w12],[w4,w2,w0,w1,w44,w3,w24],[w4,w2,w0,w1,w44,w12],[w4,w2,w0,w1,w284,w3],[w4,w2,w0,w1,w284,w3,w12],[w4,w2,w0,w1,w36,w3],[w4,w2,w0,w1,w36,w3,w24],[w4,w2,w0,w1,w226,w3],[w4,w2,w0,w1,w227,w3],[w4,w2,w0,w1,w77,w289,w3],[w4,w2,w0,w1,w77,w24],[w4,w2,w0,w1,w285,w3],[w4,w2,w0,w1,w286,w3],[w4,w2,w0,w1,w168,w3],[w4,w2,w0,w1,w11,w18,w3],[w4,w2,w0,w1,w46,w18,w3],[w4,w2,w0,w1,w46,w718,w3],[w4,w2,w0,w1,w46,w3],[w4,w2,w0,w1,w46,w3,w12],[w4,w2,w0,w1,w46,w3,w24],[w4,w2,w0,w1,w46,w24],[w4,w2,w0,w1,w103,w3],[w4,w2,w0,w1,w369,w3],[w4,w2,w0,w1,w369,w3,w12],[w4,w2,w0,w1,w18,w3],[w4,w2,w0,w1,w18,w3,w12],[w4,w2,w0,w1,w132,w3],[w4,w2,w0,w1,w132,w3,w12],[w4,w2,w0,w1,w289,w3],[w4,w2,w0,w1,w717],[w4,w2,w0,w707,w3],[w4,w2,w60,w186,w1,w3],[w4,w2,w60,w6,w1,w3],[w4,w2,w640,w1,w3],[w4,w2,w164,w1,w3],[w4,w2,w641,w1,w3],[w4,w2,w38,w278,w1,w3],[w4,w2,w38,w6,w1,w3],[w4,w2,w38,w1,w3,w24],[w4,w2,w38,w1,w3,w375],[w4,w2,w70,w6,w1,w3],[w4,w2,w642,w1,w3],[w4,w2,w26,w274,w1,w3],[w4,w2,w26,w221,w1,w3],[w4,w2,w26,w6,w1,w3],[w4,w2,w26,w1,w3,w12],[w4,w2,w26,w1,w3,w24],[w4,w2,w144,w1,w3],[w4,w2,w144,w1,w3,w12],[w4,w2,w651,w1,w3],[w4,w2,w652,w1,w3],[w4,w2,w65,w6,w1,w3],[w4,w2,w65,w1,w3,w24],[w4,w2,w65,w1,w3,w293],[w4,w2,w362,w30,w1,w3],[w4,w2,w79,w8,w1,w3],[w4,w2,w166,w6,w1,w3],[w4,w2,w166,w1,w3],[w4,w2,w8,w86,w1,w3],[w4,w2,w8,w6,w1,w3],[w4,w2,w8,w6,w3],[w4,w2,w8,w1,w3,w12],[w4,w2,w8,w1,w3,w81],[w4,w2,w8,w1,w3,w24],[w4,w2,w8,w1,w3,w54],[w4,w2,w80,w1,w3],[w4,w2,w30,w280,w1,w3],[w4,w2,w30,w6,w1,w3],[w4,w2,w30,w1,w3,w12],[w4,w2,w30,w1,w3,w24],[w4,w2,w167,w1,w3],[w4,w2,w167,w1,w3,w12],[w4,w2,w121,w1,w3],[w4,w2,w69,w1,w3],[w4,w85,w0,w6,w1,w3],[w4,w599,w0,w1,w3],[w4,w8,w1,w41,w3],[w556,w2,w0,w1,w3],[w332,w2,w0,w1,w3],[w94,w10,w2,w0,w1,w3],[w97,w2,w0,w6,w1,w3],[w97,w2,w0,w1,w3],[w10,w7,w2,w0,w1,w3],[w10,w19,w2,w0,w1,w3],[w10,w25,w2,w0,w1,w3],[w10,w2,w0,w6,w1,w3],[w10,w2,w0,w1,w72,w3],[w10,w2,w0,w1,w41,w3],[w10,w2,w0,w1,w3],[w180,w2,w0,w1,w11,w3],[w7,w2,w29,w0,w6,w3],[w7,w2,w0,w6,w11,w3],[w7,w2,w0,w1,w11,w3],[w73,w2,w0,w1,w3,w12],[w181,w2,w0,w6,w1,w11,w3],[w181,w2,w0,w1,w11,w3],[w45,w2,w0,w1,w3,w12],[w45,w29,w0,w1,w3],[w45,w0,w1,w3,w12],[w25,w2,w0,w6,w1,w11,w3],[w25,w2,w0,w1,w11,w3],[w25,w29,w0,w1,w3],[w2,w85,w0,w1,w40,w3],[w2,w353,w0,w6,w1,w3],[w2,w353,w0,w1,w3],[w2,w29,w0,w6,w1,w3],[w2,w29,w0,w6,w3],[w2,w29,w0,w1,w3],[w2,w29,w8,w1,w3],[w2,w0,w6,w1,w11,w18,w3],[w2,w0,w6,w1,w11,w41,w3],[w2,w0,w6,w1,w11,w3],[w2,w0,w6,w1,w11,w92],[w2,w0,w95,w40,w3],[w2,w0,w51,w1,w11,w3],[w2,w0,w51,w1,w40,w3],[w2,w0,w13,w1,w130,w3],[w2,w0,w13,w130,w3],[w2,w0,w1,w44,w99,w3],[w2,w0,w1,w367,w3,w12],[w2,w0,w1,w77,w3,w12],[w2,w0,w1,w709,w3,w12],[w2,w0,w1,w129,w3,w12],[w2,w0,w1,w169,w3,w12],[w2,w0,w1,w11,w18,w3],[w2,w0,w1,w11,w41,w3],[w2,w0,w1,w11,w3],[w2,w0,w1,w130,w3],[w2,w0,w1,w99,w3],[w2,w60,w1,w40,w3],[w85,w0,w1,w40,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelN true s14_T 6 s14_d_6_3 := levelStep_fast (nl := 825) (nx := s14_x_5) (decHints s14_P 3568 [0x91994e19212b74df,0x421323432451e11d,0x151e149491991e12,0xdf21020c74df0291,0xf90e141100192d74,0xdf247b1df152e124,0x4df218d3df3bf5b3,0xdf448b1df67f2e7,0xf990df1e1990df99,0xc3df87f151e1990d,0x4df01bd3df8f1df2,0xe1511001921020f7,0xe070051e160f0e90,0x1007a78a756e0472,0x1e2320373055133,0x1257278a727606,0x711730703730521,0x15711778a753e101,0x71e4144115151001,0xdf1a1a11e579d0e4,0x57aa755155171cd3,0x102130203730113e,0x1001157178a70e10,0x2307672b794df51,0x276060320e3200e3,0x4252100133727887,0x6050e24223203430,0x235aa2a8a821b60,0xd894df521001350e,0x70373015106761e,0x78a753e101071173,0xdf15151001157117,0x714b64661b82f384,0x14b66a6ab3df0e61,0x2f484df1153e3df1,0x60e16010164111b9,0x513e3df16bf4b11a,0x744f0e471e416611,0x51551616161611e5,0x413030113e57aa75,0x515a1a8a851e1010,0x700e305110011010,0x61b67606032d72e3,0x1001337887788755,0x768682e32d9e31e5,0xe05e578873e561b6,0x31319898915e0341,0x30203584df30e011,0x89891e10100e1922,0x222b21e101010e9,0xdf890df3203f5f3,0xf8890df230302289,0x10202890df8890d,0xe43dfa84df30010,0x10093e03984df2e,0x4003e10e9898913e,0x40f43df030e01150,0xf0021e010e3df050,0x31dff43df1e0a84d,0x1199131df2002001,0xe03b84df0e021e0,0xb0df21e0200db0df,0x313db0df8db0df8d,0xe03c84df3e031e01,0xdc2e0b3f11e0dc1,0xdf1dc8dc8dc1dc0e,0x1e017d3df1e151e3,0x11e3df5ec2df5604,0x2423020430212400,0x94989891e1010112,0xdf42e14110410101,0x14430fd0430416c0,0xdf86c0df14110101,0x10105416c0df86c0,0x141d2df600100141,0x1df143e040e040e0,0x41e01e14431df443,0xdf143e041e042e0,0x41ff0df8ff0df8ff,0x84df30291e013135,0x2e192e84df3203d,0xdf3e101019898101,0x4df32030af3022b0,0x810102e12b0df209,0x101012b0df82b0df,0x6100314613232100,0x21023211013e3df6,0xe10102e19223030,0x2301e101010e9898,0xe1622113e3df602,0x30123e164b66100,0xdf1989810102e193,0x1e19d3df10109d3,0xfbb0df2230302210,0xdf860600e21bbb0d,0x10303bb0df8bb0,0x6163e16303021301,0x100110105614b668,0x302b2b200156130,0x86bb3df1e6764b63,0x100160303634b66,0x61e01002360c3df3,0x15614b6686060100,0xe11e4de1de31e01e,0x41e1ce036e033e01,0x43df7e05b001e11e,0xa0a0e0a00994df48,0xe3df0ea8b00a008b,0x2042a55a002df228,0xdf050e240e202044,0xa20ea821ba9f09e3,0xe150bfe0252e255a,0x21e11e25e1511e51,0xde31e11e900fe11e,0x19098e01e11e4de1,0x924df11003d2df00,0xc8fababbe3df1e19,0x2020b94dfa94df20,0xe910e980e101021,0xab0ab4e01ab2e1ab,0xe3dfab1832df9ab9,0x9924df8080e02e1c,0xb9ab2e9213df0ab0,0xdb2543df2991919a,0x2020f94dfd94df20,0x53df0e2e94df0e,0x5b21b762df0fe3df,0xfc0f232df2db5bab,0x10afe02ab2e2abc0,0x290e2ab21e11e91e,0x1ab19bf3dfab0e29,0xab92e2c93df252df,0x3df8b1abaaab2112,0x19190e1ab2ab29bf,0xa0df1e14d2df191e,0x2e1e50df12f3df9d,0xa4df22dbfaa3f3df,0x3e10e211e21a4df0,0x2b21a2e1a0e911e9,0x12d93dfa2a2e2ab2,0x2df9a9a1c803df1a,0x1ab2a0e21210e253,0xfa1632df9a9a1a2e,0x1e21e11e28e14f3d,0x282821e11e900fe1,0xdf1812e93df8282e,0x12432df889a1c903,0x1e41e140dfe02212,0x1e41e10afe01e141,0x3a4df2a4df201e1,0x3df5b0e101021202,0x2e17b5cf149f5baf,0x87b5b7b07b4e017b,0x2e18f3df7b1c22df,0xb96f07b0aa8080e0,0xdf7b5b7b0e5b75f5,0x3b7b05b5b17b19f3,0xcf3df3b03b09a4df,0x3b0e10102c3b103b,0xf3b0e1722dfaa3b1,0xdf0d32df3b3b380d,0x3b03bff3df3b0604,0x7d2df1e3b334df90,0xf3b71173b3b6d2df,0x3df3b3b004df3b90,0xdf7104df0de1dfef,0x34df7107170704a4,0x73b3d0df70e10104,0x1e10afe0172e1771,0x1e119f3b380df3b,0xdf3b03b2e0d63df0,0x9cf5e0153df00860,0x8d2df008bc80df,0x3cfff3df702df56f,0xfd14df504df7117,0xb1ee1df704df68f3,0x706a4df7714df08,0x10a34df71071177,0xf11b4f11634df1e1,0x11773b814df79d2d,0x1b863df1e172e177,0xf1b704df1b17cf1b,0xb5a4df804df7743d,0x1bb04df1b7cb1df1,0x4df1fb1fb1b43df,0xdf17cd1df1534df9,0xdf7c2df1d04dfcb3,0xf7fd1dfa04df7ad2,0x129f14fe04dfef3d,0x1e02b00e63df000e,0xf008b253df0253df,0x3dfc03df3e0dd2d,0xf622df3bd14df3bb,0x4df114df7f4fb04d,0x1e015e0125f17101,0xb6bed2df3e0ed2df,0x4df190f9c60df0e3,0x1214df314df0e1c0,0xf0fd2df1e015e02e,0x9b50df0e3b6bfd2d,0x14df11d04df522df,0x963df002e1214df4,0x53df0d14df0f32df,0x3dfbc1dfb34dfaa3,0xdf04c3df00e2dfdb,0xdf6b113df6b0b50,0x3b004df3b802dfc6,0x8fe04df65f90f65f,0xf171514df614df74,0x100805fe03b3b158,0xb7b3b1e11e2df5e0,0x2e01e1e14df1e8f3,0xdf5e07b007b3b03b,0x24df7b7bb02dfcf3,0xdf7b07baa7b7b113,0x17b097f0ba4dfaa4,0x10d34dfc34df107b,0x35f3b624df3b0e10,0xb0e01a2e1aa02df1,0xaa3b1e0a0a1e02b7,0x1a6e01a1424df0cf,0x1cfaa3ba3ba0a1e0,0x10cfe02e1524dfa1,0xe01e1f02dfaa3b1e,0x883b1e08081e0880,0x7fe0181724dffbf,0xb1e12e2df5e01009,0xe1824df1012dfaa3,0xdfcbfa24df683df5,0xb24dff83df1e1943,0xeec00fe1c43dfcd,0x20204420421e178f,0x51b21b60601e240e,0xde3252e255aa21ea,0x8b08b01e11e4de1,0x18b08b0100100101,0xf32fb34df334df5e,0xdf2e1634df10e039,0x51e150bfe01e1934,0x1e4de1de31e1511e,0x4331e8066032b1e1,0xc7f344df32b33404,0x6774302437374488,0xf78221df74bf762b,0x8de3774741e7221d,0x7887646462b67686,0x723df303047471e4,0x4dfd03df00823df0,0xe54dfd6f1e02b34,0xe02b0d9f04060880,0x2bd44dfd6f2bd6f0,0x1df444df3523df30,0xc0dfdc0df806604c,0xc0df66d9f440668d,0x3043f054dfdc0dfd,0xf54dfb21df4e0404,0x21df602b02b08800,0x224343400402b00b,0x8d7fd44df6060440,0xb440ecc0df8cc0df,0x4df2b544df2b1e42,0x662b2ba01df30374,0x42b6062b0582df2b,0xa01df82b8a01df2b,0x44554df2b454df66,0x2b02b6363944df0,0x6754df004b6680e6,0x6060e07e3033064,0x2b75e41e86060606,0x88774a4df551df77,0xdf7223df123df0e7,0xdf111b0e172be33,0xdf660df11474df67,0x1144117114711670,0x1711b1c33dfd33df,0x17670df775f2df0e,0x5a4df1f0df7f2f71,0xf7740e7440e741e7,0x92df064df0e7264d,0x1f0df6f2df164df0,0x1f0df77222b71b77,0x70e31e788776a4df,0x3df747f13dfe13df,0x2b192df2b7222be3,0x2b71b772b7f2df,0x923df0e0423df003,0xe0af2df002823df,0xe001df2be03df,0x4df720af7eb7a4df,0x2b664dfb13df47c7,0xa4df82b8330064df,0x8424432b72271e88,0xe083442b0e32b2b8,0x20808030e040023,0x3df30030040402b,0x300402fe0334483f,0x1411e41e10e036e0,0xb020880a64df801e,0x8c13df3033040402,0x42424482e31e4822,0xdf7ebaa4df0e03e3,0xe64df7f74df72494,0x1df2b8440164df2b,0x227882b2bba4df92,0xe2b921df42b43347,0xe0400fe0442b2e40,0xf0e01e1411e41e19,0xe020020205b0af0d,0xe0200af0df404020,0x300e1010240e0321,0x78251df771302037,0x1e10afe0172e1771,0x3043e101022e11e4,0x670df77117307037,0x441e172e17711778,0x1660df1670df1441,0x473e4144171374df,0xf670df71e47a7f0e,0x1fe00e11e47660d,0x1e1411e41e19e04,0xe19e0203df5e019e,0xdf14cf3b574df3b1,0xf72b94f0e71e1474,0x694df7f2f08f07f2,0xe7eb78eb7f2f772b,0xc70e274274220220,0x1df022bbf270e271,0x22022020205b006,0x75e20e01e45e2404,0x7887e7f772b794df,0x7420e32247323378,0xf37337278337272b,0x2b894df772320207,0xf71e47c4f484df77,0x70df690df778690d,0x4747474747041e7c,0x90df690dfc70df47,0x7c4f384df7c70df6,0x47c70df690df79e4,0xdf3e47447444f6e,0x82df364df260df26,0x60df260df0040406,0xc1c260df8260df82,0xa84df2e00e24241,0x433420083822b32e,0xcbcbcf2df41e0332,0x3886e02233cb4cb4,0x2002b22e00b20e38,0x320300b332433838,0xb2b2032020202b1c,0x4df2d74df001c1c2,0x2294df2e84df218,0x264df4b0df4b0df0,0x7292df664df781f7,0xb0df8403dfe64df7,0x724284df74b0df84,0x4494df3230af81f2,0x228270e22b2b1c24,0x94df323194df221c,0xe41e372271e82424,0x271e31e41e372271,0xe372b2b71e81e327,0xe31e41e378873e43,0x2080801e34474473,0x38228404030302b0,0xe03324241e31e41e,0x20020205b0994df0,0xe2404022002864df,0x1e242e2420e01e45,0x20020205b0af0df0,0x45e2404022002f9f,0x5e2420e01e]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := ((s14_d_6_0 ++ s14_d_6_1) ++ (s14_d_6_2 ++ s14_d_6_3))
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append (LevelN_append s14_l_6_0 s14_l_6_1) (LevelN_append s14_l_6_2 s14_l_6_3))
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 928 = s14_d_6.length := by decide +kernel
def s14_d_7_0:=[[w377,w4,w2,w0,w1,w3],[w190,w9,w4,w2,w0,w1,w3],[w190,w4,w2,w0,w1,w3],[w378,w4,w2,w0,w1,w3],[w294,w4,w2,w0,w1,w3],[w93,w9,w4,w2,w0,w1,w3],[w93,w5,w4,w2,w0,w1,w3],[w93,w43,w2,w0,w1,w3],[w93,w22,w2,w0,w1,w3],[w93,w4,w2,w0,w6,w1,w3],[w93,w2,w0,w1,w40,w3],[w379,w4,w2,w0,w1,w3],[w96,w5,w4,w2,w0,w1],[w96,w5,w4,w2,w0,w1,w3],[w96,w5,w4,w0,w1,w3],[w96,w4,w25,w0,w1,w3],[w96,w4,w2,w0,w6,w1,w3],[w96,w4,w2,w0,w1,w24],[w295,w4,w2,w0,w1,w3],[w32,w39,w4,w2,w0,w1,w3],[w32,w17,w4,w2,w0,w1,w3],[w32,w23,w4,w2,w0,w1],[w32,w23,w4,w2,w0,w1,w3],[w32,w23,w4,w2,w0,w3],[w32,w31,w4,w2,w0,w1,w3],[w32,w9,w4,w2,w0,w1,w3],[w32,w5,w4,w2,w0,w1,w3],[w32,w28,w4,w2,w0,w1,w3],[w32,w53,w4,w2,w0,w1,w3],[w32,w4,w7,w2,w0,w1,w3],[w32,w4,w25,w2,w0,w1,w3],[w32,w4,w213,w2,w0,w1,w3],[w32,w4,w2,w101,w0,w1,w3],[w32,w4,w2,w0,w6,w1,w3],[w32,w4,w2,w0,w6,w3],[w32,w4,w2,w0,w1,w41,w3],[w32,w4,w2,w0,w1,w92],[w381,w4,w2,w0,w1,w3],[w191,w4,w2,w0,w1,w41,w3],[w191,w4,w2,w0,w1,w3],[w147,w5,w4,w2,w0,w1,w3],[w147,w4,w2,w0,w1,w3],[w386,w4,w2,w0,w1,w3],[w387,w4,w2,w0,w1,w3],[w39,w5,w4,w2,w0,w1,w3],[w39,w48,w2,w0,w1,w3],[w39,w4,w2,w0,w6,w1,w3],[w39,w4,w2,w0,w1,w3,w24],[w39,w2,w34,w0,w1,w3],[w39,w2,w0,w1,w3,w12],[w21,w4,w2,w0,w6,w1,w3],[w21,w2,w0,w6,w1,w3],[w21,w2,w0,w1,w3],[w392,w4,w2,w0,w1,w3],[w17,w23,w4,w2,w0,w3],[w17,w9,w4,w2,w0,w3],[w17,w9,w4,w0,w1,w3],[w17,w5,w4,w2,w0,w1,w3],[w17,w22,w4,w2,w0,w1,w3],[w17,w4,w7,w0,w1,w3],[w17,w4,w2,w0,w6,w1,w3],[w17,w4,w2,w0,w6,w3],[w17,w4,w2,w0,w1,w44,w3],[w17,w4,w2,w0,w1,w3,w229],[w17,w4,w2,w0,w1,w3,w12],[w17,w4,w2,w0,w1,w3,w24],[w17,w4,w2,w0,w41,w3],[w74,w4,w2,w0,w6,w1,w3],[w74,w4,w2,w0,w1,w3],[w231,w4,w2,w0,w1,w3],[w23,w5,w4,w2,w0,w1,w3],[w23,w48,w4,w2,w0,w3],[w23,w22,w4,w2,w0,w1,w3],[w23,w4,w7,w2,w0,w3],[w23,w4,w2,w34,w0,w1,w3],[w23,w4,w2,w0,w6,w1],[w23,w4,w2,w0,w6,w1,w3],[w23,w4,w2,w0,w1,w3,w12],[w23,w4,w2,w0,w1,w3,w24],[w23,w4,w2,w0,w40,w3],[w23,w4,w2,w0,w3,w92],[w23,w4,w2,w26,w1,w3],[w122,w4,w2,w0,w1,w3],[w122,w4,w2,w0,w1,w3,w12],[w115,w4,w2,w0,w1,w3],[w115,w4,w2,w0,w1,w3,w24],[w115,w4,w2,w0,w3],[w115,w4,w2,w0,w3,w24],[w305,w9,w4,w2,w0,w1,w3],[w305,w4,w2,w0,w1,w3],[w135,w5,w4,w2,w0,w1,w3],[w135,w4,w2,w0,w1,w3],[w436,w9,w4,w2,w0,w1,w3],[w237,w5,w4,w2,w0,w1,w3],[w31,w9,w4,w2,w0,w1,w3],[w31,w9,w4,w0,w1,w3],[w31,w5,w4,w2,w0,w1,w3],[w31,w43,w2,w0,w1,w3],[w31,w4,w7,w0,w1,w3],[w31,w4,w2,w0,w6,w1,w3],[w31,w4,w2,w0,w1,w3,w24],[w31,w2,w0,w1,w40,w3],[w27,w7,w2,w0,w1,w3],[w27,w2,w0,w1,w3],[w20,w9,w4,w2,w0,w1,w3],[w20,w5,w4,w2,w0,w1,w3],[w20,w4,w2,w0,w6,w1,w3],[w20,w4,w2,w0,w1,w3],[w9,w5,w4,w2,w0,w1,w3],[w9,w5,w4,w0,w1,w3],[w9,w48,w4,w2,w0,w1,w3],[w9,w22,w4,w2,w0,w1,w3],[w9,w28,w4,w0,w1,w3],[w9,w53,w4,w2,w0,w1,w3],[w9,w104,w4,w2,w0,w1,w3],[w9,w4,w7,w2,w0,w3],[w9,w4,w25,w0,w1,w3],[w9,w4,w2,w34,w0,w1,w3],[w9,w4,w2,w0,w6,w1,w3],[w9,w4,w2,w0,w1,w3,w12],[w9,w4,w2,w0,w1,w3,w24],[w9,w4,w0,w1,w41,w3],[w174,w4,w2,w0,w1,w3],[w137,w4,w2,w0,w1,w3],[w137,w4,w0,w1,w40,w3],[w137,w4,w0,w1,w3],[w5,w43,w4,w2,w0,w1,w3],[w5,w43,w4,w0,w1,w3],[w5,w48,w4,w2,w0,w1,w3],[w5,w22,w4,w2,w0,w1,w3],[w5,w28,w4,w2,w0,w1,w3],[w5,w14,w4,w2,w0,w1,w3],[w5,w14,w2,w0,w1,w3],[w5,w53,w4,w2,w0,w1,w3],[w5,w104,w4,w2,w0,w1,w3],[w5,w4,w10,w2,w0,w1,w3],[w5,w4,w7,w2,w0,w1,w3],[w5,w4,w7,w0,w1,w3],[w5,w4,w19,w2,w0,w1,w3],[w5,w4,w25,w2,w0,w1],[w5,w4,w25,w2,w0,w1,w3],[w5,w4,w2,w34,w0,w1,w3],[w5,w4,w2,w0,w6,w1,w3],[w5,w4,w2,w0,w1,w72,w3],[w5,w4,w2,w0,w1,w40,w3],[w5,w4,w2,w0,w1,w41,w3],[w5,w4,w2,w0,w1,w3,w12],[w5,w4,w2,w0,w1,w3,w24],[w5,w4,w2,w0,w1,w3,w92],[w5,w4,w34,w0,w1,w3],[w5,w4,w0,w1,w3,w24],[w5,w10,w2,w0,w1,w3],[w42,w4,w2,w0,w1,w3],[w42,w4,w2,w0,w1,w3,w12],[w151,w4,w2,w0,w1,w3],[w151,w4,w0,w1,w3],[w151,w4,w0,w1,w3,w92],[w37,w4,w7,w2,w0,w1,w3],[w37,w4,w2,w0,w1,w3],[w243,w4,w2,w0,w1,w3],[w477,w4,w2,w0,w1,w3],[w43,w4,w25,w0,w1,w3],[w43,w4,w2,w0,w6,w1,w3],[w43,w2,w34,w0,w1,w3],[w43,w2,w0,w1,w3,w12],[w478,w4,w2,w0,w1,w3],[w154,w4,w2,w0,w1,w3],[w156,w4,w2,w0,w6,w1,w3],[w156,w4,w2,w0,w1,w3],[w48,w4,w7,w2,w0,w1,w3],[w48,w4,w25,w2,w0,w1,w3],[w48,w4,w2,w0,w6,w1,w3],[w48,w4,w2,w0,w6,w3],[w48,w2,w0,w1,w40,w3],[w493,w4,w2,w0,w1,w3],[w497,w4,w2,w0,w1,w3],[w22,w123,w4,w2,w0,w1,w3],[w22,w56,w4,w2,w0,w1,w3],[w22,w4,w7,w2,w0,w1,w3],[w22,w4,w25,w2,w0,w1,w3],[w22,w4,w2,w50,w0,w1,w3],[w22,w4,w2,w0,w6,w1,w3],[w22,w4,w2,w0,w1,w129,w3],[w22,w4,w2,w0,w1,w41,w3],[w22,w2,w0,w1,w3,w12],[w203,w4,w2,w0,w1,w3],[w499,w4,w2,w0,w1,w3],[w109,w4,w2,w0,w1,w3],[w138,w4,w2,w0,w1,w3],[w52,w4,w2,w0,w1,w3],[w28,w4,w7,w0,w1,w3],[w28,w4,w2,w0,w6,w1,w3],[w28,w4,w2,w0,w1,w3,w24],[w28,w2,w34,w0,w1,w3],[w28,w2,w0,w1,w3,w12],[w14,w2,w0,w1,w3],[w123,w4,w2,w0,w1,w3],[w140,w4,w2,w0,w1,w3],[w249,w4,w2,w0,w6,w1,w3],[w53,w4,w2,w0,w6,w1,w3],[w53,w4,w2,w0,w1,w3,w24],[w53,w2,w0,w1,w40,w3],[w56,w4,w2,w0,w1,w3],[w104,w4,w2,w0,w6,w1,w3],[w104,w2,w0,w1,w3,w12],[w4,w557,w2,w0,w1,w3],[w4,w141,w2,w0,w1,w3],[w4,w558,w2,w0,w1,w3],[w4,w559,w2,w0,w1,w3],[w4,w560,w2,w0,w1,w3],[w4,w125,w2,w0,w1,w3],[w4,w575,w2,w0,w1,w3],[w4,w576,w2,w0,w1,w3],[w4,w10,w2,w0,w1,w3],[w4,w180,w2,w0,w6,w1,w3],[w4,w180,w2,w0,w1,w3],[w4,w7,w25,w0,w1,w3],[w4,w7,w2,w0,w6,w1,w3],[w4,w7,w2,w0,w6,w3],[w4,w7,w2,w0,w1,w3,w12],[w4,w7,w2,w0,w1,w3,w81],[w4,w7,w2,w0,w1,w3,w24],[w4,w7,w2,w0,w41,w3],[w4,w7,w2,w8,w1,w3],[w4,w7,w0,w1,w41,w3],[w4,w259,w2,w0,w1,w3],[w4,w19,w2,w0,w1,w3],[w4,w73,w2,w0,w1,w3],[w4,w45,w2,w0,w1,w3],[w4,w45,w0,w1,w40,w3],[w4,w45,w0,w1,w3],[w4,w25,w2,w0,w6,w1,w3],[w4,w25,w2,w0,w1,w3,w12],[w4,w25,w2,w0,w1,w3,w24],[w4,w25,w2,w0,w1,w24],[w4,w25,w2,w30,w1,w3],[w4,w25,w34,w0,w1,w3],[w4,w25,w0,w1,w3,w24],[w4,w213,w2,w0,w1,w3],[w4,w214,w2,w0,w1,w3],[w4,w214,w0,w1,w3],[w4,w182,w2,w0,w1,w3],[w4,w182,w2,w0,w1,w3,w12],[w4,w89,w2,w0,w1,w3],[w4,w89,w0,w1,w3],[w4,w89,w0,w1,w3,w92],[w4,w2,w85,w0,w1,w3],[w4,w2,w101,w0,w1,w3],[w4,w2,w261,w0,w1,w3],[w4,w2,w110,w0,w1,w3],[w4,w2,w160,w0,w1,w3],[w4,w2,w120,w0,w1,w3],[w4,w2,w624,w0,w1,w3],[w4,w2,w98,w0,w1,w3],[w4,w2,w50,w0,w1,w3],[w4,w2,w76,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 928) (nx := s14_x_6) (decHints s14_P 13107 [0x80e090e0a34df8e0,0xe51e10afe0500100,0x5a2df05c161e1511,0x16964b69b2df1606,0x6160e1616111b2df,0x350562e164e160e1,0x5a0e5144df550535,0x1e1f5f384df5580e,0x1611e571171e4166,0x2e57117551552e16,0x10e080e086e0151,0x51e150bfe050010e,0x3d34df301e31e11e,0x4df3380e380e300e,0x1e82e3cd9e323308,0x523e572271e57227,0xe0d5f61e0111e052,0xe0df0010e08b2df2,0x11009c9007b2df2,0x404d05af00b2df20,0x2e0df2e0df8021e0,0x20020051f55fc008,0x2df05d0e0206d1e0,0xe0d9f2e0d63df7d,0xa00333dfa00b13df,0x23df00233df1006b,0x51e0404050623df5,0x43e041f22fc8aa80,0xf6e0505d00a51e04,0x83df711df4e0c83d,0xae045e026e039e0b,0xb2422e4711df2284,0xb000b000b3df40b0,0xe0b0ea3dfa0b0b00,0x34000e30b200b200,0xa1e0423223434300,0x5a22850506d02080,0xdfe34df210e2522e,0xdfa22534df122ad4,0xdf264df2bb9220b4,0xdf221174df122184,0x2302044304252164,0x21bfc061f052e242,0x52e255aa2a8a851b,0x20215df6f4df2002,0x115df611df22020,0x105df0e200e200e2,0x2080611df00e30e2,0x402200322f20020,0x2420e01e42332e24,0xdd4df2e0232342e,0x1e01b4dfa4e00b2e,0x150bfe05001009b8,0xd2df001e1511e51e,0x51e07dee0f63df8,0x1e102fe01e1a64b6,0xa4e0073df9d2df0,0x51e04040501010a,0x1010a0a8e01e11ea,0xdf551e1a55a551e0,0x50050400273dfad2,0xe5343df10150550a,0x114f1ea32f00e400,0x5040104041e030f1,0xb6e01512e5a11a50,0xafe050015e0a000,0xe12142e11e51e15,0x11784df564df191a,0x20f00e4051150e15,0x1ea53e1010544140,0xb5ee0152e15a5a1,0xe1511e51e1508fe0,0xe080e0a5e00bae01,0x9e0300a74df0e010,0xd2e5a8a8506fe04,0xcd37300260f141e5,0xe121e14849401100,0x14150e1a911a2f93,0xe1490e1241211241,0x1100220c8f124f0,0xe12120e17c11d1e9,0x19891df150e19190,0x18af1e11d9142f2e,0x195951e11e2032df,0xf15de11e204fe12d,0x1595951e11e2132d,0xa91117f93e12121e,0x1195e12e211250e1,0xdf550e12d5195599,0x11255452232df012,0x2121e10e5a551155,0x4152d5a9171f92e1,0x5191a15252424212,0x25b52df240022e51,0x60e023a1f340e025,0x21e124848a0df406,0x2522112928a0df24,0xa0df8a0df0e12214,0x7001e15152114228,0xdf170076a2df05c1,0x797c41df710119b2,0x70e17170e17120e1,0x142f2e1721e150e1,0x5650505403e1772f,0xe4211d0f5a5a500e,0x179aa95582f234f1,0x72fe6faa45441171,0xf1400151155a5151,0x100330e015158d3d,0x121e14844e0df401,0xe1a911baf4e0df1e,0x40e12391df411553,0x20e140e14e0df242,0xe023359e3df2700,0xd3df0e0231e3df37,0x2e12787811df707e,0x1e292811df21292f,0x722112291df42255,0x1070f3df0211772,0x70e01515c14df170,0x911df70011d04df1,0x2f124140e1fb1797,0x1caf911df1e12116,0xf6f9af11551e1a91,0x5400e1771e6f2e1,0x505151001f34df15,0xe154141241e15a5a,0xe1a52e1a91154fa1,0x1505400e15a51151,0xa5a55151001144df,0xe141240e1334df15,0x150e1a5152e191a1,0xe11e51545450e15,0x24411044df5a5a50,0x79aa95577aa55424,0x125425110e511711,0x420e195a515044df,0x7f17447740f7247,0x7aa779a771ded771,0xf5e54552d51551e1,0xe50bbb2e5a55334d,0xea1e578d0e475e40,0x7aa71e5752f44f71,0xe90110022052d2e5,0x15a4df1a91df1ed1,0x191194e192112121,0x11e2151aaf0e1ed1,0x1e10b1511511e51e,0x1021e3020ffe11e2,0x5a0e50155244df50,0xbb55010b1515580e,0x23132323232310e3,0x51153e181a133233,0x5115113e5859118,0x4f10111e90110022,0x90e2112111a4df16,0x164f1e10e91196e1,0x4df501023535023e,0x5580e5a0e5015514,0x2421241e1bb500e1,0x191a152250e21124,0x2e5911927f51552e,0xdf4105c60e15115a,0x3df11303df011a43,0x6ba11433df4b11d3,0xf62e23dff23df0e1,0x61622667a1df5a1d,0x116a1df161e1964b,0xe160e137f0e1616,0xb01131ed4df3110,0x19b81e12b4df94e1,0x1e11e21e11a4df2e,0xe11e901fe19111e2,0xe080e0424df3e01,0x35e040e050e01008,0x1411e41e1ce036e0,0xe3bd4df13301e31e,0x3b4df81e3624df01,0x25e34331339b81e3,0xe01e11e4de1326e3,0xf61e0673dfbd2df1,0xf0e0c33df2e0ac2d,0x533df070df00713d,0x33df500106ba00,0xeaf0c23dfd23df0,0xdf070df8041e067f,0xf0057f1e01e18070,0x70df074f11e0070d,0x11070df100401000,0xe3110112e01b3df2,0x9322301311010100,0x10102cd32230e02,0x944893e101011011,0x9115b4df93e122e1,0x964df151411441bb,0x1302077f9d302911,0x8980e1010284f121,0xd0df5e0142e14919,0x550010aa006b4dfe,0x1e0551e0a94df400,0xe0411e0400b94df4,0xed0df14044e0fd40,0x2e1b2f41ed0df448,0x57f02fe0301fe0,0xe0fd0015e0fd0df,0xfd0df448fd0df2e1,0xb0de4df0e00b01e1,0xb0b00e30b0b00b0,0x5df0b0b805df0b0,0x402b02080d60df09,0xafda1df0fd3074f0,0xd60df1c2d60df28f,0xdf83d60df38cb448,0xb1dfc2f24284fd60,0x44df1220e02cd332,0xb9228b4dfdb22123,0x164df2214122342b,0x1df24bf2964df251,0xf03f2020db2db24c,0x281f0e25c1df72f7,0xb7f2c4f26c1df0e,0x5bdb5b21ba7f0e2f,0x2c7f2242e24db2db,0x3fdbdb28bfdb2b4f,0x22e05dfff4dff7f0,0xf2f2c4f2d7f2281f,0xd2f7bfe7f071edb,0xdf797f2250f71bf7,0xb5b73bf20f5bfbc1,0xdb72db27db75b0ed,0xd76bf2e240f8d72e,0xb0b00b0b2e0228,0xdb00b00b00b200b2,0x9d1df02bf0205b0,0xb5bdbdb2db25ba4f,0x9ce0240f2dbdb5bd,0x1009b81e09b4df,0x15e0900fe0e84df,0xe1a0f5e12e92e11e,0x1df9e153e195e123,0x7c3e18f1df94e19f,0x1e94e19115e21e1,0xe10102fe0773df10,0xe01e113f11ca0df1,0x90e018f2e0ca0dfd,0xdf0e1ca0df9ca0df,0x1e101020e010873,0x1e10110db2df1011,0x11020201e10e019,0xf1e12e92e1202021,0xe0783dfed2df0142,0x5010a0090df06b3,0x1e068f028f0a23df,0x9090df090df9091f,0x90df1e02e113f16,0x90df10091f011e0,0xb3df893df1e01d4f,0x80270df4e0331e02,0x3df6a3df00450020,0xdf270df92e070f5a,0x270df0021129270,0x221e0270df0070f0,0xe00b6e02e4f270df,0x903fe0214df2e013,0x2e92e11e013e0bbf,0x9190e12122e180f1,0x150e15a4dfc64df1,0x2078fcbf20764df,0x80f0e10101921122,0x1d2e11d9112e90e1,0x91fb80f1241421e1,0xdf6f1df33f97c17c,0x138f515ee1df1774,0xdbfabf2927c2121b,0x1e4f2f4f223f97f2,0xdfde1df197c17c7c,0xf148f113f9bf17f1,0x97c97c7c97c7c9d4,0x90214df3e00e17c,0xe00af0e050af0109,0x1e093e0002df35f2,0xe17c38f14e913e01,0x109096e01e138f2,0xe0e84df0af00af3e,0x1df4e913e011e093,0x2e17cee1df2e1ee,0x980df1e030e00b1e,0xf094df0055002080,0x94df1e0331e0294d,0x70f1e0200394df4,0x21e021e0980df70f,0x80df9980df9980df,0x212143f05f22f4f9,0x5010a0a80df6e01,0x594df694df0194df,0x18f11e0a80df1e0,0x9a80df191f091f0e,0x1148fa80df9a80df,0xb1ce02e115f25f,0x92e11e012e0904fe,0xf0e12142e158f12e,0x18a4dfd64df191f3,0x764df15117c0e151,0xf0a02dfb8f802df0,0x101f3fa8f198f0d2,0x702df11202df7110,0xf3f3bf3f3b88f0e1,0xe0152f2e152ff3f1,0x10e010e080e0f3fb,0xfe0e84df0e050e0,0xe1ebf2e015e0f3f0,0xe1f3f3bf3f3bf3f2,0xe030080e0901fe01,0x10efe0a84df0e050,0xdf5e1d8f1944892e,0x5c61001183dfdd2,0xdf011d33df110014,0x1633df190df11213,0x412df2d0f0e16ba1,0xf91522112df490f4,0xcf2e19190df190d,0x1190df41141109f1,0x90df0e150e1fbf0e,0xe10212010e250e11,0x211222e141e21222,0x15e21221252e241e,0x3312e414191d41df,0xe3203320010b0b2,0xdf22021a3df00b02,0x40e288229a3df8e0,0x948e0df4142cf125,0x1e2422e8f240e122,0xdf8e0df2253f225,0x50df00fe150e2476,0xf1411fb3e1a04dfe,0x292e50df2125e13c,0xfe50df3e153f2f8f,0xdf9fbf9e153e129,0x1100330e50df9e5,0xdf11001331331001,0x40e18811064df7e0,0xf4940e12124e1211,0x5542e155f1447e0d,0xbbde140e17e0df14,0xe10e265f3e24e10b,0x2d192e17997be122,0x11cb4df93e121211,0xe24cf39f22511bb9,0x52e911e97e12e211,0x33230b022d51e151,0xb4dfa2202644df00,0x184df5250e28822d,0x12f8f5252e242242,0xe2a5595aa21cf15,0x14022155212125,0x1aa11eb4dfa11011,0x425241784df5150e,0x50e1a559a15152e1,0x8e102e105e119f51,0x24223e14110b3e10,0xdf4e10e24221210e,0xe153e11e49be1a12,0x2e15e21e10b0e15e,0x2e11e52e163f8e12,0xb97e120e121e1519,0x11e21e1cb4df2e19,0x3e12e901fe12e22e,0x2e101011e30171f,0x39b81e1fb4df91e1,0x3131bb1010b0e10e,0xe132323313313232,0xb02151e19558901f,0x82202744df001e30,0x500b23388220c4df,0x323321e32084df32,0x622df3312722df1e,0x1323e3252833882,0x90e102e101013131,0x1e1bb10153e180e1,0x19ee12e22e1211e2,0x150e15cf1955992e,0xe1a1a1011001401,0x524114384df51505,0xa559a11a5154e142,0xe1551e175f511515,0x5cf1519192e12120,0x1df1425242421241,0x41a55949f1519194,0x75f55151a1a2e141,0x522e51e41661f5f5,0xe51151161614520e,0xe1a2e593e549f0,0x60e0964b6212110e,0x13310fa2df63b2df,0x2116160016160e10,0x80e322e361101011,0x40e350e30e080e3,0x310330303003003,0x6064010106060303,0x60e017171e471174,0x4b6e33df66453df4,0x3361e0223df116a6,0x2df6864b0e659f06,0x2df4b6460069f624,0x38e4df0e340606f3,0xe380e380e3754df3,0x3035e0a54df0e310,0x6060606030303030,0x1e03105e41e86060,0xa2df10904b0cb2df,0x101ea2df04b2df0c,0x1616001616011e0,0xdf0036060e010010,0xdf010a04b04008f2,0x6023df123df0f13,0x265b64b6061e08cf,0x3e06060061e073f2,0x904b2e0311e011,0x5b2df0ca2df10011,0x6011e01010da2df0,0x10e0100161600161,0x6060e010e060600,0x11032105d2df121,0x22100c2df1210202,0x323110ab2df20220,0x14a0df64a0df1610,0x10110202016160e0,0x4a0df4b211220202,0xf61e012124a0df4b,0x4b041e0361e0763d,0x3df500e13df010a0,0x60023df123df0013,0x864b6061e0452df0,0x6013e0f42df116,0xdf2e08b3df2e0606,0xdf6e019e046e01e0,0xe0df4481e18e01e0,0xe04df5e019e01e11,0xdf7e017e0acf1e0,0x121e023e0252dfc8,0xc80df10fc80df212,0x212189f2c80df10f,0x202092b60df24211,0xf72020c84df664df,0xf221274df122944d,0x1221354df252c44d,0x3020852df652df30,0xdfb60df21752df12,0x82289f21b6060b60,0x60df2b60df8b60df,0xa04b2e01420e124b,0xf4005500d44df010,0x4df61e0351e0454d,0x6d42df64e011e075,0x3f4b6686061e0600,0x330e0261619cf68,0xe101102209d0df2,0x9d0df1022042012,0x552df10011011011,0x481333e101011003,0x1752df10e09d0df4,0xfe0bf4df0e03132e,0xf5b1e0462dfe1f07,0xe0262df0e0100e1,0x2e1a5f6e013e0ccf,0xdf1e1f3be1f3be1f,0x100b00b2e01e1062,0x5b0e1f00b00b020,0x1f15bbcf0dcf0101,0xf5be1f5be1fe1f1e,0x516162f1162dfe1,0xdf0662c2df7a2df6,0x6964b6fb2df162a2,0x160e1616119a2df1,0x161e160e100f0e16,0x66c43df4600e162e,0x4b6843df66003df0,0x2df660e1413df6a6,0x62dfc62df66a3f27,0xc72df164b64b0e6d,0x64b6a9f611c5f761,0x14f16166ecf762df,0x9d3df2770e4df472,0x11975d0df7d64df7,0x7b1f70e1b14df770,0x2df71bf7a7f082df,0x202df7193f761757,0xdf74b5d0df79bf7,0x617672df0e10e75d,0xe4df3e72df172df0,0xb0f62dfe62df361,0xdf4b868a4df93f6,0xfc5f784b370df637,0x70df4b1661e1c14d,0xfb5f71174b370df3,0x100f16161fcffcc1,0xf4b71176161113f1,0x11717370df4b370d,0x106100e1551e15c6,0xe150e160016161,0xdf0663c2df8a2df6,0xf162e1964b6160a2,0x1061611661009a2d,0x16106110101d82df,0x4161156e9f6d2df1,0xdf1102f602f16146,0xf26115651166bd82,0xf882df6392dfc82d,0x4b64b61a2df2982d,0xf111c2df1292df16,0x2f4b0e1f82dfe82d,0x2df11a82df4b02f0,0xdf5d192dfb82df68,0xb02f4b02f114b782,0x31172f1092df02f4,0xe1010e314e00e13,0x21200e1717001717,0x2127270027271011,0x682df12101011010,0x79f61a93df133617,0x4f822033033185f,0xa3df55fcf00804f,0xf6a92df05afb92df,0x4f04f910692df6b0,0x792df0e1992df790,0x4f04f22003a2df7,0x2df20206d0b92df0,0x313100e1782df89,0x1e10e016a0df1e1,0x1011011011011021,0x6a0df20e92df101,0xe1220b9f20101022,0x560df6a0df560df1,0x11010e01e16a0df,0x1717011e01011e03,0xe0cb2df2e0171700,0x2df01090b41df010,0x10e010e0d92df06b,0x10e07171a82df0e0,0x7a0df8024e040610,0x3df55b5f0087a0df,0xa0df0020e011e0ee,0xdf0004f02010907,0xe020e04a2df007a,0x10100b012e0b82df,0x1e100f113e0df1e,0x3e0df3bd82df18fe,0x4e1040e103e0df3b,0x10151e10e01c50df,0xc50df0c50df00200,0x892df0aa2df01010,0x2f1e10110110110,0x101e11ec50df1e1,0xe03013011e011e03,0x13e016160016160,0xe0606061e01020e,0x70e1712606010e01,0x1010551e15c71171,0x2df021e150e17fb1,0x7172bf704c2df72b,0x92df5e10fb2df710,0x72e177179641df70,0xf8220b02b0e32b01,0x4df55c1f0085af5a,0x36331b3f582df644,0xb2b9f2b21544df13,0xfb92df04a2df00e2,0xaa2df2020b92df04,0xf6061ba2df0192df,0xaf95af9492df592d,0x616110610e017175,0xe15c61e150e16001,0xc92df06061e1551,0x902f61601018f101,0x2e11b2df614b66,0x11e21e10b4e195e1,0x11e95e11e21e122e,0x3131001e1eb2df5e,0x66f0e181001e11e0,0xe01150e15c10e011,0xf010010066f066f2,0x10106c2df08c2d,0x11e66f2e10101001,0x3001e3001e17c2df,0x3e1680df0e1810e,0x101150e1dc2df11e,0x3030303030302030,0x108110680df11030,0x2df11041100e100e,0x1e1680df4481e13d,0x424df3135e11e313,0x328e310e321e31e1,0x13131e482e3831e1,0x13323340e3431e14,0x1cc2df2e1680df18,0x1832323132323214,0x14d2df680df44891,0x403c3df0de2df14,0xe18b6fb6f8041e03,0x501010a0b6f4e01,0xb6f004040040e04,0xdf40040e0101001f,0xfd2df00e4004ee2,0x9f01fb6fb6f01f0b,0xf40441e00e2df11a,0x503df10140440b6,0x104b6f044045054,0x4b6f1101f4404404,0x622ae2df3361412e,0x2e2df0e34033422,0x78390df390df8442,0x4046464041100711,0xe455400a4390df,0x2df390df390df101,0x3360e4040682df3e,0xe344e00b0bce2df,0x570df8550b04e2df,0xf93df22fcf8570df,0xf046e33df6405500,0xf114a4570df4ff2d,0x50570df0e400203d,0xe2df570df570df50,0x5f401f5050782df5,0xc3df0fe2df04044e,0xe1896f96f8041e08,0x733df96f0043e01,0xce2df05010106ba0,0x96f00f2df096f1e0,0x2df0e03040040100,0xb0459f061d3df01f,0xdf22c62df5b6c6c5,0xc0040e0d9f4e00d3,0xdf0106ba00833df6,0xdf0e0ce2df0509e2,0xb06c0fd2df0e0df2,0xdf02e2df07f2df04,0x2df006c4e2df09f2,0x453df1f2df004088,0xef2df68e4df1d3df,0xb6c66c4b5b65d3df,0x625f2dfd62df65b4,0xdf2e03d3df3f2df2,0x2df6c0fd2df00cf2,0xdf06f2df06c4b0bf,0xbe2df09f2df08e2,0x6062f2df066c06c6,0xf00ef2df600982df,0x4b6c4b6c4b6c4b32,0xf34faf2df4f2df6c,0x3df0603df0e0112d,0x3df1e0442df065f,0xdf8041e02e3df01,0xf4e071178470df47,0xdf01e2df0e0043d,0xe07e2df05040a047,0xa82df00470df0010,0xe0470df470df0040,0x1e04041e03064040,0x5f89e0df9e0df805,0x40e044e0de3df22b,0x5004004040104040,0x50b82df009e0df00,0x1f2df3368cf0600,0x88c8c8440e01d3df,0xf5a1df7f3df272df,0x464fe2df66006f3d,0x4103df48c44b0e46,0x4a404655402e4eaf,0xc0054411403df48c,0x40c82df703df8c8,0x1e02e4df0d43df04,0xf03df594df0b23df,0x2e100f1696b6b90,0xb6e0bcf00653df2e,0x50106ba00933df6,0x3df106b06b0dd2df,0x3df0e0d82df10001,0xf001903df6b100f0,0xf0f32dfe43df703d,0xfc03df2d3df02f2d,0x2df1e6b314df643d,0x3df137f0e1ecf76,0x953df553df42e08,0xdf0106b06b040a5f,0x5e2df0d03df03e2,0xb0943df6b113df6b,0x3df002fd82df10e6,0x16b16bcd2df505e0,0xf1b03dfa03df3e6b,0xdff43df73ffbf1e6,0x3f2df69f3e4df6f3,0x3df0e13d3df0d3df,0xc5f761e0ce14df61,0xdf4040116a1df161,0x6b0803df0e2df513,0x1066a0c0ca055bc6,0x6803df0c0cdd2df5,0x13df1f82dfe82df6,0xcf313df0c0c30f16,0xb06b1e0053df000,0xe01e13b64b60c9f0,0x3df02e15e0a6f0ff,0xfa5051e04e4df015,0xf0059e01e1aa6fa6,0x10106ba00a33dfa6,0x3b0e0c9f50100a6f,0x30601e1a6f3ba6f,0x60e03063051e061e,0x44e0a14df116864b,0xe060606061e0100,0x50e060106060e06,0x45e4df4253df260e,0xf9554d3df24f2df,0xdfa23df5c769d0fd,0xf70100e1e84df764,0x313df1374df1423d,0x53df404411b14df7,0xe4a4f3bf0853df7,0x60d0fd0fe5f323df,0xbf88f0843df243df,0x3dfa03df903df6e,0xfa5151092dfd4fb,0xe1554c4c0ed0fad,0xdf7f3df353df2155,0xf225f2df242df6e4,0x290df290df91743d,0x413df1e1c72df169,0x101143df11c14df1,0x292df2e1290df40,0x3df16d2df11016b1,0xdf11a290df0e174,0x1a23df1423df1129,0x14207f2df0e34005,0x61e18580df580df8,0x13df331331dc2df1,0xf41141400724df19,0x80df44141010580d,0xf1101813df100e15,0x580df11a10403d2d,0xf8f3df6015141400,0x1964b61620667e4d,0x3e15c16f14df162e,0x640101600144df16,0x2f0e10013df101,0xf23df1004b11a106,0xe340127f511e23df,0xf8aa8550b09f2df0,0xf2df2e0d14df22c1,0xfaa54505074f2e40,0xe505050192dfd03d,0x323dfa55a5a65500,0x64460e0151723df5,0xdf116a6a65d3df06,0x6a405046640e0e14,0x9f50691f6f03df6a,0xdf5823dfa55a550c,0xe420e049f5151923,0xe19aa91522af2df1,0x1014f34df1d13df3,0xc13df101151e1a40,0x151a11a6d2df1101,0xdf2df064400151e,0x64b60b0d9f06560e,0xe0513df6143df64b,0x457f04404040441,0xdf06bd0df0460404,0xb650056004606f33,0x5e4bd0df4bbd0df4,0xf6a6a6ef2df46446,0x55c9f5613df6743d,0x51ea46e55e40b56b,0x43df5443df2e5a6e,0xdf8f2df1f2df5e55,0xc68c4b864460b1d3,0x4df353dfa3f684b8,0x4dff43df7a1df66e,0xe4df053df153df3e,0x8c44b44646fe2df4,0x64b2e408f4b43df4,0x43dfd43df68c4b8c,0x153df392df628f6e,0xb8c4b47d446053df,0x44253df8c444b8c4,0xdf3863df300412df,0x60e30f53df0338e4,0x88e60df6e60df4b8,0x63df161663dfb3f6,0xf2e00b56b6614df3,0x30e53df30030f53d,0x303faf0963df3030,0x6e60df0e60df6030,0x50492df606163df0,0xe60df8e60df86505,0x301cf55463dfa558,0xf1e8330b0063df1e,0xe00b5714df22582d,0x50da1df2e3063df2,0x592df263df880e30,0x3df83383300e3055,0x1310100622df3356,0x1dd0df0e181e1013,0x40e10150e16b106e,0x142521e142421121,0x158e190e1dd0df0e,0xe1a5591e16d2df0e,0xf2e1dd0df1914121,0x2211242421516d2d,0xa63dfa5599119425,0x11e2a34df02fe151,0xe51e122e1211e21e,0x155e151192e1911,0xd2df1e050383df1e,0x962df93c3c906b0c,0x683df2e02e100f1,0x583df3c4e0ccf0,0xe0383df0e0103c3c,0xdf13c1cd2df3e011,0x73df0011c73dfd73,0x483df1e03542df3b,0xe3c83c006bdd2df5,0x73df1e15ca62df82,0x103c03c5e0c14dfe,0x3df0283df0973df0,0xdf0010103c03c0a7,0x13c13cdd2df00483,0xf1f73df083df3e3c,0xe0bf4df0e01f6f9a,0x1009b81e01c4df84,0xe140dfe040e050e0,0x4df87e01e1411e41,0xa4df11e09b81e02c,0x3e04003f3df11e0e,0xe11e41e1ce036e03,0xe0741df3e00b4e01,0x4be0034df50e015,0x2e11e41e14ce046e,0xf101091280df0e14,0xdf71010894df864d,0x14151140e14111f3,0xdf03430280df4121,0x41e10100e41304c1,0xdf1280df8280df8,0x3e00b3e0142e1428,0xe036e0300405fe01,0x300b301e11e41e10,0xe30330705df3030,0xe4df0e300e304330,0x404402b02b080808,0x1e83e53df300e304,0xee01e31e482e31e4,0xe010e080e0441df,0x6e045e040e050e01,0xe01e11e41e14de04,0xe010e080e0e70dfb,0xe04f3df0e050e010,0xf2e015e0e70df02f,0xdf5be70df2e11e2d,0xf471e1e70df5be70,0xdf717054df1ff4d,0xe28e3df77022974d,0xdf7745c1df723731,0xd0df723f7798f093,0x740e20e74d0df784,0x54df303e05df0e32,0xf3380e380e300e31,0x2271e8de32339e3d,0x127271e472271e47,0x2021e03032021e0,0x30e027270027271e,0xf541df3e011e0200,0x3df040108800393d,0x17713e2df0e01097,0x4044e03032021e01,0x455400a46d0df40,0x493df6d0df3e014e,0x6d0df4010108800,0x7271721e14004010,0x7220203530e23732,0x2322037300e250e2,0x22770293df012412,0x127722778180df77,0xf27247440e21720e,0x27247180df27ad3d,0x522702570b164df2,0x440242424240e257,0x60df424276c1df02,0x660df180df180df6,0xdf71e47a8f193df7,0x30e21e47660df180,0x30b0e312e322e313,0xe35e13e35e10e323,0x1e31e1413131e41,0x420040e21e032320,0x25212320e02240e2,0x202002002022e02,0x4020205b0341df02,0xe31e2421e41e240,0x20e320e300332300,0x20e320e31e010e3,0x1033032033002030,0x101080803203303,0x312121e42112404,0x31e07d3df03754df,0xe06d3df313838330,0xb050993df0208086,0x92df008003003000,0xf36e3df0e3123406,0x21e320e383836d3d,0xe8079f4a3df00330,0xdf42e3830b520331,0xa3df4488792dfb93,0x3e44df03a3df1e0c,0xf04df0e93df1e030,0x79960df960df91e0,0xdf0e00b0032e0711,0xdf3e0ca3df00960,0x4f08800aa3df96,0xe2df0e020a73df05,0xd93df960df960df5,0x3030b00b1e0553f,0xdf41e0b24df041e,0x32e05e3df114a47d,0xdf3e050040e00b00,0xf0208800ba3df7d0,0x2df007d0df406c2d,0x1e01e300e3005089,0x6e3df3654df38383,0x3340308330303300,0xe844a92dfe93df88,0x50b79f222a3df1,0x850df414554df155,0x130b964df0b37394,0xf741474df1470203,0x3430850df4228e3d,0xdf052524430bb7f0,0x4e4fd93dffcf08a3,0xe850df8850df8e5f,0x32550e255850df40,0x8313654df3a05df3,0x3239e3df2323e383,0x992df221e3030332,0x33822882bc2df020,0x6602da3df0520b24,0x1229f60dff60df90,0x323ae3df2b93df0e,0xe3df2c93df313112,0xdf030302f60df00c,0xf60dff60df20da3,0xf60df228204f202,0xd3df2e32527a3df0,0xe30b2e3a05df3e37,0xda3dfca3df1e80b0,0xe81e31e5b92df70f,0xb2e31e582e31e51,0x30033754df3001e3,0xdf0e310e380e380e,0x42df033e050e34e3,0x33030303803300d,0x2df0fa3df0808035,0x445541e8440540c9,0xe300e32301e3455,0xe300e310e320e32,0x2e312e325e300e32,0x21124152e1818132,0xb30b002121424554,0xf854df4b3df1e030,0x6f85b00442df342d,0xb3df12123485b1e4,0x200b00b5e09e3df3,0xf00b000b000b200b,0x40d92df0205b046,0xf46f246f25b7e2df,0x3df46f5b445b5b46,0x2291df425b3df6b,0x181001e11e031310,0x3df10e0111d0df0e,0x2022e01150e1ab,0x100101020201001,0xb1d0df5b2e101010,0x1e1bb3df11d0df5,0xb030b31c3df0b0,0xb006bce2df54000b,0xf9b3df85b1ee3f85,0xc3dfdb3df1e1ab3d,0xe3f0b00b000b2e04,0x3df0b0020100b0b0,0xe3fe3f00b0b001c,0xdf101eb3df05be3f,0x15bce2df00400e92,0xfe3f5b445b5be3f1,0x391df41fb3df0c3d,0x6e01ae0424df4e01,0x6e0f70df7e0eb3df,0x3dff70df3e09c3df,0x70df2e11e013e07c,0x1f70df3bf70df3bf,0x60df1e122e15c3df,0xf1010bb9113c4dfa,0xdf71010d94dfa64d,0xdf0e1574df0e1ab3,0x3df11e64df511bb3,0xa60df0e12fb3df0c,0x20dc3dfac3df302,0x1a60df2bc3df213,0xdf8115c3df0e101,0x14a60df1a60df8a6,0xc4df3a0df3e0142e,0xf4040501010aa004,0xdf60e04041e03c3d,0xe01003a0df1e0ec3,0xdf413a0df4484041,0xe08b3df5e02e16c3,0xdfae0ad0df9e015,0x1e10e0ec3df6e0ad,0xb03301e1ad0df448,0xb05df200b0b00b0,0x1c3df0b00b0b020b,0xf950df02c3df0b0b,0xc3df08950df0950d,0xf2df040b9f2b029,0x3df063df0ec3df30,0x8bd448950df228f5,0x3df950df83950df3,0x2e0233cc3df242bc,0xb0b00b0b00b000b,0x6c6c00b00b02020,0xa2df022d3df05b6c,0xb6c05d3df01a2df0,0x3df6c5b6c5b6c225,0xba0dfbe0282f24d,0x50e010e010e080e,0xf6e0ba0df5e00b0e,0x15e0ba0df2e07d3d,0xdf4481e1ff2df2e0,0xe05e0dfbe01e1ba0,0xe050e010e010e080,0x5e0df02fe0cb3df0,0xdf4481e11e015e0,0x1df221e1ad3df15e,0x311df212b54df12d,0xdf6b3df242237292,0xe2020cd3df725b3,0x311df72770bd3df0,0xdf0e1272e277275b,0x2092211df212c54,0x422373020084df72,0xf6b3df22f64df522,0x30203e3df7305b3d,0xf727700e3df02112,0x1720e1277278211d,0x405040a02a0df4e0,0x107b3df41e0551e0,0x2a0df2a0df4046e0,0x1fd3df472a0df448,0x2092001011e02417,0x4201b3df1210e32,0x1103101010101022,0x9448133193e1010,0x7021e3023132e10e,0xf85f7d54df7e3df0,0xaf76af6af870d83d,0xb3df5712020e3886,0x32332323232320b3,0xf2786af6af832323,0x5e3df3a2df72ae3d,0xaf726af27203df44,0x2728e3df76af4486,0x204242124122e8f,0x2214122373010442,0xe23020443024424,0x21bb5f0fe3df0225,0x22d0df82d0df841b,0x252e254c0f2d0df,0x4200b00b040e00b,0xb3df50b0b0e320b,0x50504a2df02080a0,0xa53532e5a2285030,0x32e03be023352525,0x30e030e03be032e0,0x4ae030e030e030e0,0xf4e3151445548118,0x5e31e3df3382e3a1,0xe3830399f0e30335,0xe300e39e3df0e380,0xf3df1e83350e300,0x4822845546a2df22,0xfe03ce042520e455,0x30e030e030e0300,0xe421129e030e030e,0x2330233022121421,0x3233232323232323,0xe240e200e242023,0x1df80e3221212024,0xe21e41e28c11dfc1,0x319e311e33e21e41,0xe3230320e302e323,0xe320e310e300e320,0x124142e181813300,0x300330012121e421,0x3033030300200103,0xe181001e10030303,0xf3df10e0116e0df0,0x10010101150e11,0xdf2e1503df101101,0x141e16e0df4486e0,0x80330013030300e3,0x303403303303103,0xe383005d2df11e3,0x50e3431e03310e38,0x4101101010101033,0xdf433001e11e41e1,0xdf0432e0334008e4,0x3340433030303aa0,0xdf0e484006b45400,0x441e11f3df0e4aa0,0x101080aa0df1e0,0x12e4aa0df1184004,0xdf0308c3df00e314,0xdf03380338030452,0x33403367f0332e3,0x300763df0e300334,0xe32f3df0e380e38,0xdf08082e03340e31,0x1e840408a2df08f3,0x2df127f4df1415e4,0x9e4df79f3df0156,0x4df3d0df1e171707,0x2df115c71bb9118c,0xf71f73df083df17c,0x3d0df70e1010af3d,0xdf2e0172e177173b,0xdf07fe00b0e08f4,0x1009b81e09c4df38,0xdf2e19e0183df00,0x380df3b380df3b38,0x8fe05f4df1e01e1,0x4dff90df4e0a34df,0xe01ae050e013e013,0xdf3bf90df2e16b3,0x1bf3df1f90df3bf9,0x162df129f4df142e,0xce4df7704df0211,0xc4dffb1e17117707,0x384df71010bb911b,0x74df51e15c71010,0xf710f73df083df11,0x1114df0e1010514d,0x79fb7a03df1180f1,0xf41b1e172e177117,0x62df1baf4dfae4d,0x189f1b1b5c3df141,0xdfcf3df7fb1bfb1b,0xef3df1b750f1bbe4,0xfb17c80f1d93df1b,0xefb1cc4dffbb04df,0xf5f464df404df710,0x4dfff3df100f751,0xb1c73dfd73df5151,0xf904dfdf3df1fb1f,0xf100f7702df1014d,0xf903df1004dfbf3d,0xe12efb70efb7b03d,0xc3df0e00b0030e00,0xdf0ca3df1e02b009,0xdc4df780df1e0ca3,0x283df0505af08800,0x3dfa83df1e0331e0,0xf3e0d03df0e02098,0xdf780df163df263d,0xf780df9780df9780,0x4df304df7f8fef3d,0x42e01722df17120,0xdfc60df8e0262df0,0x83df3e010aa00ec4,0xe010183df383df03,0x6be03df3e0e03df3,0xdf9c60df9c60df1,0xe1104dfff3df1c6,0x2e02e1404df504df,0xdfb50df8e0dcf004,0x83df05010aa00fc4,0xe010783df883df04,0xf16bf03df0f03df2,0xb50df9b50df9b50d,0x4df604df11004df,0x773df111fe02e14,0xdf2e1013df2e017e,0x1cd0df9cd0df9cd0,0xcf4df2e01e1804df,0xbbf05fe0462df0e0,0xc4df0e01009b6b00,0x6e013e0583df0e0e,0xf3b332df2e1113df,0x4df1832df3bc04d,0x1020200101001e1b,0x9110202010010010,0x10873df6e10cd4df,0x114df10e01e96e10,0xefe01e1414df2e1,0xe010e080e0ea0df,0x3e0183df0e050e01,0xa0df2e1213df5e01,0x1e1ea0df9ea0df9e,0x370c52df3914df07,0x1e0c1f42dfa14df1,0x1fd14dfde3df7117,0x4df814df01f93df4,0xc0c70c0c87015714,0xdf5711015cc5f780,0x110c10c1183dfe73,0x4df19a2df11f14df,0x72e0c710c170c1e1,0xb5e009f171b14df,0xde4df6e0b80df9e0,0x10e080e0b80df6e0,0x573df0e050e010e0,0xf2e1713df5e013e0,0xb80df9b80df9b80d,0xdfae0bf4df2e01e1,0xf4df6e076f1e0552,0x81e01d4df76f7e00,0xe050e010e010e09b,0x80e076f0e0473df0,0xf0e040e010e010e0,0xdf176f4481e1813d,0x3300103001e1124,0x3203302e30010032,0x2df3131010110110,0xe482e3832e10105d,0x340e3431e1410e01,0x552df01f4df003,0xf303030376f076f3,0x4df76f0322f02f4d,0xdf040101076f8052,0x4df76f4489118373,0x1a12df141324df22,0xf4df3f4df4014124,0x11b1b4140bc1df04,0xb9113d4df750df1e,0x101a4dff9f1010b,0xf0e1974df0e15c71,0x101750dfd0f17c2d,0xe1010f24dfc24df,0x50dfa1150e1bf3df,0x50e750df1750dfa7,0x1e031e00b00152e1,0xd4dfa1e05051e044,0x508c2df02088004,0x50aa2df00ad63df5,0x24dfa55a1e0551e0,0x5d4dfa04fe01518,0x73df50501010aa0,0xc9f51e01010a0a0,0x4df52e1a55aa55a5,0xf173df15fe02e192,0x55a1e1c9f7e0f63d,0xc0dfe01e1a24df1a,0x3df0010e010e09b2,0x34df0015e02c00a3,0x2df3b2c3b1e11e02,0x404fe01ce01e163,0x11df0e050045e040,0xe01412e4841df110,0x5050050040104042,0x10aa0234dfa04505,0xdf5e63df55c9f510,0x51515a6e5a11a273,0x51551e24df5d24df,0xe080e0a11df11fe0,0x6b0e050e010e010,0xe050015e0a11df0,0x1e1334df1a55a1e1,0xe080e05a0df10fe0,0x6b0e050e010e010,0x10e0a0e05a0df0e,0x1b13df0e050e010e,0xb00b2e01e1a55a1e,0xa0df00b00b020100,0xab13df0501010a05,0x534dfa55a5a0df11,0x4df511df0ffe0151,0x10e010e09b81e06d,0x11df006b0e00b0e0,0x581e10e050015e05,0x1e031e00b001e1a5,0xd4df81e03031e033,0xb05c2df02088007,0xa2df008763df3050,0x4df83381e033005b,0xf1a0df13fe013363,0xe010e09b81e08d4d,0xdf0e06b0e050e010,0x10e010e090e01a0,0x591e1c13df0e050e,0x42e01e1734df1a5,0xf1a0df0405020104,0x10101a0df90b34d,0xfa5599119c13df05,0x163f151934df834d,0xe1011e21e11e21e,0x11e51e1e9fee1210,0x5163f4e151192e19,0xe00b0e0c83df7e01,0xe0e80dfae06f4dfa,0xe08b2df0e020e0a0,0xe80df0e0d9f0e050,0xe0d5f0e010e080e0,0xae80df22a6b0e030,0x16461252e34dfa55,0xf4a3406360fc3df4,0x554411ed3df4170d,0x70df1170df610e54,0x9b2df0e1d04df161,0x4b170df68a651551,0x14df814df86170df,0xb65511015c600e1c,0x4dfa55a170df11a6,0xdf5e0111fe015104,0x80e00e0df0e0c33,0xdf0e050e010e030e,0xdf90e0df91e1ac2,0x1eec31013106e10e,0x51f444dfee3df1e1,0x4fe100e1010a3df,0x1019b81e19d4dfec,0x127e11eec1e15c5e,0x92da0df231013101,0x11a3df2644df21e1,0x1d33df3e19f1dfbe,0xe101180e1da0df0e,0x1e15c10152e1a0f2,0x1e1da0df9da0df9,0x2020320b2001313e,0x2200202021001100,0x2105b0d80df03200,0xdf0d44df0ca2df10,0x22d80df0e282e13,0x10e250e2944df20e,0xbd80df5bd80df212,0x2121c44df2d80df5,0x3033003300300300,0x601e303031013030,0x12069a0df09a0df,0x9a0df0e282606021,0xe2f44df21e0111e2,0x9a0df4482110e250,0xb000b000b001212,0x20200b00b030b003,0xf254df000b000b00,0x86f86f03400754d,0x2df02e04df05b86f,0xf0454df40ab2dfda,0xe86f85b023df123d,0x12944df844df85b1,0x25b0e095f942df12,0x354df86f445b86f2,0x3003300300300242,0x1e3030303030303,0xdf06d50df0d50df6,0x6b24df0b0f606f04,0xbd50df688e33df60,0x4dfa44df86d50df4,0xdf85f61d02df16b4,0xd50df81e0560b254,0xdfd50df448d50df8,0xbf4df8e02cf44554,0xe0f33df0dfe019e0,0xe030080e00a0df0,0xa0df17642df0e05,0x70a0df4480a0df71,0x55f171954df]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1:=[[w4,w2,w29,w0,w1,w3],[w4,w2,w142,w0,w1,w3],[w4,w2,w356,w0,w1,w3],[w4,w2,w637,w0,w1,w3],[w4,w2,w638,w0,w1,w3],[w4,w2,w34,w0,w6,w1,w3],[w4,w2,w34,w0,w1,w41,w3],[w4,w2,w0,w6,w1,w11,w3],[w4,w2,w0,w6,w1,w40,w3],[w4,w2,w0,w6,w1,w18,w3],[w4,w2,w0,w6,w1,w41,w3],[w4,w2,w0,w6,w1,w3,w12],[w4,w2,w0,w6,w1,w3,w24],[w4,w2,w0,w6,w1,w3,w92],[w4,w2,w0,w6,w1,w92],[w4,w2,w0,w6,w40,w3],[w4,w2,w0,w6,w3,w92],[w4,w2,w0,w187,w1,w3],[w4,w2,w0,w95,w1,w3],[w4,w2,w0,w95,w3],[w4,w2,w0,w51,w1,w3],[w4,w2,w0,w51,w1,w3,w12],[w4,w2,w0,w13,w1,w3],[w4,w2,w0,w13,w1,w3,w24],[w4,w2,w0,w13,w3],[w4,w2,w0,w13,w3,w24],[w4,w2,w0,w1,w224,w3],[w4,w2,w0,w1,w697,w3],[w4,w2,w0,w1,w225,w3],[w4,w2,w0,w1,w44,w3],[w4,w2,w0,w1,w72,w3],[w4,w2,w0,w1,w367,w3],[w4,w2,w0,w1,w77,w3],[w4,w2,w0,w1,w129,w3],[w4,w2,w0,w1,w169,w3],[w4,w2,w0,w1,w711,w3],[w4,w2,w0,w1,w11,w3],[w4,w2,w0,w1,w712,w3],[w4,w2,w0,w1,w46,w41,w3],[w4,w2,w0,w1,w46,w3],[w4,w2,w0,w1,w18,w3],[w4,w2,w0,w1,w288,w3],[w4,w2,w0,w1,w41,w3,w12],[w4,w2,w0,w1,w41,w3,w24],[w4,w2,w0,w1,w719,w3],[w4,w2,w0,w1,w3,w371],[w4,w2,w0,w1,w3,w229],[w4,w2,w0,w1,w3,w290],[w4,w2,w0,w1,w3,w726],[w4,w2,w0,w1,w3,w373],[w4,w2,w0,w1,w3,w728],[w4,w2,w0,w1,w3,w374],[w4,w2,w0,w1,w3,w291],[w4,w2,w0,w1,w3,w81],[w4,w2,w0,w1,w3,w292],[w4,w2,w0,w1,w3,w730],[w4,w2,w0,w1,w3,w731],[w4,w2,w0,w224,w3],[w4,w2,w60,w1,w3],[w4,w2,w38,w1,w3],[w4,w2,w26,w1,w3],[w4,w2,w65,w1,w3],[w4,w2,w8,w1,w3],[w4,w2,w30,w1,w3],[w4,w85,w0,w1,w3],[w10,w2,w0,w1,w3],[w7,w2,w29,w0,w1,w3],[w2,w29,w0,w1,w3],[w2,w34,w0,w1,w40,w3],[w2,w0,w6,w1,w11,w3],[w2,w0,w1,w11,w3],[w2,w0,w1,w40,w3,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 928) (nx := s14_x_6) (decHints s14_P 4160 [0xe030e035e0acf5e0,0xe030e030e030e030,0x30e0402fe0424df0,0x30e030e030e030e0,0x41413e4811830e0,0x5e0d70df9e0102fe,0xe0043df2e0cb2df,0xe010e080e0d70df,0x15b442df0e050e03,0xf5bd70df5bd70df1,0xe0192f1c54dfd70d,0x40e010e040e0421f,0x4411df8411df8300,0xe03ce01e4e54df2e,0x30e030e0305fe035,0x811830e030e030e0,0x40e0418fe01412e4,0x50e040e010e040e0,0x2e4241df225b30e0,0xbf034300e1212242,0x1b60602241414304,0x30704080df49441b,0xdf743730f02df034,0x54df447d8f141954,0xdf8080df840d545e,0x3e01440e1440e080,0x1011e0600314e01,0x1e010e010e060606,0x4b1186060311e031,0x4ac3df141f54df00,0xdf724eb4eb4652df,0xe47373f7f03f2cd3,0x9f3df1e4774749d0,0x3dfb1f802dfe94df,0xeb8ec2df141abfcf,0x202244eb4490eeb8,0x2542442154544172,0x11232203430240e1,0x4df4e10102412412,0x1998984d2df1e122,0xf1bd1df14911991,0xd3df15140e143e16,0xc05dfdf4dfe94dfb,0xdf093df7bfe7fe2f,0xacac4242193df674,0x3df93f761af3df71,0xe7de1df014df7df,0x4bac4b243dfc24df,0x7f44fac9ac90eac,0x464df364df711011,0x874df17cde1df151,0xf4df20115f9f144f,0x2112210e20d05dfe,0x1e1114df0e101019,0x2df1ed9119911e9,0xf1ed117c1e1c8f1b,0x34304bc3df151f9,0x252484f0e430bc4f,0x3dfc1f09a4df0545,0xdf151323df5f4fef,0x5a559a50ea8a8463,0x2212e5172553e25,0x50e49d1df5bf00e4,0x8f004df606042524,0x55954ea5d0f51514,0x464df571553e155a,0x2e24422115cf5151,0x834dfbe12113e211,0x599112e9a63df1e1,0x1e22df0e15911995,0x22e152e1551132df,0x708fe10e2005df3e,0xf1d22df1156e1799,0x1752df2441e1032d,0x244024480df2442,0x144244244240b81f,0xdf1674df191480df,0x1324df4124df1572,0xf9480df941414141,0xe4480df41414480d,0x1545140e14cd1df2,0x46bf244242421241,0xf191a14215125252,0xf15151672df1874d,0x951511934df5734d,0xf50e1a51512e5a9a,0x2e00e5232df5f22d,0x1011031003100404,0x1001100101040504,0x43df101101001001,0xdf2e1b11df2e1813,0xe1bb10e0a55ab11,0x32002022e0153e15,0x5df0e200320b2002,0x80df020200e20010,0x200d5f2002200a0f,0x23df0500b2df2002,0x2e2a2f80df2e2825,0x2bb20e0a55af80df,0x250e2164df21230e,0x105df200b00b2e02,0xf80df00b00b020b0,0x3df050182df020a0,0xdfa55af80df22a62,0x232323232252164,0xdf02e05df205df33,0xdf2305df332332b1,0xfa50df83232332b1,0xa4dff74df078a50d,0x2204df7b3f7045fa,0x23df55824df743f2,0x788a50dfa50df877,0xdf72a50df27a50df,0xb5bb70e3a558a50,0x3cc3df20e5271202,0xc2f1e30bc2f00e30,0x2df0ba4df01e3533,0x3634df05f304df58,0xb5338334e8563df3,0x413223e355132200,0xdf3407421f4a183f,0xb1df094ff05df405,0x2f141fd3df7370b8,0xf01a121f1455447b,0xf15c7018a4df284d,0xf115f1584df1404d,0x23df15d24df11b2d,0x8a21f21f87443df8,0x21f7a121f1a721f7,0x110155bb70e5a55a,0x4019f10e51464df7,0x553e4cb1df87f00e,0x1625f6604df60604,0xea443df5823df515,0x511e51e101e5a556,0xf46c3df1175f512e,0xf4dd3df421f4a49c,0x55440bf7b1df505d,0xdf404dfa21f21fa4,0x924df772df15f484,0x43df923df55e24df,0x4dfa55a21fa21fa5,0x1df6e466419f5546,0xf6a6a42e542e54bb,0x5a24df5625f6604d,0x1ea543df5923df3e,0xf575f2e5a2e5a2e5,0x11002022e00e5a0,0x202031003100210,0x110011001100101,0x18192e1911010110,0x174df10e0955992e,0x115131bb0e150e1,0x31002101102022e,0x10010102020310,0x93e1010110011001,0x1e10e0955992e181,0x22e01150e1bb115,0x310031001001002,0xe100e10110910202,0xe100311000c2df0,0xe18193e10105d2df,0x2e1274df10e02e92,0x1f2e01150e1b84df,0xf3d84df002010903,0xb47f00015df605d,0x94df094df03593df,0x31f05a3df6a3df02,0x1214df0931f031f,0x5194df00db2df1,0x194df006ba23df,0x931f9131f19a23df,0x931f31f8931f31f8,0xbb764df31f9931f9,0x1764df115891df11,0xe21e10e011891df1,0x111e231013102e11,0x101e1011c2df8e19,0xe92e18196e1e9f0e,0x84df2e1374df1e12,0x93001010e0150e1e,0x3003300330330320,0x1010320705df303,0x101100110010010,0xe0944892e18193e1,0x50e1794df1141e10,0xb0b0f1f0b2e011,0x5df30b000b200b1,0x5df0b0030e0b008,0x1090f1f00b0b008,0xf00ca4df994df001,0xa94df40ac2df9c2d,0xf1f19c23dfd23df0,0xf89f1ff1f89f1f91,0x1ff1f4f1f49f1ff1,0xdf315411bb964dff,0x231310e011411964,0x1330133133132293,0x8e1322a05df32330,0x892e18198e100e10,0xb2e1474df10e3944,0x92001010e0150e10,0x1003100100100220,0x10910220b05df203,0x24df100110011001,0x183e10100e100114,0xe1574df10e02e92e,0x3230e150e1c94df2,0x2313238d0df2432,0x33233402e05df433,0x2e1818d0df133424,0x11411dc2df401440,0x48d0df2e48491184,0x4114015411bb2e48,0x2df0e3dc3df1e311,0x3df0e380e380e385,0x40e343e377f0e33e,0xb2df22704df1e833,0x1e4fc2df300e3032,0xdf31e482e3838228,0xe343242402e3084,0x100220422e0330,0x220420310031001,0x1024df1001010101,0xe10102d2df0e1001,0xe1410e01e492e183,0x211220203150e142,0xb2df0e10102e190e,0x100e10e9112e911e,0x4f2e15164f1158f1,0x211f212f54df1e16,0xf0230a4df0221129,0xdf222a4df223693d,0x1911f111f11f17a3,0x158f11414df804df,0xa4dff94df01eb2df,0x3a4df15c972df018,0xe23dff23df14a4df,0x1f8911f11f899119,0xf11f911f11f911f1,0xf015aaf11bbf9f11,0xc4b1663e1aaf11f9,0x93df110e3df4baca,0x793df06360be3df2,0xdf61f9a4dffe3df3,0x4df16ac1ac618a3,0xdf17f1df11514df9,0x6f24df193f5c6fb2,0x84bac114b843df61,0xc4bac4bac4b86ac6,0x484df384df284dfa,0xac7f1df015611f5f,0x61a4dff94df107f1,0x1002022e011015,0x9102020310031001,0xdf10011001100110,0x3e10100e10011a34,0x974df10e02e92e18,0xb21150e11a4df2e1,0xf020323030b20222,0xf880dfda3df2da3d,0x606025af2020880d,0xf9880df9880df228,0x22a4df121200880d,0x3316a4df7a4df225,0xf0604010e0121332,0x60100e101016fa3d,0x61004b6694b11a61,0x4df3a4df3e1584df,0xe18a4df61155114a,0x30303034e00e1551,0x131010101030301e,0xe3832e10105d2df3,0xdf4331e10e01e482,0xb2e033daf51e3da4,0xb000b0020100b00,0x1090a030b0030b00,0x5500033df5055010,0xa2e59119a53df500,0x1bb5115115a2e585,0x20104045e011553,0xa03500350045055,0x550050050010109,0xe582e59591196b50,0x115bb551151155a2,0xe00b1e0a0f51155,0x20b04200b00b04,0x30b0030b000b000b,0x5505b2df020a0a0,0x3df5003500133df5,0x25a2e582e5a22a76,0xe0125512b74df525,0x1011e51e11e41e10,0x101e1015ce131013,0x2e1811e51e1e9f0e,0x3032e0150e108e1a,0x33003303303030,0x4df500101080a033,0x550b5005500503,0xa2e582e5a11856b5,0xd74df5c74df51515,0x20e0522df5115511,0x33230e2323232323,0x28aa833023302332,0xe2434df2021e51e,0x1e2c53df2b53df20,0xb5e2522a2e2821e5,0xb2e00e321202120,0xb000b0020100b0,0x10a0a030b0030b0,0x6b50055005005001,0xf5a2e582e5a5a11a,0x11e74df51551e64d,0x4200b00b5e01155,0x30b000b000b0020b,0xb2df020a0a030b00,0x53df500550050506,0x5a2e582e5a5a22ad,0x2084df52552f64df,0x40104045e012351,0xa0a035003500505,0xdf50055005500101,0x5a11a56b50055a34,0x515074df5a2e582e,0x511f5f5384df5515,0x30e0ec3df1e05115,0xe30303fd03303030,0x3550550606060601,0xe3831e51e83763df,0x84df3884df31e582,0xe30e0c22df312e39,0xe3c34df3039e101f,0x1e51e1c63df31300,0x533131e15182e383,0x1011e21e11e21e13,0xe51e1e9fce131013,0x151a0f4e192e1811,0xb020100b00b2e0,0x50101090a41df00b,0xdfa5599119233df0,0x83df0e00b0151174,0xb0115df200b00b0b,0xea3df0b00b0b020,0x7b2df020a0fa4df,0xad32df22a333df05,0xb2e02520b4dfa55,0xdf00b00b020100b0,0x6b4df01010904b4,0x97b4df99119533df,0xdf11a2f15b4df7cf,0x11292ab4df212064,0xdf19a3df2db4df22,0x1df11a04df191bb4,0x9633df1eb4df118f,0xcb4df6cf9f0f9911,0x100b00b2e0117f1,0x105b006f00b00b02,0x5b733df04c4df010,0x5b5c4df5ba32df11,0x1baf13c4dfb32df,0xdf00252df007c3df,0x93df010e83df0ac4,0x3d0aa3df0dc4df03,0x1bbf0cd4df106b0,0x933df0fc4df134df,0xdf432df113d943df,0xf932dfdd0d4df7c4,0x9f1caf1cc4dfbc4d,0xf83df02d4df2e02,0xdf04d4df0493df01,0xdf010102c02c0ba3,0x116c4dfa33df05d4,0xdf732df0e2c532df,0xdf0e00b0154f13d4,0x215df200b00b0c83,0xe80df00b00b020b0,0xd9f050382df020a0,0xd4dfa55ae80df22a,0x3863df38c3df252a,0x3fd1df3fd4df3838,0xf2e4df88c8c83434,0xe4df3c2df68f7e4d,0x8c4488c88c88c444,0xb3e090f445e4df,0x6f81e0cf4df56f1e,0x683df0e040e01005,0x19e0553df6e019e0,0x156f3b56f3b56f2e,0xe01f4df01e1ae4df,0xf010108056f0acf0,0x953df653df045f4d,0xf118303030303030,0x4df9f4df56f44856,0x10103103cf141af,0x1011033003300101,0x330031003803304,0x33033003bf4df30,0x410e01e41e31e134,0x9e4df71eeb1e31e1,0x2dfb8fc05dfdf4df,0xdfbe4df7082df7a0,0x4ee4df7dbfcbfef4,0x3df443f4df0d2df4,0xeeb7eb780eeb8775,0xeb44ebeb44ebeb70,0xbf7f2d1df03f447,0x9d474474cf65f39f,0x465f39f474005df4,0x5dfce4df8ebeb81e,0x3fe4df4c2df78fd0,0x3df444f4df1d2df3,0xb4488338eb8eb885,0xf44eb77f33205dfe,0x32b222b1e834344c,0xe42e32f4df30f4df,0x1e38228963df2e31,0x2424430b382e31e4,0xdf5e345e3305df34,0x323e3e05]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := (s14_d_7_0 ++ s14_d_7_1)
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append s14_l_7_0 s14_l_7_1)
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 328 = s14_d_7.length := by decide +kernel
def s14_d_8:=[[w93,w4,w2,w0,w1,w3],[w96,w4,w2,w0,w1,w3],[w32,w4,w2,w0,w1,w3],[w39,w4,w2,w0,w1,w3],[w17,w4,w2,w0,w1,w3],[w23,w4,w2,w0,w1,w3],[w31,w4,w2,w0,w1,w3],[w9,w4,w2,w0,w1,w3],[w5,w4,w2,w0,w1,w3],[w43,w4,w2,w0,w1,w3],[w48,w4,w2,w0,w1,w3],[w22,w4,w2,w0,w1,w3],[w28,w4,w2,w0,w1,w3],[w53,w4,w2,w0,w1,w3],[w104,w4,w2,w0,w1,w3],[w4,w7,w2,w0,w1,w3],[w4,w25,w2,w0,w1,w3],[w4,w2,w34,w0,w1,w3],[w4,w2,w0,w6,w1,w3],[w4,w2,w0,w1,w40,w3],[w4,w2,w0,w1,w41,w3],[w4,w2,w0,w1,w3,w12],[w4,w2,w0,w1,w3,w24],[w4,w2,w0,w1,w3,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := levelStep_fast (nl := 328) (nx := s14_x_7) (decHints s14_P 1847 [0x962df0b00b00b0b0,0x262df0b00b03b2df,0x2dfec0df0e0b0dcf,0xb20b09b9b0e0b0da,0xb20b0ca2dfd82df0,0xf0b0b682df582df0,0xb00b061f0e00b03a,0xf2e0b020b014f200,0x41f020a0ec0df022,0x5aec0df22a51f050,0x59f00b025220fa5,0xdfa9b02cdd00b05d,0x32f09ba460df0460,0xf5b3f1bc0e82df1,0x5040104042e016f4,0xd01010a0460df040,0xf11a0d30f7d40f5d,0xb51518da55a460d,0xdf32f50b46d569f4,0x291dffc5a62df391,0x26f526fa9b5162df,0xdfed5bb92f82f9ba,0x26f4a48af434fb70,0x26fa455441d4e6f4,0x62f52f44ff6fa26f,0x26fa26fa72f559af,0xf2ded592f82fa55a,0xcf00b00b0b071f24,0xf0e0b0652df00b0f,0x9b0e0b0ea2df550d,0x2df0b0b01af0b19b,0xaf00392df0b0b00a,0xb0550df0b000b0d,0xb054f0b20b10b00b,0x550df00b0b037f0,0xf19caf064f010109,0x50df9550df91550d,0xb011d127f550df95,0xf00b017f0242df00,0x9e0f0e0f99b03db2,0xb1df47f0d3ffd19b,0x92df84fbc01a2df2,0x2f0201090e0f2e00,0xf0e0fe0f0da1df0c,0x7f74f1fd1b2f09e0,0x91e0f19faf077f05,0x9d67fe0f9e0f9e0f,0x42df20b1eaf152f1,0x2df147f10b2baf14,0x99b1452df1a2f1d6,0xf1fa2dff0f4c1df,0xdfa4f19b9bf0f9f,0x1297f1bbd2fa7fb7,0xbf213bf1292f0f2,0x91f0f1bb1df21bf2,0x2bf11eaf11cb1df1,0xf9f0f91f0f1987f1,0xa4f1d2fa7ff0f9f0,0xb00b0b071f24f2d,0xb0650df0b0b02af,0xb0f82df20b09b0b,0x2a2df0b0b0e62df2,0xb00b00b0b5f0b0b0,0x7bf200b00b05bf0,0xf650df00b00b020b,0x81f05b650df0650d,0xf0f7f02d1dfe7f02,0xdf5b650df225bc4,0x8af26bf650df5b65,0xc1df642df10bf2f2,0x9cd3f33f10b1c7fb,0x3d23f19b10e9c19b,0xcd3a2df108fbd1df,0xf70fd4f1c62df1fc,0x191f1e9c12d1dfe7,0x18f41f38f28f13f1,0xf133f123f19c19c1,0x1df1abfe4f157f74,0x80f2e9c119c9bffd,0x2dfbbf0b03f162f1,0xd7f4bf4b2df85fa0,0x32df0b7f1df6f1df,0xcc9b6b16fb8fa8f6,0xdf08fcd1df9b6b1e,0xbfa2f07f192df202,0x8f2c35f78f552dfd,0x3fc4f802df002df5,0xf1df6bcccc6b05f4,0xf9f1df15fcaf88f8,0x6b1ecc6b25f51f98,0xd1dffafebfcbf68f,0xb8fa8f35f78f9bff,0xbcc6bcc6b0d30f7d,0xf702df45fcc6bcc6,0xb0b02af53f087f72,0x9b836f036f89b00,0xdf117f0292df1fbf,0x5d04a2df40cf0542,0xbf0b053f00b079f4,0x3030336f036f305,0x8036f0361f0e8f3,0x5f43f04412df0101,0x1cf36f44836f1180,0xf2fbf31af90f3141,0xb3832df2c7f3f62d,0xb0b29b24af34af29,0xf26d35a2df263f30,0x30b232323232342d,0xaf8323254f0b290f,0x55f13f222cf84af4,0xaf4484af22815f44,0xf30bf24229f19f4,0x2df722df0cf33afa,0xb3732df39fd7f317,0x63f39b8d1f3d1f89,0xf4cfbaf3492df5cf,0xf30b30b31e0bd32d,0xb30b30b3d1f0bd1,0x1f822f0b0ba0f30b,0x1df75f522df8d1fd,0x825f44622df18fda,0x49fd1f448d1f8d1f,0xf0b00b0b0bb1df44,0xb2df06f0e0b036,0x92df10b09b9b0e0b,0xf0b0b0f22df10b05,0xb0032df0b0b06a2d,0xf0b00b00b0432df0,0xdf0b020100b0b006,0x6f06f00b0b0532,0x4f101132df05b06f,0xf115b58f0332df0d,0x32df06f5b06f5b06,0xf00b00b0b0134f12,0xdf0b0b009f00b0c5,0x4af0b29b0b0b0450,0xf0b0b07a2df0b0b0,0xf0b20b00b2e0e22d,0xf00b00b00b20b06c,0xdf091f0205b0450d,0x50df25b8f1df0b32,0xdf5b450df450df24,0x2a32df450df5b450,0x2df00b00b0b02e6f,0xdf0b0b0f8f00b077,0xdf20b09b0b0b0a70,0x1f0b0b3cf20b0892,0xb0b0a70df0b2e0d,0xb0f32df0b0b2020,0x8f0205b0a70df00e,0xdf225b9f1df0402,0x427cfa70df445ba7,0x2df5b2df00f00b02,0xbf08bf9d1df0b06b,0x3d0081f00132df0f,0xdf089f02cf0106b0,0xf3d9b0e0fb2f0522,0x6b3d01b2df3d252d,0x95f09c23f19b9b3d,0xdf32f08a2dff42df,0xf16b03d0112df012,0x3f023f1b2f0a1f9c,0x3d16bcbf68f083f7,0x8cf3d6b3d6b3d3d1,0xcb1df1f6f1d42df,0xcf00b0672df00b,0xc02c0412df00ccf0,0xdf0b52df055f0102,0x2c9b0460dfdd0622,0xb0e2c02b2df2cbcf,0x7f0c92df195f09b9,0xcc35f78fde1df14,0x10173f02c2c02c2c,0x62dfa5fc52dfe4f,0xe2c112c35f78fdd0,0x32df0b019af199f2,0x53f36f053f00b04,0x3daf07b2df30303,0xf0802af00b0b0303,0xdf04ccf070f0972d,0x2af39b0802df002,0xb9f3272df09b32af,0x572df0c7f38b1df0,0xf8d7f342f09a2df3,0x4b1f2af4482af82a,0xf6bfb1f232df97f4,0xf5c0b932df1ebb1c,0xdf9b2df8b2df792d,0xf7a1df6a1df0b5a1,0xfc1fa32df63fa12d,0xdf7cf29f19f27fd5,0x2df1ebb49f20fe72,0xfb92dfc72df95f94,0x8cf08f60f7b1df94,0x80f9d67f93fd42df,0xb9bbb45f8da3f99f,0xf92f82f9ebb9b0eb,0x82dff0fd2fa7f26,0x92f82f382df182df,0xbf27b2df31d2fa7f,0xf0b231af21af3237,0x90f4af390f30b16c,0x1af1314f2ab2df32,0xf852df752df2e181,0xee1df117f3b9f3ac,0x911888f14148ff4f,0x481af89b31af39b8,0x1d5fc1f0b0b11af4,0xa2df3692df43bf14,0x72df1baf3891df4a,0xb2211292d3f2129,0x92df265f20b1b9f1,0xd3f1d3fd3f175f2d,0x133f1fd1a1f9cf19,0x9ebf1e92df133f9c,0x3f99b1d3f19b9911,0xffde0f1d3f9d3f9d,0x92df992df144f193,0x1a91dfaafba2df1a,0x8f30b3532df0ba2f,0xbab2df30b30b30be,0xbf32df0b0b337f0,0xaf8a0fd1f3a0f30b,0xc2fd92df89f83af3,0x2df98f55b52df38f,0x5d39a2df3462df56,0x3af83af8b02dfc8f,0xf89b33af39b8a558,0x82df1bf55e72df3a,0xf6d3aa2df3782df8,0x2df0e0b5c1df6c1d,0x2df416f4a4f7f433,0xf50b44554464f4b3,0x6fac22df40b59a2d,0x77fe92df83fa16f1,0x62dfa5fc52dfabf,0xfcca8fb8fa8f40f5,0xbaa55a16fa16fab8,0x5a3f16fa9b516f59,0xdf982dfa82df2bf5,0xc5ba2df5b82dfc82,0xdf550fb4fb7fe2ff,0x124242124140f460,0x1aa2df10b2425221,0x91b70df1d22df20b,0xcfa9f1702df152e1,0x1bc1ba2df1762dfe,0x119d8ff02dfd02df,0xb1b70df19b9a5599,0x82df082dfb70df99,0xf1a4f1ed5382df1,0xed26f5a4ff]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 24 = s14_d_8.length := rfl
def s14_d_9:=[[w4,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := levelStep_fast (nl := 24) (nx := s14_x_8) (decHints s14_P 30 [0x1e9b20f51f40f30f,0xbc24f0d14f5d1d7d,0x1f6d52fdd1e9b32f,0x2f5e9b22fcd2d8d6,0x41ffc71f4]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)

def stop_T : Nat := 6127710290222234160
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,10,[4,3,2,0,5],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,10,[4,3,2,0,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[62],[63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4611686018427387904]
def stop_QM : List Nat := [9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 1 1 1 2 1 1 stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10:=[[w4,w2,w0,w1,w3,w732]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0xcafe0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6127710290222234160
def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 48) (p2 := 56) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127138__k13

theorem PEqualNP.Outside.V_meta_127138__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6127710290222234160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6127710290222234160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127138__k13.upper, PEqualNP.Outside.V_meta_127138__k13.lower⟩
