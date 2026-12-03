import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133860__k13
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xff00ff00ff00ff00
def Jb : Nat := 0xaaaaaaaaaaaaaaaa
def Jc : Nat := 0xcccccccccccccccc
def Jd : Nat := 0xffffffff00000000
def Je : Nat := 0xffff0000ffff0000
def Jf : Nat := 0xf0f0f0f0f0f0f0f0
def Jg : Nat := 0xffffccccffffcccc
def Jh : Nat := 0xcccc0000cccc0000
def Ji : Nat := 0x0000cccc0000cccc
def Jj : Nat := 0x3333000033330000
def Jk : Nat := 0x3333cccc3333cccc
def Jl : Nat := 0x0f000f000f000f00
def Jm : Nat := 0xfcfcfcfcfcfcfcfc
def Jn : Nat := 0xfffff0f0fffff0f0
def Jo : Nat := 0x0000fcfc0000fcfc
def Jp : Nat := 0x3333303033333030
def Jq : Nat := 0xffaaffaaffaaffaa
def Jr : Nat := 0xeeeeaaaaeeeeaaaa
def Js : Nat := 0x3333fcfc3333fcfc
def Jt : Nat := 0xfffffcfcfffffcfc
def Ju : Nat := 0xffccff00ffccff00
def Jv : Nat := 0xffffff00ffffff00
def Jw : Nat := 3435973836
def Jx : Nat := 4294901760
def Jy : Nat := 0xeeeeeeeeeeeeeeee
def Jz : Nat := 0xffffffff3333cccc
def JA : Nat := 0xffffaaaaffffaaaa
def JB : Nat := 0xffffffff0000cccc
def JC : Nat := 0xffffffff33330000
def JD : Nat := 0xffffffffaaaaaaaa
def JE : Nat := 0x5555555500000000
def JF : Nat := 0xffffffffcccccccc
def JG : Nat := 0xffffffffffff0000
def JH : Nat := 0xffccffccffccffcc
def JI : Nat := 0xcccc333300000000
def JJ : Nat := 0xffaaffaaaaaaaaaa
def JK : Nat := 0x0000ffaa0000ffaa
def JL : Nat := 0x3300ff003300ff00
def JM : Nat := 0x3322332233223322
def JN : Nat := 0xcccccccc00000000
def JO : Nat := 0xffff000000000000
def JP : Nat := 0x0000eeee0000eeee
def JQ : Nat := 0x3333222233332222
def JR : Nat := 0x0000ff000000ff00
def JS : Nat := 0x0000ffff00000000
def JT : Nat := 0x3333333300000000
def JU : Nat := 0xff000000ff000000
def JV : Nat := 0xffaacc88ffaacc88
def JW : Nat := 0xffffffffcccc0000
def JX : Nat := 0x00ff000000ff0000
def JY : Nat := 0xcccccccc0000cccc
def JZ : Nat := 0xccccffff00000000
def J0 : Nat := 0xffff000033330000
def J1 : Nat := 0xffff333300000000
def J2 : Nat := 0xffffffffff00ff00
def J3 : Nat := 0xf3f3fcfcf3f3fcfc
def J4 : Nat := 4294954188
def J5 : Nat := 0x2222aaaa2222aaaa
def J6 : Nat := 0xcfcccfcccfcccfcc
def J7 : Nat := 0xffff0f00ffff0f00
def J8 : Nat := 0xffffffff3333fcfc
def J9 : Nat := 0x3322ffaa3322ffaa
def Ka : Nat := 0xcccc030300000000
def Kb : Nat := 0x5555000055550000
def Kc : Nat := 0xfcfcf0f0fcfcf0f0
def Kd : Nat := 0x0000ffcc0000ffcc
def Ke : Nat := 0x0000ffff0000cccc
def Kf : Nat := 0x00ff00ff00000000
def Kg : Nat := 0x3333330033333300
def Kh : Nat := 0x3333333333330000
def Ki : Nat := 0x0000ffff0000aaaa
def Kj : Nat := 0x3300330033003300
def Kk : Nat := 0x3333333322222222
def Kl : Nat := 0x4444444444444444
def Km : Nat := 0xfc00fc00fc00fc00
def Kn : Nat := 0xff00f000ff00f000
def Ko : Nat := 0xffffffff0000fcfc
def Kp : Nat := 0xffffffff33333030
def Kq : Nat := 0x00ffff0000ffff00
def Kr : Nat := 0x00cc00cc00cc00cc
def Ks : Nat := 0xcccccfcf00000000
def Kt : Nat := 0xf000f000f000f000
def Ku : Nat := 0xf0f0fcfcf0f0fcfc
def Kv : Nat := 0xf3f3f0f0f3f3f0f0
def Kw : Nat := 0xffff030300000000
def Kx : Nat := 0xffffccccaaaa8888
def Ky : Nat := 4291624704
def Kz : Nat := 0x0000cfcc0000cfcc
def KA : Nat := 0x3333030033330300
def KB : Nat := 0xfff0f0f0fff0f0f0
def KC : Nat := 0xffffcccc00000000
def KD : Nat := 4291624908
def KE : Nat := 4294967040
def KF : Nat := 0x0000cccccccccccc
def KG : Nat := 0x33330000ffff0000
def KH : Nat := 0x5500550055005500
def KI : Nat := 0xcc88ffaacc88ffaa
def KJ : Nat := 0xccccffffcccccccc
def KK : Nat := 0xff00fc00ff00fc00
def KL : Nat := 0xffaa3322ffaa3322
def KM : Nat := 0xffccfcccffccfccc
def KN : Nat := 0xffff3333ffff0000
def KO : Nat := 0xfffffc00fffffc00
def KP : Nat := 0x5555444455554444
def KQ : Nat := 0xccccccccffffcccc
def KR : Nat := 0xcccccfcccccccfcc
def KS : Nat := 0xccccffccccccffcc
def KT : Nat := 0xddddccccddddcccc
def KU : Nat := 0xffccff0000000000
def KV : Nat := 0xffccffcc00000000
def KW : Nat := 0xffff0000ffffcccc
def KX : Nat := 0xffff0300ffff0300
def KY : Nat := 0xffff3300ffff3300
def KZ : Nat := 0xffff4444ffff4444
def K0 : Nat := 0xffffff0000000000
def K1 : Nat := 0xffffffccffffffcc
def K2 : Nat := 4278255360
def K3 : Nat := 0x00ff00cc00ff00cc
def K4 : Nat := 0x0ccc0ccc0ccc0ccc
def K5 : Nat := 0x0f0f0f0f0a0a0a0a
def K6 : Nat := 0x3333eeee3333eeee
def K7 : Nat := 0xcccccccccccc0000
def K8 : Nat := 0xff00ff0000000000
def K9 : Nat := 0xffaa0000ffaa0000
def Qa : Nat := 0xffff0000cccc0000
def Qb : Nat := 0x0f0a0f0a0f0a0f0a
def Qc : Nat := 0x1111444411114444
def Qd : Nat := 0x3333ffff00000000
def Qe : Nat := 0xcc88cc88cc88cc88
def Qf : Nat := 0xeeaaeeaaeeaaeeaa
def Qg : Nat := 0xffaaaaaaffaaaaaa
def Qh : Nat := 0x0000ffaa0000aaaa
def Qi : Nat := 0x0a0a0a0a0a0a0a0a
def Qj : Nat := 0x0f0c0f000f0c0f00
def Qk : Nat := 0x3322332222222222
def Ql : Nat := 0xa0a0a0a0a0a0a0a0
def Qm : Nat := 0xaaaaeeeeaaaaeeee
def Qn : Nat := 0xbbbbaaaabbbbaaaa
def Qo : Nat := 0xcccc8888cccc8888
def Qp : Nat := 0xccffccccccffcccc
def Qq : Nat := 0xcfcc0f00cfcc0f00
def Qr : Nat := 0xeeee0000eeee0000
def Qs : Nat := 0xffaaeeaaffaaeeaa
def Qt : Nat := 0xffff00ccffff00cc
def Qu : Nat := 0xffffeeeeffffeeee
def Qv : Nat := 0x0000330000003300
def Qw : Nat := 0x00aa00aa00aa00aa
def Qx : Nat := 0x03000f0003000f00
def Qy : Nat := 0xaa00aa00aa00aa00
def Qz : Nat := 0xaaffffaaaaffffaa
def QA : Nat := 0xf4f4f4f4f4f4f4f4
def QB : Nat := 0xfc00f000fc00f000
def QC : Nat := 0xff00cc00ff00cc00
def QD : Nat := 0xffccccccffcccccc
def QE : Nat := 0xffffffff0000eeee
def QF : Nat := 0xffffffff33332222
def QG : Nat := 0x00000f0000000f00
def QH : Nat := 0x0000ffffcccccccc
def QI : Nat := 0x003300cc003300cc
def QJ : Nat := 0x0300030003000300
def QK : Nat := 0x0f0c0f0c0f0c0f0c
def QL : Nat := 0x0f0f0f000f0f0f00
def QN : Nat := 0x0f0f0f0f0f000f00
def QO : Nat := 0x33333333ffff0000
def QP : Nat := 0x8888cccc8888cccc
def QQ : Nat := 0xaaaaaaaaffaaffaa
def QR : Nat := 0xaaaaffaaaaaaffaa
def QS : Nat := 0xbbbb0000bbbb0000
def QT : Nat := 0xbbbbeeeebbbbeeee
def QU : Nat := 0xcccc0300cccc0300
def QV : Nat := 0xcccc3300cccc3300
def QW : Nat := 0xcccccccc88888888
def QX : Nat := 0xcccccf00cccccf00
def QY : Nat := 0xccccffff8888aaaa
def QZ : Nat := 0xf0fff0fff0f0f0f0
def Q0 : Nat := 0xf5f5f0f0f5f5f0f0
def Q1 : Nat := 0xff33ffccff33ffcc
def Q2 : Nat := 0xffcc0300ffcc0300
def Q3 : Nat := 0xffccffcccccccccc
def Q4 : Nat := 0xffff0000aaaa0000
def Q5 : Nat := 0xffff3333aaaa2222
def Q6 : Nat := 0xffffcccccccccccc
def Q7 : Nat := 0xffffccccffff0000
def Q8 : Nat := 0xffffff00ffff0000
def Q9 : Nat := 4294966524
def Va : Nat := 0x0000030000000300
def Vb : Nat := 0x0000fcfcfcfcfcfc
def Vc : Nat := 0x33333030fffff0f0
def Vd : Nat := 0x3333ffcc3333ffcc
def Ve : Nat := 0x3f33cfcc3f33cfcc
def Vf : Nat := 0x5511554455115544
def Vg : Nat := 0xf5f5f4f4f5f5f4f4
def Vh : Nat := 0xfcfcfcfc0000fcfc
def Vi : Nat := 0xff00ffccff00ffcc
def Vj : Nat := 0xff33ff00ff33ff00
def Vk : Nat := 0xfff0fcf0fff0fcf0
def Vl : Nat := 0xffffcfccffffcfcc
def Vm : Nat := 0xfffff0f033333030
def Vn : Nat := 4244438268
def Vo : Nat := 4294963440
def Vp : Nat := 0x0000ccccffffcccc
def Vq : Nat := 0x0f0f0f0c0f0f0f0c
def Vr : Nat := 0x3322ffaa2222aaaa
def Vs : Nat := 0x33330000ffffcccc
def Vt : Nat := 0x3333cfcc3333cfcc
def Vu : Nat := 0x5555554455555544
def Vv : Nat := 0xaaaa8888ffffcccc
def Vw : Nat := 0xaaaaffffaaaaaaaa
def Vx : Nat := 0xbbaaffaabbaaffaa
def Vy : Nat := 0xbbbbbbbbaaaaaaaa
def Vz : Nat := 0xcc00cc00cc00cc00
def VA : Nat := 0xcccc0000cccccccc
def VB : Nat := 0xcccc0000ffff0000
def VC : Nat := 0xccccc0c0ccccc0c0
def VD : Nat := 0xcccccc00cccccc00
def VE : Nat := 0xddddddddcccccccc
def VF : Nat := 0xeeee8888eeee8888
def VG : Nat := 0xf0fff0fcf0fff0fc
def VH : Nat := 0xfcfc0000fcfc0000
def VI : Nat := 0xfcfcfcfc00000000
def VJ : Nat := 0xffaacc88aaaa8888
def VK : Nat := 0xffcc0000ffcc0000
def VL : Nat := 0xffcccc00ffcccc00
def VM : Nat := 0xfff0fff0fff0fff0
def VN : Nat := 0xffff5555ffff0000
def VO : Nat := 0xffffcccc0000cccc
def VP : Nat := 0xffffcccc33330000
def VQ : Nat := 0xfffff0f000000000
def VR : Nat := 3435974604
def VS : Nat := 3435986892
def VT : Nat := 4294902528
def VU : Nat := 4294914816
def VV : Nat := 0x00000f0a00000f0a
def VW : Nat := 0x0000332200003322
def VX : Nat := 0x0000333300000000
def VY : Nat := 0x0000ffffffff0000
def VZ : Nat := 0x00cccccc00cccccc
def V0 : Nat := 0x0302030203020302
def V1 : Nat := 0x0f00cfcc0f00cfcc
def V2 : Nat := 0x33333333cccccccc
def V3 : Nat := 0x3333ffff2222aaaa
def V4 : Nat := 0x33cc33cc33cc33cc
def V5 : Nat := 0x3f330f003f330f00
def V6 : Nat := 0x5454545454545454
def V7 : Nat := 0x88888888cccccccc
def V8 : Nat := 0xaaaa0000ffff0000
def V9 : Nat := 0xaaaaaaaaeeeeeeee
def Xa : Nat := 0xaaaaaaaaffffaaaa
def Xb : Nat := 0xaaaabbbbaaaaaaaa
def Xc : Nat := 0xaaffaaaaaaffaaaa
def Xd : Nat := 0xbbaabbaabbaabbaa
def Xe : Nat := 0xcc00cccccc00cccc
def Xf : Nat := 0xcc88cc8888888888
def Xg : Nat := 0xcc88cf8acc88cf8a
def Xh : Nat := 0xcccc0f00cccc0f00
def Xi : Nat := 0xcccccfcf0000cccc
def Xj : Nat := 0xccccff00ccccff00
def Xk : Nat := 0xcfcc0300cfcc0300
def Xl : Nat := 0xeeeebbbbaaaaaaaa
def Xm : Nat := 0xeeeeeeeeaaaaaaaa
def Xn : Nat := 0xf0f0f0f0fcfcfcfc
def Xo : Nat := 0xf0f0f0f0fffff0f0
def Xp : Nat := 0xf0fcf0fcf0fcf0fc
def Xq : Nat := 0xf0fff0f0f0fff0f0
def Xr : Nat := 0xfc00fc00fcfcfcfc
def Xs : Nat := 0xfca8fca8fca8fca8
def Xt : Nat := 0xfcf0fcf0fcf0fcf0
def Xu : Nat := 0xfcfcfcfca8a8a8a8
def Xv : Nat := 0xfcfcfcfcf0f0f0f0
def Xw : Nat := 0xfcfcfcfcfc00fc00
def Xx : Nat := 0xff00f000fffff0f0
def Xy : Nat := 0xff330000ff330000
def Xz : Nat := 0xffaa0000aaaa0000
def XA : Nat := 0xffaa0302ffaa0302
def XB : Nat := 0xffaaf0a0ffaaf0a0
def XC : Nat := 0xffcc3300ffcc3300
def XD : Nat := 0xffccfc00ffccfc00
def XE : Nat := 0xffff030333330000
def XF : Nat := 0xffffaaaaaaaaaaaa
def XG : Nat := 0xffffcc00ffffcc00
def XH : Nat := 0xffffccccff00cc00
def XI : Nat := 0xfffff0f0aaaaa0a0
def XJ : Nat := 0xfffff0f0f0f0f0f0
def XK : Nat := 0xfffff0f0ff00f000
def XL : Nat := 0xfffffcfc00000000
def XM : Nat := 0xffffffffffffcccc
def XN : Nat := 4294967244
def XO : Nat := 0x0000333300002222
def XP : Nat := 0x0000eeaa0000eeaa
def XQ : Nat := 0x0000f4f40000f4f4
def XR : Nat := 0x0000ffaacccceeee
def XS : Nat := 0x000c0c0c000c0c0c
def XT : Nat := 0x00cc00cccccccccc
def XU : Nat := 0x00ee00aa00ee00aa
def XV : Nat := 0x00f000f000f000f0
def XW : Nat := 0x00ff0000ffff0000
def XX : Nat := 0x0c0c0c0c0c0c0c0c
def XY : Nat := 0x0f0e0f0a0f0e0f0a
def XZ : Nat := 0x1100550011005500
def X0 : Nat := 0x1111554411115544
def X1 : Nat := 0x3030303030303030
def X2 : Nat := 0x3131303031313030
def X3 : Nat := 0x3322222233222222
def X4 : Nat := 0x33223322ffff2222
def X5 : Nat := 0x3322eeaa3322eeaa
def X6 : Nat := 0x3333ffff0000cccc
def X7 : Nat := 0x3333ffff33330000
def X8 : Nat := 0x5050505050505050
def X9 : Nat := 0x5555505055555050
def Ya : Nat := 0x5555550055555500
def Yb : Nat := 0x8888888888888888
def Yc : Nat := 0xa0aaa0aaa0aaa0aa
def Yd : Nat := 0xaa0aaa0aaa0aaa0a
def Ye : Nat := 0xaaa0aaa0aaa0aaa0
def Yf : Nat := 0xaaaaaaaaffffeeee
def Yg : Nat := 0xaaaafefeaaaafefe
def Yh : Nat := 0xbbaacc88bbaacc88
def Yi : Nat := 0xbbbbbababbbbbaba
def Yj : Nat := 0xcc00ff00cc00ff00
def Yk : Nat := 0xcc88ffaa8888aaaa
def Yl : Nat := 0xcccc0044cccc0044
def Ym : Nat := 0xcccc00cccccc00cc
def Yn : Nat := 0xcccccfcc00000000
def Yo : Nat := 0xcccccfcf88888a8a
def Yp : Nat := 0xccccdddd00000000
def Yq : Nat := 0xccccffcc00000000
def Yr : Nat := 0xccccffeeccccffee
def Ys : Nat := 0xccccffff0000cccc
def Yt : Nat := 0xccccffffcccc0000
def Yu : Nat := 0xccdd0000ccdd0000
def Yv : Nat := 0xccff0000ccff0000
def Yw : Nat := 0xdddddcdcdddddcdc
def Yx : Nat := 0xee00aa00ee00aa00
def Yy : Nat := 0xeeeeababaaaaaaaa
def Yz : Nat := 0xf000fc00f000fc00
def YA : Nat := 0xf0f0f0f0fffffcfc
def YB : Nat := 0xf0fef0faf0fef0fa
def YC : Nat := 0xf1f1f4f4f1f1f4f4
def YD : Nat := 0xf300f000f300f000
def YE : Nat := 0xfcfcfc00fcfcfc00
def YF : Nat := 0xff003300ff003300
def YG : Nat := 0xff00cc00ffffcccc
def YH : Nat := 0xff00fc00fffffcfc
def YI : Nat := 0xff00fffcff00fffc
def YJ : Nat := 0xff33ff30ff33ff30
def YK : Nat := 0xffaa3322aaaa2222
def YL : Nat := 0xffaaccccffaacccc
def YM : Nat := 0xffaafca8ffaafca8
def YN : Nat := 0xffbbcc88ffbbcc88
def YO : Nat := 0xffccf0c0ffccf0c0
def YP : Nat := 0xffccff00cccc0000
def YQ : Nat := 0xffccff03ff00ff00
def YR : Nat := 0xffeeeeaaffeeeeaa
def YS : Nat := 0xffeeff88ffeeff88
def YT : Nat := 0xffeeffaaffeeffaa
def YU : Nat := 0xfffafcf8fffafcf8
def YV : Nat := 0xfffcfcfcfffcfcfc
def YW : Nat := 0xffff030000000000
def YX : Nat := 0xffff0303aaaa0202
def YY : Nat := 0xffff111100000000
def YZ : Nat := 0xffff330000000000
def Y0 : Nat := 0xffff3322ffff3322
def Y1 : Nat := 0xffff333333330000
def Y2 : Nat := 0xffff3333cccc0000
def Y3 : Nat := 0xffff5454ffff5454
def Y4 : Nat := 0xffffeeeeaaaaaaaa
def Y5 : Nat := 0xfffffcfcaaaaa8a8
def Y6 : Nat := 0xfffffcfcf0f0f0f0
def Y7 : Nat := 0xfffffcfcfafaf8f8
def Y8 : Nat := 0xfffffcfcff00fc00
def Y9 : Nat := 0xffffffcc00000000
def Za : Nat := 0xffffffff3333eeee

def s0_T : Nat := 0x1818181818181818
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 (ofL [65]) (ofL [4095]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14,15]]
def s0_d_2 : List (List Nat) := [[Qi,X8,Jc],[XX,X1,Jb],[0x2a2a2a2a2a2a2a2a,Jc,Jf],[0x3232323232323232,Jb,Jf],[0x4c4c4c4c4c4c4c4c,Jb,Jf],[V6,Jc,Jf],[Yb,Jy,Jf],[0xa8a8a8a8a8a8a8a8,Jc,Jf],[Jb,0xb0b0b0b0b0b0b0b0,Jc],[Jb,0xc8c8c8c8c8c8c8c8,Jf],[Jb,Jc,0xd0d0d0d0d0d0d0d0],[Jb,Jc,0xf2f2f2f2f2f2f2f2],[Jb,Jc,QA],[Jb,0xecececececececec,Jf],[Jc,0xeaeaeaeaeaeaeaea,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[Qi,Jb,Jc,Jf],[XX,Jb,Jc,Jf],[0x2222222222222222,Jb,Jc,Jf],[X1,Jb,Jc,Jf],[Kl,Jb,Jc,Jf],[X8,Jb,Jc,Jf],[Yb,Jb,Jc,Jf],[Ql,Jb,Jc,Jf],[Jb,0xc0c0c0c0c0c0c0c0,Jc,Jf],[Jb,Jc,Jy,Jf],[Jb,Jc,Jf,0xfafafafafafafafa],[Jb,Jc,Jf,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 19 [0x52b2081b1a0b104b,1732846395]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 13 [0x0410b860a753921b]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 0xe8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64,128]
def s1_QM : List Nat := [1,2,4,16]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0xacacacacacacacac
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0xacc4acc4acc4acc4
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (52428,5,[2,3,0],true) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(52428,5,[2,3,0],true),(43690,4,[1,2,3],false),(61680,3,[0,1,3],false),(65280,3,[0,1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,s3_s_2,s3_s_3,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(1,[]),(0,[(0,0,1)]),(0,[(0,1,2)]),(0,[(0,0,2)]),(0,[]),(0,[(3,0,1)]),(0,[(2,0,1)]),(0,[(0,0,1),(1,0,1)]),(0,[(3,1,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1),(3,3,2)]),(0,[(3,0,1),(3,3,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,6,7,10,11,13,15],[0,1,3,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,64,128,1024,2048,8192,32768]
def s3_QM : List Nat := [1,2,8,16,32,256,512,4096,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 15 15 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,16,15,18,17,19,3,20,21,23,4,5,7,22],[24,26,6,8,10,11,14,25,27,30,34,9,12,13,28,29],[31,32,33,35,36,37]]
def s3_d_2 : List (List Nat) := [[Qw,K4,Ql],[Qi,K4,Qy],[0xa00aa00aa00aa00a,Jc,Kt]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[Qw,K4,Jb,Jf],[Qw,Ql,Jc,Kt],[Qi,K4,Jb,Ja],[Qi,Qy,Jc,Kt],[K4,Ql,Jb,Ja],[K4,Qy,Jb,Jf],[K4,Jb,Kt,VM],[0x0ff00ff00ff00ff0,Jb,Jc,Kt],[0x4ccc4ccc4ccc4ccc,Jb,Jf,Ja],[Ye,Jb,Jc,Kt]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 8 [1665348677]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 10 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[Qw,Ql,Jc,Jf,Ja],[Qw,Jb,Jc,Kt,Jf],[XV,Qy,Jb,Jc,Jf],[Qi,Qy,Jc,Jf,Ja],[Qi,Jb,Jc,Kt,Ja],[0x0aaa0aaa0aaa0aaa,Jb,Jc,Jf,Ja],[K4,Jb,Kt,Jf,Ja],[K4,Jb,Jf,Ja],[Jl,Ql,Jb,Jc,Ja],[0x50f050f050f050f0,Jb,Jc,Jf,Ja],[0x5f005f005f005f00,Jb,Jc,Jf,Ja],[0xa000a000a000a000,Jb,Jc,Jf,Ja],[Ql,Jb,Jc,Kt,Ja],[Yc,Jb,Jc,Jf,Ja],[Yc,Jc,Jf,Ja],[Qy,Jb,Jc,Kt,Jf],[Yd,Jb,Jc,Jf,Ja],[Yd,Jc,Jf,Ja],[Ye,Jb,Jc,Jf,Ja],[Jb,Jc,Kt,VM],[Jb,Jc,0xf050f050f050f050,Jf,Ja],[Jb,Jc,Jf,0xf500f500f500f500,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 10) (nx := s3_x_3) (decHints s3_P 35 [0x967a8655024331cb,0xc951bb7300bbb024,0x000004ba0c5b5b02]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 22 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[Qw,Jb,Jc,Jf,Ja],[XV,Jb,Jc,Jf,Ja],[Qi,Jb,Jc,Jf,Ja],[Jl,Jb,Jc,Jf,Ja],[Ql,Jb,Jc,Jf,Ja],[Qy,Jb,Jc,Jf,Ja],[Jb,Jc,Kt,Jf,Ja],[Jb,Jc,Jf,Ja,VM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 22) (nx := s3_x_4) (decHints s3_P 102 [0x9b20428c109b20ac,0x8b60808b6c5c0203,0xab5219c01ab21010,0xb10b813b4c3c1217,0x122bcb06b22b1013,0x5b16b1b00bdb2b42,0x926b6eb1b20521b2,0x1fb0104ba83eb7db,0x000003bfb011c27c]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 8 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[Jb,Jc,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 8) (nx := s3_x_5) (decHints s3_P 12 [0x534ba7b496277b0b]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 1 = s3_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 0x6666666666666666
def s4_R : List Nat := [0,1]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0xacc0acc0acc0acc0
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (17476,3,[2,3],false) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(43690,4,[1,2,3],false),(61680,3,[0,1,3],false),(65280,3,[0,1,2],false),(17476,3,[2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,s5_s_2,s5_s_3,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[6,7,10,11,13,15],[0,1,2,3,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [64,128,1024,2048,8192,32768]
def s5_QM : List Nat := [1,2,4,8,16,32,256,512,4096,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 4 4 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,1,4,5,3]]
def s5_d_3 : List (List Nat) := [[K4,Jb,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[Jb,Jc,Kt,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 6 [2294020]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 1 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[Jb,Jc,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 1) (nx := s5_x_4) (decHints s5_P 9 [22062104836]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 0x0ee20ee20ee20ee2
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (255,3,[2,0,1],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (34952,3,[2,3],false) := mkSlice (w := 3) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(255,3,[2,0,1],false),(3855,3,[3,0,1],false),(34952,3,[2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,5,6,7,9,10,11],[0,2,3,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,32,64,128,512,1024,2048]
def s6_QM : List Nat := [1,4,8,16,256,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,3,0,2,4]]
def s6_d_4 : List (List Nat) := [[Jb,Jc,Jf,Ja,VM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 1 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[Jb,Jc,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 1) (nx := s6_x_4) (decHints s6_P 5 [4900]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 0x03c203c203c203c2
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,64,128,256,512]
def s7_QM : List Nat := [1,4,8,16,32,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1]]
def s7_d_5 : List (List Nat) := [[Jb,Jc,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0xaafcfc04aafcfc04
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (3435973836,6,[2,3,4,0],true) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (202116108,5,[3,4,0],true) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (21845,3,[3,1,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SliceProp true s8_R s8_T (5570645,3,[4,1,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_9 : SliceProp true s8_R s8_T (251662080,3,[0,1,4],false) := mkSlice (w := 8) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_10 : SliceProp true s8_R s8_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_11 : SliceProp true s8_R s8_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_12 : SliceProp true s8_R s8_T (858980352,3,[0,2,3],false) := mkSlice (w := 16) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_13 : SliceProp true s8_R s8_T (269488144,3,[3,4],false) := mkSlice (w := 4) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_14 : SliceProp true s8_R s8_T (1077952576,3,[3,4],false) := mkSlice (w := 6) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(252645135,7,[0,1,3,4],false),(858993459,6,[0,2,3,4],false),(1431655765,6,[1,2,3,4],false),(3435973836,6,[2,3,4,0],true),(202116108,5,[3,4,0],true),(168430090,4,[1,3,4],false),(572662306,4,[2,3,4],false),(21845,3,[3,1,2],false),(5570645,3,[4,1,2],false),(251662080,3,[0,1,4],false),(252641280,3,[0,1,3],false),(855651072,3,[0,2,4],false),(858980352,3,[0,2,3],false),(269488144,3,[3,4],false),(1077952576,3,[3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,s8_s_3,s8_s_4,s8_s_5,s8_s_6,s8_s_7,s8_s_8,s8_s_9,s8_s_10,s8_s_11,s8_s_12,s8_s_13,s8_s_14,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(7,[]),(12,[]),(14,[]),(9,[]),(8,[]),(6,[]),(0,[(0,2,3)]),(2,[]),(10,[]),(4,[]),(0,[(0,2,3),(1,2,3)]),(11,[]),(3,[(0,1,2)]),(0,[(0,2,3),(3,4,1)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(0,[]),(2,[(1,2,3)]),(1,[]),(3,[(0,1,2),(1,1,2)]),(1,[(0,2,3)]),(13,[]),(3,[(3,1,2)]),(3,[(1,1,2)]),(0,[(1,2,3),(0,2,3),(3,5,4)]),(0,[(0,2,3),(1,2,3),(3,4,1)]),(0,[(0,2,3),(1,2,3),(1,4,1)]),(3,[(2,1,2)]),(0,[(0,2,3),(1,4,1)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,10,11,12,13,14,15,18,19,20,21,22,23,25,27,29,31],[0,1,3,4,5,6,7,8,9,16,17,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s8_QM : List Nat := [1,2,8,16,32,64,128,256,512,65536,131072,16777216,67108864,268435456,1073741824]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 31 31 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,2,5,4,6,3,8,9,12,31,7,13,19,33,37],[10,11,32,34,36,16,17,20,22,39,43,44,15,38,41,14],[25,35,18,21,23,24,26,29,30,40,42,27,28,45,46,47],[48,52,53,54,55,49,50,51,56,57,58,59,60,61,62,63],[64,65]]
def s8_d_3 : List (List Nat) := [[Qz,Jc,KB,Jv],[Qz,Jf,QD,Jv]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[XS,Jb,JU,KB,Jv],[Kq,0xaa0000aaaa0000aa,Jc,Jf,Jv],[Kq,Jb,Jc,KB,Jv],[Kq,Jb,Jf,QD,Jv],[Kq,Qz,Jc,Jf,JU],[Kq,Qz,Jc,Jf,Ja],[Kq,Qz,Jc,Jf,Je],[Kq,Qz,Jc,Jf,Jv],[Jb,JU,KB,YV,Jv],[Qz,Jc,Jf,JU,Jv]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 7 [0x0000a7b0d7ba1d3b]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 10 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[JR,Xc,Jc,Jf,Ja,Je],[XS,Jb,JU,Ja,KB,Je],[VZ,Jb,Jf,JU,Jv],[JX,QR,Jc,Jf,Ja,Je],[Kq,Jb,Jc,Jf,JU],[Kq,Jb,Jc,Jf,JU,Jv],[Kq,Jb,Jc,Jf,Ja],[Kq,Jb,Jc,Jf,Ja,Je],[Kq,Jb,Jc,Jf,Je],[Kq,Jb,Jc,Jf,Jv],[Ya,Jb,Jc,Jf,JU,Jv],[Jb,Jc,JU,KB,Jv],[Jb,Jc,Ja,KB,Je,Jv],[Jb,Jf,JU,QD,Jv],[Jb,JU,Ja,KB,YV,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 10) (nx := s8_x_4) (decHints s8_P 45 [0x6c31202a0ddc013c,0xbc39b43b28bec0bc,0xaeb07b2cbc04b201,0xc5b8b021d08c3b04,3764]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 15 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[JR,JX,Jb,Jc,Jf,Ja],[JR,JX,Jb,Jc,Jf,Ja,Je],[JR,JX,Jb,Jc,Jf,Je],[JR,Kb,Jb,Jc,Jf,Ja,Je],[JR,0xaaaa00aaaaaa00aa,Jc,Jf,Ja,Je],[JR,Jb,Jc,Jf,JU,Je],[JR,Jb,Jc,Jf,Ja,Jv],[JR,QR,Jc,Jf,Ja,Je],[JK,Jb,Jc,Jf,Ja,Je],[VZ,Jb,Jf,JU,Ja,Je],[JX,KH,Jb,Jc,Jf,Ja,Je],[JX,0xaa00aaaaaa00aaaa,Jc,Jf,Ja,Je],[JX,Jb,Jc,Jf,JU,Ja],[JX,Jb,Jc,Jf,Je,Jv],[JX,Xc,Jc,Jf,Ja,Je],[0x00ff00aa00ff00aa,Jb,Jc,Jf,Ja,Je],[KH,Jb,Jc,Jf,Ja,Je,Jv],[Kb,Jb,Jc,Jf,Ja,Je,Jv],[Ya,Jb,Jc,Jf,Ja,Je,Jv],[0xaa00ff00aa00ff00,Jb,Jc,Jf,Ja,Je],[Jb,0xaaff0000aaff0000,Jc,Jf,Ja,Je],[Jb,Jc,Jf,JU,Ja,Je,Jv],[Jb,Jc,Jf,JU,Ja,Jv],[Jb,Jc,Jf,JU,Je,Jv],[Jb,Jc,Jf,JU,Jv],[Jb,Jc,Jf,0xff00aa00ff00aa00,Ja,Je],[Jb,Jc,Jf,Ja,0xff55ff00ff55ff00,Je],[Jb,Jc,Jf,Ja,K9,Je],[Jb,Jc,Jf,Ja,Je,0xffff5500ffff5500],[Jb,Jc,JU,Ja,KB,Je],[Jb,Jc,Ja,KB,Je],[Jb,Jf,JU,Ja,QD,Je],[QR,Jc,Jf,Ja,Je],[Xc,Jc,Jf,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 15) (nx := s8_x_5) (decHints s8_P 239 [0x23a08b2c434b433d,0x808213012b802eb0,0x34126b2386b30b23,0x4131315212383826,0xb0924c9c04c01b4c,0x6b010404910612b3,0x104049608146b404,0x13c2013101010154,0x0101013135020153,0x2c8fb25c31602b15,0x080804b439343434,0x6b3c206b28ceb202,0x9bfc6b203b20c8c0,0x514201510151ec6c,0xc09c606304312131,0xb36fc0300b7b2d39,0xdb3dc60dc1b00b0f,0x01518b231510c030,164]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 34 = s8_d_6.length := rfl
def s8_d_7 : List (List Nat) := [[JR,Jb,Jc,Jf,Ja,Je],[JX,Jb,Jc,Jf,Ja,Je],[KH,Jb,Jc,Jf,Ja,Je],[Kb,Jb,Jc,Jf,Ja,Je],[Jb,Jc,Jf,JU,Ja,Je],[Jb,Jc,Jf,Ja,Jq,Je],[Jb,Jc,Jf,Ja,Je,JA],[Jb,Jc,Jf,Ja,Je,Jv]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 34) (nx := s8_x_6) (decHints s8_P 231 [0xc31240f12c36260f,0x20b9b3bb52cc5276,0xbb8b23bb2cc21c4b,0x7b4b29b3bb232cc2,0xc01050f12d0603ba,0x01c0c4ab59ac507f,0xb03c40ab9ac00bfb,0x7b0c4fb0ab09ac9a,0x7171cd00f56153ba,0x17bded153c4d3151,0xbdb1b8b5d0151717,0xbdb0b03106010600,0xb31bcbecdb5b30f1,0x10f0b1bdb1b03db1,0xd6dabfb0bb9b320f,0x51717fb09b39d8d7,0x51717ebfd1434361,0x1c25c2b3d1dd0201,0x2b122b5d22b4d42b,0x1c5c525c5291c1ad,0xab0c44b29d8d7d6d,79409676]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 8 = s8_d_7.length := rfl
def s8_d_8 : List (List Nat) := [[Jb,Jc,Jf,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 8) (nx := s8_x_7) (decHints s8_P 24 [0x4b3b9b77ccb5b7eb,0x5bcb5bcb5bcb7c8b,0x0007ba2c6c7c5bcb]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
def s8_x_8 := toC16 s8_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_8 : 1 = s8_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 0xaaccccc4aaccccc4
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(252645135,7,[0,1,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,6,7,10,11,14,15,18,19,22,23,25,27,29,31],[0,1,3,4,5,8,9,12,13,16,17,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,64,128,1024,2048,16384,32768,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s9_QM : List Nat := [1,2,8,16,32,256,512,4096,8192,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_7 : List (List Nat) := [[Jb,Jc,Jf,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1]) s9_cfg (LevelN_nil true s9_T 6) rfl rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 1 = s9_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 0xeac8eac8eac8eac8
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s10_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[Jb,Jc,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0xfeeafce8feeafce8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (252645135,4,[0,1,3,4],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (255,4,[0,1,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(252645135,4,[0,1,3,4],false),(858993459,4,[0,2,3,4],false),(255,4,[0,1,2],false),(1431633920,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,s11_s_2,s11_s_3,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,6,7,10,11,12,13,14,15,17,19,21,22,23,25,26,27,28,29,30,31],[0,1,2,4,8,9,16,18,20,24])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_QM : List Nat := [1,2,4,16,256,512,65536,262144,1048576,16777216]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,0,2,4,5,3]]
def s11_d_4 : List (List Nat) := [[0x00fc00fc00fc00fc,Jb,Jc,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 1 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[Jb,Jc,Jf,Jm,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 1) (nx := s11_x_4) (decHints s11_P 6 [77860]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[Jb,Jc,Jf,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 1) (nx := s11_x_5) (decHints s11_P 10 [4311889172]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 1 = s11_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 0xeac8eacaeac8eaca
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (255,3,[1,0,2],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(4294901760,4,[0,1,2,3],false),(255,3,[1,0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,2,4,5,8,10,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s12_QM : List Nat := [1,4,16,32,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4]]
def s12_d_4 : List (List Nat) := [[Qw,Jb,Jc,Jf,Je],[Jb,Jc,Jf,JH,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 2 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[Jb,Jc,Jf,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 2) (nx := s12_x_4) (decHints s12_P 10 [4311945732]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 0x0188018801880188
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(3855,5,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,128,256]
def s13_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 8191 3 13 8192 (ofL [67117057]) (ofL [549755813887]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1]]
def s13_d_5 : List (List Nat) := [[Jb,Jc,Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def stop_T : Nat := 0xffeefc883322fd88
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,0,8),(4,1,17),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,9,[5,3,0,1,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,8,[5,3,2,1,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446744069414584320,7,[3,1,4,0,2],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (361700864190383365,7,[5,3,1,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,6,[3,1,0,2,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3689348814741910323,6,[3,4,0,2,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (252645135,6,[3,0,1,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4222189076152335,6,[5,0,1,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (67555025218437360,6,[5,0,1,4],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1080880403494997760,6,[0,1,4,5],true) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6124988953138320640,6,[1,4,2,5],true) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (360293467831665920,5,[1,4,5],true) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (281470681743360,4,[1,3,2,0],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3689348813882916864,4,[3,4,0,2],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (67555025202708480,4,[0,1,4],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (361700864106168320,4,[1,3,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3855,3,[1,3,0],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (50529027,3,[4,3,0],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4222124651642880,3,[5,0,1],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (54044020174749888,3,[5,0,4],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (67553994426286080,3,[5,0,1],false) := mkSlice (w := 20) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (289360691352306692,3,[5,3,4],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (361695345157406720,3,[5,3,1],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4629771061636907072,3,[5,3,4],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (5787125522518507520,3,[5,3,1],false) := mkSlice (w := 20) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (10485920,3,[1,4],false) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (167774720,3,[1,4],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592571150095,9,[5,3,0,1,4],false),(6148914691236517205,8,[5,3,2,1,4],false),(18446744069414584320,7,[3,1,4,0,2],false),(361700864190383365,7,[5,3,1,4],false),(281470681808895,6,[3,1,0,2,5],false),(3689348814741910323,6,[3,4,0,2,5],false),(252645135,6,[3,0,1,4],false),(4222189076152335,6,[5,0,1,4],false),(67555025218437360,6,[5,0,1,4],false),(1080880403494997760,6,[0,1,4,5],true),(6124988953138320640,6,[1,4,2,5],true),(360293467831665920,5,[1,4,5],true),(281470681743360,4,[1,3,2,0],false),(3689348813882916864,4,[3,4,0,2],false),(67555025202708480,4,[0,1,4],false),(361700864106168320,4,[1,3,4],false),(3855,3,[1,3,0],false),(50529027,3,[4,3,0],false),(4222124651642880,3,[5,0,1],false),(54044020174749888,3,[5,0,4],false),(67553994426286080,3,[5,0,1],false),(289360691352306692,3,[5,3,4],false),(361695345157406720,3,[5,3,1],false),(4629771061636907072,3,[5,3,4],false),(5787125522518507520,3,[5,3,1],false),(10485920,3,[1,4],false),(167774720,3,[1,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(25,[]),(19,[]),(24,[]),(26,[]),(17,[]),(14,[]),(4,[]),(11,[]),(16,[]),(5,[]),(13,[]),(8,[]),(15,[]),(18,[]),(11,[(0,0,1)]),(12,[]),(21,[]),(6,[]),(8,[(0,2,3)]),(5,[(2,0,3)]),(0,[(0,3,4),(1,3,4)]),(5,[(1,1,3)]),(2,[]),(11,[(0,0,1),(1,0,1)]),(11,[(3,0,1)]),(11,[(1,0,1)]),(11,[(2,0,1)]),(0,[(3,3,4)]),(3,[(2,2,3)]),(6,[(1,2,3)]),(4,[(2,0,3)]),(4,[(1,1,3)]),(3,[]),(3,[(0,2,3)]),(3,[(3,2,3)]),(7,[]),(2,[(1,1,2)]),(0,[(1,3,4),(0,3,4),(3,6,5)]),(1,[(1,3,4)]),(0,[(0,3,4),(1,3,4),(3,5,6),(1,7,0)]),(1,[(0,3,4),(1,3,4)]),(0,[(2,3,4)]),(0,[(1,3,4)]),(23,[]),(9,[(3,1,2),(1,4,3)]),(9,[(2,1,2),(1,4,3)]),(0,[(0,3,4)]),(0,[(2,3,4),(3,3,4)]),(20,[]),(1,[(0,3,4),(3,5,1)]),(22,[]),(1,[(0,3,4),(1,3,4),(3,5,6)]),(0,[(0,3,4),(1,5,2)]),(0,[(3,3,4),(1,5,0)]),(0,[(2,3,4),(1,5,0)]),(0,[(0,3,4),(1,5,2),(1,3,4)]),(0,[(0,3,4),(1,3,4),(3,5,6),(3,7,0)]),(1,[(1,2,3),(1,5,4)]),(0,[]),(1,[(3,3,4),(3,5,0)]),(1,[(2,3,4),(3,5,0)]),(1,[(0,3,4),(1,3,4),(1,6,2)]),(1,[(2,0,4)]),(1,[(2,0,3)]),(0,[(3,3,4),(1,3,4)]),(8,[(0,2,3),(3,4,1)]),(0,[(2,3,4),(1,3,4)]),(1,[(1,3,4),(0,3,4),(1,5,2),(3,6,7)]),(0,[(3,3,4),(3,5,0)]),(0,[(2,3,4),(3,5,0)]),(0,[(0,3,4),(1,5,1),(1,3,4)]),(0,[(3,0,3),(3,5,4)]),(0,[(3,0,4),(3,5,3)]),(0,[(1,3,4),(2,5,0)]),(0,[(1,3,4),(1,0,2),(0,5,6)]),(1,[(0,0,4)]),(0,[(3,0,3)]),(1,[(1,3,4),(0,5,0)]),(0,[(3,0,4)]),(0,[(3,2,3),(1,5,4)]),(0,[(3,2,4),(1,5,3)]),(1,[(0,0,3)]),(1,[(0,3,4),(1,3,4),(3,5,6),(3,7,0)]),(0,[(1,3,4),(0,3,4),(1,6,1),(3,6,5),(1,8,0)]),(0,[(1,3,4),(0,3,4),(3,6,5),(1,6,1)]),(1,[(0,3,4),(1,3,4),(3,5,1)]),(0,[(3,0,4),(1,5,3)]),(0,[(3,0,3),(1,5,4)]),(0,[(3,0,3),(1,3,4)]),(0,[(3,0,4),(1,3,4)]),(0,[(0,3,4),(1,5,1)]),(0,[(1,0,2),(2,5,4)]),(0,[(1,0,2),(2,5,3)]),(0,[(1,3,4),(1,0,2)]),(1,[(0,0,4),(1,5,2)]),(1,[(0,0,3),(1,5,2)]),(0,[(0,3,4),(1,3,4),(2,6,0)]),(0,[(1,3,4),(0,3,4),(1,6,2),(3,6,5),(1,8,0)]),(0,[(1,3,4),(0,3,4),(3,6,5),(1,6,2)]),(0,[(1,0,4),(2,5,3)]),(0,[(1,0,3),(2,5,4)]),(0,[(0,3,4),(1,3,4),(1,0,2),(0,6,7)]),(1,[(0,3,4),(1,3,4),(0,6,0)]),(1,[(0,0,3),(3,5,4)]),(0,[(1,0,3)]),(1,[(0,3,4),(3,5,1),(2,6,2)]),(0,[(0,3,4),(1,3,4),(3,5,1)]),(0,[(1,0,4)]),(7,[(3,2,3)]),(1,[(0,0,4),(3,5,3)]),(1,[(0,0,1),(3,5,4)]),(1,[(0,0,1),(3,5,3)]),(0,[(1,0,4),(0,5,3)]),(0,[(0,3,4),(1,3,4),(3,5,1),(1,7,2)]),(0,[(0,3,4),(3,5,1),(1,6,2)]),(0,[(0,3,4),(3,5,2),(3,5,1)]),(0,[(1,0,3),(0,5,4)]),(1,[(1,2,4),(2,5,3),(3,6,0)]),(0,[(3,3,4),(1,0,2),(3,5,6)]),(0,[(2,3,4),(1,0,2),(3,5,6)]),(2,[(1,1,2),(2,5,3)]),(1,[(2,0,4),(0,3,4)]),(1,[(2,0,3),(0,3,4)]),(0,[(0,3,4),(1,3,4),(1,0,2)]),(1,[(0,3,4),(3,5,0)]),(0,[(1,0,2),(0,5,4)]),(1,[(1,2,3),(2,5,4),(3,6,0)]),(0,[(1,0,2),(0,5,3)]),(0,[(0,3,4),(1,3,4),(3,5,2)]),(0,[(0,3,4),(1,1,2),(3,5,6)]),(0,[(0,3,4),(3,5,1)]),(7,[(0,2,3)]),(1,[(0,3,4),(3,5,1),(1,2,4),(1,7,3)]),(1,[(2,0,3),(3,5,4)]),(0,[(0,3,4),(1,5,2),(3,6,1)]),(0,[(0,3,4),(1,5,2),(1,6,1)]),(0,[(0,3,4),(1,5,2),(1,3,4),(3,6,1)]),(0,[(0,3,4),(1,5,2),(1,3,4),(1,6,1)]),(0,[(2,3,4),(3,3,4),(1,6,0)]),(0,[(3,0,4),(2,3,4)]),(0,[(3,0,3),(3,3,4)]),(0,[(2,3,4),(3,3,4),(1,5,0)]),(0,[(3,3,4),(1,0,2),(0,6,3)]),(1,[(3,3,4),(0,0,3)]),(0,[(2,3,4),(1,0,2),(0,6,4)]),(1,[(2,3,4),(0,0,4)]),(0,[(0,3,4),(1,0,2),(2,6,4)]),(0,[(0,3,4),(1,0,2),(2,6,3)]),(0,[(0,3,4),(1,0,2),(3,5,6)]),(1,[(2,0,4),(3,5,3)]),(10,[(3,0,1),(1,4,3)]),(0,[(3,3,4),(0,3,4)]),(0,[(2,1,2),(1,3,4)]),(0,[(2,1,2),(0,3,4),(1,3,4)]),(0,[(2,1,2),(0,3,4),(1,3,4),(3,6,7)]),(0,[(2,1,2),(0,3,4),(1,6,2),(1,3,4)]),(0,[(0,3,4),(1,1,2),(1,3,4),(3,5,7)]),(0,[(0,3,4),(1,3,4),(1,1,2),(3,5,7)]),(0,[(0,3,4),(1,5,2),(1,1,2),(1,3,4)]),(0,[(0,3,4),(1,1,2),(3,5,6),(1,5,2)]),(0,[(1,3,4),(0,3,4),(1,1,2),(3,6,7),(1,6,2)]),(0,[(1,1,2),(1,3,4)]),(0,[(0,3,4),(1,1,2),(1,3,4)]),(0,[(1,1,2),(1,0,2),(2,6,4)]),(0,[(1,1,2),(1,0,2),(2,6,3)]),(0,[(1,1,2),(3,3,4),(1,0,2),(3,6,7)]),(0,[(1,1,2),(2,3,4),(1,0,2),(3,6,7)]),(0,[(1,1,2),(1,3,4),(1,0,2)]),(0,[(0,3,4),(1,1,2),(1,0,2),(2,7,4)]),(0,[(0,3,4),(1,1,2),(1,0,2),(2,7,3)]),(0,[(0,3,4),(1,1,2),(1,3,4),(1,0,2)]),(0,[(1,1,2),(0,3,4),(1,0,2),(3,6,7)]),(0,[(1,0,2),(2,5,4),(0,3,4),(1,1,2),(3,7,8)]),(0,[(1,0,2),(0,3,4),(1,1,2),(3,6,7)]),(0,[(0,3,4),(1,1,2),(3,5,6),(1,0,2),(2,8,3)]),(0,[(1,2,4),(0,3,4),(1,1,2),(3,6,7)]),(10,[(2,0,1),(1,4,3)]),(0,[(2,3,4),(0,3,4)]),(0,[(1,2,3),(0,3,4),(1,1,2),(3,6,7)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,8,10,11,12,13,14,15,17,21,24,25,28,29,35,39,42,43,44,45,46,47,49,50,51,53,54,55,56,57,58,59,60,61,62,63],[0,1,2,4,5,6,9,16,18,19,20,22,23,26,27,30,31,32,33,34,36,37,38,40,41,48,52])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,128,256,1024,2048,4096,8192,16384,32768,131072,2097152,16777216,33554432,268435456,536870912,34359738368,549755813888,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,16,32,64,512,65536,262144,524288,1048576,4194304,8388608,67108864,134217728,1073741824,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,1099511627776,2199023255552,281474976710656,4503599627370496]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 179 179 134217727 37 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,5,2,3,4,6,8,7,9,13,10,12,11,15,16],[14,17,18,24,26,25,19,22,21,20,29,43,30,31,28,23],[33,48,36,34,35,27,32,37,50,108,38,47,40,44,53,131],[39,41,201,45,57,42,54,64,66,198,62,199,205,209,211,68],[69,184,187,188,190,191,200,204,236,357,51,63,183,185,186,189],[194,197,210,213,223,225,229,230,234,235,252,259,301,346,358,391],[421,473,511,46,49,52,56,59,60,181,195,196,203,206,207,208],[212,215,222,224,226,253,260,261,263,278,290,317,345,365,376,508],[73,180,182,192,193,202,214,216,217,227,228,231,233,237,238,239],[242,244,245,246,251,255,256,262,298,299,307,319,328,352,353,354],[355,359,371,381,402,403,428,451,453,463,468,472,485,486,509,515],[65,218,221,232,240,241,243,250,254,258,265,266,267,268,269,270],[277,289,291,300,302,306,308,309,314,318,321,326,332,339,343,349],[350,366,373,399,401,417,422,426,427,432,439,440,442,449,450,452],[459,460,461,470,484,488,491,492,495,496,497,500,502,503,505,510],[1024,55,61,81,89,130,179,219,247,249,257,271,274,282,286,287],[292,294,297,304,310,315,316,320,327,329,330]]
def stop_d_3 : List (List Nat) := [[0x3300fc00ffccff00,Js,Jb,Jg],[Js,0xeeeeabab2222aaaa,Ja,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[3435922176,Jb,QU,Ja,Jg],[Ky,Js,Jb,Ja,Jg],[Ky,Js,Jb,Ju,Jg],[Ky,Jb,Jh,KK,Jg],[Ky,Jb,Jh,XD,Jg],[Jl,Jb,Ju,Jg,Jz],[Jl,Jr,Ja,Jg,Jz],[Qj,Jb,Ju,Jg,Jz],[Qc,Jf,Ja,Jg,Za],[0x1111454411114544,Vt,Ja,Jg,Jd],[0x2222a8a8aaaaaaaa,Js,Ka,Ja,Jg],[J5,Js,Ka,Ja,Jg],[J5,Js,Ja,Jg,J8],[0x3300fc00ff00ff00,Js,Jb,Ka,Jg],[JL,Js,Jb,Ka,Jg],[JL,Js,Jb,Jg,J8],[X5,Jf,Ju,Jg,Jd],[J9,Jb,Jc,KO,Jd],[J9,Jb,KM,Je,Jd],[Jk,0xeeeebbbb2222aaaa,Jf,Ja,Jg],[Vt,Jr,Ja,Jg,Jd],[Js,0x5511555455115554,Ja,Jg,Jd],[Js,Jb,Ka,Ja,Jg],[Js,Jb,Ka,Ju,Jg],[Js,Jb,Ka,YQ,Jg],[Js,Jb,Jc,Ja,XE],[Js,Jb,Xi,Ja,Je],[Js,Jb,0xeeeeabab00000000,Ja,Jg],[Js,Jb,Ja,KU,Jg],[Js,Jb,Ja,0xffccff0300000000,Jg],[Js,Jb,Ja,Jg,0xffffffff003300fc],[Js,Jb,Ja,Jg,0xffffffff11115454],[Js,Jb,Ja,Jg,J8],[Js,Jb,KU,Ju,Jg],[Js,Jb,Ju,Jg,J8],[Js,Jb,YQ,Jg,Jd],[Js,Ka,Jr,Ja,Jg],[Js,Ka,Yy,Ja,Jg],[Js,VF,Jr,Ja,Jd],[Js,Jr,Ja,Jg,J8],[Js,Yy,Ja,Jg,Jd],[Ve,Jb,Ja,Jg,Jz],[Vf,Jf,Ja,Jg,Jz],[Jb,0xcccc030000000000,QU,Ja,Jg],[Jb,QU,Ju,Jg,Jd],[Jb,Ka,Ja,Jg,J8],[Jb,Qq,Ja,Jg,Jz],[Jb,Jf,0xffccff003300cc00,Ju,Jg],[Jb,Jf,Ju,Jg,0xffffffcc3333cccc],[Jb,J3,Ju,Jg,Jz],[Jb,Ju,Jg,Jt,Jz],[Jb,Ju,Jg,Jt,J8],[Jh,Jr,YS,Jt,Jd],[QU,Jr,Ja,Jg,Jd],[Jr,J3,Ja,Jg,Jz],[Jr,Ja,Jg,Jt,Jz],[Jr,Ja,Jg,Jt,J8],[Xl,Jf,Ja,Jg,Jz]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 3 [50455707183]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 58 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[859045116,Js,Jb,Ja,Jg,Jd],[3435925248,Jb,Xh,Jc,Ja,Je],[3435934464,Jb,QV,Jf,Ja,Jg],[3435974400,Jb,Jc,QX,Ja,Je],[VR,Ji,Jb,KR,Ja,Je],[VR,Kz,Jb,Jc,Ja,Je],[3486253824,Jb,Jc,Xk,Ja,Je],[4291560192,Jb,Jc,Ja,Q2,Je],[Ky,Jk,Jb,Jf,Ja,Jg],[Ky,Jk,Jb,Jf,Ju,Jg],[Ky,Jb,Jh,Ja,Jg,Jt],[Ky,Jb,Jh,Ju,Jg,Jt],[KD,Ji,Jp,Jb,Ja,Je],[VT,Jj,Jb,Jc,Ja,KX],[VT,KA,Jb,Jc,Ja,Je],[J4,Js,Jb,Ja,Jg,Jd],[Q9,Js,Jb,Ja,Jg,Jd],[KE,Jo,Jj,Jb,Jc,Ja],[Va,Jk,Jb,Jh,Ja,Jd],[Va,Jb,Jh,Ju,Jg,Jd],[Va,Jh,Jr,Ja,Jg,Jd],[Qv,Jk,Jb,Jf,Ju,Jd],[VW,Jh,Jr,Jf,Ja,Jd],[Ji,Jp,Jb,Xi,Ja,Je],[Ji,Jp,Jb,Ja,Je,J8],[Ji,Js,Jb,Ka,Ja,Je],[Ji,Js,Jb,Ks,Ja,Je],[Ji,Js,Jb,Ja,Je,Kp],[Ji,Js,Jb,Ja,Je,J8],[Ji,Jb,Yn,KR,Ja,Je],[Ji,Jb,J6,Ja,Je,JC],[KF,Jl,Kh,Jb,Ja,Je],[Kz,Jb,Jc,Ja,J0,Jd],[Kz,Jb,Jc,Ja,Je,JC],[JP,Jp,Jb,Jc,Ja,QE],[0x0000fcccffccffcc,Jo,Jb,Jc,Ja,Je],[Jo,0x0000fcfcffccfffc,Jb,Jc,Ja,Je],[Jo,Jj,Jb,Jc,Ja,XE],[Jo,Jj,Jb,Jc,Ja,J8],[Jo,JQ,Jb,Ja,Je,QF],[Jo,QO,Jb,Jc,Ja,Je],[Jo,Js,Jb,Jc,Ja,JC],[Jo,Js,Jb,Jc,Ja,J8],[Jo,Jb,KI,Jc,Ja,Jd],[Jo,Jb,Jc,QY,Ja,Jd],[Jo,Jb,Jc,Ja,K9,Ko],[Jo,Jb,Jc,Ja,JV,Jd],[Jo,Jb,Jc,Ja,Je,XE],[Jo,Jb,Jc,Ja,Kx,Jd],[Vb,Kh,Jb,Jc,Ja,Je],[Qh,Qk,Jh,Jf,Ja,Jd],[JK,Jb,Jh,Jc,Kn,Jd],[JK,Jb,Jc,KM,Je,Jd],[XR,Jb,Jc,Jf,Ja,Je],[XR,Jc,Jf,Ja,JJ,Je],[Ki,J9,Jc,Jf,Ja,Jd],[Ke,Jl,KG,Jb,Jc,Ja],[Ke,Vc,Jb,Jc,Ja,Je],[QH,Jp,Jb,Jc,Ja,Je],[QI,Jb,Jh,J3,Ja,Jd],[QI,Jb,Jf,Ja,Jg,Jz],[0x003300fc003300fc,Js,Jb,Ja,Jg,Jd],[K3,Js,Jb,Jh,Ja,Jd],[K3,Jh,Jr,Ja,Jt,Jd],[Kf,Js,Jb,Ja,Jg,Jd],[0x0c0003000c000300,Jk,Jb,Jh,Ja,Jd],[Jl,Jk,Jb,Jh,JI,Ja],[Jl,Jk,Jb,Jh,Ja,Jz],[Jl,Jk,Jb,JI,Jc,Ja],[Jl,Jk,Jb,JI,Ja,Je],[Jl,Jk,Jb,JI,Ja,Jg],[Jl,Jk,Jb,Jc,Ja,Jz],[Jl,Jk,Jb,Ja,Je,Jz],[Jl,Jk,Jb,Ja,Jg,Jz],[Jl,Jk,Jb,Ju,Jg,Jd],[Jl,Jk,Jr,Ja,Jg,Jd],[Jl,Jb,Jh,JI,Ja,Jg],[Jl,Jb,Jh,Ja,Kx,Jd],[Jl,Jb,Jh,Ja,Jg,Jz],[Jl,Jb,JY,KJ,Ja,Je],[Jl,Jb,Jc,Ys,Ja,Je],[Jl,Jb,Jc,Ja,J0,KN],[Jl,Jb,Jc,Ja,Je,Y1],[Jl,Jb,Ju,Jg,Jd,JW],[Jl,Jr,Ja,Jg,Jd,JW],[0x0f030f0c0f030f0c,Jk,Jb,Jh,Ja,Jd],[Qb,Jk,Jb,Jh,Ja,Jd],[Qb,Jh,Jr,Ja,Jg,Jd],[Qj,Jk,Jb,Ju,Jg,Jd],[Qj,Jb,Ju,Jg,Jd,JW],[XY,Jh,Jr,Ja,Jg,Jd],[Vq,Jk,Jb,Jh,Ja,Jd],[Vq,Jh,Jr,Ja,Jg,Jd],[0x1100770011007700,Jh,Jr,Jf,Jg,Jd],[Qc,K6,Jf,Ja,Jg,Jd],[Qc,Jb,Jf,Ja,Jg,Jz],[0x1111545411115454,Js,Jb,Ja,Jg,Jd],[X0,Vd,Jf,Ja,Jg,Jd],[X0,Jh,Jf,Ja,Jg,Jd],[0x22228888aaaaaaaa,Jk,JI,Jf,Ja,Jg],[J5,Jk,JI,Jf,Ja,Jg],[J5,Jk,Jf,Ja,Jg,Jz],[J5,Js,Ja,Jg,Jd],[J5,Jh,KK,Ja,Jg,Jd],[0x3131f4f43131f4f4,Jb,Jh,Ja,Jg,Jd],[JL,Jk,Jb,JI,Jf,Jg],[JL,Jk,Jb,Jf,Jg,Jz],[JL,Js,Jb,Jg,Jd],[JL,Jb,Yh,Jh,Jf,Jd],[JL,Jb,Jh,Jf,JV,Jd],[JL,Jb,Qq,Jg,Jd],[JM,Jb,Jh,Km,Je,Jd],[JM,Jb,Jc,Je,KO,Jd],[X4,Jb,Jc,Jf,Ja,Je],[X4,Jc,Jf,Ja,JJ,Je],[0x3322cc883322cc88,Jb,Jh,Jf,Ja,Jd],[X5,Jh,Jf,Ja,Jg,Jd],[Vr,Jc,Jf,Ja,Je,0xffffffff2222aaaa],[J9,Kk,Jf,Ja,Je,Jd],[J9,Jb,Jc,QB,Je,Jd],[J9,Jb,Jc,Km,Je,Jd],[J9,Jb,Jc,Kn,Je,Jd],[J9,Jr,Jf,Ja,Jg,Jd],[Jj,Js,Jb,Ka,Jc,Ja],[Jj,Js,Jb,Jc,Ja,Kw],[Jj,Js,Jb,Jc,Ja,Ko],[Jj,Js,Jb,Jc,Ja,J8],[Jj,Jb,Jc,Ja,YW,KX],[Jj,Jb,Jc,Ja,J7,JB],[KA,Jb,JY,Ja,Je,Jd],[KA,Jb,Jc,Ja,Je,JB],[0x33333000ffffff00,Jp,Jb,Jc,Ja,Je],[Jp,0x33333030ffffff30,Jb,Jc,Ja,Je],[Jp,Js,Jb,Ja,Je,JB],[Jp,Js,Jb,Ja,Je,J8],[Jp,Jb,Qe,Ja,Je,Kp],[Jp,Jb,Jc,Xi,Ja,Je],[Jp,Jb,Ja,KL,Je,Jd],[Jp,Jb,Ja,JV,Je,Jd],[Jp,Jb,Ja,Je,Q5,Jd],[Jp,Jb,Ja,Je,Kx,Jd],[Jk,Ve,Jb,Jh,Ja,Jd],[Jk,Ve,Jb,Jc,Ja,Jd],[Jk,Ve,Jb,Ja,Je,Jd],[Jk,Ve,Jb,Ja,Jg,Jd],[Jk,Vf,Jh,Jf,Ja,Jd],[Jk,Vf,Jc,Jf,Ja,Jd],[Jk,Vf,Jf,Ja,Je,Jd],[Jk,Vf,Jf,Ja,Jg,Jd],[Jk,Vu,Jh,Jf,Ja,Jd],[Jk,Jb,Jh,JI,J3,Ja],[Jk,Jb,Jh,JI,Ja,Jt],[Jk,Jb,Jh,0xf0f3f0fcf0f3f0fc,Ja,Jd],[Jk,Jb,Jh,VG,Ja,Jd],[Jk,Jb,Jh,YC,Ja,Jd],[Jk,Jb,Jh,0xf300fc00f300fc00,Ja,Jd],[Jk,Jb,Jh,0xf3f0fcf0f3f0fcf0,Ja,Jd],[Jk,Jb,Jh,J3,Ja,Jz],[Jk,Jb,Jh,Vg,Ja,Jd],[Jk,Jb,Jh,KK,Ja,Jd],[Jk,Jb,Jh,Ja,Vk,Jd],[Jk,Jb,Jh,Ja,Vl,Jd],[Jk,Jb,Jh,Ja,Jt,Jz],[Jk,Jb,JI,Jc,Kv,Ja],[Jk,Jb,JI,Jc,J3,Ja],[Jk,Jb,JI,Jc,Ja,Jn],[Jk,Jb,JI,Jc,Ja,Jt],[Jk,Jb,JI,Jf,Ja,Jg],[Jk,Jb,JI,Jf,Ju,Jg],[Jk,Jb,JI,Ku,Ja,Je],[Jk,Jb,JI,J3,Ja,Je],[Jk,Jb,JI,J3,Ja,Jg],[Jk,Jb,JI,Kc,Ja,Jg],[Jk,Jb,JI,Jm,Ja,Je],[Jk,Jb,JI,Jm,Ja,Jg],[Jk,Jb,JI,Ja,Je,Jt],[Jk,Jb,JI,Ja,Jg,Jn],[Jk,Jb,JI,Ja,Jg,Jt],[Jk,Jb,Jc,Kv,Ja,Jz],[Jk,Jb,Jc,J3,Ja,Jz],[Jk,Jb,Jc,Ja,J7,Jd],[Jk,Jb,Jc,Ja,Jn,Jz],[Jk,Jb,Jc,Ja,Jt,Jz],[Jk,Jb,Qq,Ja,Jg,Jd],[Jk,Jb,J6,Ja,Je,Jd],[Jk,Jb,0xeeeebbbb00000000,Jf,Ja,Jg],[Jk,Jb,Jf,Ja,VL,Jd],[Jk,Jb,Jf,Ja,KU,Jg],[Jk,Jb,Jf,Ja,0xffccff3300000000,Jg],[Jk,Jb,Jf,Ja,XH,Jd],[Jk,Jb,Jf,Ja,Jg,0xffffffff003300cc],[Jk,Jb,Jf,Ja,Jg,0xffffffff11114444],[Jk,Jb,Jf,Ja,Jg,Jz],[Jk,Jb,Jf,VL,Ju,Jd],[Jk,Jb,Jf,KU,Ju,Jg],[Jk,Jb,Jf,Ju,Jg,Jz],[Jk,Jb,Ku,Ja,Je,Jz],[Jk,Jb,J3,Ja,Je,Jz],[Jk,Jb,J3,Ja,Jg,Jz],[Jk,Jb,J3,Ju,Jg,Jd],[Jk,Jb,Kc,Ja,Jg,Jz],[Jk,Jb,Jm,Ja,Je,Jz],[Jk,Jb,Jm,Ja,Jg,Jz],[Jk,Jb,Ja,Je,Jt,Jz],[Jk,Jb,Ja,Jg,Jn,Jz],[Jk,Jb,Ja,Jg,Jt,Jz],[Jk,Jb,Ju,Jg,Jt,Jd],[Jk,0xbbaaeeaabbaaeeaa,Jh,Jf,Ja,Jd],[Jk,Jh,Jf,Ja,Qs,Jd],[Jk,JI,Jr,Jf,Ja,Jg],[Jk,JI,Xl,Jf,Ja,Jg],[Jk,VF,Jr,Jf,Ja,Jd],[Jk,Jr,Jf,Ja,Jg,Jz],[Jk,Jr,J3,Ja,Jg,Jd],[Jk,Jr,Ja,Jg,Jt,Jd],[Jk,Xl,Jf,Ja,Jg,Jd],[Vt,Jb,Jh,Ja,Jg,Jd],[Vt,Jb,Ja,Jg,Jd],[K6,Jb,0xcccc111100000000,Jf,Ja,Jg],[K6,Jb,Jf,Ja,Jg,Za],[K6,Jb,Jf,Ju,Jg,Jd],[K6,Jr,Jf,Ja,Jg,Jd],[0x3333fcfc00000000,Js,Jb,Ja,Jg,Jd],[Js,Qd,Jb,Ja,Jg,Jd],[Js,JE,Jb,Ja,Jg,Jd],[Js,Jb,0xbbbbfefebbbbfefe,Ja,Jg,Jd],[Js,Jb,Jh,Ka,Ja,Jg],[Js,Jb,Jh,Ja,Jg,J8],[Js,Jb,Jh,Ja,K1,Jd],[Js,Jb,Ka,Jc,Ja,Je],[Js,Jb,Ka,Jc,Ja,Jg],[Js,Jb,Ka,Ja,Je,Jg],[Js,Jb,Ka,Ja,Jg],[Js,Jb,Ka,Ja,Jg,Jt],[Js,Jb,Ka,Ja,Jg,Jd],[Js,Jb,Jc,Ks,Ja,Je],[Js,Jb,Jc,Ja,Je,Kw],[Js,Jb,Jc,Ja,Je,Ko],[Js,Jb,Jc,Ja,Je,Kp],[Js,Jb,Jc,Ja,Je,J8],[Js,Jb,Jc,Ja,Jg,J8],[Js,Jb,Jr,Ja,Jg,Jd],[Js,Jb,Ja,0xff33fffcff33fffc,Jg,Jd],[Js,Jb,Ja,Jq,Jg,Jd],[Js,Jb,Ja,Ju,Jg,Jd],[Js,Jb,Ja,Je,Jg,J8],[Js,Jb,Ja,KC,Jg,Jd],[Js,Jb,Ja,Jg,XL,Jd],[Js,Jb,Ja,Jg,Jt,J8],[Js,Jb,Ja,Jg,Jd],[Js,Jb,Ja,Jg,Jd,J8],[Js,Jb,Ja,Jg,Jd,JD],[Js,Jb,Ja,Jg,Jd,JW],[Js,Jb,Ja,Jg,Jd,J2],[Js,Jb,Ja,Jg,J8],[Js,Jb,Ju,Jg,Jt,Jd],[Js,Jb,Ju,Jg,Jd],[Js,Jr,Ja,Jg,Jt,Jd],[Js,Jr,Ja,Jg,Jd],[Vd,Jb,Jh,Ja,Jt,Jd],[Vd,Jr,Jf,Ja,Jg,Jd],[Vv,Jb,Jh,Ja,Jt,Jd],[Jb,Yh,Jh,Jf,Ja,Jd],[Jb,QT,Jf,Ja,Jg,Jz],[Jb,0xcc883322cc883322,Jh,Jf,Ja,Jd],[Jb,Xg,Jc,Ja,Je,Kp],[Jb,KI,Jc,Kn,Je,Jd],[Jb,Jh,QU,Ja,Jg,Jd],[Jb,Jh,Ka,Ja,Jg,Jt],[Jb,Jh,0xcccc3322cccc3322,Jf,Ja,Jd],[Jb,Jh,JI,J3,Ja,Jg],[Jb,Jh,JI,Ja,Jg,Jt],[Jb,Jh,Jc,Jq,KO,Jd],[Jb,Jh,Jf,Ja,VJ,Jd],[Jb,Jh,J3,Ja,Q1,Jd],[Jb,Jh,J3,Ja,Jg,Jz],[Jb,Jh,Vg,Ju,Jg,Jd],[Jb,Jh,QB,Jq,Jg,Jd],[Jb,Jh,Km,Jq,Jg,Jd],[Jb,Jh,Kc,Ja,JV,Jd],[Jb,Jh,Jm,Ja,JV,Jd],[Jb,Jh,Kn,Jq,Jg,Jd],[Jb,Jh,KK,Jq,Jg,Jd],[Jb,Jh,KK,Ju,Jg,Jd],[Jb,Jh,KK,Jg,Jd,J2],[Jb,Jh,YH,Ja,Jg,Jd],[Jb,Jh,Ja,JV,YU,Jd],[Jb,Jh,Ja,JV,Jn,Jd],[Jb,Jh,Ja,JV,Jt,Jd],[Jb,Jh,Ja,YM,Jg,Jd],[Jb,Jh,Ja,XD,Jg,Jd],[Jb,Jh,Ja,KU,Jg,Jt],[Jb,Jh,Ja,Kx,Y7,Jd],[Jb,Jh,Ja,Kx,Jt,Jd],[Jb,Jh,Ja,Jg,Y5,Jd],[Jb,Jh,Ja,Jg,Y8,Jd],[Jb,Jh,Ja,Jg,Jt,Jz],[Jb,Jh,Ja,Jg,Jt,J8],[Jb,Jh,Jq,KM,Je,Jd],[Jb,Jh,XD,Ju,Jg,Jd],[Jb,Jh,KU,Ju,Jg,Jt],[Jb,Jh,Ju,Vk,Jg,Jd],[Jb,Jh,Ju,0xfffcfcf0fffcfcf0,Jg,Jd],[Jb,QU,Ja,Jg,Jd],[Jb,0xcccc0f0000000000,Xh,Jc,Ja,Je],[Jb,0xcccc330000000000,QV,Jf,Ja,Jg],[Jb,QV,Jf,Ju,Jg,Jd],[Jb,JI,Jf,Ja,Jg,Jz],[Jb,Jc,0xcccccf0000000000,QX,Ja,Je],[Jb,Jc,QX,Ks,Ja,Je],[Jb,Jc,QX,Ja,Je,Kp],[Jb,Jc,0xcfcc030000000000,Xk,Ja,Je],[Jb,Jc,Jf,Ja,YL,JB],[Jb,Jc,Km,KL,Je,Jd],[Jb,Jc,Ja,XA,Je,Ko],[Jb,Jc,Ja,0xffcc030000000000,Q2,Je],[Jb,Jc,Ja,Q2,Je,Kw],[Jb,Jc,Ja,Q2,Je,Ko],[Jb,Qq,Ja,Jg,Jd,JW],[Jb,Jr,Jf,Ja,Jg,Jz],[Jb,Jf,Ja,Q1,Jg,Jz],[Jb,Jf,Ja,YN,Je,JC],[Jb,Jf,Ja,Ju,Jg,Jz],[Jb,Jf,Ju,Jg,Jz],[Jb,Ju,Jg,Jt,Jd,JW],[Jh,VF,Jr,Ja,Jt,Jd],[Jh,Jr,Jf,Ja,JV,Jd],[Jh,Jr,Jf,Ja,0xffeecc88ffeecc88,Jd],[Jh,Jr,Jf,YS,Jg,Jd],[Jh,Jr,YB,Ja,Jg,Jd],[Jh,Jr,VG,Ja,Jg,Jd],[Jh,Jr,YC,Ja,Jg,Jd],[Jh,Jr,Vg,Ja,Jg,Jd],[Jh,Jr,0xfefef8f8fefef8f8,Ja,Jg,Jd],[Jh,Jr,KK,Ja,Jg,Jd],[Jh,Jr,Ja,Vk,Jg,Jd],[Jh,Jr,Ja,Jg,Vl,Jd],[Jh,Jr,Ja,Jt,K1,Jd],[Jh,Jf,Ja,0xff22eeaaff22eeaa,Jg,Jd],[Jh,Jf,Ja,VJ,JJ,Jd],[Jh,Jf,Ja,JV,Qs,Jd],[Jh,Jf,Ja,JV,Jd,JD],[Jh,Jf,Ja,YR,Jg,Jd],[Jh,Jf,Qs,Ju,Jg,Jd],[Jh,Jf,Ju,YR,Jg,Jd],[QV,Jr,Jf,Ja,Jg,Jd],[Jr,Jf,Ja,Jg,Jz],[Jr,Ja,Jg,Jt,Jd,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 58) (nx := stop_x_4) (decHints stop_P 194 [0xe2f74f64f0b5d25f,0xd10f10f87f91f11f,0xf0ec0f430f7110f7,0xcd0df143f20fca0d,0xf60f21fa1f21f60f,0xf71f340df70f4c31,0xf51f1390fa0fed23,0xf5bea0dff2f44c94,0xb2fc0f0a0df61f03,0xf10f10f430f5c0f3,0xa1f150b1577fcd0d,0x5df4f350dff4fe4f,0xf15fd0f160dfb1f5,0x314c00fd0fd1f515,0x0f63fb2f0b70f80f,0x81fa0f67f94fa4f9,0x3f30f7d1340df51f,0x83f84f13f41fc4f8,0x0df30f131b4f3cbf,0xd30f64f33f1b0f34,0xf91fc1f83f7d83f7,0x7fe1fe2f53fa4f81,0xf4c5340dfd4f63f6,0x5d303fb2f191f387,0xf174f4c14cf4f15f,0xc1fe1f5db1fd1f33,0x91fa53f11f51361f,0xdf77fd0f0bbbf73f,0xb93fb1f31f60f350,0x05f550df05fd4f30,0x2ff2f157bf00f54b,0x00d1f21f160df0bf]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 348 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[859032780,Jk,Jb,Jf,Ja,Jg,Jd],[Jw,Kz,Jb,Jc,Ja,Je,Jd],[Jw,Qh,Jb,Jc,Jf,Ja,Je],[Jw,Qh,Jc,Jf,Ja,JJ,Je],[Jw,JS,Jp,Jb,Jc,Ja,Je],[Jw,Jl,Jb,Jc,Ja,Je,KN],[Jw,KA,Jb,Jc,Ja,Je,Jd],[Jw,Jp,JE,Jb,Jc,Ja,Je],[Jw,Jp,Jb,Jc,Ks,Ja,Je],[Jw,Jp,Jb,Ja,Je,Jg,Jd],[Jw,Jb,Jc,Ja,Je,KN,Jn],[Jw,Jb,J6,Ja,Je,Jg,Jd],[Jw,Jc,Jf,Ja,Xz,JJ,Je],[VR,Jb,Jc,KR,Ja,Je],[3435986688,Jb,Jc,Xj,Jf,Ja,Je],[VS,Ji,Jb,KS,Jf,Ja,Je],[VS,Kd,Jb,Jc,Jf,Ja,Je],[3435986926,JK,Jb,Jc,Jf,Ja,Je],[4291572480,Jb,Jc,Jf,Ja,XC,Je],[Ky,Jb,Jh,Jf,Ja,Jg],[Ky,Jb,Jh,Jf,Ju,Jg],[Ky,Jb,Jc,Kc,Ju,Je],[KD,Ji,Jb,Jc,Ja,Je,Jn],[KD,Jo,Jb,Jc,Ja,Je],[KD,Jp,Jb,Jc,Ja,Je],[KD,Jb,Jh,Jf,Ja,Jg],[Jx,Kz,Jb,Jc,Ja,Je,Jd],[Jx,Jo,JT,Jb,Jc,Ja,Je],[Jx,Jo,JE,Jb,Jc,Ja,Je],[Jx,Jo,Jb,Jc,Ja,Je,Kw],[Jx,Jo,Jb,Jc,Ja,Jg,Jd],[Jx,Jl,Jb,Jc,KJ,Ja,Je],[Jx,Qk,Jb,Jc,Jf,Ja,Je],[Jx,Qk,Jc,Jf,Ja,JJ,Je],[Jx,KA,Jb,Jc,Ja,Je,Jd],[Jx,Jb,Jc,KJ,Jm,Ja,Je],[Jx,Jb,Jc,Ja,J7,Jg,Jd],[Jx,Xf,Jc,Jf,Ja,JJ,Je],[VT,Jb,Jc,Ja,Je,KX],[VU,Jj,Jb,Jc,Jf,Ja,KY],[VU,Kg,Jb,Jc,Jf,Ja,Je],[4294914850,JM,Jb,Jc,Jf,Ja,Je],[J4,Jo,Jb,Jc,Ja,Jg,Jd],[J4,Jl,Jb,Jh,Ja,Jg,Jd],[J4,Jp,Jb,Ja,Je,Jg,Jd],[J4,Jk,Jb,Jf,Ja,Jg,Jd],[J4,Vu,Jc,Jf,Ja,Je,Jd],[J4,JE,Jb,Jh,Jf,Ja,Jg],[J4,Jb,Jh,Ja,Jg,Jt,Jd],[J4,Jb,Jc,Ja,Je,Vl,Jd],[J4,Xb,Jc,Jf,Ja,Je],[Q9,Jo,Jb,Jc,Ja,Jg,Jd],[Q9,Jp,Jb,Ja,Je,Jg,Jd],[Q9,Jb,Jh,Ja,Jg,Jt,Jd],[KE,Jo,Jb,Jc,Ja,Je],[KE,Jj,Jb,Jc,Jm,Ja,Je],[KE,Jp,Jb,Jc,Ja,Je],[KE,Jb,Jh,Jf,Ja,Jg],[XN,Jb,Jh,Jf,Ja,Jg],[Va,Jb,Jh,Ja,Jg,Jd],[QG,Jb,Jh,Ja,Jg,Jd],[VV,JK,Jb,Jh,Jc,Ja,Jd],[VV,Jb,Yl,Jc,Ja,Je,Jd],[Qv,Jk,Jb,Jh,Jf,Ja,Jd],[Qv,Jb,Jh,Jf,Ju,Jg,Jd],[Qv,Jh,Jr,Jf,Ja,Jg,Jd],[VW,Jb,Jh,Jf,Ja,Jd],[XO,Jb,Jh,Jf,Ja,Jd],[0x00003333ffffcccc,Jb,Jc,Jf,Ja,Je],[0x000033cc000033cc,V4,Jb,Jc,Jf,Je,Jd],[Ji,JK,Jc,Jy,Jf,Ja,Jd],[Ji,JX,Jp,Jb,Jc,Ja,Jd],[Ji,Jl,Jb,Jc,JZ,Ja,Je],[Ji,Jl,Jb,Jc,Ja,Q4,Jd],[Ji,Jl,Jb,Jc,Ja,Je,JC],[Ji,X2,Jb,Jc,Ja,Je,Jd],[Ji,Jj,Jb,Jc,Ja,J7,Jd],[Ji,Jj,Jb,J6,Ja,Je,Jd],[Ji,KA,Jb,Jc,Ja,Je,Jd],[Ji,KA,Jb,Ja,Je,Jd],[Ji,JQ,Jb,Yp,Jf,Ja,Je],[Ji,JQ,Jb,Jf,Ja,Je,QF],[Ji,Jp,Js,Jb,Ja,Je,Jd],[Ji,Jp,Jb,Yi,Ja,Je,Jd],[Ji,Jp,Jb,Jc,Ks,Ja,Je],[Ji,Jp,Jb,Jc,Ja,Je,Kp],[Ji,Jp,Jb,Jc,Ja,Jv,Jd],[Ji,Jp,Jb,Ks,Ja,Je],[Ji,Jp,Jb,Jy,Ja,Je,Jd],[Ji,Jp,Jb,Ja,YJ,Je,Jd],[Ji,Jp,Jb,Ja,Jq,Je,Jd],[Ji,Jp,Jb,Ja,JH,Je,Jd],[Ji,Jp,Jb,Ja,Je,J1],[Ji,Jp,Jb,Ja,Je,Jd,JB],[Ji,Jp,Jb,Ja,Je,Jd,JD],[Ji,Jp,Jb,Ja,Je,Jd,JF],[Ji,Jp,Jb,Ja,Je,Jd,J2],[Ji,Jp,Jb,Ja,Je,JB],[Ji,Jp,Jb,Ja,Je,Kp],[Ji,Jp,Jb,Ja,Jg,Jd],[Ji,Jk,Jb,JI,Jf,Ja,Je],[Ji,Jk,Jb,Jf,Ja,Je,Jz],[Ji,Js,Jb,Ja,Je,Jd],[Ji,Jb,KI,Jc,Jf,Ja,Jd],[Ji,Jb,Jc,KR,Ja,Je,Jd],[Ji,Jb,Jc,Ks,Ja,Je,Jn],[Ji,Jb,Jc,Jf,Ja,K9,J1],[Ji,Jb,Jc,Jf,Ja,K9,JB],[Ji,Jb,Jc,Jf,Ja,JV,Jd],[Ji,Jb,Jc,Jf,Ja,YL,Jd],[Ji,Jb,Jc,Ku,Ja,K9,Jd],[Ji,Jb,Jc,Km,Jq,Je,Jd],[Ji,Jb,Jc,Jm,Ja,K9,Jd],[Ji,Jb,Jc,Kn,Jq,Je,Jd],[Ji,Jb,Jc,Xx,Ja,Je,Jd],[Ji,Jb,Jc,Ja,XB,Je,Jd],[Ji,Jb,Jc,Ja,YO,Je,Jd],[Ji,Jb,Jc,Ja,KM,Je,Jd],[Ji,Jb,Jc,Ja,KV,Je,Jn],[Ji,Jb,Jc,Ja,Je,XI,Jd],[Ji,Jb,Jc,Ja,Je,XK,Jd],[Ji,Jb,Jc,Ja,Je,Jn,Kp],[Ji,Jb,Jc,Ja,KO,Jd],[Ji,Jb,KR,Ja,Je,Jd],[Ji,Jb,Yq,KS,Jf,Ja,Je],[Ji,Jb,J6,Ja,Je,Jd,JF],[Ji,Jb,Jy,Jf,Ja,Je,JC],[Ji,Jb,Jf,Ja,JH,Je,JC],[Ji,Jc,Jf,Ja,Xz,JJ,Jd],[KF,Ki,Jb,Jc,Jf,Ja,Je],[KF,Jl,Jb,Jc,Ja,Je,JG],[KF,K5,Jb,Jc,Ja,Je],[KF,Jp,Jb,Ja,Je,Jd],[KF,Kh,Jb,Jf,Ja,Je],[Vp,Jl,Jb,Jc,Ja,Je,Jd],[Vp,Jb,Jc,Ja,Je,Jt,Jd],[Kz,Jj,Jb,Jc,Ja,Je,Jd],[Kz,Jj,Jb,Jc,Ja,Jd],[Kz,Jb,Jh,Jc,Ja,Je,Jd],[Kz,Jb,Jc,KR,Ja,Je,Jd],[Kz,Jb,Jc,Ja,Je,Jd,0xffffffff0000cfcc],[Kz,Jb,Jc,Ja,Je,Jd,JF],[Kz,Jb,Jc,Ja,Jg,Jd],[0x0000cfcf0000cece,Jb,Jc,Ja,Je,Jd],[JP,Jj,Jb,Jc,Jf,Ja,YY],[JP,Jj,Jb,Jc,Jf,Ja,QE],[JP,Jp,Jb,Jc,Ja,Je,Jd],[JP,Jp,Jb,Jc,Ja,Jd],[JP,K6,Jb,Jc,Jf,Ja,Jd],[JP,Jb,Jh,Jc,Ja,Jn,Jd],[JP,Jb,Jc,Jf,Ja,J0,Jd],[JP,Jb,Jc,Jf,Ja,Qa,Jd],[JP,Jb,Jc,Jf,Ja,Je,JC],[JP,Jb,Jc,Ja,Jn,QE],[XQ,Jj,Jb,Jc,Ja,Je,Jd],[0x0000fca80000fca8,Jb,Jc,Ja,Je,Jd],[0x0000fccc0000fccc,Jb,Jc,Ja,KM,Je,Jd],[0x0000fcfc0000a8a8,Jb,Jc,Ja,Je,Jd],[Jo,JK,Jb,Jc,Ja,Jd],[Jo,Ki,Jb,Jc,Ja,Jd],[Jo,Kr,Jj,Jb,Ja,Je,Jd],[Jo,JM,Jb,Jc,Ja,Je,Jd],[Jo,Jj,Js,Jb,Jc,Ja,Jd],[Jo,Jj,Jb,Yg,Jc,Ja,Jd],[Jo,Jj,Jb,Jc,JZ,Ja],[Jo,Jj,Jb,Jc,Ja,YI,Jd],[Jo,Jj,Jb,Jc,Ja,Jq,Jd],[Jo,Jj,Jb,Jc,Ja,Je,Kw],[Jo,Jj,Jb,Jc,Ja,Je,Ko],[Jo,Jj,Jb,Jc,Ja,Kw],[Jo,Jj,Jb,Jc,Ja,JA,Jd],[Jo,Jj,Jb,Jc,Ja,Jv,Jd],[Jo,Jj,Jb,Jc,Ja,Jd,JC],[Jo,Jj,Jb,Jc,Ja,Jd,JD],[Jo,Jj,Jb,Jc,Ja,Jd,J2],[Jo,Jj,Jb,Jc,Ja,Jd,JG],[Jo,Jj,Jb,Jc,Ja,Ko],[Jo,Jj,Jb,Jc,Ja,JC],[Jo,Jj,Jb,Ja,JH,Je,Jd],[Jo,Jj,Jb,Ja,Jg,Jd],[Jo,KG,Jb,Jc,Ja,Jd],[Jo,JQ,Jb,Jc,Ja,Je,Jd],[Jo,JQ,Jb,Ja,Je,Jd],[Jo,Jp,Jb,Ja,Jg,Jd],[Jo,Kg,Jb,Jc,Ja,Je,Jd],[Jo,Kk,Jb,Jc,Ja,Je,Jd],[Jo,Kh,Jb,Jc,Ja,Je,Jd],[Jo,Js,Jb,Jc,Ja,Je,Jd],[Jo,Js,Jb,Jc,Ja,Jd],[Jo,Jb,QS,Jc,Ja,Jd],[Jo,Jb,Jh,Ja,JH,Je,Jd],[Jo,Jb,Jh,Ja,Jg,Jd],[Jo,Jb,Qo,Ja,Je,Jd],[Jo,Jb,JN,Jc,Ja,Je,JG],[Jo,Jb,Jc,KQ,Ja,Je,Jd],[Jo,Jb,Jc,JZ,Ja,Je],[Jo,Jb,Jc,0xeeee0202eeee0202,Ja,Je,Jd],[Jo,Jb,Jc,Jy,Ja,Je,Ko],[Jo,Jb,Jc,Ja,Xy,Jd],[Jo,Jb,Jc,Ja,K9,Jd],[Jo,Jb,Jc,Ja,XA,Je,Jd],[Jo,Jb,Jc,Ja,Jq,Je,Ko],[Jo,Jb,Jc,Ja,Jq,Jg,Jd],[Jo,Jb,Jc,Ja,Q2,Je,Jd],[Jo,Jb,Jc,Ja,KV,Je],[Jo,Jb,Jc,Ja,JH,Je,Kw],[Jo,Jb,Jc,Ja,JH,Je,Ko],[Jo,Jb,Jc,Ja,J0,Jd],[Jo,Jb,Jc,Ja,Q4,Jd],[Jo,Jb,Jc,Ja,Je,YX,Jd],[Jo,Jb,Jc,Ja,Je,0xffffabab00000000],[Jo,Jb,Jc,Ja,Je,K0],[Jo,Jb,Jc,Ja,Je,0xffffff0300000000],[Jo,Jb,Jc,Ja,Je,0xffffffff000000fc],[Jo,Jb,Jc,Ja,Je,0xffffffff00005454],[Jo,Jb,Jc,Ja,Je,JC],[Jo,Jb,Jc,Ja,KW,Jd],[Jo,Jb,Jc,Ja,Qt,Jd],[Jo,Jb,Jc,Ja,Kw,Jg],[Jo,Jb,Jc,Ja,KZ,Jd],[Jo,Jb,Jc,Ja,Y3,Jd],[Jo,Jb,Jc,Ja,Q7,Jd],[Jo,Jb,Jc,Ja,Jg,Jd,JD],[Jo,Jb,Jc,Ja,Jg,Jd,J2],[Jo,Jb,Jc,Ja,Jg,Ko],[Jo,Jb,Jc,Ju,Je,Jd],[Jo,Jc,Jr,Ja,Je,Jd],[0x0000fcfc5454fcfc,Jb,Jc,Ja,Je,Jd],[Vb,Jb,Jc,Ja,Je,Jg,Jd],[Vb,Jb,Jc,Ja,Je,JF],[Vb,Jb,Jc,Ja,Je,JG],[0x0000fcfcfffffcfc,Jb,Jc,Ja,Je,Jg,Jd],[JR,JM,Jb,Jh,Jf,Je,Jd],[JR,J9,Jb,Jc,Jf,Je,Jd],[Qh,Qk,Jc,Jf,Ja,Je,Jd],[Qh,Jb,Jh,Jc,Jf,Ja,Jd],[Qh,Jh,Jc,Jf,Ja,JJ,Jd],[JK,Kj,Jb,Jh,Jc,Jf,Jd],[JK,JL,Jb,Jh,Jc,Jf,Jd],[JK,Jp,Jb,Jc,Ja,Je,Jd],[JK,Jb,Jh,Jc,Kc,Ja,Jd],[JK,Jb,Jh,Jc,Jm,Ja,Jd],[JK,Jb,Jh,Jc,Ja,Jn,Jd],[JK,Jb,Jc,0xcccccfcecccccfce,Ja,Je,Jd],[JK,Jb,Jc,Jf,Ja,J0,Jd],[JK,Jb,Jc,Jf,Ja,Qa,Jd],[JK,Jb,Jc,Jf,Ja,Je,JC],[JK,Jb,Jc,Kn,Je,Jd],[JK,Jh,Jc,Jr,Jf,Ja,Jd],[JK,Jh,Jc,Jy,Jf,Ja,Jd],[0x0000ffaa3322ffaa,Jb,Jc,Jf,Ja,Je,Jd],[0x0000ffaacc88ffaa,Jb,Jc,Jf,Ja,Je,Jd],[0x0000ffaaccccffee,Jb,Jc,Jf,Ja,Je,Jd],[Kd,Jp,Jb,Jc,Ja,Je,Jd],[Kd,Jb,Jc,KR,Ja,Je,Jd],[Kd,Jb,Jc,Jf,Ja,J0,Jd],[Kd,Jb,Jc,Jf,Ja,Je,JC],[JS,Jl,Jb,JY,Jc,Ja,Je],[JS,Jb,Jc,Vh,Ja,Je],[JS,Jb,Jc,Ja,Je,Vm],[Ki,Jl,Jb,Jh,Jc,Ja,Jd],[Ki,Jp,Jb,Jc,Ja,Je,Jd],[Ki,Jb,Jc,0xcccccfcfcccccece,Ja,Je,Jd],[Ki,Jh,Jc,Jf,Ja,Jq,Jd],[Ke,Jl,Jb,JN,Jc,Ja,Je],[Ke,KG,Jb,Jc,Jf,Ja],[Ke,Jp,Jb,Jc,Ja,Je,Jd],[Ke,Jb,JN,Jc,Ja,Je,Jn],[Ke,Jb,Jc,J6,Ja,Je,Jd],[QH,Jl,Jb,Jc,Ja,Je],[QH,Jb,Jc,Jf,Ja,Je,Jg],[QH,Jb,Jc,Jm,Ja,Je],[QH,Jb,Jc,Ja,Je,Jn],[VY,Jl,Jb,Jc,Ja,Je],[VY,Jb,Jc,Jm,Ja,Je],[QI,Jk,Jb,Jh,Jf,Ja,Jd],[QI,Jk,Jb,Jc,Jf,Ja,Jd],[QI,Jk,Jb,Jf,Ja,Je,Jd],[QI,Jk,Jb,Jf,Ja,Jg,Jd],[0x0033330000333300,Kq,Jb,Jc,Jf,Je,Jd],[0x0054fcfc0054fcfc,Jb,Jc,Ja,Je,Jd],[0x00cccc0000cccc00,Kq,Jb,Jc,Jf,Je,Jd],[XU,Jh,Jr,Jf,Ja,Jg,Jd],[K3,Jk,Jb,Jh,Jf,Ja,Jd],[K3,Jb,Jh,Ja,Jt,Jd],[K3,Jh,Jr,Jf,Ja,Jg,Jd],[Kf,Jk,Jb,Jf,Ja,Jg,Jd],[Kf,Jb,Jh,Ja,Jg,Jt,Jd],[0x00ff33cc00ff33cc,Jb,Jc,Jf,Je,Jd],[QJ,Jb,Jh,Ja,Jg,Jd],[Qx,J5,JL,Jc,Je,Jd],[Qx,J5,Jc,Ja,Je,Jd],[Qx,JL,Jb,Jh,Jg,Jd],[Qx,Jb,Jh,Ja,Jg,Jd],[Qx,Jb,Jc,Ju,Je,Jd],[0x0300cfcc0300cfcc,Jb,Jc,Ja,Je,Jd],[V0,JM,Jb,Jh,Ja,Je,Jd],[V0,Jb,Jc,Yu,Ja,Je,Jd],[0x03020f0a03020f0a,J9,Jb,Jc,Ja,Je,Jd],[0x0c080f0a0c080f0a,Jb,KI,Jc,Ja,Je,Jd],[Jl,J5,JL,Jc,Je,Jd],[Jl,J5,Qd,Jc,Ja,Je,Jd],[Jl,J5,Jh,Ja,Jg,Jd],[Jl,JL,Jb,Jh,Jg,Jd],[Jl,Jj,Jb,QW,Ja,Je,Jd],[Jl,Jj,Jb,Jc,Ja,Je,J1],[Jl,Jj,Jb,Jc,Ja,Je,JB],[Jl,KG,Jb,Jc,Ja,Je,JF],[Jl,Vs,Jb,Jc,Ja,Je,Jd],[Jl,JT,Jb,Jc,Ja,J0,Je],[Jl,Kk,Jb,Jh,Ja,Je,Jd],[Jl,Kh,Jb,Jc,Ja,JO,Je],[Jl,V2,Jb,Jc,Ja,Je],[Jl,QO,Jb,Jc,Ja,Je],[Jl,Jk,Jb,Jh,Ja,Jg,Jd],[Jl,Jk,Jb,Jh,Ja,Jd],[Jl,Jk,Jb,Jc,Ja,Je,Jd],[Jl,Jk,Jb,Jc,Ja,Jd],[Jl,Jk,Jb,Ja,Je,Jd],[Jl,Jk,Jb,Ja,Jg,Jd],[Jl,Qd,Jb,Jh,Ja,Jg,Jd],[Jl,X6,Jb,Jc,Ja,Je,Jd],[Jl,V3,Jb,Jc,Ja,Je,Jd],[Jl,X7,Jb,Jc,Ja,Je,Jd],[Jl,JE,Jb,Jh,Ja,Jg,Jd],[Jl,JE,Jb,JY,Jc,Ja,Je],[Jl,JE,Jb,Jc,Ja,J0,Je],[Jl,Jb,Jh,Jr,Ja,Jg,Jd],[Jl,Jb,Jh,Ja,KC,Jg,Jd],[Jl,Jb,Jh,Ja,Jg,Jd,JD],[Jl,Jb,Jh,Ja,Jg,Jd,JW],[Jl,Jb,Jh,Ju,Jg,Jd],[Jl,Jb,Jc,JZ,Ja,Je,JC],[Jl,Jb,Jc,QY,Ja,Je,Jd],[Jl,Jb,Jc,Yt,Ja,Je,Jd],[Jl,Jb,Jc,Jy,Ja,Je,JB],[Jl,Jb,Jc,Ja,Je,J1,JB],[Jl,Jb,Jc,Ja,Je,Q5,Jd],[Jl,Jb,Jc,Ja,Je,Y2,Jd],[Jl,Jb,Jc,Ja,Je,JA,JC],[Jl,Jb,Jc,Ja,Je,VO,Jd],[Jl,Jb,Jc,Ja,Je,VP,Jd],[Jl,Jb,Jc,Ja,Je,Kx,Jd],[Jl,Jb,Jc,Ju,Je,Jd,JW],[Jl,Jh,Jr,Ja,Jg,Jd],[Jl,Jc,Jr,Ja,Je,Jg,Jd],[Jl,Jc,Jr,Ja,Je,Jd,JW],[V1,Jb,Jc,Ja,Je,Jd,JB],[V1,Jb,Jc,Ja,Je,JB],[0x0f0a03020f0a0302,Jb,Jc,Ja,KL,Je,Jd],[Qb,Jb,Jh,Ja,Jg,Jd],[Qb,Jh,Jc,Jr,Ja,Je,Jd],[Qj,Jb,Jh,Ja,Jg,Jd],[Qj,Jb,Jh,Ju,Jg,Jd],[Qj,Jb,Jc,Ju,Je,Jd,JW],[QK,Jb,Jh,Ja,Jg,Jd],[XY,Jh,Jc,Jr,Ja,Je,Jd],[QL,Jb,Jh,Ja,Jg,Jd],[Vq,Jb,Jh,Ja,Jg,Jd],[K5,KG,Jb,Jc,Ja,Je],[K5,Jb,Jh,Ja,Jg,Jd],[QN,Jb,Jh,Ja,Jg,Jd],[XZ,Jh,Jr,Jf,Ja,Jg,Jd],[Qc,Jk,Jb,Jh,Jf,Ja,Jd],[Qc,Jk,Jb,Jc,Jf,Ja,Jd],[Qc,Jk,Jb,Jf,Ja,Je,Jd],[Qc,Jk,Jb,Jf,Ja,Jg,Jd],[Qc,Jb,Jh,Jf,Ja,Jg,Jd],[Qc,Jh,Jr,Jf,Ja,Jg,Jd],[J5,Jk,Jf,Ja,Jg,Jd],[J5,Jh,Jf,QC,Ja,Jg,Jd],[J5,Jh,Ja,Jg,Jt,Jd],[J5,Jc,QB,Ja,Je,Jd],[Kj,J9,Jb,Jc,Jf,Je,Jd],[0x3300cc003300cc00,Jk,Jb,Jh,Jf,Ja,Jd],[JL,JM,Jb,Jh,Jf,Je,Jd],[JL,Jk,Jb,Jf,Jg,Jd],[JL,KP,Jb,Jh,Jf,Jg,Jd],[JL,Jb,Vx,Jh,Jf,Jg,Jd],[JL,Jb,Jh,Jf,Jq,Jg,Jd],[JL,Jb,Jh,Jg,Jt,Jd],[JL,Jb,Jc,Qq,Je,Jd],[JL,Jb,Jf,Ju,Jg,Jd],[0x3322302033223020,Jb,Jc,Ja,Je,Jd],[Qk,Jb,Jh,Jf,Ja,Je,Jd],[Qk,Jh,Jf,Ja,JJ,Je,Jd],[JM,Jj,Jf,Ja,Je,JA,Jd],[JM,Jp,Jb,Ja,Je,Jd],[JM,Jb,Jh,Kc,Ja,Je,Jd],[JM,Jb,Jh,Jm,Ja,Je,Jd],[JM,Jb,Jh,Ja,Je,Jn,Jd],[JM,Jb,JY,Jf,Ja,Je,Jd],[JM,Jb,K7,Jf,Ja,Je,Jd],[JM,Jb,Jc,Jf,Ja,Je,JB],[JM,Jb,Jc,Km,Je,Jd],[JM,Jb,Jc,Ja,Je,0xffff0302ffff0302,Jd],[JM,Jh,Jr,Jf,Ja,Je,Jd],[JM,Jh,Jf,Ja,Je,JA,Jd],[0x332233223322ffaa,Jb,Jc,Jf,Ja,Je,Jd],[0x33223322ffaa3322,Jb,Jc,Jf,Ja,Je,Jd],[0x33223322ffff3322,Jb,Jc,Jf,Ja,Je,Jd],[Vr,Jb,Jc,Jf,Ja,Je,Jd],[Vr,Jc,Jf,Ja,JJ,Je,Jd],[Vr,Jc,Jf,Ja,Je,Jd],[J9,Jb,Jh,Jf,Ja,Jg,Jd],[J9,Jb,Jc,Kc,Ja,Je,Jd],[J9,Jb,Jc,Jm,Ja,Je,Jd],[J9,Jb,Jc,Ja,Je,Jn,Jd],[J9,Jc,Jr,Jf,Ja,Je,Jd],[J9,Jc,Jy,Jf,Ja,Je,Jd],[J9,Jc,Jf,Ja,Je,JA,Jd],[J9,Jc,Jf,Ja,Je,Jd,JD],[Jj,Jk,Jb,JI,Jc,Jf,Ja],[Jj,Jk,Jb,Jc,Jf,Ja,Jz],[Jj,Js,Jb,Jc,Ja,Jd],[Jj,Jb,Qe,JZ,Jf,Ja,Je],[Jj,Jb,Qe,Jf,Ja,Je,JC],[Jj,Jb,Qe,Kv,Ja,Je,Jd],[Jj,Jb,Qe,Ja,Je,Jn,Jd],[Jj,Jb,Jc,Jf,Ja,YZ,KY],[Jj,Jb,Jc,Jf,Ja,JA,JB],[Jj,Jb,Jc,Jf,Ja,Jv,JB],[Jj,Jb,Jc,Km,Jq,Je,Jd],[Jj,Jb,Jc,Xr,Ja,Je,Jd],[Jj,Jb,Jc,Xs,Ja,Je,Jd],[Jj,Jb,Jc,YE,Ja,Je,Jd],[Jj,Jb,Jc,Xu,Ja,Je,Jd],[Jj,Jb,Jc,Xw,Ja,Je,Jd],[Jj,Jb,Jc,Jm,Ja,Je,Kw],[Jj,Jb,Jc,Jm,Ja,Je,K0],[Jj,Jb,Jc,Jm,Ja,Je,Ko],[Jj,Jb,Jc,Kn,Jq,Je,Jd],[Jj,Jb,Jc,Ja,Je,KX,Jd],[Jj,Jb,Jc,Ja,Je,KO,Jd],[Jj,Jb,Jc,Ja,KX,Jd],[Jj,Jb,Jc,Ja,J7,Jd,JG],[Jj,Jb,Jf,Ja,KL,Je,Jd],[Jj,Jb,Jf,Ja,JV,Je,Jd],[Jj,Jb,Jf,Ja,YN,Je,Jd],[Jj,Jb,Ja,KM,Je,Jd],[Jj,Xf,Jf,Ja,JJ,Je,Jd],[KG,Kk,Jb,Jc,Jf,Ja,Je],[Vs,Jb,Jc,Ja,Je,Jt,Jd],[KA,Jb,Jh,Jc,Ja,Je,Jd],[KA,Jb,Jc,Ja,Je,KX,Jd],[KA,Jb,Jc,Ja,Je,Jd,0xffffffff33330300],[KA,Jb,Jc,Ja,Je,Jd,JG],[KA,Jb,Ja,Je,Jg,Jd],[0x3333030333330202,Jb,Jc,Ja,Je,Jd],[0x33330f0033330f00,Jb,Jc,Ja,Je,Jd],[JQ,K6,Jb,Jf,Ja,Je,Jd],[JQ,Jb,Jh,Jm,Ja,Je,Jd],[JQ,Jb,JY,Jf,Ja,Je,Jd],[JQ,Jb,K7,Jf,Ja,Je,Jd],[JQ,Jb,Jc,Jf,Ja,Je,JB],[JQ,Jb,Jm,Ja,Je,QF],[0x3333300033333000,Jb,Jc,Ja,Je,KO,Jd],[0x3333303022222020,Jb,Jc,Ja,Je,Jd],[Jp,Kk,Jb,Ja,Je,Jd],[Jp,Js,Jb,Jc,Ja,Je,Jd],[Jp,Js,Jb,Ja,Je,Jd],[Jp,QP,Jb,Ja,Je,Jd],[Jp,Jb,Xe,Ja,Je,Jd],[Jp,Jb,Qe,Ja,Je,Jd],[Jp,Jb,Xg,Jc,Ja,Je,Jd],[Jp,Jb,Jh,Jc,Ja,Jv,Jd],[Jp,Jb,Jh,Ja,Jg,Jd],[Jp,Jb,0xcccc8a8acccc8a8a,Jc,Ja,Je,Jd],[Jp,Jb,JY,Ja,Je,Jd],[Jp,Jb,QW,Ja,Je,Jd],[Jp,Jb,Jc,QX,Ja,Je,Jd],[Jp,Jb,Jc,Ks,Ja,Je,Jv],[Jp,Jb,Jc,Yo,Ja,Je,Jd],[Jp,Jb,Jc,Qr,Ja,Jd],[Jp,Jb,Jc,0xeeeeefef00000000,Ja,Je],[Jp,Jb,Jc,Ja,Jq,Je,Kp],[Jp,Jb,Jc,Ja,KV,Je],[Jp,Jb,Jc,Ja,0xffccffcf00000000,Je],[Jp,Jb,Jc,Ja,JO,Je,JF],[Jp,Jb,Jc,Ja,Je,KW,Jd],[Jp,Jb,Jc,Ja,Je,J1],[Jp,Jb,Jc,Ja,Je,JA,Kp],[Jp,Jb,Jc,Ja,Je,K0],[Jp,Jb,Jc,Ja,Je,Jv,Kp],[Jp,Jb,Jc,Ja,Je,JB],[Jp,Jb,Jc,Ja,Je,0xffffffff00330030],[Jp,Jb,Jc,Ja,Je,0xffffffff11111010],[Jp,Jb,Jc,Ju,Je,Jd],[Jp,Jb,KQ,Ja,Je,Jd],[Jp,Jb,Ks,Ja,Je,Jg],[Jp,Jb,Qp,Ja,Je,Jd],[Jp,Jb,KT,Ja,Je,Jd],[Jp,Jb,Yw,Ja,Je,Jd],[Jp,Jb,Ja,Jq,Je,Jg,Jd],[Jp,Jb,Ja,Je,Q6,Jd],[Jp,Jb,Ja,Je,Jg,Jd,JD],[Jp,Jb,Ja,Je,Jg,Jd,J2],[Jp,Jb,Ja,Je,Jg,Kp],[Jp,Jc,Jr,Ja,Je,Jd],[0x3333303077777070,Jb,Jc,Ja,Je,Jd],[Vc,Jb,Jc,Ja,Je,Jg,Jd],[Vc,Jb,Jc,Ja,Je,JF],[Vc,Jb,Jc,Ja,Je,JG],[0x33333030fffffcfc,Jb,Jc,Ja,Je,Jg,Jd],[Kg,Jb,JY,Jf,Ja,Je,Jd],[Kg,Jb,Jc,Jf,Ja,Je,JB],[Kg,Jb,Jc,Ja,Je,KX,Jd],[JT,Jb,Jc,Vh,Ja,Je],[JT,Jb,Jc,Ja,Je,Vm],[Kk,Jb,Jc,Ja,Je,0xffff0303ffff0202,Jd],[Kk,Jh,Jf,Ja,Jq,Je,Jd],[Kh,Jb,Jc,Jm,Ja,JO,Je],[Kh,Jb,Jc,Ja,Je,J7,Jd],[V2,Jb,Jc,Ja,Je,Jn],[QO,Jb,Jc,Jf,Ja,Je,Jg],[QO,Jb,Jc,Jm,Ja,Je],[QO,Jb,Jc,Ja,Je,Jn],[0x3333cccc00000000,Jk,Jb,Jf,Ja,Jg,Jd],[Jk,Qd,Jb,Jf,Ja,Jg,Jd],[Jk,KH,Jb,Jh,Jf,Ja,Jd],[Jk,KP,Jb,Jh,Jf,Ja,Jd],[Jk,JE,Jb,Jf,Ja,Jg,Jd],[Jk,Jb,QT,Jh,Jf,Ja,Jd],[Jk,Jb,QT,Jc,Jf,Ja,Jd],[Jk,Jb,QT,Jf,Ja,Je,Jd],[Jk,Jb,QT,Jf,Ja,Jg,Jd],[Jk,Jb,0xcc003300cc003300,Jh,Jf,Ja,Jd],[Jk,Jb,Jh,JI,Jf,Ja],[Jk,Jb,Jh,JI,Jf,Ja,Jg],[Jk,Jb,Jh,Jf,QC,Ja,Jd],[Jk,Jb,Jh,Jf,Ja,Q1,Jd],[Jk,Jb,Jh,Jf,Ja,Jq,Jd],[Jk,Jb,Jh,Jf,Ja,Jg,Jz],[Jk,Jb,Jh,Jf,Ja,Qu,Jd],[Jk,Jb,Jh,Jf,Ja,K1,Jd],[Jk,Jb,Jh,Jf,Ja,Jz],[Jk,Jb,Jh,J3,Ja,Jg,Jd],[Jk,Jb,Jh,J3,Ja,Jd],[Jk,Jb,Jh,Ja,Jg,Jt,Jd],[Jk,Jb,Jh,Ja,Jt,Jd],[Jk,Jb,JI,Jc,Jf,Ja],[Jk,Jb,JI,Jc,Jf,Ja,Je],[Jk,Jb,JI,Jc,Jf,Ja,Jg],[Jk,Jb,JI,Jf,Ja,Je],[Jk,Jb,JI,Jf,Ja,Je,Jg],[Jk,Jb,JI,Jf,Ja,Jg],[Jk,Jb,JI,Jf,Ja,Jg,Jd],[Jk,Jb,Jc,JZ,Jf,Ja],[Jk,Jb,Jc,Jf,Ja,Q1,Jd],[Jk,Jb,Jc,Jf,Ja,Jq,Jd],[Jk,Jb,Jc,Jf,Ja,Je,Jz],[Jk,Jb,Jc,Jf,Ja,JA,Jd],[Jk,Jb,Jc,Jf,Ja,Jg,Jz],[Jk,Jb,Jc,Jf,Ja,Jv,Jd],[Jk,Jb,Jc,Jf,Ja,JC],[Jk,Jb,Jc,Jf,Ja,Jz],[Jk,Jb,Jc,Kv,Ja,Jd],[Jk,Jb,Jc,J3,Ja,Je,Jd],[Jk,Jb,Jc,J3,Ja,Jd],[Jk,Jb,Jc,Ja,Je,Jt,Jd],[Jk,Jb,Jc,Ja,Jn,Jd],[Jk,Jb,Jc,Ja,Jt,Jd],[Jk,Jb,Jr,Jf,Ja,Jg,Jd],[Jk,Jb,Jy,Jf,Ja,Je,Jd],[Jk,Jb,Jf,Ja,Q1,Je,Jd],[Jk,Jb,Jf,Ja,Q1,Jg,Jd],[Jk,Jb,Jf,Ja,Jq,Je,Jd],[Jk,Jb,Jf,Ja,Jq,Jg,Jd],[Jk,Jb,Jf,Ja,Ju,Jg,Jd],[Jk,Jb,Jf,Ja,JH,Je,Jd],[Jk,Jb,Jf,Ja,Je,J1],[Jk,Jb,Jf,Ja,Je,Jg,Jz],[Jk,Jb,Jf,Ja,Je,JB],[Jk,Jb,Jf,Ja,Je,Jz],[Jk,Jb,Jf,Ja,KC,Jg,Jd],[Jk,Jb,Jf,Ja,Jg,Jd],[Jk,Jb,Jf,Ja,Jg,Jd,Jz],[Jk,Jb,Jf,Ja,Jg,Jd,JD],[Jk,Jb,Jf,Ja,Jg,Jd,JW],[Jk,Jb,Jf,Ja,Jg,Jd,J2],[Jk,Jb,Jf,Ja,Jg,Jz],[Jk,Jb,Jf,Ju,Jg,Jd],[Jk,Jb,Ku,Ja,Je,Jd],[Jk,Jb,J3,Ja,Je,Jd],[Jk,Jb,J3,Ja,Jg,Jd],[Jk,Jb,Kc,Ja,Jg,Jd],[Jk,Jb,Jm,Ja,Je,Jd],[Jk,Jb,Jm,Ja,Jg,Jd],[Jk,Jb,Ja,Je,Jt,Jd],[Jk,Jb,Ja,Jg,Jn,Jd],[Jk,Jb,Ja,Jg,Jt,Jd],[Jk,Jr,Jf,Ja,Jg,Jd],[K6,Jb,Jh,Jf,Ja,Jg,Jd],[K6,Jb,Jc,Jf,Ja,Je,Jd],[K6,Jb,Jf,Ja,Jg,Jd],[Js,Jb,Jh,Ja,Jg,Jt,Jd],[Js,Jb,Jh,Ja,Jg,Jd],[Js,Jb,Jc,Ja,Je,Jg,Jd],[Js,Jb,Jc,Ja,Je,Jd],[Js,Jb,Jc,Ja,Jg,Jd],[Js,Jb,Ja,Je,Jg,Jd],[Js,Jb,Ja,Jg,Jt,Jd],[Js,Jb,Ja,Jg,Jd],[Vd,Jb,Jh,Jf,Ja,Jg,Jd],[Vd,Jb,Jf,Ja,Jg,Jd],[Qd,Jb,Jh,Ja,Jg,Jt,Jd],[V3,Jc,Jf,Ja,Jq,Je,Jd],[0x3333ffff3333cccc,Jb,Jf,Ja,Jg,Jd],[0x3377307033773070,Jb,Jc,Ja,Je,Jd],[0x33cc000033cc0000,V4,Jb,Jc,Jf,Je,Jd],[V5,Jb,Jc,Ja,Je,Jd,JC],[V5,Jb,Jc,Ja,Je,JC],[0x5454fcfc0000fcfc,Jb,Jc,Ja,Je,Jd],[KH,Jh,Jr,Jf,Ja,Jg,Jd],[KP,Jb,Jh,Jf,Ju,Jg,Jd],[KP,Jh,Jr,Jf,Ja,Jg,Jd],[KP,Jh,Jf,Ja,Jg,Jd,JD],[Vu,Jh,Jf,Ja,Jg,Jd],[JE,Jb,Jh,Ja,Jg,Jt,Jd],[JE,Jb,JY,Jc,Ja,Je,Jn],[JE,Jb,Jc,Vh,Ja,Je],[JE,Jb,Jc,Jm,Ja,J0,Je],[JE,Jb,Jc,Ja,Je,Vm],[0x7777707033333030,Jb,Jc,Ja,Je,Jd],[Vv,Jb,Jh,Jf,Ja,Jg,Jd],[Vv,Jb,Jc,Ja,Je,Jt,Jd],[Jb,QQ,Jh,Jf,Ja,Jg,Jd],[Jb,Yf,Jh,Jf,Ja,Jg,Jd],[Jb,Qm,Jc,Jf,Ja,Je,JC],[Jb,Vw,JY,Jc,Jf,Ja,Je],[Jb,Vx,Jh,Jf,Ja,Jg,Jd],[Jb,Qn,Jc,Jf,Ja,Je,JB],[Jb,Vy,Jc,Jf,Ja,J0,Je],[Jb,QT,Jh,Jf,Ja,Jg,Jd],[Jb,Xg,Jc,Ja,Je,Jd],[Jb,Yk,Jc,Jf,Ja,Je,Jd],[Jb,KI,Jh,Jc,Jf,Ja,Jd],[Jb,KI,Jc,JZ,Jf,Ja,Je],[Jb,KI,Jc,Jf,Ja,Je,JC],[Jb,KI,Jc,Kv,Ja,Je,Jd],[Jb,KI,Jc,Jm,Ja,Je,Jd],[Jb,KI,Jc,Ja,Je,Jn,Jd],[Jb,Jh,QV,Jf,Ja,Jg,Jd],[Jb,Jh,JI,Jf,Ja,Jg],[Jb,Jh,Jc,KR,Ja,Je,Jd],[Jb,Jh,Jc,0xccccffaaccccffaa,Jf,Ja,Jd],[Jb,Jh,Jc,Jf,Ja,JV,Jd],[Jb,Jh,Jc,QB,Jq,Je,Jd],[Jb,Jh,Jc,Km,Jq,Je,Jd],[Jb,Jh,Jc,Kn,Jq,Je,Jd],[Jb,Jh,Jc,Ja,KM,Je,Jd],[Jb,Jh,Jc,Ja,Je,KX,Jd],[Jb,Jh,Jc,Ja,Je,KO,Jd],[Jb,Jh,Jc,Ja,J7,Jg,Jd],[Jb,Jh,Jc,Ja,KO,Jd],[Jb,Jh,Qq,Ja,Jg,Jd],[Jb,Jh,J6,Ja,Je,Jg,Jd],[Jb,Jh,J6,Ja,Jg,Jd],[Jb,Jh,Jr,Ja,Jg,Jt,Jd],[Jb,Jh,Jf,QC,Ju,Jg,Jd],[Jb,Jh,Jf,YG,Ja,Jg,Jd],[Jb,Jh,Jf,Ja,KL,Je,Jd],[Jb,Jh,Jf,Ja,JV,Je,Jd],[Jb,Jh,Jf,Ja,JV,Jg,Jd],[Jb,Jh,Jf,Ja,JV,Jd],[Jb,Jh,Jf,Ja,Qs,Jg,Jd],[Jb,Jh,Jf,Ja,JJ,Jg,Jd],[Jb,Jh,Jf,Ja,VL,Jg,Jd],[Jb,Jh,Jf,Ja,KU,Jg],[Jb,Jh,Jf,Ja,KV,Jg],[Jb,Jh,Jf,Ja,0xffee3322ffee3322,Je,Jd],[Jb,Jh,Jf,Ja,KC,Jg,JD],[Jb,Jh,Jf,Ja,Kx,Jg,Jd],[Jb,Jh,Jf,Ja,Kx,Jd],[Jb,Jh,Jf,Ja,XH,Jg,Jd],[Jb,Jh,Jf,Ja,Jg,Y4,Jd],[Jb,Jh,Jf,Ja,Jg,K0],[Jb,Jh,Jf,Ja,Jg,Y9],[Jb,Jh,Jf,Ja,Jg,Jz],[Jb,Jh,Jf,VL,Ju,Jg,Jd],[Jb,Jh,Jf,KU,Ju,Jg],[Jb,Jh,Jf,Ju,Jg,Qu,Jd],[Jb,Jh,YA,Ja,Jg,Jd],[Jb,Jh,VG,Ja,Jg,Jd],[Jb,Jh,QZ,Ja,Jg,Jd],[Jb,Jh,J3,Ja,Jg,Jd],[Jb,Jh,Vg,Ja,Jg,Jd],[Jb,Jh,QB,Ja,Jg,Jd],[Jb,Jh,Km,Ja,Jg,Jd],[Jb,Jh,Kc,Ja,Jq,Jg,Jd],[Jb,Jh,Jm,Ja,Jq,Jg,Jd],[Jb,Jh,Kn,Ja,Jg,Jd],[Jb,Jh,KK,Ja,Jg,Jd],[Jb,Jh,Ja,Jq,Jg,Jn,Jd],[Jb,Jh,Ja,Jq,Jg,Jt,Jd],[Jb,Jh,Ja,KM,Je,Jd],[Jb,Jh,Ja,Ju,Jg,Jt,Jd],[Jb,Jh,Ja,Vk,Jg,Jd],[Jb,Jh,Ja,J7,Jg,Jd],[Jb,Jh,Ja,KC,Jg,Jt,Jd],[Jb,Jh,Ja,Jg,Vl,Jd],[Jb,Jh,Ja,Jg,XL,Jt,Jd],[Jb,Jh,Ja,Jg,Y6,Jd],[Jb,Jh,Ja,Jg,Jt,Jd,JD],[Jb,Jh,Ja,Jg,Jt,Jd,JW],[Jb,Jh,Ja,Jg,Jt,Jd,J2],[Jb,Jh,Ja,Jt,K1,Jd],[Jb,Jh,Ju,Jg,Jt,Jd],[Jb,Xh,Jc,Ja,Je,Jd],[Jb,QV,Jf,Ja,Jg,Jd],[Jb,0xcccc3333cccc0000,Jf,Ja,Jg,Jd],[Jb,VD,Jc,Ja,Je,KO,Jd],[Jb,JN,Jc,QY,Jf,Ja,Je],[Jb,JY,Jc,Jf,Ja,JJ,Je],[Jb,JY,Jc,Jf,Ja,Je,Q8],[Jb,JY,Jc,Ja,Je,J7,Jd],[Jb,JY,KJ,Jf,Ja,Je],[Jb,K7,Jc,Ja,Je,J7,Jd],[Jb,Jc,KQ,Ja,Je,J7,Jd],[Jb,Jc,QX,Ja,Je,Jd],[Jb,Jc,Yn,KR,Ja,Je],[Jb,Jc,Ks,Ja,Je,Kp],[Jb,Jc,Yo,Ja,Je,Jd],[Jb,Jc,0xccccff0000000000,Xj,Jf,Ja,Je],[Jb,Jc,JZ,Jm,Ja,Je,JC],[Jb,Jc,Ys,Jf,Ja,Je],[Jb,Jc,QY,Jm,Ja,Je,Jd],[Jb,Jc,Xk,Ja,Je,Jd],[Jb,Jc,Qq,Ja,Je,Jd,JW],[Jb,Jc,0xcfcccfcc0000cfcc,Ja,Je,Jd],[Jb,Jc,J6,Ja,J0,Je,Jd],[Jb,Jc,J6,Ja,Qa,Je,Jd],[Jb,Jc,J6,Ja,Je,KW,Jd],[Jb,Jc,J6,Ja,Je,JB],[Jb,Jc,J6,Ja,Je,JC],[Jb,Jc,Jy,Ja,Je,Jn,JB],[Jb,Jc,Yz,Vi,Je,Jd],[Jb,Jc,Jf,Ja,YK,Je,Jd],[Jb,Jc,Jf,Ja,KL,Je,J1],[Jb,Jc,Jf,Ja,KL,Je,JB],[Jb,Jc,Jf,Ja,VJ,Je,Jd],[Jb,Jc,Jf,Ja,JJ,J0,Je],[Jb,Jc,Jf,Ja,0xffcc330000000000,XC,Je],[Jb,Jc,Jf,Ja,0xffccffcc0000cccc,Je],[Jb,Jc,Jf,Ja,Q3,J0,Je],[Jb,Jc,Jf,Ja,JO,Je,Q5],[Jb,Jc,Jf,Ja,J0,KN],[Jb,Jc,Jf,Ja,Je,Y1],[Jb,Jc,Jf,Ja,Je,0xffffff0033330000],[Jb,Jc,Jf,Ja,Je,0xffffffcc0000cccc],[Jb,Jc,Jf,Ja,Je,0xffffffcc33330000],[Jb,Jc,Ku,Ja,KL,Je,Jd],[Jb,Jc,YD,Vj,Je,Jd],[Jb,Jc,QB,Ju,Je,Jd],[Jb,Jc,Km,Jq,Je,Jg,Jd],[Jb,Jc,Xr,Ja,Je,Jg,Jd],[Jb,Jc,Xs,Ja,Je,Jg,Jd],[Jb,Jc,Kc,KU,Ju,Je],[Jb,Jc,Vh,Ja,Je,Jg,Jd],[Jb,Jc,Xu,Ja,Je,Jg,Jd],[Jb,Jc,Xw,Ja,Je,Jg,Jd],[Jb,Jc,Jm,Ja,KL,Je,Jd],[Jb,Jc,Jm,Ja,JV,Je,Jd],[Jb,Jc,Jm,Ja,Je,JA,JC],[Jb,Jc,Jm,Ja,Je,Kx,Jd],[Jb,Jc,Kn,Jq,Je,Jg,Jd],[Jb,Jc,Xx,Ja,Je,Jg,Jd],[Jb,Jc,KK,Jq,Je,Jg,Jd],[Jb,Jc,KK,Je,Jg,Jd,J2],[Jb,Jc,KK,Je,K1,Jd],[Jb,Jc,YH,Ja,Je,Jg,Jd],[Jb,Jc,0xff00fcccff00fccc,Ja,Je,Jd],[Jb,Jc,Ja,0xff33fc00ff33fc00,Je,Jd],[Jb,Jc,Ja,XA,Je,Jd],[Jb,Jc,Ja,KL,Je,Jn,Jd],[Jb,Jc,Ja,JV,YU,Je,Jd],[Jb,Jc,Ja,JV,Je,Jn,Jd],[Jb,Jc,Ja,JV,Je,Jt,Jd],[Jb,Jc,Ja,XB,Je,Jg,Jd],[Jb,Jc,Ja,YM,Je,Jg,Jd],[Jb,Jc,Ja,VK,KM,Je,Jd],[Jb,Jc,Ja,Q2,Je,Jd],[Jb,Jc,Ja,Je,YW,KX],[Jb,Jc,Ja,Je,Kw,Ko],[Jb,Jc,Ja,Je,YX,Jd],[Jb,Jc,Ja,Je,0xffff0f0033330300,Jd],[Jb,Jc,Ja,Je,J7,JB],[Jb,Jc,Ja,Je,J7,JC],[Jb,Jc,Ja,Je,J1,Jn,JB],[Jb,Jc,Ja,Je,Q5,Jn,Jd],[Jb,Jc,Ja,Je,VO,Jt,Jd],[Jb,Jc,Ja,Je,VP,Jt,Jd],[Jb,Jc,Ja,Je,Kx,Jn,Jd],[Jb,Jc,Ja,Je,Kx,Y7,Jd],[Jb,Jc,Ja,Je,Kx,Jt,Jd],[Jb,Jc,Ja,Je,Jg,Vm,Jd],[Jb,Jc,Ja,Je,Jg,XI,Jd],[Jb,Jc,Ja,Je,Jg,XK,Jd],[Jb,Jc,Ja,Je,Jg,0xfffffcfc0000fcfc,Jd],[Jb,Jc,Ja,Je,Jg,0xfffffcfc33333030,Jd],[Jb,Jc,Ja,Je,Jg,Y5,Jd],[Jb,Jc,Ja,Je,Jg,Y8,Jd],[Jb,Jc,Ja,KX,Jg,Jd],[Jb,Jc,Jq,KM,Je,Jd],[Jb,Jc,Jq,Je,KO,Jd],[Jb,Jc,KM,Je,Jv,Jd],[Jb,Jc,Ju,Je,Jg,Jt,Jd],[Jb,Jc,Ju,Je,Jt,Jd],[Jb,Jc,JH,Je,KO,Jd],[Jb,KR,Ja,Je,Jg,Jd],[Jb,Jr,Jf,Ja,Jg,Jd,JW],[Jb,Jf,Ja,YP,Jg,Jd],[Jb,Jf,Ja,Ju,Jg,Jd,JW],[Jb,Jf,Ju,Jg,Jd,JW],[Xb,Jh,Jf,Ja,Jg,Jd],[Qm,Jc,Jf,Ja,Jq,Je,JB],[Qn,Jc,Jf,Ja,Jq,Je,JC],[Yk,Jc,Jf,Ja,JJ,Je,Jd],[Jh,Jc,Jr,YB,Ja,Je,Jd],[Jh,Yx,Jr,Jf,Ja,Jg,Jd],[Jh,VF,Jr,Jf,Ja,Jg,Jd],[Jh,Jr,Jf,QC,Ja,Jg,Jd],[Jh,Jr,Jf,Ja,Jq,Jg,Jd],[Jh,Jr,Jf,Ja,YT,Jg,Jd],[Jh,Jr,Jf,Ja,Jg,Qu,Jd],[Jh,Jr,Jf,Ja,Jg,K1,Jd],[Jh,Jr,Ja,Jg,Jt,Jd],[Jh,Jy,Jf,Ja,JA,Jg,Jd],[Jh,Jf,Ja,Qs,Jg,Jd],[Jh,Jf,Ja,JJ,Jg,Jd],[Jh,Jf,Ja,Jq,Jg,Jd,JD],[JY,Jc,Jf,Ja,JJ,Je],[Jc,QY,Jf,Ja,Jq,Je,Jd],[Jc,Jr,Ja,Je,Jg,Jt,Jd],[Jc,Jy,Jf,Ja,Jq,Je,JB],[Jc,Jy,Jf,Ja,Je,JA,JB],[Jc,Jy,Jf,Ja,Je,JA,JC],[Jc,Jf,Ja,YK,JJ,Je,Jd],[Jc,Jf,Ja,VJ,JJ,Je,Jd],[Jc,Jf,Ja,JV,Qs,Je,Jd],[Jc,Jf,Ja,JV,Je,Jd,JD],[Jc,Jf,Ja,JJ,J0,Je],[Jc,Jf,Ja,Jq,Je,Q5,Jd],[Jc,Jf,Ja,Jq,Je,JA,JC],[Jr,Jf,Ja,Jg,Jd,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 348) (nx := stop_x_5) (decHints stop_P 2649 [0x30f3076f5a1f02df,0xfb3f25f0415f287f,0x0f11f124051704c3,0xb011b01b00b21b06,0xb50b41f4c70f0b21,0xb0b90f4c80f0b4c0,0x0f141263fa0f4205,0xf02fe7fcbf0410ba,0x405b8f107521df5c,0x1b01b94f84f6c27a,0x70df051f540a14c3,0xf42003f39bf2fa38,0xf10ba0b32731df03,0x1ed300f2e1dfeb1d,0x01c1f8b11c11c61f,0xfed17fb0f61f508b,0x0c1df300fc02dfb0,0x4b10ba0b10b14c7d,0x2d202f04127b05b0,0xf166f027b20fc3f2,0xc8f5b20f3b61dff5,0x23f7831df1035b34,0xf1acfe91df13f10f,0x4f710fa127b172a9,0x737bbcf37b74b71a,0x1df30e8f37373a0f,0x13f123fa4f13f783,0xfc51df3b13b6f137,0xfb6fa375d771dfb2,0xf407021027bc0f33,0x302caf5b0baf4cba,0x7ba024020302ab07,0xab01b07021027102,0x37b353230a571b02,0xc3f0b03b1011f43f,0xdb103b040b2071f4,0x5b7fb1471f70b707,0x131a8414b5b1453f,0x230a1b44ba1360f4,0x024b09b04b081f30,0x0527b0481f017202,0x2021a9b0131027b5,0xdf3f21df8cf1217b,0xf17b54b51d4f5cd0,0xa1df3093ff91df73,0x35c4f3f21df53520,0x8cf591f103f517b5,0x4fd4f1cd0df5d4f3,0x5013b6f131277b5c,0xc13067fa0210502c,0x91df0a1df32c313c,0x5077f57b4b3022cf,0x051cbf2c504351a1,0x9b1a83f0517b9b01,0x3fde1df39bde1df0,0x10512dafeaf5a1f8,0x52eaf58db4fdaf54,0x5050504021025252,0x5152c193f21b5050,0x49b57b9b351e4f53,0x4f6c030250515050,0x101b1f55b08b32cf,0xb06c0415b09bb1f0,0x3017ac1f419b3015,0x09b047d03c1f05f0,0x250e7f02f1731404,0xfd1fa02323011b10,0x53b00be1f02f8a0d,0x04042d0f3b1dbe1f,0xb41dfa425f050505,0xa350b515135f50b5,0x1df171df24fa173b,0x9f144f7304045ff6,0x7f14c55f14c13151,0xf0d1dfa155f537fa,0x1cbb51bb1bb34bb7,0x168fbb15b0c960df,0x15b7b4c1bb1bb1bb,0x0d5f5b09b01f3f9b,0xb35bb5b1cbb57f4b,0x21bb168fbb13bb3b,0xf402ff5f28dc3f04,0xc3f0b3fc3f1e1f02,0xdf34c040404bb71f,0x5ffbf61f451dfa61,0xbb65fccf1a3fd7fa,0x61df34bb75f85fcc,0xfbbf8f1bb02166fb,0x95fbba241dfdbfc7,0xf1fbb1341df8f0df,0x1b5f4c14c1b40ebf,0xbed4cbbc5fd3ffaf,0x40804cc5fa3fbb1b,0x7f5bbc5fb5f04143,0xb04d3fd7fbb300f4,0x08f14cdcbbdcd3fb,0x4c08f05b04f7f14c,0xfbb1bbed4cbb1bb1,0x041bb128f4c28f18,0xc0cf1a1c1a38f05b,0x00b023b043b48f14,0xb14c10b10b10b10b,0x5d41df3880df4c10,0x73ba350b51f0f50b,0xfc61df271dff0fa1,0x350b54bf350b511c,0x34b711df811df54b,0x3db3db3db4b502df,0xb55b532cf4c911df,0x41df24ff0f281df5,0xd11df5a101450b5f,0xcf1170df151c11df,0xfdb1db021df154b4,0x15b3cf1db1db480d,0x4c1a0b1515b68f1c,0xb01305bb1f010171,0x4b5b01f3f415b018,0x04b78f0f3f14b035,0x52434340408b047d,0x57f5821df57f557f,0xbd90df4c12f6cf17,0x8f5b7e5f5b0d5f55,0x2b0df3f90df12f08,0xfda0df7cf5fa0df6,0xd651dfb2f0bd1f57,0xdfb6f1340df5e0f5,0x034500bf4098f131,0x27b10240204b02ab,0x2ab52402ab01b010,0xb02db1df5b051b05,0xa8f17b10251027b4,0x74b27010bf4c084f,0x4319b405fb0b0231,0x311b41341ba4b94f,0x67f0352020204a30,0x9f12023130302504,0xf77b3102dbe91dfa,0x03dbd8f07a70931d,0x728b017a18bcb1df,0xf9e1df730272db72,0x41029cfaaf7402aa,0xd8fcb1df4b704b70,0x2d7037a25fdb7070,0x0723acf2329e1df7,0x3104f7178b78bdb7,0x0f1027070701706f,0x0c3201351db1010d,0x0b9a0df7cf103170,0x07cbf0407411cf4f,0xdf3a90df22f0ba14,0xf250df65f1af5151,0x2af0b75fecf55db2,0x1df711df481dfb2f,0x5fcfc11dfb51dff5,0xf529f24ff0f381df,0xfc90df441dff0fd6,0xff7fbb1df6cf801d,0xf811df42f55d6c1d,0xd11df671df5db71d,0x8f5116ff0f3551df,0xd0bb2f051df5d0b4,0x81df2af6c1df85f5,0x6f53cc1a71dfcc38,0xdfdbecf051df35fd,0xf3afbd1df565fe41,0x4c3cc1181df3981d,0x1dfccdbfcf551df5,0xbf39f22f55d61f25,0x6f851df26fb2f02d,0x0df22f49f75d14f3,0x7f76f46fb2f56f8f,0xfebfe3f581df59f2,0xb54ba81df27f461d,0x14b15541df0c5150,0x861df5dc71df01b2,0x0b515961df86f5d5,0xb2f32f5d150b4b16,0x1dfe0fcc6c7f5d0b,0x32fcc5cc73024165,0xdf51657cc025139f,0x961dfcc1851df861,0x709f2f1dff0f114f,0x4b3dc1adcf3f1df3,0xf1a3f450df5f1df1,0x3b73770f69f24fb0,0xdff71df5d373b5a3,0xd75d34fa73ba3e71,0x1a5127fcc13b95f5,0x971df1cf1af071df,0x27f22f45f3f1df5d,0x0dfa71df081dff1f,0x1bf671df0b17f145,0x1df18f450dfb51df,0x80f79fb0f471df18,0xc6cc51df771df9cc,0xf971dfdba49f34fc,0xcf51dfb71dfcc159,0xfcc6c26fc71dfcc6,0x46fe71dfcca36f86,0xfcc156ff71dfcc7a,0x81df1d1461df081d,0xd02df0b42f260df8,0x0dff0f681df481df,0x1df50b981dfd7f26,0x111df300b89fa309,0xdf3db1d81dfe81df,0x1df4b1dffb1dfcd1,0x1df691dfcc1cc12b,0xb35b1df4a1dfdb59,0x1dfdb340df911dfd,0xfdbcc3cf13b1df7a,0x1a7f791df96ffa1d,0x91df2a1df5172cdb,0xdb7bdbcc7b340df8,0x1991df3a1df4bdb1,0xf8a1df32c31db1db,0xd9fcc32c32caa91d,0xdf3f2fc9f13c91df,0xc97f52f1311df491,0xbf1b1dfda1df99fc,0x1b9f3b91dfd91dfb,0xb7fe9f1a6fea1df3,0xf5358f4b51f9a1df,0x1df4b6b1df14c3f9,0xa0df2596f134c141,0x4c511c140c410b1b,0xf72f357c1dfb90df,0xf0af16f14c58f36b,0x0701b51b6c5073a6,0xb1df1520af0af517,0xb308b1f0f2170df9,0x73fab4b8b1704144,0x17fac02dfdb1df35,0x5f22f5250df50b51,0x4c5af18b34b03afa,0x9b08c1dfd5f5b04b,0xc6f9c1dff3f5be5f,0x5b6afdd1df88f8b0,0x03ec9b01a0ab0c1f,0x7bc6f3566f13ecab,0xbb3bb5eb317b5105,0x15fafa61dfbb68f1,0xbf1bb1bbb61dfa4c,0xdf14ca02df4a1df7,0xc134c2d1dfa150e1,0x02df4c3bf33d1df4,0x021dfac1df802df7,0xf4af34c31d1df6cf,0xaf4c69f524f1902d,0x7f560df1660df158,0x7d1dfb5f560df0b0,0xf15a5560df1071df,0x5f1dfd02df0b2f1d,0xbd1dffbf5d76f1bf,0xf471df14cb02df0b,0x1df4c79f54c51e1d,0xf14c337f189f0bfd,0x372f1dbcc3db1519,0x151df17c1dfb11df,0xc1df5eb1518c1df5,0x1df18c1df5eb1519,0x6af75af159c1dfac,0xaf2cf102df1eb171,0xdfec1df15d1df4c7,0xd1df6afe6f1eb251,0xf3d1df7af3b9f172,0x7a074b7bdd1df7f6,0xf4c7a1df13eb177b,0xf8af35d1dfedec1d,0x9fa10e1df202df41,0x60df9a1dfa1c11c2,0x81df451df14c47f0,0xf151535c9fc81dfb,0xdf62f307fea1df7b,0x6fe9ffa1df2bfe02,0x4c7bf402dfad1dfe,0xdb1eb6b1df791df1,0xf2b1df181dfdb14c,0xeded1df4c2bf3b1d,0xfdc78b4b90ffd1df,0x2f9af17f164f3e1d,0x4272317bab01515e,0xb13103be7f5b8f30,0x74f7e1df7b8b37b8,0x0407074b4243f14b,0xb02f50420570df32,0xfae1df7bbb91f043,0xa130f042424faf21,0x0a9ba3b53f20f18d,0x250b404244af2504,0xc3f70bb3f70b0525,0x507101dc713572d2,0x5b7050539c1df15b,0x45af0caf5250530b,0xfab40e4f0b10ba1f,0xe6f11a0df7af176a,0x1abaab0d1df23103,0xab1d1df04bcf39b0,0xd1df0ab04f2d1df0,0x03f6f17a1fab04f3,0x7b9b59b4b30ab74b,0x5024a8f331fee1df,0x2424e70df202010a,0xe8f72d1c8ff5fa24,0xd1df4006f3b15371,0x70713be4f06f07f7,0x3ad1df62f1db32c1,0xf04bdd1df04b0131,0xb3c6f78f03ab0305,0x757dbab0ab2ab704,0x151515312ab505ab,0x50b2bf28f50bc5f5,0xdc15154b50b50b51,0x1df344f04057f44b,0x1dfbf1df5002df68,0xdf4c902df8f1df01,0xf08fe90df12f5202,0xf38f980df12f7d3b,0x9f091df0b57daf1d,0xb0cf5402df58f1df,0xdf4b1df981dfdb30,0x7bf8f1dfe02df5b1,0x00f102df55f402df,0x1df902dfa02dfa15,0xa515702df381df72,0x02df1aa0df602df1,0xb5a0df0525275058,0x14602df040b1b57d,0x24802df14702df04,0xb71b06a0df727257,0xb50be02dfd3f51d0,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 845 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[64764,Jo,Jb,Jc,Ja,Je,Jd],[858992688,Jp,Jb,Jc,Ja,Je,Jd],[Jw,JP,Jb,Jc,Jf,Ja,Je,Jd],[Jw,Jo,Jb,Jc,Ja,Je,Jd],[Jw,JK,Jb,Jc,Jf,Ja,Je,Jd],[Jw,Kd,Jb,Jc,Jf,Ja,Je,Jd],[Jw,JS,Jl,Jb,Jc,Ja,Je],[Jw,JS,Jb,Jc,Jf,Ja,Je,Jg],[Jw,JS,Jb,Jc,Jm,Ja,Je],[Jw,JS,Jb,Jc,Ja,Je,Jn],[Jw,Jl,Jj,Jb,Jc,Ja,Je,Jd],[Jw,Jl,JT,Jb,Jc,Ja,Je],[Jw,Jl,JE,Jb,Jc,Ja,Je],[Jw,Jl,Jb,Jc,Ja,Je,Jg,Jd],[Jw,JM,Jb,Jc,Jf,Ja,Je,Jd],[Jw,Jj,JE,Jb,Jc,Jf,Ja,Je],[Jw,JQ,Jb,Jc,Jf,Ja,Je,Jd],[Jw,Jp,Jb,Jc,Ja,Je,Jd],[Jw,Kg,Jb,Jc,Jf,Ja,Je,Jd],[Jw,JT,Jb,Jc,Ja,Je,Jn],[Jw,JE,Jb,Jc,Jf,Ja,Je,Jg],[Jw,JE,Jb,Jc,Jm,Ja,Je],[Jw,JE,Jb,Jc,Ja,Je,Jn],[Jw,Jb,Vw,Jc,Jf,Ja,Je],[Jw,Jb,Vy,Jc,Jf,Ja,Je],[Jw,Jb,Jc,KJ,Jf,Ja,Je],[Jw,Jb,Jc,Qp,Jf,Ja,Je,Jd],[Jw,Jb,Jc,J6,Ja,Je,Jd],[Jw,Jb,Jc,KT,Jf,Ja,Je,Jd],[Jw,Jb,Jc,Jf,Ja,JJ,Je],[Jw,Jb,Jc,Jf,Ja,Q3,Je],[Jw,Jb,Jc,Jf,Ja,Je,KN],[Jw,Jb,Jc,Jf,Ja,Je,Q8],[Jw,Jb,Jc,Ja,Je,J7,Jd],[Jw,Jb,Jc,Ja,Je,Jg,Jn,Jd],[Jw,Jb,Jc,Ja,Je,Jg,Jt,Jd],[Jw,Jb,Jy,Jf,Ja,Je,Jg,Jd],[Jw,Jb,Jf,Ja,JH,Je,Jg,Jd],[Jw,Jc,Jf,Ja,JJ,Je],[VS,Jb,Jc,KS,Jf,Ja,Je],[3439316172,Jb,Jc,Qp,Jf,Ja,Je,Jd],[3722300620,Jb,Jc,KT,Jf,Ja,Je,Jd],[Vn,Jo,Jb,Jc,Ja,Je,Jd],[Vn,Jj,Jb,Jc,Jm,Ja,Je,Jd],[Vn,Jb,Jc,Jm,Ja,Je,Jg,Jd],[K2,KF,Jb,Jc,Jf,Ja,Je],[K2,KG,Jb,Jc,Jf,Ja,Je],[K2,Jb,Jh,Jf,Ja,Jg,Jd],[Ky,Jb,Jh,Jc,Jf,Ja,Je],[Ky,Jb,Jh,Jc,Jf,Ju,Je],[KD,Ji,Jb,Jc,Jf,Ja,Je],[KD,Jj,Jb,Jc,Jf,Ja,Je],[KD,Jb,Jh,Jc,Jf,Ja,Je],[KD,Jb,Jc,Jf,Ja,Je,Jg],[KD,Jb,Jc,Jm,Ja,Je],[KD,Jb,Jc,Ja,Je,Jn],[Jx,Ji,Jl,Jb,Jc,Ja,Je,Jd],[Jx,Ji,JE,Jb,Jc,Jf,Ja,Je],[Jx,JP,Jb,Jc,Jf,Ja,Je,Jd],[Jx,Jo,Jb,Jc,Ja,Je,Jd],[Jx,JK,Jb,Jc,Jf,Ja,Je,Jd],[Jx,Kd,Jb,Jc,Jf,Ja,Je,Jd],[Jx,JS,Jl,Jb,Jc,Ja,Je],[Jx,JS,Jb,Jc,Jm,Ja,Je],[Jx,Jl,JT,Jb,Jc,Ja,Je],[Jx,Jl,JE,Jb,Jc,Ja,Je],[Jx,Jl,Jb,Jc,Ja,Je,Jg,Jd],[Jx,JM,Jb,Jc,Jf,Ja,Je,Jd],[Jx,JQ,Jb,Jc,Jf,Ja,Je,Jd],[Jx,Jp,Jb,Jc,Ja,Je,Jd],[Jx,Kg,Jb,Jc,Jf,Ja,Je,Jd],[Jx,JT,Jb,Jc,Jf,Ja,Je,Jg],[Jx,JT,Jb,Jc,Jm,Ja,Je],[Jx,JT,Jb,Jc,Ja,Je,Jn],[Jx,JE,Jb,Jc,Jf,Ja,Je,Jg],[Jx,JE,Jb,Jc,Jm,Ja,Je],[Jx,JE,Jb,Jc,Ja,Je,Jn],[Jx,Jb,Vw,Jc,Jf,Ja,Je],[Jx,Jb,Vy,Jc,Jf,Ja,Je],[Jx,Jb,Jc,KJ,Jf,Ja,Je],[Jx,Jb,Jc,J6,Ja,Je,Jd],[Jx,Jb,Jc,Jf,Ja,JJ,Je],[Jx,Jb,Jc,Jf,Ja,Q3,Je],[Jx,Jb,Jc,Jf,Ja,Je,Qt,Jd],[Jx,Jb,Jc,Jf,Ja,Je,KN],[Jx,Jb,Jc,Jf,Ja,Je,KZ,Jd],[Jx,Jb,Jc,Jf,Ja,Je,Q8],[Jx,Jb,Jc,Jf,Ja,JA,Jg,Jd],[Jx,Jb,Jc,Jf,Ja,Jg,Jv,Jd],[Jx,Jb,Jc,Jm,Ja,Je,Jg,Jd],[Jx,Jb,Jc,Ja,Je,J7,Jd],[Jx,Jb,Jc,Ja,Je,Jg,Jt,Jd],[Jx,Jc,Jf,Ja,JJ,Je],[4294901964,Jb,Jc,Jf,Ja,Je,Qt,Jd],[VU,Jb,Jc,Jf,Ja,Je,KY],[4294919236,Jb,Jc,Jf,Ja,Je,KZ,Jd],[J4,VX,Jb,Jc,Jf,Ja,Je],[J4,K3,Jb,Jc,Jf,Ja,Je,Jd],[J4,Jl,Jb,Jc,Ja,Je,Jg,Jd],[J4,KP,Jb,Jc,Jf,Ja,Je,Jd],[J4,JE,Jb,Jc,Jf,Ja,Je,Jg],[J4,Jb,Jh,Jf,Ja,Jg,Jd],[J4,Jb,Jc,Jf,Ja,Je,Qu,Jd],[J4,Jb,Jc,Jf,Ja,Je,K1,Jd],[J4,Jb,Jc,Jm,Ja,Je,Jg,Jd],[J4,Jb,Jc,Ja,Je,Jg,Jn,Jd],[J4,Jb,Jc,Ja,Je,Jg,Jt,Jd],[Vo,Ji,Jb,Jc,Ja,Je,Jn,Jd],[Vo,Jp,Jb,Jc,Ja,Je,Jd],[Vo,Jb,Jc,Ja,Je,Jg,Jn,Jd],[Q9,Jb,Jc,Ja,Je,Jg,Jt,Jd],[KE,Ji,Jb,Jc,Jf,Ja,Je],[KE,Jj,Jb,Jc,Jf,Ja,Je],[KE,Jb,Jh,Jc,Jf,Ja,Je],[KE,Jb,Jc,Jf,Ja,Je,Jg],[KE,Jb,Jc,Jm,Ja,Je],[KE,Jb,Jc,Ja,Je,Jn],[XN,Jb,Jc,Jf,Ja,Je,Jg],[1082331758844,Jo,Jb,Jc,Ja,Je,Jd],[Va,Jb,Jc,Ja,Je,Jg,Jd],[QG,Ji,Jb,Jc,Ja,Je,Jd],[QG,Jj,Jb,Jc,Ja,Je,Jd],[QG,Jb,Jh,Jc,Ja,Je,Jd],[QG,Jb,Jc,Ja,Je,Jg,Jd],[VV,JK,Jb,Jc,Ja,Je,Jd],[0x00000f0c00000f0c,Kd,Jb,Jc,Ja,Je,Jd],[0x00000f0f00000a0a,Ki,Jb,Jc,Ja,Je,Jd],[Qv,K3,Jb,Jc,Jf,Je,Jd],[Qv,Jb,Jh,Jf,Ja,Jg,Jd],[VW,Jb,Jc,Jf,Ja,Je,Jd],[VX,Jb,Jh,Jf,Ja,Jg,Jd],[XO,Jb,Jc,Jf,Ja,Je,Jd],[0x0000545400005454,Jo,Jb,Jc,Ja,Je,Jd],[0x0000bbaa0000bbaa,Jb,Jc,Jf,Ja,Je,Jd],[0x0000bbbb0000aaaa,Jb,Jc,Jf,Ja,Je,Jd],[Ji,JR,Jb,Jc,Jf,JH,Je,Jd],[Ji,JK,Jb,Jc,Jf,Ja,Jd],[Ji,Ki,Jb,Jc,Jf,Ja,Jd],[Ji,JX,Jb,Jc,Ja,Jn,Jd],[Ji,Kf,Jb,Jc,Ja,Je,Jn,Jd],[Ji,QJ,Jb,Jc,Ja,Je,Jd],[Ji,0x0f0003000f000300,Jb,Jc,Ja,Je,Jd],[Ji,Jl,Jj,Jb,Jc,Ja,Je,Jd],[Ji,Jl,Jj,Jb,Jc,Ja,Jd],[Ji,Jl,Jj,Jb,Ja,Je,Jd],[Ji,Jl,JT,Jb,Jc,Ja,Je,Jd],[Ji,Jl,JE,Jb,Jc,Ja,Je,Jd],[Ji,Jl,Jb,Jh,Ja,Je,Jd],[Ji,Jl,Jb,Jc,Jy,Ja,Je,Jd],[Ji,Jl,Jb,Jc,Ja,JO,Je,Jd],[Ji,Jl,Jb,Jc,Ja,Je,J1],[Ji,Jl,Jb,Jc,Ja,Je,J1,Jd],[Ji,Jl,Jb,Jc,Ja,Je,Jd,JB],[Ji,Jl,Jb,Jc,Ja,Je,Jd,JD],[Ji,Jl,Jb,Jc,Ja,Je,Jd,JF],[Ji,Jl,Jb,Jc,Ja,Je,JB],[Ji,Jl,Jb,Jc,Ja,Jg,Jd],[Ji,0x0f000f0c0f000f0c,Jb,Jc,Ja,Je,Jd],[Ji,V1,Jb,Jc,Ja,Je,Jd],[Ji,Qb,Jb,Jc,Ja,Je,Jd],[Ji,QK,Jb,Jc,Ja,Je,Jd],[Ji,QL,Jb,Jc,Ja,Je,Jd],[Ji,K5,Jb,Jc,Ja,Je,Jd],[Ji,QN,Jb,Jc,Ja,Je,Jd],[Ji,Kj,Jb,Jc,Jf,Jq,Je,Jd],[Ji,JM,Jb,Jc,Jf,Ja,Je,Jd],[Ji,Jj,Jb,Jc,JZ,Jf,Ja],[Ji,Jj,Jb,Jc,Jf,Ja,Jq,Jd],[Ji,Jj,Jb,Jc,Jf,Ja,JA,Jd],[Ji,Jj,Jb,Jc,Jf,Ja,Jv,Jd],[Ji,Jj,Jb,Jc,Jf,Ja,JC],[Ji,Jj,Jb,Jc,Kv,Ja,Jd],[Ji,Jj,Jb,Jc,Ja,Jn,Jd],[Ji,Jj,Jb,Jy,Jf,Ja,Je,Jd],[Ji,Jj,Jb,Jf,Ja,Jq,Je,Jd],[Ji,Jj,Jb,Jf,Ja,JH,Je,Jd],[Ji,Jj,Jb,Jf,Ja,Je,J1],[Ji,Jj,Jb,Jf,Ja,Je,JB],[Ji,Jj,Jb,Jf,Ja,Jg,Jd],[Ji,Jj,Jb,Ku,Ja,Je,Jd],[Ji,Jj,Jb,Jm,Ja,Je,Jd],[Ji,JQ,Jb,Jc,Jf,Ja,Je,Jd],[Ji,JQ,Jb,Jf,Ja,Je,Jd],[Ji,Jp,Jb,Jc,Ja,Je,Jn,Jd],[Ji,Jp,Jb,Jc,Ja,Je,Jd],[Ji,Jp,Jb,Ja,Je,Jn,Jd],[Ji,Jp,Jb,Ja,Je,Jd],[Ji,Kg,Jb,Jc,Jf,Ja,Je,Jd],[Ji,Kg,Jb,Jf,Ja,Je,Jd],[Ji,JT,Jb,Jc,Ja,Je,Jn,Jd],[Ji,Kh,Jb,Jf,Ja,Je,Jd],[Ji,Jk,Jb,Jf,Ja,Je,Jd],[Ji,JE,Jb,Jc,Ja,Je,Jn,Jd],[Ji,Jb,QQ,Jc,Jf,Ja,Je,Jd],[Ji,Jb,Xa,Jc,Jf,Ja,Je,Jd],[Ji,Jb,Xd,Jc,Jf,Ja,Je,Jd],[Ji,Jb,Qn,Jc,Jf,Ja,Je,Jd],[Ji,Jb,Jh,Jf,Ja,Jq,Je,Jd],[Ji,Jb,VC,Ja,Je,Jn,Jd],[Ji,Jb,Jc,KS,Jf,Ja,Je,Jd],[Ji,Jb,Jc,JZ,Jf,Ja,Je],[Ji,Jb,Jc,J6,Ja,Je,Jd],[Ji,Jb,Jc,Jy,Ja,Je,Jn,Jd],[Ji,Jb,Jc,Yz,Ja,Je,Jd],[Ji,Jb,Jc,Jf,YF,Jq,Je,Jd],[Ji,Jb,Jc,Jf,Ja,K9,Jd],[Ji,Jb,Jc,Jf,Ja,KL,Je,Jd],[Ji,Jb,Jc,Jf,Ja,Qg,Je,Jd],[Ji,Jb,Jc,Jf,Ja,0xffaabbaaffaabbaa,Je,Jd],[Ji,Jb,Jc,Jf,Ja,JJ,Je,Jd],[Ji,Jb,Jc,Jf,Ja,Jq,Je,J1],[Ji,Jb,Jc,Jf,Ja,Jq,Je,JB],[Ji,Jb,Jc,Jf,Ja,Jq,Jg,Jd],[Ji,Jb,Jc,Jf,Ja,QD,Je,Jd],[Ji,Jb,Jc,Jf,Ja,KV,Je],[Ji,Jb,Jc,Jf,Ja,JO,Je,JD],[Ji,Jb,Jc,Jf,Ja,Q4,Jd],[Ji,Jb,Jc,Jf,Ja,Je,XF,Jd],[Ji,Jb,Jc,Jf,Ja,Je,K0],[Ji,Jb,Jc,Jf,Ja,Je,JC],[Ji,Jb,Jc,Xo,Ja,Je,Jd],[Ji,Jb,Jc,Ku,Ja,Jq,Je,Jd],[Ji,Jb,Jc,Xq,Ja,Je,Jd],[Ji,Jb,Jc,QZ,Ja,Je,Jd],[Ji,Jb,Jc,Kv,Ja,Je,Jd],[Ji,Jb,Jc,Q0,Ja,Je,Jd],[Ji,Jb,Jc,Km,Ja,Je,Jd],[Ji,Jb,Jc,Jm,Ja,Jq,Je,Jd],[Ji,Jb,Jc,Kn,Ja,Je,Jd],[Ji,Jb,Jc,Ja,Jq,Je,Jn,Jd],[Ji,Jb,Jc,Ja,JH,Je,Jn,Jd],[Ji,Jb,Jc,Ja,KB,Je,Jd],[Ji,Jb,Jc,Ja,Je,J7,Jd],[Ji,Jb,Jc,Ja,Je,J1,Jn],[Ji,Jb,Jc,Ja,Je,J1,Jn,Jd],[Ji,Jb,Jc,Ja,Je,VQ,Jn,Jd],[Ji,Jb,Jc,Ja,Je,XJ,Jd],[Ji,Jb,Jc,Ja,Je,Jn,Jd,JB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 845) (nx := stop_x_6) (decHints stop_P 2291 [0xb501bbd309b535bf,0x35d60df3703d7104,0x20303456b502ecfa,0x05281df2c5b81df3,0x4303fa1df5252525,0xfa350302047a1dfa,0x1c00c1df42042b1d,0x053b72af040420c0,0xf02501b102c43af5,0x11f20c6b1df03bc6,0xaf020247e1df18b4,0x0260f00c4bbaaf2b,0x1ab01b104043bf1b,0x2402bb0490f802df,0x74b020240501bfb1,0x1f70f21b27292df2,0x12041411f2db80f3,0xf1fa2df0db74b2df,0x23df241b051b7441,0x123df270c5051b50,0x1b053b41b31f01b1,0x1b23df0b3b4023b1,0xb53b400c020b01b0,0x3df2041b04145123,0xf4bb90f04d83dff8,0xdf1b4201b0404264,0x2011b01b01b01893,0x5120b93df502e2f4,0xf0bd93df70b514b1,0x041f60f6b0b0e93d,0xb216b20f93df7272,0x24c3df4241c32406,0xbec3df17424221f4,0xd3dfac3df01b80fd,0x2fb3b03b1580fdb2,0x2151510516bcf3df,0x24b74f0a0f26b26b,0x04bf2f10b21b51f1,0x2502c03404014241,0x80df016c5021b030,0x850df50152850dfc,0x3b40200b40b40b41,0x0b403b2043b43b40,0xb10b10b3523df140,0xb20b5b40b40b1510,0x3b5bed3b0b3b20b5,0x0bb0f5b0b5b40b5b,0x3b5b00f3b0b3b25b,0xb19b20b9b020b40b,0x24b23b43b7d9b3b0,0xb40b03b8b3b10b8b,0x0f3b0b120b5b20b5,0xb1c0f3b4b7c3b5bc,0x24b0b10b820bab24,0xf9b13f27d13b8a4f,0x40701bfb0243931d,0x21b302579f230302,0x323f22c20f33f43f,0xdf24af0204343240,0x5d6f02a4371f04b1,0xf02a3b4f5b1df02c,0xf1df1b320404bbca,0x02df1ab301b04048,0x1342df231c0463f7,0xf1020404a32df0c0,0xb7024772df15760d,0xb2b92df124b02476,0x7272727072782dfd,0x5b2df204ba2df150,0xdf06b2df0b4070b5,0xb2df023f20b32ea2,0x071b540703204db7,0x04301b4f13df251b,0x1b71b4e13df1b33f,0x233b03823df1b070,0x320b700b6b0b31b0,0xdf3bf73df53b400b,0x71f6b6c6bb4f0883,0x2c83df424bb1243b,0xb0c73df24210f424,0x31b230f40a701b01,0xb2a6b20a93df5252,0xa6c0b00b01b046c6,0x2737a38d73df71b0,0xf2c59a3df1fb00ba,0x73df183df2401b20,0x4281f41c63f41c0e,0xf72c1d3df9c3df42,0x4f26b202f3df2320,0x726b26b27a753f0c,0x30b67fa30142410a,0x7c01b0a021b32cbf,0x0fb4a31b1fdcdbf1,0xf2f4f01ab1fb2141,0x70df3fb243030173,0x623df0b1b293f108,0x4c1d53df060df0b3,0xf060df83f93f0b51,0xd40df405151e4f73,0xbfb12fb2a1f1b041,0x1f3bfb10154f77f0,0x77f91fe4ffb154f9,0x0db0729bfb80df03,0xf7017172707010db,0x1f05f87ffb54f19b,0xba9b20b320b40b1c,0xb23b303b23b43ba0,0xb8b30b3b8bd1f0b8,0xb20b5b20b5b40b03,0xa37c3b5bd0f3b0b3,0xb82aab2a8bd0f30b,0x23b33b815f2d1f30,0x34b25f3b4b7c4e1f,0x881df52b5300bab2,0xdf3cd3df1539b42f,0x83203135f34b45d3,0x2a1c398fb11dfa03,0xc0c8b472df1a1303,0x73df1c7b310121ce,0xc301c05b7b733df7,0x1021c7b81c35b081,0x143cd3df15b45f1c,0xb9f4203145f1c0c0,0x7fa80a7f0c34c9f0,0x802a7b34a1b1df49,0xb023b13409b1df41,0x34b33d1df13b2033,0x35f1eb873df533df,0x4b55fb7fa365f50b,0x3df375fdc102a014,0x154b51973df51d1e,0xb1012a0144b01515,0x9fa76f53ca0c85f3,0x503c581df981df08,0x3023084b0a0c084b,0x39b15024d0534b4a,0xb30a9bebf3130a5b,0xca2a4a6a0ba132a3,0x521df302ab2c7fa0,0xa9b032a7bad1df37,0xb31a9b032a7b3431,0x5f39b9af17fdaf18,0xbb1bb95fa3f1a5fb,0x1c3faf1c31bbeaf1,0xb0201b040bf241c7,0xb00c41c5bbebbb0b,0x9b0702df24202df5,0xcbb247fabb30bb43,0xe02df47f32043bbd,0x3402df0302447f32,0xcf502df0243f1f9b,0x047fabb32f02df38,0xb9b13ddeb3bbdcbb,0x3031a9b032a5b30b,0xbb4f02dfe02dfa5b,0x0326c5b30343bbdc,0x26c5b30bb4316c9b,0x2a5b3034316c9b03,0xc3b3c00b4316ca03,0x0b430b316c0b0326,0xb316c9b0326c5b30,0xf405ba9b02540c05,0xb56d2df15135c32d,0xdf14b2cf8d2df154,0x1cd2df53752dfad2,0x2df10b5156c852df,0xbfd2df1db1510bdd,0xbacdb3e2df1db13d,0xb131df36e2df19bd,0xf3762dfdc9e2df64,0x733b713a8fa1ce2d,0x3fe2df3b373de2df,0xf2c34ba2f2df6a3b,0x2df2c6c2ca0c9f2d,0x03df6c2c0d6c4bdf,0xdfdc350b972df404,0xb7b02fb3fa0a0572,0x37c11df88f1020d4,0x4b0903dfe72dfdb5,0x0db792df2db18bdb,0xd3f801df0da392df,0xdba48fdb4bdb18f3,0xff7f71cfdb0de3f3,0xdfc3f7a3730373c7,0x3cde3fa3f72df911,0x5f0cf7411df011df,0xf308f58f7a28f73c,0x311dfa7111df3a38,0x9b3135ca2df415b7,0x33b72fb3ba3a5b31,0x2dfacc9f2df36372,0xde2df73fe2df3b2f,0x1ba711df811df5a3,0x1b01b01b076302fb,0x409b5b01b01b01b0,0x3df40c04b04b3502,0x3dc4c843df3053a2,0x3024b7ba0d73eb36,0x0883df54b050b53a,0x695f5654b0404505,0xf2bb1a83df9bbb9b,0x8cfb5fbba4bb093d,0x3c293df405cdb9ba,0x93dfa9b3c5dc618f,0x9b012fa5dc0a2a03,0xf9b68f60dc0239b0,0xf6d11df3cf06021d,0x3df843df69b19b78,0x63593df693df9b2a,0x09b09b029bab080a,0xdf034080a635029b,0x040d2f0363502493,0xd11df3dc2593df03,0xdf8d328d21b2e3df,0xf14b4c3cf3dc0693,0xb059ba3102ab7b4c,0x7cf9b7510a93df59,0x0b00b03c93df7c40,0x06f1f090df0b20b6,0x9b059b601b01b01b,0x23df0ba500a3df53,0xb12d1a80df20b1b7,0x8f131dfe93df0b20,0x00b356a3fa80df7a,0xb06c0b0326cb80df,0x8f3dc022a3df0309,0xa169b303239b0366,0xdb36c503239b059b,0xc6cdb0d30326c0d0,0xd7f30326c3c9d363,0x0a2a0585058580a6,0xf0305b012fa5f3fa,0x078f6c5f3f02ca3d,0xcfa0a2a86b3dfa78,0x80a3ca1a821df9b5,0x38f9b029b3dfab30,0xf0247bdb6cf365cf,0x67d7cf3721df9b48,0xa5b3a1a30323830a,0x5fa435c3df232b34,0x27c3dfa73e7ffbfa,0x0cfadb7db350f0db,0x372fb2737c3dffb2,0xb2356303234306c6,0x000011df07c3df31]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Ji,Jb,Jc,Ja,Je,Jn,Jd,JD],[Ji,Jb,Jc,Ja,Je,Jn,Jd,JF],[Ji,Jb,Jc,Ja,Je,Jn,Jd,J2],[Ji,Jb,Jc,Ja,Je,Jn,JB],[Ji,Jb,Jc,Ja,Je,Jt,Jd],[Ji,Jb,Jc,Ja,Jg,Jn,Jd],[Ji,Jb,Jc,Ja,Jg,Jt,Jd],[Ji,Jb,Jc,Ja,Jn,Jv,Jd],[Ji,Jb,KS,Jf,Ja,Je,Jd],[Ji,Jb,KJ,Jf,Ja,Je,Jd],[Ji,Jb,Jy,Jf,Ja,Je,Jd,JF],[Ji,Jb,Jf,Ja,Q3,Je,Jd],[Ji,Jb,Jf,Ja,JH,Je,Jd,JF],[Ji,Qm,Jc,Jf,Ja,Jq,Je,Jd],[Ji,Jc,Jy,Jf,Ja,Jq,Je,Jd],[Ji,Jc,Jy,Jf,Ja,Je,JA,Jd],[Ji,Jc,Jf,Ja,Qg,Je,Jd],[Ji,Jc,Jf,Ja,JJ,Je,Jd],[Ji,Jc,Jf,Ja,Jq,Je,Jd,JD],[0x0000cccc0000ffcc,Jb,Jc,Jf,Ja,Je,Jd],[KF,Jl,Jb,Jc,Ja,Je,Jd],[KF,Jb,Jc,Jf,Ja,Je,JD],[KF,Jb,Jc,Jf,Ja,Je,JG],[KF,Jb,Jc,Ja,Je,Jn,Jd],[Vp,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Vp,Jb,Jc,Jf,Ja,Je,Jd],[0x0000ccff0000cccc,Jb,Jc,Jf,Ja,Je,Jd],[Kz,Jb,Jc,Ja,Je,Jd],[0x0000dddd0000cccc,Jb,Jc,Jf,Ja,Je,Jd],[XP,Jb,Jc,Jf,Ja,Je,Jd],[XP,Jc,Qf,Jf,Ja,Je,Jd],[0x0000eeee0000aaaa,Jb,Jc,Jf,Ja,Je,Jd],[JP,Jl,Jb,Jc,Ja,Je,Jd],[JP,Jj,Jb,Jc,Jf,Ja,Je,Jd],[JP,Jj,Jb,Jc,Jf,Ja,Jd],[JP,Jb,Jh,Jc,Jf,Ja,Je,Jd],[JP,Jb,Jc,Qr,Jf,Ja,Je,Jd],[JP,Jb,Jc,Jy,Jf,Ja,Je,QE],[JP,Jb,Jc,Jf,Ja,Je,YY],[JP,Jb,Jc,Jf,Ja,Je,Jd,QE],[JP,Jb,Jc,Jf,Ja,Je,Jd,JF],[JP,Jb,Jc,Jf,Ja,Je,QE],[JP,Jb,Jc,Jf,Ja,Jg,Jd],[JP,Jb,Jc,Jm,Ja,Je,Jd],[JP,Jb,Jc,Ja,Je,Jn,Jd],[JP,Jb,Jc,Ja,Jn,Jd],[JP,Jc,Jf,Ja,Jq,Je,Jd],[0x0000f0f00000fcfc,Jb,Jc,Ja,Je,Jd],[XQ,Jb,Jc,Ja,Je,Jd],[0x0000fcfc00000000,Jo,Jb,Jc,Ja,Je,Jd],[Jo,JS,Jb,Jc,Ja,Je,Jd],[Jo,Kr,Jb,Jc,Ja,Je,Jd],[Jo,JX,Jb,Jc,Ja,Je,Jd],[Jo,Kf,Jb,Jc,Ja,Je,Jd],[Jo,Jj,Jb,Jc,Jm,Ja,Je,Jd],[Jo,Jj,Jb,Jc,Jm,Ja,Jd],[Jo,Jj,Jb,Jc,Ja,Je,Jd],[Jo,Jj,Jb,Jc,Ja,Jd],[Jo,JT,Jb,Jc,Ja,Je,Jd],[Jo,Kl,Jb,Jc,Ja,Je,Jd],[Jo,V6,Jb,Jc,Ja,Je,Jd],[Jo,Kb,Jb,Jc,Ja,Je,Jd],[Jo,JE,Jb,Jc,Ja,Je,Jd],[Jo,Jb,Yg,Jc,Ja,Je,Jd],[Jo,Jb,Jh,Jc,Ja,Je,Jd],[Jo,Jb,JN,Jc,Ja,Je,Jd],[Jo,Jb,Jc,Jy,Ja,Je,Jd],[Jo,Jb,Jc,VH,Ja,Je,Jd],[Jo,Jb,Jc,VI,Ja,Je,Jd],[Jo,Jb,Jc,Jm,Ja,Je,Kw],[Jo,Jb,Jc,Jm,Ja,Je,Ko],[Jo,Jb,Jc,Jm,Ja,Jg,Jd],[Jo,Jb,Jc,Ja,YI,Je,Jd],[Jo,Jb,Jc,Ja,Jq,Je,Jd],[Jo,Jb,Jc,Ja,JH,Je,Jd],[Jo,Jb,Jc,Ja,JO,Je,Jd],[Jo,Jb,Jc,Ja,Je,Kw],[Jo,Jb,Jc,Ja,Je,Kw,Jd],[Jo,Jb,Jc,Ja,Je,JA,Jd],[Jo,Jb,Jc,Ja,Je,Jg,Jd],[Jo,Jb,Jc,Ja,Je,Jv,Jd],[Jo,Jb,Jc,Ja,Je,Jd,Ko],[Jo,Jb,Jc,Ja,Je,Jd,JD],[Jo,Jb,Jc,Ja,Je,Jd,JF],[Jo,Jb,Jc,Ja,Je,Jd,J2],[Jo,Jb,Jc,Ja,Je,Jd,JG],[Jo,Jb,Jc,Ja,Je,Ko],[Jo,Jb,Jc,Ja,Jg,Jt,Jd],[Jo,Jb,Jc,Ja,Jg,Jd],[Vb,Jb,Jc,Ja,Je,Jd],[JR,JM,Jb,Jc,Jf,Je,Jd],[JR,Jj,Jb,Jc,Jf,Jq,Je,Jd],[JR,Jb,Jh,Jc,Jf,Jq,Je,Jd],[JR,Jb,Jh,Jc,Jf,JH,Je,Jd],[JR,Jb,Jh,Jf,Ja,Jg,Jd],[JR,Jb,Jc,Qp,Jf,Je,Jd],[Qh,Jb,Jc,Jf,Ja,Je,Jd],[Qh,Jc,Jf,Ja,JJ,Je,Jd],[JK,Kj,Jb,Jc,Jf,Je,Jd],[JK,Jj,Jb,Jc,Jf,Ja,Je,Jd],[JK,Jb,Jh,Jc,Jf,Ja,Je,Jd],[JK,Jb,Jh,Jc,Jf,Ja,Jd],[JK,Jb,Yl,Jc,Jf,Ja,Je,Jd],[JK,Jb,Jc,Yr,Jf,Ja,Je,Jd],[JK,Jb,Jc,Jf,Ja,Je,Jd,0xffffffff0000ffaa],[JK,Jb,Jc,Jf,Ja,Je,Jd,JF],[JK,Jb,Jc,Jm,Ja,Je,Jd],[JK,Jb,Jc,Ja,Je,Jn,Jd],[JK,Jc,Jy,Jf,Ja,Je,Jd],[0x0000ffcc0000cccc,Jb,Jc,Jf,Ja,Je,Jd],[Kd,Jj,Jb,Jc,Jf,Ja,Je,Jd],[Kd,Jj,Jb,Jc,Jf,Ja,Jd],[Kd,Jb,Jh,Jc,Jf,Ja,Je,Jd],[Kd,Jb,Jc,KS,Jf,Ja,Je,Jd],[Kd,Jb,Jc,Jf,Ja,Je,Jd,0xffffffff0000ffcc],[Kd,Jb,Jc,Jf,Ja,Je,Jd,JF],[Kd,Jb,Jc,Jf,Ja,Jg,Jd],[Kd,Jb,Jc,Jm,Ja,Je,Jd],[Kd,Jb,Jc,Ja,Je,Jn,Jd],[JS,Jl,Jj,Jb,Jc,Ja,Je,Jd],[JS,Jl,Jb,Jh,Jc,Ja,Je,Jd],[JS,Jj,Jb,Jc,Jm,Ja,Je,Jd],[JS,Jp,Jb,Jc,Ja,Je,Jd],[JS,Jb,Jh,Jf,Ja,Jg,Jd],[JS,Jb,JY,Jc,Jf,Ja,Je],[Ki,Jl,Jb,Jc,Ja,Je,Jd],[Ki,Jb,Jh,Jc,Jf,Ja,Jd],[Ki,Jb,JN,Jc,Jf,Ja,Je],[Ki,Jb,Jc,Jf,Ja,JO,Je],[Ki,Jb,Jc,Jm,Ja,Je,Jd],[Ki,Jb,Jc,Ja,Je,Jn,Jd],[Ki,Jc,Jf,Ja,Jq,Je,Jd],[Ke,Jl,Jb,Jc,Ja,Je,Jd],[Ke,Jj,Jb,Jc,Jf,Ja,Jd],[Ke,Jb,JN,Jc,Jf,Ja,Je],[Ke,Jb,Jc,Jy,Jf,Ja,Je,Jd],[Ke,Jb,Jc,Jf,Ja,Jq,Je,Jd],[Ke,Jb,Jc,Jf,Ja,JH,Je,Jd],[Ke,Jb,Jc,Jf,Ja,JO,Je],[Ke,Jb,Jc,Jf,Ja,Jg,Jd],[Ke,Jb,Jc,Jm,Ja,Je,Jd],[Ke,Jb,Jc,Ja,Je,Jn,Jd],[QH,Jb,Jc,Jf,Ja,Je],[VY,Jb,Jc,Jf,Ja,Je],[0x0033003000330030,Jp,Jb,Jc,Ja,Je,Jd],[Kr,Jj,Jb,Jm,Ja,Je,Jd],[Kr,Jp,Jb,Jc,Ja,Je,Jd],[Kr,Jb,Jc,Jf,Ja,Je,JC],[XT,Jb,Jf,Ja,Je,Jg,Jd],[0x00cc00ccffff00cc,Jb,Jc,Jf,Ja,Je,Jd],[XU,Jh,Jc,Jr,Jf,Ja,Je,Jd],[JX,Jp,Jb,Jc,Ja,Je,Jd],[JX,Jb,Jc,Jf,Ja,Je,JB],[0x00ff0000ccffcccc,Jb,Jc,Jf,Ja,Je,Jd],[XW,Jb,Jc,Jf,Ja,Jg,Jd],[K3,Jb,Jh,Jf,Ja,Jg,Jd],[K3,Jb,Jc,Ja,Je,Jt,Jd],[0x00ff00ccffffcccc,Jb,Jc,Jf,Ja,Je,Jd],[Kf,Jj,Jb,Jc,Jm,Ja,Je,Jd],[Kf,Jp,Jb,Jc,Ja,Je,Jd],[Kf,Jb,Jh,Jf,Ja,Jg,Jd],[Kf,Jb,Jc,Jm,Ja,Je,Jg,Jd],[Kf,Jb,Jc,Ja,Je,Jg,Jn,Jd],[Kf,Jb,Jc,Ja,Je,Jg,Jt,Jd],[0x00ffcccc00ffcccc,Jb,Jc,Jf,Ja,Je,Jd],[Kq,Jb,Jc,Jf,Je,Jd],[QJ,Jj,Jb,Jc,Ja,Je,Jd],[QJ,Jb,Jh,Jc,Ja,Je,Jd],[QJ,Jb,Jc,Ja,Je,Jg,Jd],[Qx,JL,Jb,Jh,Jc,Je,Jd],[Qx,Jb,Jh,Jc,Ja,Je,Jd],[V0,JM,Jb,Jc,Ja,Je,Jd],[0x0303030003030300,Kg,Jb,Jc,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 845) (nx := stop_x_6) (decHints stop_P 1970 [0xc3df0302d50df5bf,0x701b0d5f36111df8,0x5f311df0402ab1cf,0x7c3df50fbd2a3b3e,0xeb3411dfadb3bdb3,0xba0d3db31303238a,0xf13ddeb3e3f13dde,0xf7fa9ba23034a6e3,0xdf6cdca037b33ca1,0xa050a3b03751ff21,0x3df3040850a5a0a7,0x5f3df50405bdc02e,0xf3df0805cebf3c50,0x6c0a2a80a4a0a656,0xf3df0a45059b6a1a,0x40f5f6ca5750a2a8,0x4a7b36c3cdf3df02,0xc04bb4bb23204a0b,0x40d2f0b24c8f0bb1,0xb20bb8f9cf400b3b,0x1df0b640b0e93df0,0x0dfdb0606c8f6b83,0xdb731df0db60db74,0x03fbd8f6fba10640,0xb0b00b6140fb00b3,0x6c6931dffb0b60bf,0x32be8f350329b053,0xf304f8406f3804f0,0x864fccf4bcfacff8,0xb0a51b3bda510f34,0x0a5150a409b02a99,0xa590df340a40302a,0xdf00c0a42a5b3a02,0x4b1b41df4073b403,0x010341df441dfdcf,0xb1d16f31043050b1,0x0a5d2f03b01b0403,0x2040340341dfdc02,0x3a0a0b1b3fcf0515,0xa03630319f441dfa,0xc014026c93c41010,0xdfa1316f02a63c46,0x09f19f016f3c0541,0xb0403c10402a9b31,0xba53b352b1b21b81,0x534d41df354243c1,0x0a50a504050f329b,0x09b5059b9c39c535,0x971df2c1c81df39b,0xa9ba9ba2c029f505,0x52c3050252a2ca20,0x0f52df162df0d7b0,0x514b015151517025,0x51df13903df2c69f,0xdf22c09b030322fb,0x9f4b3671df02ca81,0x0d32f3129fe0f2c4,0xf551df546f2c59f1,0x4b651df152dff61d,0xc51df56f51851df5,0x1dff51df1dd32f4b,0x6f4b114f4b39f546,0xc3050505136f5152,0xdf303c5053c23f52,0x43850071df2c0e81,0x3049d3589f39b530,0x525052c322c03030,0x3c0304333f502c30,0x7b1b0df651df3030,0xb5303c53591df505,0x1df50d52b5491df9,0xb3840df5271df317,0x2c0091df30505051,0x1df3c5471df0566f,0x032c013c0534f077,0xc25052b534d1b0df,0x6c50245023205022,0x13039326c5302530,0xdfa9b59ba9ca4510,0x41df039b09b02851,0xc71df8b3dfb71dfe,0xf451df9b509b0a3c,0xf30a71df2c014f86,0x9b2b171df9b0151d,0xc3dfe71df9b3c9b3,0x2b9b081df181df00,0x2b9b2e0f1171df05,0x4f29bf71df09b32c,0x0e70df032050525a,0xfbd50a0550fe70df,0x5081df0303032c3d,0xc51df22fd81df350,0x2c3df504043f30a5,0xa30a443f302c3050,0xdf861df76fa549f3,0x71df353ddadd0961,0x02020f35a32f2c12,0x1dfa559fa9ba2b9b,0x50515f23681df0b6,0x432525252522c3df,0xdf481df051df0302,0x61df05226f99f3c3,0x51df03381df02c2c,0x0245252525202512,0x301b020236f96f02,0x0224fa52471df46f,0x50f52a25bd3b80df,0xc71df3534f32c3df,0xfa6f352181df5232,0xdeb3252a556fb51d,0xdc1f3520a61df13d,0xdfa6f5dda271df5d,0xd1599f3186f4bd81,0x8077f1596f1532f0,0x1df02c791df502b0,0x1df180608991df89,0xb10214304b5b80b9,0x1dfc91df405b05b8,0x1637ba40808b63b9,0xc416dc650b45f1eb,0xfa0a3023045130a6,0x2a70451ae2f4e91d,0x4f4af91dfd91df40,0xa1dfa0804a50a0a7,0x09a1df5b01735b00,0xb5b52fa4307b538b,0xf5b75f1313833df8,0xa1df3b6f5b0d9f97,0xdf5b4a1df0a9f5b3,0x35b0430a7f5310a1,0x343203f45b0a14b5,0x0a5138a1df051524,0x1df4a1df6c8e41df,0xdf52fa808db13415,0x6f04030450c9f2a1,0x354b5bda7b34ebfb,0xb4b133b1df43175b,0xa4347b518b10c4b5,0x432f2f4134304d31,0x53031ab363705243,0xb36c138026c033ca,0x241bfe9fa1802087,0xfb0b320430102df4,0x6311f7020db10752,0x883df5823df3535a,0x4b1df565052f73df,0x20f9f3a42bb13406,0xdf00b03b85f13b03,0x290df0b00b1af970,0x020410c2f03b0f9f,0xba02033b400b403b,0xdf2a5130dc6cb8f3,0x251df6c200b40051,0x00af33b028a3b132,0x201afa4024041032,0x2325b0320403a0df,0xb232bb1df13fb1df,0x4b0883df50124b53,0xdfbb1df5cb1df3b5,0x3802533b1b5b0eb1,0x3523b0533b31b3b0,0x1dc7c933ba51b025,0xc3b2603535352532,0x0523eb1dfdb1df20,0x1b01b01b053b451b,0xb3b2af50403af6b0,0x3034040c6f0c1df6,0xb303033b473b73b7,0xb064af6b6040d6f6,0x71092df892df7108,0x9f12158b1319178b,0xb1db027db1718b02,0x0b12d1b0b2690dfd,0x424a0a792d10b121,0xaf04085e3df55c41,0x7d92df18b9c79c77,0xf78bab78b182dfdb,0xb293ba0b0df22bc7,0xa2424a23ba23b1b3,0x3df14c14c0fb01a9,0x4c0d1df10b51ebe5,0x4babe6fec1df14c1,0x103a8be6fa1209ca,0x52df102fb1fbafb0,0x0707210202152aba,0x3df34cebf53df54c,0x52d1df4c1d1df574,0xf121ab52106a3df1,0xf5b3df121ab71b3d,0xc2039b019b572d1d,0x02b8ac1dfa6af8a6,0xec8176020682b802,0x7b14b562df362df1,0xa83dfbb7b3130121,0xb30bb03e33df7b5b,0x5b02017b8bb5b08b,0xb0145d3df31f6f31,0xdfbb7b02031f6f34,0x0bb062fbb7b1c032,0x021c5d1dfbb960df,0xb01c7b5b7d1df1c1,0x21c62f7b8afbb30b,0xdfd32df0407f1c10,0xdf14b0cd1df31e32,0xb14bda2df8080bd1,3670535]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[0x0303030302020202,Kk,Jb,Jc,Ja,Je,Jd],[0x0c000f000c000f00,Jj,Jb,Jc,Ja,Je,Jd],[Jl,J5,Jh,Jc,Ja,Je,Jd],[Jl,JL,Jb,Jh,Jc,Je,Jd],[Jl,Jj,JE,Jb,Jc,Ja,Je,Jd],[Jl,Jj,Jb,Jh,Jc,Ja,Jd],[Jl,Jj,Jb,JN,Jc,Ja,Je,Jd],[Jl,Jj,Jb,Jc,JZ,Ja,Je],[Jl,Jj,Jb,Jc,JZ,Ja,Je,Jd],[Jl,Jj,Jb,Jc,Ja,Je,JA,Jd],[Jl,Jj,Jb,Jc,Ja,Je,Jd,JC],[Jl,Jj,Jb,Jc,Ja,Je,Jd,JD],[Jl,Jj,Jb,Jc,Ja,Je,Jd,JG],[Jl,Jj,Jb,Jc,Ja,Je,JC],[Jl,Jj,Jb,Ja,Je,Jg,Jd],[Jl,KG,Jb,Jc,Ja,Je,Jd],[Jl,JQ,Jb,Jc,Ja,Je,Jd],[Jl,JT,Jb,Jh,Jc,Ja,Je,Jd],[Jl,Kk,Jb,Jc,Ja,Je,Jd],[Jl,Kh,Jb,Jc,Ja,Je,Jd],[Jl,Qd,Jb,Jh,Jc,Ja,Je,Jd],[Jl,JE,Jb,Jh,Jc,Ja,Je,Jd],[Jl,JE,Jb,Jc,Ja,Je,Jg,Jd],[Jl,V7,Jb,Jc,Ja,Je,Jd],[Jl,QP,Jb,Jc,Ja,Je,Jd],[Jl,V8,Jb,Jc,Ja,Je,Jd],[Jl,Jb,QS,Jc,Ja,Je,Jd],[Jl,Jb,Jh,Jc,Jr,Ja,Je,Jd],[Jl,Jb,Jh,Jc,Jy,Ja,Je,Jd],[Jl,Jb,Jh,Jc,Ja,Je,JA,Jd],[Jl,Jb,Jh,Jc,Ja,Je,Jg,Jd],[Jl,Jb,Jh,Jc,Ja,Je,Jd,JD],[Jl,Jb,Jh,Jc,Ja,Je,Jd,JW],[Jl,Jb,Jh,Jc,Ja,Je,Jd,JF],[Jl,Jb,Jh,Jc,Ja,Je,Jd,JG],[Jl,Jb,Jh,Jc,Ja,Jg,Jd],[Jl,Jb,Jh,Jc,Ju,Je,Jd],[Jl,Jb,Jh,Ja,Je,Jg,Jd],[Jl,Jb,Jh,Ja,Jg,Jd],[Jl,Jb,VA,Jc,Ja,Je,Jd],[Jl,Jb,VB,Jc,Ja,Je,Jd],[Jl,Jb,Qo,Jc,Ja,Je,Jd],[Jl,Jb,JN,Jc,Ja,Je,Jg,Jd],[Jl,Jb,JN,Jc,Ja,Je,JF],[Jl,Jb,JN,Jc,Ja,Je,JG],[Jl,Jb,JY,Jc,Ja,Je,Jd],[Jl,Jb,QW,Jc,Ja,Je,Jd],[Jl,Jb,K7,Jc,Ja,Je,Jd],[Jl,Jb,Jc,KQ,Ja,Je,Jd],[Jl,Jb,Jc,JZ,Ja,Je],[Jl,Jb,Jc,KJ,Ja,Je,Jd],[Jl,Jb,Jc,KT,Ja,Je,Jd],[Jl,Jb,Jc,VE,Ja,Je,Jd],[Jl,Jb,Jc,Qr,Ja,Je,Jd],[Jl,Jb,Jc,Ja,JO,Je,Jg,Jd],[Jl,Jb,Jc,Ja,JO,Je,JF],[Jl,Jb,Jc,Ja,JO,Je,JG],[Jl,Jb,Jc,Ja,J0,Je,Jd],[Jl,Jb,Jc,Ja,Q4,Je,Jd],[Jl,Jb,Jc,Ja,Qa,Je,Jd],[Jl,Jb,Jc,Ja,Je,KW,Jd],[Jl,Jb,Jc,Ja,Je,J1],[Jl,Jb,Jc,Ja,Je,KN,Jd],[Jl,Jb,Jc,Ja,Je,KZ,Jd],[Jl,Jb,Jc,Ja,Je,VN,Jd],[Jl,Jb,Jc,Ja,Je,KC,Jg,Jd],[Jl,Jb,Jc,Ja,Je,Q6,Jd],[Jl,Jb,Jc,Ja,Je,Q7,Jd],[Jl,Jb,Jc,Ja,Je,Jg,Jd,JD],[Jl,Jb,Jc,Ja,Je,JB],[Jl,Jb,Jc,Ja,Je,JC],[Jl,Jh,Jc,Jr,Ja,Je,Jd],[Jl,Jc,Jr,Ja,Je,Jd],[0x0f030f000f030f00,Jj,Jb,Jc,Ja,Je,Jd],[Qb,Jj,Jb,Jc,Ja,Je,Jd],[Qb,Jb,Jh,Jc,Ja,Je,Jd],[Qb,Jb,Jc,Ja,Je,Jg,Jd],[Qj,Jb,Jh,Jc,Ja,Je,Jd],[Qj,Jb,Jh,Jc,Ju,Je,Jd],[QK,Jj,Jb,Jc,Ja,Je,Jd],[QK,Jb,Jh,Jc,Ja,Je,Jd],[QK,Jb,Jc,Ja,Je,Jg,Jd],[QL,Jj,Jb,Jc,Ja,Je,Jd],[QL,Jb,Jh,Jc,Ja,Je,Jd],[QL,Jb,Jc,Ja,Je,Jg,Jd],[Vq,Jb,Jc,Ja,Je,Jg,Jd],[K5,Jj,Jb,Jc,Ja,Je,Jd],[K5,Jb,Jh,Jc,Ja,Je,Jd],[K5,Jb,JN,Jc,Ja,Je],[K5,Jb,Jc,Ja,JO,Je],[K5,Jb,Jc,Ja,Je,Jg,Jd],[QN,Jj,Jb,Jc,Ja,Je,Jd],[QN,Jb,Jh,Jc,Ja,Je,Jd],[QN,Jb,Jc,Ja,Je,Jg,Jd],[XZ,Jh,Jc,Jr,Jf,Ja,Je,Jd],[0x1111101011111010,Jp,Jb,Jc,Ja,Je,Jd],[0x2222332222223322,Jb,Jc,Jf,Ja,Je,Jd],[0x2222333322222222,Jb,Jc,Jf,Ja,Je,Jd],[J5,JL,Jc,Jf,Ja,Je,Jd],[J5,JL,Jc,Jf,Je,Jd],[J5,Qd,Jc,Jf,Ja,Je,Jd],[J5,Jh,Jf,Ja,Jg,Jd],[J5,Jc,Kc,Ja,Je,Jd],[0x3030303033333030,Jb,Jc,Ja,Je,Jd],[X2,Jb,Jc,Ja,Je,Jd],[Kj,Jj,Jb,Jc,Jf,Je,Jv,Jd],[Kj,Jb,Jh,Jc,Jf,Jq,Je,Jd],[Kj,Jb,Jh,Jc,Jf,Je,Jv,Jd],[Kj,Jb,Jh,Jf,Ja,Jg,Jd],[Kj,Jb,Jc,Jf,Je,Qt,Jd],[JL,Jb,Vx,Jh,Jc,Jf,Je,Jd],[JL,Jb,Jh,Jc,Jf,Jq,Je,Jd],[JL,Jb,Jh,Jf,Ja,Jg,Jd],[JL,Jb,Jh,Jf,Jg,Jd],[JL,Jb,Jc,Jf,Ju,Je,Jd],[JL,Jb,Jc,Jf,Je,Jg,Jd],[JL,Jc,Jr,Jf,Je,Jd],[0x3300ffcc3300ffcc,Jb,Jc,Jf,Ja,Je,Jd],[X3,Jb,Jc,Jf,Ja,Je,Jd],[X3,Jc,Jf,Ja,Qg,Je,Jd],[Qk,Jb,Jc,Jf,Ja,Je,Jd],[Qk,Jc,Jf,Ja,JJ,Je,Jd],[JM,Jj,Jb,Jf,Ja,Je,Jd],[JM,Jb,Jh,Jc,Jf,Ja,Je,Jd],[JM,Jb,Jh,Jf,Ja,Je,Jd],[JM,Jb,Jc,Yu,Jf,Ja,Je,Jd],[JM,Jb,Jc,Jf,Ja,Je,Y0,Jd],[JM,Jb,Jc,Jf,Ja,Je,Jd,0xffffffff33223322],[JM,Jb,Jc,Jf,Ja,Je,Jd,JG],[JM,Jb,Jc,Jm,Ja,Je,Jd],[JM,Jb,Jc,Ja,Je,Jn,Jd],[JM,Jc,Jf,Ja,Je,JA,Jd],[J9,Jb,Jh,Jc,Jf,Ja,Je,Jd],[J9,Jb,Jc,Jf,Ja,Je,Jd],[Jj,Kk,Jb,Jf,Ja,Je,Jd],[Jj,Jk,Jb,Jc,Jf,Ja,Jd],[Jj,V5,Jb,Jc,Ja,Je,Jd],[Jj,JE,Jb,Jc,Jm,Ja,Je,Jd],[Jj,Jb,V9,Jc,Jf,Ja,Je,Jd],[Jj,Jb,QQ,Jc,Jf,Ja,Je,Jd],[Jj,Jb,Qm,Jc,Jf,Ja,Je,Jd],[Jj,Jb,QR,Jc,Jf,Ja,Je,Jd],[Jj,Jb,Yj,Jc,Jf,Jq,Je,Jd],[Jj,Jb,Qe,Jf,Ja,Je,Jd],[Jj,Jb,KI,Jc,Jf,Ja,Je,Jd],[Jj,Jb,Jh,Jc,Jf,Ja,Jq,Jd],[Jj,Jb,JN,Jc,Jf,Ja,Je,JD],[Jj,Jb,QW,Jf,Ja,Je,Jd],[Jj,Jb,Jc,JZ,Jf,Ja,Jq,Je],[Jj,Jb,Jc,JZ,Jm,Ja,Je],[Jj,Jb,Jc,JZ,Jm,Ja,Je,Jd],[Jj,Jb,Jc,J6,Ja,Je,Jd],[Jj,Jb,Jc,Qf,Jf,Ja,Je,Jd],[Jj,Jb,Jc,0xeeaaffaaeeaaffaa,Jf,Ja,Je,Jd],[Jj,Jb,Jc,Xm,Jf,Ja,Je,Jd],[Jj,Jb,Jc,Jf,Ja,JJ,Je,Jd],[Jj,Jb,Jc,Jf,Ja,Jq,Je,JC],[Jj,Jb,Jc,Jf,Ja,KV,Je],[Jj,Jb,Jc,Jf,Ja,Je,KY,Jd],[Jj,Jb,Jc,Jf,Ja,Je,J1],[Jj,Jb,Jc,Jf,Ja,Je,XG,Jd],[Jj,Jb,Jc,Jf,Ja,Je,K0],[Jj,Jb,Jc,Jf,Ja,Je,JB],[Jj,Jb,Jc,Jf,Ja,KY,Jd],[Jj,Jb,Jc,Jf,Ja,KN,Jd],[Jj,Jb,Jc,Jf,Ja,JA,Jd,JG],[Jj,Jb,Jc,Jf,Ja,Q8,Jd],[Jj,Jb,Jc,Jf,Ja,Jv,Jd,JG],[Jj,Jb,Jc,Xn,Ja,Je,Jd],[Jj,Jb,Jc,Ku,Ja,Je,Jd],[Jj,Jb,Jc,Xp,Ja,Je,Jd],[Jj,Jb,Jc,QZ,Ja,Je,Jd],[Jj,Jb,Jc,YD,Ja,Je,Jd],[Jj,Jb,Jc,Kv,Ja,Jq,Je,Jd],[Jj,Jb,Jc,QA,Ja,Je,Jd],[Jj,Jb,Jc,Km,Ja,Je,Jd],[Jj,Jb,Jc,Xt,Ja,Je,Jd],[Jj,Jb,Jc,VH,Jm,Ja,Jd],[Jj,Jb,Jc,VI,Jm,Ja,Je,Jd],[Jj,Jb,Jc,Xv,Ja,Je,Jd],[Jj,Jb,Jc,Jm,Ja,Jq,Je,Jd],[Jj,Jb,Jc,Jm,Ja,Je,JA,Jd],[Jj,Jb,Jc,Jm,Ja,Je,Jv,Jd],[Jj,Jb,Jc,Jm,Ja,Je,Jd,JC],[Jj,Jb,Jc,Jm,Ja,Je,Jd,JD],[Jj,Jb,Jc,Jm,Ja,Je,Jd,J2],[Jj,Jb,Jc,Jm,Ja,Je,Jd,JG],[Jj,Jb,Jc,Jm,Ja,Je,JC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 845) (nx := stop_x_6) (decHints stop_P 2143 [0x020b310b2df045bf,0x1cec0c8b18b2010b,0xb1c58afbb5ba1012,0x1df5bbb8bb5ba2f5,0xf1cbb0e1df1b1cfd,0xabf032dfbb7b1e1d,0xdfbb5b0bb05b1cbb,0x42e1df1c1021cfd1,0x1eb1c5b11c0201b0,0x4142802df18b04bb,0xc11c1272f0c1c101,0x2df5b03472f12041,0x10472f12513df060,0x3e1df002df01028b,0xf1102df0662df241,0x72f1c10c1c12613d,0x40411ccdeb1a1c10,0x27fbb01c0bb12040,0x430215b10c4041c0,0xc42b12040c502df0,0x19e1df021c310c40,0x25b010c3b2df4b20,0xdf4204ae1df21301,0x01b043f1dfbb00e1,0xbf1b1042bf20801b,0x041c31b04bb04202,0x11b1c040430304bb,0x5b04bb00c40c04bb,0x0419b04af1df05b0,0x3df343df3ab38b08,0xfaabc02df7b5b104,0x0bb20805b7b041da,0xc9e1dfbb44f5f1df,0xbd02df2b83dff9f1,0x1b037f4bb2a02df1,0x1bf20430410bf204,0xb1bbf6f443df1bb3,0xfbb5b1bb1bbeaf1b,0xc7bbb5b4bb41c562,0x5b4bf1cbb4a02df1,0x1ca1c45fd63dfa1c,0x43df4c31c31cfafa,0xff63df1ebbb07f12,0x02dfaf1df4c14c35,0xbf44f34cbb1e1dfb,0x1df2e1df14bf4c12,0x7fbb2f1dfee1dfde,0xf1df4c14c13f1df3,0x0135b04bb0473f1b,0xb0410315b0404043,0x03015b04bb5b040b,0x4bb1bb7e1df041ab,0xbb1dfbaf127fbb0c,0x400ccaf201c20404,0x0303e73df2bb24bb,0x1c0bb21c308f1df2,0xb04bb044b1df2bb2,0x4bb23e1dfbb01c3b,0xb230303083df2bb2,0x0c183df241232105,0x0c1c04041b03021c,0xf135b103044b095f,0x0301c308171f0140,0x041b018131c1044b,0xb040c9b1c5b01c04,0x04242931df1c041a,0x43430c1df2026bbb,0xf4af30ae1df2c8f0,0x030321c241c2d83d,0x1caaf2bb10103bf2,0x1cbb1bb0404041c2,0x01c241ce83df2f1f,0xf83df20c305b1b03,0xbb040428b3bb3243,0x60f0135b10a49af3,0xbb0a40c08a4350f3,0xf041ab1b8301b013,0x01c08144b432bf1d,0x10413bb083434312,0xdf21902df244f0ab,0xbb202df35c3df093,0xf193df217f3bb232,0x602df690df0c6c3d,0x04bb402a3f11c21c,0xb4bb5bbb1c5bb0bb,0xdf1cbb0d02df1c0b,0x1cc02dfbb0404b02,0x21c8b0c8b4bec8b4,0x10c8b0c018b1c101,0x7b5b7b5b3101215b,0x5b35b212df037b5b,0x431112df3102017b,0xb42031112df30c01,0xc5b0bb01c5bbabf5,0xf1c1021c7ba50df6,0xb41c562fbb5b312d,0x4512df1c7bbb5b4b,0xc018b5b412df1cbb,0x5b3101215b10c4b0,0xb5b0bb5b7b5bbb7b,0x1612df3102017b4b,0x2031612df34b0143,0x121c8b0c8b0c0141,0x1c01c7b5b7b5ba10,0xdf31021c7b5b35b0,0x12df1c0c01431812,0x2df34b0143120318,0x18c3b10141203191,0x7b40b43b1310123b,0x0b7b5c00b03b7b0b,0x12df30b20b03b7b4,0x12df01b04043b0bb,0xb9cf04040c0b10ba,0x0383101431203b33,0x18b7c031b12df3b1,0x310123b8b0c8b0c0,0x5b00b03b7b5b7b5b,0x31c12df313b7b40b,0x7c31c12df3b0c014,0xb680dfd12df0405b,0xfc82df7ac0f92df4,0x3030470d82df992d,0x34b05123084b03dc,0x568af57f5b35b34b,0xfd1df5b370df950b,0xdf370df992f50b56,0xc70df76970b565d1,0x1d61d0e1df793b85,0x1e1df080df422df6,0x0b54c3522df622df,0xf722df57f95c70b5,0xb872b4b70b56568a,0xb8c1b2b0b10b1711,0x024d064d7f1748c2,0x5822df405b05b9ba,0x7bec0809b0a1df4b,0x4b950bf6f1eb194b,0x092f0270df4a9019,0x0a9f67ba22df592f,0x55b05b05bd22df9c,0xbe22dfa22df592f0,0x0df4c923df1a9f67,0xf550df650b07f1a6,0xdf16132df16ae22d,0x2df150b2e1df1a60,0x0df132df6550dfd2,0x60df650b17d1dfa6,0x50b5c22df1550dfa,0xf22dfa60dfb22df6,0x4662f7b5b55b10b5,0x7b4d132df695b40b,0x69015b1025b05b4d,0x5b0609025a60df01,0xb0a95b02a0a0a5b3,0x101404b0102168b4,0x084b08b040142168,0x0332df0c05121631,0xdf014217a15030f4,0x8b53fd91df401432,0x0c532df015b14b31,0xf040c017b59b18b1,0x5b153df9b15b832d,0x2df075f3131bd1df,0xdf732df042df5bf3,0x91df932df5b01a22,0x0415b01cd1df5b3b,0x12cd0df415b1613a,0x181b32df07372404,0x2df0832df14b02c3,0xf04b63108451dfd3,0x32df932df10c232d,0xdf042df806040806,0x5b17b5b35b040532,0x2df92f842dfb42df,0xf5b357f5b180df74,0xf0205b192f40dd1d,0xe42dfd42df5bc42d,0xb180df822df942df,0x4b03bc91dfa42df5,0x2f2df4b53b1313b0,0x1dd2df0b1ccfd2df,0xf052df4b166d2df5,0x13df1c8b0c01f42d,0xb01c18b4b4613df5,0xb01b01b059102fb1,0xf430301b01b01b01,0x302408b5b013723d,0xdf04b0218b08b017,0x2df098b452df9962,0x552df8b39252df35,0xf133dff23df233df,0x5f23df14c14b033d,0x3b01b73df407c14b,0xe80df393b23b03b9,0x10402c2f03b3e1df,0xf0c4b252df033df0,0x14b5140f02c2783d,0x783dffb239f2c12c,0x3df215b12b144b51,0xb0bcfacfb5f14119,0x02408b08b02408ba,0x1901b01b01b014b9,0x4b902e23df014080,0xf2d122d21b3e3df1,0xb00c4b352df0133d,0xd078b71501a3df78,0x073033b714b13024,0x53930e93df704047,0x0738b19024d09af7,0x57062df0f93df78b,0xf23b3a23df3b78b3,0x3df3b23b28d2d80d,0xd80df7939752df88,0xc7b101852df3b17f,0x710767f652df1ec0,0x00c707107ec014b0,0xbec310123b1c80df,0x13190122c10d00c3,0xb131012198b00c0d,0x4b78b3101278b018,0xb012703a3df18bac,0xf0108b071aa62df4,0xd0c4b452df02233d,0x1df134b0121918c9,0x1215ec7b3df180d4,0xfeca1ac952df18b0,0x1901219ec00c462d,0x10d2c134beb1ec13,0xc012714100c52fb2,0x333df010ab07ec30,0xb52df952df198b02,0x1930ea3df5c0314f,0x59f8b027b2cab49f,0xb2d1f062df1c52df,0x01bf51df0783df11,0x52df26f19983df01,0x1e52df36f0402abd,0x2c13d24b46f501b0,0xdf2c12c14b0783df,1121]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Jj,Jb,Jc,Kn,Ja,Je,Jd],[Jj,Jb,Jc,Ja,Jq,Je,Jn,Jd],[Jj,Jb,Jc,Ja,Je,J7,Jd],[Jj,Jb,Jc,Ja,Je,Jt,Jd],[Jj,Jb,Jf,Ja,Jq,Je,Jg,Jd],[Jj,Jb,Jm,Ja,JH,Je,Jd],[Jj,Jb,Jm,Ja,Je,Jg,Jd],[Jj,Jb,Ja,Je,Jg,Jt,Jd],[Jj,Qn,Jc,Jf,Ja,Jq,Je,Jd],[Jj,Jc,Qf,Jf,Ja,Je,Jd],[Jj,Jc,Jy,Jf,Ja,Je,JA,Jd],[Jj,Jc,Jf,Ja,JJ,Je,Jd],[Jj,Jc,Jf,Ja,Jq,Je,JA,Jd],[Jj,Jc,Jf,Ja,Jq,Je,Jd,JD],[0x3333000033333300,Jb,Jc,Jf,Ja,Je,Jd],[KG,Jb,Jc,Jf,Ja,Je,JD],[KG,Jb,Jc,Jf,Ja,Je,JF],[KG,Jb,Jc,Jm,Ja,Je,Jd],[Vs,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Vs,Jb,Jc,Jf,Ja,Je,Jd],[0x3333003333330000,Jb,Jc,Jf,Ja,Je,Jd],[KA,Jb,Jc,Ja,Je,Jd],[0x3333111133330000,Jb,Jc,Jf,Ja,Je,Jd],[0x3333222222222222,Jb,Jc,Jf,Ja,Je,Jd],[JQ,Jb,Jh,Jc,Jf,Ja,Je,Jd],[JQ,Jb,Qo,Jc,Jf,Ja,Je,Jd],[JQ,Jb,Jc,Yp,Jf,Ja,Je],[JQ,Jb,Jc,Jf,Ja,Je,JA,QF],[JQ,Jb,Jc,Jf,Ja,Je,Jd,QF],[JQ,Jb,Jc,Jf,Ja,Je,Jd,JG],[JQ,Jb,Jc,Jf,Ja,Je,QF],[JQ,Jb,Jc,Jm,Ja,Je,Jd],[JQ,Jb,Jc,Ja,Je,Jn,Jd],[JQ,Jb,Jf,Ja,Je,Jg,Jd],[JQ,Jb,Jm,Ja,Je,Jd],[JQ,Jc,Jf,Ja,Jq,Je,Jd],[0x3333303000000000,Jp,Jb,Jc,Ja,Je,Jd],[Jp,JT,Jb,Jc,Ja,Je,Jd],[Jp,Kl,Jb,Jc,Ja,Je,Jd],[Jp,Kb,Jb,Jc,Ja,Je,Jd],[Jp,X9,Jb,Jc,Ja,Je,Jd],[Jp,JE,Jb,Jc,Ja,Je,Jd],[Jp,Jb,Yi,Jc,Ja,Je,Jd],[Jp,Jb,Jh,Jc,Ja,Je,Jd],[Jp,Jb,VC,Jc,Ja,Je,Jd],[Jp,Jb,JN,Jc,Ja,Je,Jd],[Jp,Jb,Jc,Ks,Ja,Je],[Jp,Jb,Jc,Ks,Ja,Je,Jn],[Jp,Jb,Jc,Ks,Ja,Je,Jd],[Jp,Jb,Jc,Jy,Ja,Je,Jd],[Jp,Jb,Jc,Ja,YJ,Je,Jd],[Jp,Jb,Jc,Ja,Jq,Je,Jd],[Jp,Jb,Jc,Ja,JH,Je,Jd],[Jp,Jb,Jc,Ja,JO,Je,Jd],[Jp,Jb,Jc,Ja,Je,JA,Jd],[Jp,Jb,Jc,Ja,Je,Jg,Jd],[Jp,Jb,Jc,Ja,Je,VQ,Jd],[Jp,Jb,Jc,Ja,Je,Jn,Kp],[Jp,Jb,Jc,Ja,Je,Jv,Jd],[Jp,Jb,Jc,Ja,Je,Jd,Kp],[Jp,Jb,Jc,Ja,Je,Jd,JD],[Jp,Jb,Jc,Ja,Je,Jd,JF],[Jp,Jb,Jc,Ja,Je,Jd,J2],[Jp,Jb,Jc,Ja,Je,Jd,JG],[Jp,Jb,Jc,Ja,Je,Kp],[Jp,Jb,Ja,Je,Jg,Jn,Jd],[Jp,Jb,Ja,Je,Jg,Jt,Jd],[Jp,Jb,Ja,Je,Jg,Jd],[Vc,Jb,Jc,Ja,Je,Jd],[0x3333330033330000,Jb,Jc,Jf,Ja,Je,Jd],[Kg,Jb,Jh,Jc,Jf,Ja,Je,Jd],[Kg,Jb,Jc,Jf,Ja,Je,KY,Jd],[Kg,Jb,Jc,Jf,Ja,Je,Jd,0xffffffff33333300],[Kg,Jb,Jc,Jf,Ja,Je,Jd,JG],[Kg,Jb,Jc,Jm,Ja,Je,Jd],[Kg,Jb,Jc,Ja,Je,Jn,Jd],[Kg,Jb,Jf,Ja,Je,Jg,Jd],[JT,Jb,Jh,Jf,Ja,Jg,Jd],[JT,Jb,Jc,Jf,Ja,J0,Je],[Kk,Jb,Jh,Jf,Ja,Je,Jd],[Kk,Jb,JN,Jc,Jf,Ja,Je],[Kk,Jb,Jc,Jf,Ja,JO,Je],[Kk,Jb,Jc,Jm,Ja,Je,Jd],[Kk,Jb,Jc,Ja,Je,Jn,Jd],[Kk,Jc,Jf,Ja,Jq,Je,Jd],[Kh,Jb,JN,Jc,Jf,Ja,Je],[Kh,Jb,Jc,Jf,Ja,Jq,Je,Jd],[Kh,Jb,Jc,Jf,Ja,JO,Je],[Kh,Jb,Jc,Jf,Ja,Je,JA,Jd],[Kh,Jb,Jc,Jf,Ja,Je,Jv,Jd],[Kh,Jb,Jc,Jm,Ja,Je,Jd],[Kh,Jb,Jc,Ja,Je,Jn,Jd],[Kh,Jb,Jf,Ja,Je,Jg,Jd],[V2,Jb,Jc,Jf,Ja,Je],[QO,Jb,Jc,Jf,Ja,Je],[Jk,Jb,Jh,Jf,Ja,Jg,Jd],[Jk,Jb,Jh,Jf,Ja,Jd],[Jk,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Jk,Jb,Jc,Jf,Ja,Je,Jd],[Jk,Jb,Jc,Jf,Ja,Jg,Jd],[Jk,Jb,Jc,Jf,Ja,Jd],[Jk,Jb,Jf,Ja,Je,Jg,Jd],[Jk,Jb,Jf,Ja,Je,Jd],[Jk,Jb,Jf,Ja,Jg,Jd],[0x3333ff003333ff00,Jb,Jc,Jf,Ja,Je,Jd],[Qd,Jb,Jh,Jf,Ja,Jg,Jd],[X6,Jb,Jc,Jf,Ja,Je,Jd],[V3,Jb,Jc,Jf,Ja,Je,Jd],[X7,Jb,Jc,Jf,Ja,Je,Jd],[V4,Jb,Jc,Jf,Je,Jd],[0x33ff00cc33ff00cc,Jb,Jc,Jf,Ja,Je,Jd],[Kl,Jb,Jc,Jf,Ja,Je,JC],[0x44444444ffff4444,Jb,Jc,Jf,Ja,Je,Jd],[KH,Jb,Jh,Jf,Ja,Jg,Jd],[KH,Jh,Jc,Jr,Jf,Ja,Je,Jd],[Kb,Jb,Jc,Jf,Ja,Je,JB],[0x55550000ddddcccc,Jb,Jc,Jf,Ja,Je,Jd],[KP,Jb,Jh,Jc,Jf,Ja,Je,Jd],[KP,Jb,Jh,Jf,Ja,Jg,Jd],[KP,Jc,Jf,Ja,Je,Jg,Jd,JD],[Vu,Jc,Jf,Ja,Je,Jg,Jd],[JE,Jb,Jh,Jf,Ja,Jg,Jd],[JE,Jb,JY,Jc,Jf,Ja,Je],[JE,Jb,Jc,Jf,Ja,J0,Je],[JE,Jb,Jc,Jm,Ja,Je,Jg,Jd],[JE,Jb,Jc,Ja,Je,Jg,Jn,Jd],[JE,Jb,Jc,Ja,Je,Jg,Jt,Jd],[V7,Jb,Jc,Ja,Je,Jn,Jd],[0x88888c8c88888c8c,Jb,Jc,Ja,Je,Jn,Jd],[QP,Jb,Jc,Q0,Ja,Je,Jd],[QP,Jb,Jc,Ja,Je,Jn,Jd],[0xa8a8fcfca8a8fcfc,Jb,Jc,Ja,Je,Jd],[V8,Jb,Jc,Jm,Ja,Je,Jd],[Vv,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Jb,V9,Jc,Jf,Ja,Je,Jg,Jd],[Jb,QQ,Jh,Jc,Jf,Ja,Je,Jd],[Jb,QQ,Jc,Jf,Ja,Je,Jg,Jd],[Jb,Xa,Jc,Jf,Ja,Je,Jg,Jd],[Jb,Yf,Jc,Jf,Ja,Je,Jg,Jd],[Jb,Qm,Jc,Jf,Ja,Je,Jd,JB],[Jb,Qm,Jc,Jf,Ja,Je,JB],[Jb,QR,Jh,Jc,Jf,Ja,Je,Jd],[Jb,0xaaaaffff8888cccc,Jc,Jf,Ja,Je,Jd],[Jb,0xabab0000abab0000,Jc,Jm,Ja,Je,Jd],[Jb,Xd,Jh,Jc,Jf,Ja,Je,Jd],[Jb,Vx,Jh,Jc,Jf,Ja,Je,Jd],[Jb,QS,Jc,QA,Ja,Je,Jd],[Jb,QS,Jc,Jm,Ja,Je,Jd],[Jb,Qn,Jc,Jf,Ja,Je,Jd,JC],[Jb,Qn,Jc,Jf,Ja,Je,JC],[Jb,0xbbbbb0b0bbbbb0b0,Jc,Ja,Je,Jd],[Jb,0xbbbbbbbbbbbb0000,Jc,Jf,Ja,Je,Jd],[Jb,Xe,Jc,Ja,Je,Jn,Jd],[Jb,Qe,Jc,Ja,Je,Jn,Jd],[Jb,KI,Jc,Jf,Ja,Je,Jd],[Jb,Jh,Jc,KS,Jf,Ja,Je,Jd],[Jb,Jh,Jc,Qq,Ja,Je,Jd],[Jb,Jh,Jc,J6,Ja,Je,Jd],[Jb,Jh,Jc,Jy,Ja,Je,Jn,Jd],[Jb,Jh,Jc,Jf,Ja,JJ,Je,Jd],[Jb,Jh,Jc,Jf,Ja,Jq,Jg,Jd],[Jb,Jh,Jc,Jf,Ja,KU,Je],[Jb,Jh,Jc,Jf,Ja,KV,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 845) (nx := stop_x_6) (decHints stop_P 2017 [0x27ec87ec818015bf,0x71aa62df262df101,0x2df02433df5b1080,0xc8b38b17262df155,0x6c3df21c773df8b1,0x1c662df1a5f1c41c,0x3130121eb2c14b8b,0x862df14b4c0d12c1,0xe0f4bac14b219014,0x132f6c4b9eb1318b,0xf1040832fa4bcdeb,0x19ec018014b03e3d,0x3df5c03ec1919012,0x74e3df01ec01607f,0x407171ab62df1012,0xc532df0ef3df5b60,0x418c13f3df024018,0x0c2f3b1b3b13103b,0xba12df4c62df00b4,0x27f6b90883df3b53,0xc090cb1df3b0403b,0xf2c09402c0840df2,0xbd62df9fb102c066,0xb140fb03b9304b5f,0x3b7e1dffb9fb3b03,0x31013d78b04b3bfb,0xdfec2bf62df1878b,0xe62df84072df1e62,0xf4b4e7ffbf272df1,0x711b81f172df4821,0x580df14b7134b73d,0x14034b050b341421,0x02010400b1d672df,0x00b01b402f105c2f,0x4b872df053720401,0x0b3fa72df100b1b1,0x72df10215c10c4b1,0x302168c861df0136,0xc0a034b10194b010,0x61dfa72df0672df8,0x01408c0a040218b9,0x70704b407040f702,0x704b04bdb09d4b71,0x92df107078cdb4b2,0x78704b0082dfdb0e,0x107072bf92df0c30,0x4b404b31f74b70db,0x0dfc5f4b08c04b70,0xc74b5a2df7077b79,0x7a92df8b70d74b08,0x0482df582df7172b,0x70c80df072710cdb,0x70570df0570df701,0x4b740f010483df3d,0x2df4b770f104b070,0x0a82df7008fd3fc9,0x2570df4b07170207,0x70f4b7db10483df7,0x7018f4b04b417070,0x0109f541df0c82df,0x8b02718b28f18b14,0x382df232df8b18b0,0x08b010e82dfd23df,0x2df8b1282df0db4b,0x1df07038f0a2df63,0x18b48f14b42b8b2a,0x13f21f82df0e9f17,0xdf01071b1740df70,0x192df731df7db1a2,0xc492df682df01a70,0xb104b04b0db30708,0x31582df714bcddbe,0xdf7020db80f17e3f,0x0720c720c2707740,0xb1482df8b2b7270c,0xf283df982df8bac8,0x482df2ba82df692d,0x8b272b4b8bdbf7f3,0xdf70e1f28b592df0,0x40722b2727272483,0xdfb82dfc72df0102,0xdb2111df2a2df583,0x072d72df01882df0,0x2df2721cf4b1b0af,0xdf02024db1df2719,0x27270202311df3a2,0x40f73d2124b72127,0xf4b1e82df4b483df,0xf4a2df171727492d,0x7692df12758f801d,0xdeb1710a0ccdeb72,0x5f4b720a61dfa4bc,0x2df7cd582df7cd10,0xf310a2df3c92df4a,0xf0d373a2dfa72a2d,0xfdb0802b091f17e3,0x9a2df8a2df077a2d,0x7b4d7134b73d714b,0x41413510a1419b41,0x7b18507241412cbf,0x101b61df0c838020,0xb1310c02101ac4b6,0x3df1915194baab64,0x9d93dfe93df727b2,0x00b00b85f30baaf7,0xf3b00b1b2dfa70df,0x8bf4b3b9e1df390d,0xb0c62df0b14b0b04,0x0b4030d2f00b0410,0xc31c50df402403b0,0x0c2c61df010b1022,0xf13b0c72df24b631,0xf012a4042040d72d,0x20404a0df1b11b2d,0x0180710b171b01b0,0x93df72014b0b1b0b,0x831df70b72b2df3e,0x0b710b1b0b0ae1df,0xd0b014b271720b07,0xc2b2df24f20b10b3,0x34b7c6721373d720,0x010b50b50454b01b,0xb2dfbaf6b901b01b,0x00b70470b0740404,0x06b2df6b01b0701b,0xfcaf6b75b2df0b04,0xdfc23df340407b2d,0x1063dfbc2dfcc222,0x953df0b7c2df514c,0xe2df6633df53c2df,0xf0f422df63203df5,0x2dfcc6bb2df8c2df,0xdf18f2dfbe2df6cf,0xcc9b2df5f2df6b22,0xfec2dfdc2dfde1df,0xc1df55f9c2df4c2d,0x2dfdb2dff0f50b5e,0xdf922dfcc2dfcce1,0x0b51c2df6c1df5c2,0x0fcc62c2df5ac2df,0xc650bab2df6c2dff,0x7c5eb170b5ee1dfc,0x52e2dfcc163cc3fb,0x5140cc00e2df7303,0x2df300d2df29d2df,0xdfcc96ad2df4b96e,0x3b79ccace2df9df2,0xf1cc3e2df6dafcc7,0x2dfcc16350b6cd2d,0xccef2df4b1d2dfbd,0x0b51cc4e2df19191,0x2df9f12dfeb2df4b,0xf7d2df11e2dfcc2f,0x2df5ed2df0b57c1d,0xc950b518d2df4bfc,0xe2df91a350b1eafc,0xcc003df3dc3d2dfe,0x3b73636accff2df3,0x2dfcc022dffb2df3,0xdf68c1df7e2dfaaf,0xd2df70f2df3b72f2,0xafcc73b3a9e2df32,0xdf0c2df373bacc6f,0x8e2df1bf2dfcc122,0x3f2df8b2df69c1df,0x2df5d2dfbbf7f2df,0xf4f2df31ae2df34d,0x103df2f1dfcccb2d,0x1f2df1d1df6f2dfa,0x5b0206401415b83f,0x1514c5350b365b31,0x3df3f1df59b2df0b,0xbf5bd3b458030b01,0xa00b40b7c70df3b0,0xc70df113df0b23b4,0x033b5f1df490df0b,0xbf70b30b3d3b470b,0x08f0df1413df2b81,0x8b018b02082b9802,0x4b612d11b24ba120,0x401b0c1b0b4b270b,0x4c0b1614c14c400c,0xdfab2df14c1813df,0x3df0405b05b01990,0x8d21b233b3535c81,0x03b4031b3bdc31b2,0x353043057b3033b4,0x34c1eb163df222df,0xb13df31a13df30b5,0xb2dfc22df913df4b,0x0df0140b13df183b,0xab034bc13df34b87,0xdf1514c50ba1f103,0xdf2bfcb2df735323,0x505351b51b93fd13,0x1b7e13df8f1df1b7,0xb103bf75023df1b7,0xf102fb71b102fb51,0x3602057d13df423d,0x3040db223df01b06,0x34064050db703ceb,0x2df0db603ceb3040,0x91502c3502b03c08,0xb102c04713df01b0,0x1b01b423df323dff,0xdf20401b01b40901,0x1b4523df011b0523,0xdf011b01b06011b0,0x532e3df525254623,0x08b03dc952328d39,0x4b353030405b7b53,0x7b5b9b0304b08ceb,0xb67b5b35b04b040c,0xd4b923df270df405,0xc04b08ceb4b40949,0x3df4b02727071df2,0xb64b727612d4b73e,0xbdb4b70802b060c4,0xcdbeba8740b40b04,0x010182dfadb64209,0xb8313df0db063608,0x018b282df0552dfd,0x0275b8b0ed1df8b1,0xcff23df4b8b333df,0xb8b034b0433df8b2,0xb5b4bb5b0b57b517,0x32df5bbba50df7bb,0x3df1cbb4b83df1c0,0xbbb5b4bb5b7b5b24,0x7b02012bbbad1df5,0x4f5b443df343dfbb,0x8016f714b0435c00,0x32df52442df05040,0xf1e91df67bd43df3,0x4b2a0df563df8d2d,0xb055b933df14b4c5,0xbf43df757055b055,0x757055b055b05075,1974490079]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[Jb,Jh,Jc,Jf,Ja,Je,KY,Jd],[Jb,Jh,Jc,Jf,Ja,Je,Qu,Jd],[Jb,Jh,Jc,Jf,Ja,Je,K0],[Jb,Jh,Jc,Jf,Ja,JA,Jg,Jd],[Jb,Jh,Jc,Jf,Ja,Jg,Jv,Jd],[Jb,Jh,Jc,Jf,KU,Ju,Je],[Jb,Jh,Jc,QZ,Ja,Je,Jd],[Jb,Jh,Jc,QB,Ja,Je,Jd],[Jb,Jh,Jc,Km,Ja,Je,Jd],[Jb,Jh,Jc,Kc,Ja,Jq,Je,Jd],[Jb,Jh,Jc,Jm,Ja,Jq,Je,Jd],[Jb,Jh,Jc,Jm,Ja,Je,JA,Jd],[Jb,Jh,Jc,Jm,Ja,Je,Jv,Jd],[Jb,Jh,Jc,Kn,Ja,Je,Jd],[Jb,Jh,Jc,Ja,Jq,Je,Jn,Jd],[Jb,Jh,Jc,Ja,JH,Je,Jn,Jd],[Jb,Jh,Jc,Ja,Je,J7,Jd],[Jb,Jh,Jc,Ja,Je,Jg,Jt,Jd],[Jb,Jh,Jc,Ja,Je,Jt,Jd],[Jb,Jh,Jc,Ja,Jg,Jn,Jd],[Jb,Jh,Jc,Ja,Jg,Jt,Jd],[Jb,Jh,Jc,Ja,Jn,Jv,Jd],[Jb,Jh,Jr,Jf,Ja,Jg,Jd],[Jb,Jh,Jy,Jf,Ja,Je,Jg,Jd],[Jb,Jh,Jy,Jf,Ja,Jg,Jd],[Jb,Jh,Jf,QC,Ja,Jg,Jd],[Jb,Jh,Jf,K8,Ja,Jg,Jd],[Jb,Jh,Jf,Ja,Jq,Je,Jg,Jd],[Jb,Jh,Jf,Ja,Jq,Jg,Jd],[Jb,Jh,Jf,Ja,Ju,Jg,Jd],[Jb,Jh,Jf,Ja,JH,Je,Jg,Jd],[Jb,Jh,Jf,Ja,JH,Jg,Jd],[Jb,Jh,Jf,Ja,JA,Jg,Jd],[Jb,Jh,Jf,Ja,KC,Jg,Jd],[Jb,Jh,Jf,Ja,Jg,Qu,Jd],[Jb,Jh,Jf,Ja,Jg,Jv,Jd],[Jb,Jh,Jf,Ja,Jg,K1,Jd],[Jb,Jh,Jf,Ja,Jg,Jd,JD],[Jb,Jh,Jf,Ja,Jg,Jd,JW],[Jb,Jh,Jf,Ja,Jg,Jd,JF],[Jb,Jh,Jf,Ja,Jg,Jd,J2],[Jb,Jh,Jf,Ja,Jg,Jd,JG],[Jb,Jh,Jf,Ja,Jg,Jd,XM],[Jb,Jh,Jf,Ju,Jg,Jd],[Jb,Jh,Kc,Ja,Jg,Jd],[Jb,Jh,Jm,Ja,JH,Je,Jd],[Jb,Jh,Jm,Ja,Je,Jg,Jd],[Jb,Jh,Jm,Ja,Jg,Jd],[Jb,Jh,Ja,Je,Jg,Jt,Jd],[Jb,Jh,Ja,Jg,Jn,Jd],[Jb,Jh,Ja,Jg,Jt,Jd],[Jb,VA,Jc,Ja,Je,Jn,Jd],[Jb,VA,Jf,Ja,Je,Jg,Jd],[Jb,VB,Jc,Jf,Ja,Jg,Jd],[Jb,VB,Jc,Jm,Ja,Je,Jd],[Jb,Ym,Jf,Ja,Je,Jg,Jd],[Jb,Qo,Jc,Ja,Je,Jn,Jd],[Jb,Qo,Jf,Ja,Je,Jg,Jd],[Jb,Qo,Jm,Ja,Je,Jd],[Jb,VC,Ja,Je,Jg,Jn,Jd],[Jb,VD,Jc,Ja,Je,Jn,Jd],[Jb,VD,Jf,Ja,Je,Jg,Jd],[Jb,JN,Jc,Jf,Ja,Je,Jg,JD],[Jb,JN,Jc,Jf,Ja,Je,Jg,JG],[Jb,JN,Jc,Jm,Ja,Je,JG],[Jb,JN,Jc,Ja,Je,Jg,Jn,Jd],[Jb,JN,Jc,Ja,Je,Jg,Jt,Jd],[Jb,JN,Jc,Ja,Je,Jn,JF],[Jb,JN,Jc,Ja,Je,Jn,JG],[Jb,JY,Jc,Jf,K8,Ja,Je],[Jb,JY,Jc,Jf,Ja,Jq,Je,Jd],[Jb,JY,Jc,Jf,Ja,Je,JA,Jd],[Jb,JY,Jc,Jf,Ja,Je,Jv,Jd],[Jb,JY,Jc,Ja,Je,Jn,Jd],[Jb,QW,Jc,Ja,Je,Jn,Jd],[Jb,K7,Jc,Jf,Ja,Jq,Je,Jd],[Jb,K7,Jc,Jf,Ja,Je,JA,Jd],[Jb,K7,Jc,Jf,Ja,Je,Jv,Jd],[Jb,K7,Jc,Ja,Je,Jn,Jd],[Jb,K7,Jf,Ja,Je,Jg,Jd],[Jb,Jc,KQ,Jf,Ja,Jq,Je,Jd],[Jb,Jc,KQ,Jf,Ja,Je,JA,Jd],[Jb,Jc,KQ,Jf,Ja,Je,Jv,Jd],[Jb,Jc,KQ,Jm,Ja,Je,Jd],[Jb,Jc,KQ,0xfcfcfcfcfffffcfc,Ja,Je,Jd],[Jb,Jc,KQ,Ja,Je,Jn,Jd],[Jb,Jc,KR,Ja,Je,Jd],[Jb,Jc,Ks,Ja,Je,Jn],[Jb,Jc,Xj,Jf,Ja,Je,Jd],[Jb,Jc,Yq,KS,Jf,Ja,Je],[Jb,Jc,KS,Jf,Jq,Je,Jd],[Jb,Jc,Yr,Jf,Ja,Je,Jd],[Jb,Jc,JZ,Jf,Ja,Je,Jg],[Jb,Jc,JZ,Jf,Ja,Je,JC],[Jb,Jc,JZ,Kv,Ja,Je],[Jb,Jc,JZ,Jm,Ja,Je],[Jb,Jc,JZ,Ja,Je,Jn],[Jb,Jc,QY,Jf,Ja,Je,Jd],[Jb,Jc,Yt,Jf,Ja,Je,Jd],[Jb,Jc,KJ,Jm,Ja,Je,Jd],[Jb,Jc,KJ,Ja,Je,Jn,Jd],[Jb,Jc,0xccccffffcccceeee,Jf,Ja,Je,Jd],[Jb,Jc,0xccccffffccccffcc,Jf,Ja,Je,Jd],[Jb,Jc,Yv,Jf,Ja,Jg,Jd],[Jb,Jc,Qp,Jm,Ja,Je,Jd],[Jb,Jc,Qp,0xfcfffcfcfcfffcfc,Ja,Je,Jd],[Jb,Jc,Qp,Ja,Je,Jn,Jd],[Jb,Jc,0xccffccccffffcccc,Jf,Ja,Je,Jd],[Jb,Jc,J6,Ja,Je,Jg,Jd],[Jb,Jc,J6,Ja,Je,Jd,JF],[Jb,Jc,J6,Ja,Je,Jd,JG],[Jb,Jc,0xcfcfcfcfcececece,Ja,Je,Jd],[Jb,Jc,KT,Q0,Ja,Je,Jd],[Jb,Jc,KT,Jm,Ja,Je,Jd],[Jb,Jc,KT,0xfdfdfcfcfdfdfcfc,Ja,Je,Jd],[Jb,Jc,KT,Ja,Je,Jn,Jd],[Jb,Jc,Yw,Ja,Je,Jn,Jd],[Jb,Jc,VE,Jm,Ja,Je,Jd],[Jb,Jc,VE,Ja,Je,Jn,Jd],[Jb,Jc,Qf,Jf,Ja,Je,Jg,Jd],[Jb,Jc,Qr,Jf,Ja,Jg,Jd],[Jb,Jc,Qr,Jm,Ja,Je,Jd],[Jb,Jc,Qr,Ja,Jn,Jd],[Jb,Jc,Jr,Jf,Ja,Je,Jg,Jd],[Jb,Jc,Jr,Jf,Ja,Je,Jd,JW],[Jb,Jc,0xeeeeccccffffcccc,Jf,Ja,Je,Jd],[Jb,Jc,0xeeeeeeee0000eeee,Jf,Ja,Je,Jd],[Jb,Jc,Xm,Jf,Ja,Je,Jg,Jd],[Jb,Jc,0xeeeeeeeeeeee0000,Jf,Ja,Je,Jd],[Jb,Jc,Jy,Jf,Ja,J0,Je,Jd],[Jb,Jc,Jy,Jf,Ja,Qa,Je,Jd],[Jb,Jc,Jy,Jf,Ja,Je,KW,Jd],[Jb,Jc,Jy,Jf,Ja,Je,JB],[Jb,Jc,Jy,Jf,Ja,Je,QE],[Jb,Jc,Jy,Jf,Ja,Je,JC],[Jb,Jc,Jf,QC,Je,K1,Jd],[Jb,Jc,Jf,YG,Ja,Je,Jg,Jd],[Jb,Jc,Jf,0xff00ccccff00cccc,Ja,Je,Jd],[Jb,Jc,Jf,K8,Ja,J0,Je],[Jb,Jc,Jf,Ja,0xff00ffcc0000cccc,Je,Jd],[Jb,Jc,Jf,Ja,Vi,Je,Jd,JB],[Jb,Jc,Jf,Ja,Vi,Je,JB],[Jb,Jc,Jf,Ja,0xff00ffffcc00cccc,Je,Jd],[Jb,Jc,Jf,Ja,0xff33cc00ff33cc00,Je,Jd],[Jb,Jc,Jf,Ja,0xff33ff0033330000,Je,Jd],[Jb,Jc,Jf,Ja,Vj,Je,Jd,JC],[Jb,Jc,Jf,Ja,Vj,Je,JC],[Jb,Jc,Jf,Ja,0xff33ff33ff330000,Je,Jd],[Jb,Jc,Jf,Ja,KL,Je,Jd],[Jb,Jc,Jf,Ja,Qg,Je,Jg,Jd],[Jb,Jc,Jf,Ja,JV,Je,Jg,Jd],[Jb,Jc,Jf,Ja,JV,Je,Jd],[Jb,Jc,Jf,Ja,Qs,Je,Jg,Jd],[Jb,Jc,Jf,Ja,0xffaaffaa0000ffaa,Je,Jd],[Jb,Jc,Jf,Ja,0xffaaffaa33223322,Je,Jd],[Jb,Jc,Jf,Ja,JJ,Je,Jg,Jd],[Jb,Jc,Jf,Ja,0xffaaffaacc88cc88,Je,Jd],[Jb,Jc,Jf,Ja,0xffaaffaaffaa0000,Je,Jd],[Jb,Jc,Jf,Ja,Jq,J0,Je,Jd],[Jb,Jc,Jf,Ja,Jq,Qa,Je,Jd],[Jb,Jc,Jf,Ja,Jq,Je,KW,Jd],[Jb,Jc,Jf,Ja,Jq,Je,JB],[Jb,Jc,Jf,Ja,Jq,Je,JC],[Jb,Jc,Jf,Ja,VK,Jg,Jd],[Jb,Jc,Jf,Ja,XC,Je,Jd],[Jb,Jc,Jf,Ja,0xffccccccffffcccc,Je,Jd],[Jb,Jc,Jf,Ja,YP,Je,Jd],[Jb,Jc,Jf,Ja,Ju,Je,Jd,JW],[Jb,Jc,Jf,Ja,KV,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 845) (nx := stop_x_6) (decHints stop_P 2023 [0x57b57b3ec9b305bf,0xb055b403df14300b,0xb753df757055b055,0x35aad2dfee3df375,0x7b1354ccd2df6c51,0xa3df55b455b0b515,0x5bb53df75705b588,0x7517b5b055b055b7,0xdf55b05057bf53df,0x55beb57ba33df722,0x3df75eb514a3df7b,0x5b08580505eb7b26,0x17b857b85b33df7b,0x7b1363dfa17b5eb5,0x0505b0143dff33df,0x463df732df5842df,0x5b03a1df67ba33df,0x32df5942df5b509b,0xf2c7bb33df563df8,0x2df534b04a304a1d,0x57b57b35b109b067,0x33df7b087807080b,0x3df77b877b87a5bc,0x7b663df71a63dfd3,0x42df8b605b075beb,0xf5b863df932dfdba,0x4ba0807b52f7c33d,0x41c5b3b77b75b7b1,0x2df5b1c2b1c5b35b,0x63df1c043df02047,0xf3df5b1ce62df5bd,0x3df2e2dfa9d3df34,0x09ddb30db0357180,0x7b2cad3df7bdb7bf,0x7bdbeb7b020903df,0xeb163e2df1db0c65,0xb4bdb13b582df7db,0xfa03df1db4e2df1d,0x0635b61db1db582d,0xb1482df7b5b217b6,0x1d6bf61d5beb5b77,0xfbe3df813df9e3df,0xdf5e2df6350ba13d,0x22df1d14c16bfdd3,0x3dfaf1df6bf50b52,0x636e2dfee3df1d54,0xe3df10b5193194b1,0xfe3dfc43df522df8,0x15e43dfa14c11d13,0xbc63df4c2df643df,0xf3dfd43df5150b1e,0x15156ed3df51d130,0x3df3dc9e2dfa0b4c,0x943df63632a0df86,0x4c1f3df14c9e3df3,0x2df4c5e22df463df,0xa0dfae2df6c2df74,0x63df112df4ceb4c2,0xf1b43dfa43df4c39,0x2df164c650b54c75,0x0dffd3dfbe2df613,0x312df4ceb4bf4c64,0x0b5b7f643dfb63df,0xcf43df54c1e43df5,0x4b13ce2dfa5ed0b4,0x19194b93b7364c7b,0xb1053df5612df1eb,0x0b5a636dca61c0f0,0x3df660df53653df5,0x3dfbf1df1f2df525,0x14c14ce63df5eb17,0xdfa31be3df30b10b,0x3df303df8c2dfc53,0xaeba6364c610b550,0x0f0b3753df5812df,0xcc13df31dce3df3d,0x03dfe03df9c2df14,0xf5912df1eb573dff,0x3df0b125f0b1853d,0xf2df0b5b13df1d1f,0x0b273df44fb70df4,0xb253df4c0b1b12df,0x5f0b1453df353df0,0xf50b3ff3dfdd3df8,0x7f5f2df0e3dffd3d,0x150b50b50b373df3,0xc6f2df0b4c0b1915,0x5c12df4ceb473df4,0xba636dc61553df4c,0x151213df0b10b4b0,0xb913dfc53df4c60b,0x3df8f2df132df650,0x73df412df640df0e,0x53df5b7f4ca53df6,0x63df3650b500f0bb,0xf1cf2df6eb50b314,0xb50b151eb07f263d,0x7b216c099b95b910,0x37b5b171df7beb5b,0xebdf2df6c2ca395b,0xdf396c0b5271df6c,0xf2df9dd950b31563,0xb151ebf6f363df1e,0xff2df32c32c10b50,0x32c271dfb03dfa2c,0x673b31863df36a2c,0x5f663df16cd003df,0xf373b7ebdbeb73b4,0xdb622dfde3df543d,0xf37bf17bf1963df3,0xb63dfdbd13df273d,0xdc2dff22df1673df,0xf603df103dfec2df,0xdbd03dfc03df703d,0x573df1013df373df,0x473df35f763dfe6f,0xe4f1e63dfeb2d1df,0x750df3b087f073df,0x3ba3b940db3bac3b,0xb650df0b010b10b9,0x0a031902c01403c0,0xdb015c08db5bdb5c,0xa9191d940db030ac,0x1eb76f0945c00ba0,0x7b17b80db03ccacd,0x98db37bdb020acdb,0x400b3b01b0ba9198,0xc1b41b075b2df3b1,0x471df0106b2df0b2,0x62df1fb77a2df13b,0xf03b0c57dbaa2dfd,0xb1df144b2df18a2d,0x707b2df9a2df724e,0xdf2f3df5c73df701,0x80d73df252754a93,0x32df5242df8d5042,0x760df054302521ba,0x53030405772df0b3,0xf20301b5252ba2df,0xdb7db26bdb26e13d,0x63602652db782df2,0xdf0db3b6a2df0db0,0x142df050401b4882,0x4b0543021bb32df5,0x523105040872df53,0x7acdb07230301b52,0x4010b17a79dc52db,0x100b4010b14b00b0,0xc4b2fb14b304010b,0x1b4b79f213011b22,0xb70c79f213011b2c,0x8b4b2fb26b92df24,0xd3df1733df2b04b0,0xf2b4b2098fb11dfc,0x383df01e8f81733d,0x1df170202b4b84f2,0x7b8b7b8b4040f0c1,0x94f20683df67b8b3,0x50412f21df1068b0,0xc308b38b04b04b14,0x1018b51018b34b00,0xb04b1fb1613b4b12,0x3df73b73b73b751f,0x3b72f712d73b7578,0x1515040406040f07,0xc2f4040f06671df0,0xdf983df13b03f3df,0x03b43bb73df0b670,0x2df670df0c2f3b4a,0xf703b45353b33b00,0x0140f1350510102d,0x40103b03b130b4f5,0x103b103b41310c3b,0x143b043b4b3b13b0,0x06c82c810a163b02,0xdf168a20a42c86c2,0xa4ba209c4b0a0d92,0xf343df1abafbafb0,0x101abf8f390f443d,0xf2ccf428cf1420bb,0x2bb2434fb1dfe83d,0x410b10b2b42024a1,0x9d34031b241df41b,0x2c4303049d313434,0xab06e92df1630304,0x4b04b03f92df1730,0xb11b501813501b15,0x01801b6b01813601,0xb0163b11d6340ab9,0xc3c2c0143c2c5c04,0x6c82df065c02c082,0xf50b5b01d05b01d0,0x1b013b4b0252dd3d,0x1b01b01b0fb11b61,0x1b4011b901b01b40,0xd60df06d60df0740,0x63054b01b07ecf3b,0xf51b033b33b40fcf,0xd21b96f3df1b5f3d,0xdf202df1b3b33b28,0xb01b033b401b0293,0x31df11b7f3df10b1,0xb414b11bb41df161,0xb2a743df3d1df6c4,0x3df302aab0aab6ca,0x25b93df7cf3df289,0x2a53032f93df71b7,0xa90b0df252525a8d,0xb3ba53b52a5a2a1b,0x1a130724ec1ab01a,0x690df2727273d7ec,0x10b721676211b161,0xf9b59bca3dfa9b24,0xf0012df762df843d,0x01802019b39b9b3d,0x862dfa43df10ab06,0xf0314cf03cb3dfab,0xa3dfabbf3dfaaf3d,0x943df933df1ab4bd,0xfab862df4cfb43df,0x0303bb3dfab0ab3d,0x0ab04c43df01ab02,0x401b40415150401b,0xad43df011b636040,0x40501201793df801,0x071b275170a20635,0xf7ea1df060421b28,0x1df050421b027a1d,0x3b0421b08a1df6da,0x8d2a1b5f3df033b3,0x8d1bc32df0b0df52,0x0df123b33b31b2bd,0x12d0b22d2ef3df69,0x1df2d622d23d2d1b,0xb64b13b36a4b629a,0x7b9b59b7b9b99b19,0xb264b061f2993df4,0xdfa585305032616a,0xdf7070454d7b5ed3,0x25250b52a02dffd3,0x04b1053df71fb1ab,392107]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[Jb,Jc,Jf,Ja,0xffccffcc0000ffcc,Je,Jd],[Jb,Jc,Jf,Ja,0xffccffccffcc0000,Je,Jd],[Jb,Jc,Jf,Ja,JH,J0,Je,Jd],[Jb,Jc,Jf,Ja,JH,Qa,Je,Jd],[Jb,Jc,Jf,Ja,JH,Je,KW,Jd],[Jb,Jc,Jf,Ja,JH,Je,JB],[Jb,Jc,Jf,Ja,JH,Je,JC],[Jb,Jc,Jf,Ja,0xffeeccccffeecccc,Je,Jd],[Jb,Jc,Jf,Ja,JO,Je,Jg,JD],[Jb,Jc,Jf,Ja,JO,Je,Jg,JF],[Jb,Jc,Jf,Ja,Qa,Jg,Jd],[Jb,Jc,Jf,Ja,Je,0xffff00ccffffcccc,Jd],[Jb,Jc,Jf,Ja,Je,YZ,KY],[Jb,Jc,Jf,Ja,Je,Y0,Jd],[Jb,Jc,Jf,Ja,Je,J1,Jg],[Jb,Jc,Jf,Ja,Je,J1,JB],[Jb,Jc,Jf,Ja,Je,Q5,Jd],[Jb,Jc,Jf,Ja,Je,Y2,Jd],[Jb,Jc,Jf,Ja,Je,0xffff3333ffff2222,Jd],[Jb,Jc,Jf,Ja,Je,0xffff3333ffff3300,Jd],[Jb,Jc,Jf,Ja,Je,0xffff8888ffffcccc,Jd],[Jb,Jc,Jf,Ja,Je,0xffffaaaa33332222,Jd],[Jb,Jc,Jf,Ja,Je,XF,Jg,Jd],[Jb,Jc,Jf,Ja,Je,0xffffaaaacccc8888,Jd],[Jb,Jc,Jf,Ja,Je,JA,JB],[Jb,Jc,Jf,Ja,Je,JA,JC],[Jb,Jc,Jf,Ja,Je,JA,QF],[Jb,Jc,Jf,Ja,Je,0xffffcc00ffffcccc,Jd],[Jb,Jc,Jf,Ja,Je,0xffffcc88ffffcc88,Jd],[Jb,Jc,Jf,Ja,Je,KC,Jg,JD],[Jb,Jc,Jf,Ja,Je,KC,XM],[Jb,Jc,Jf,Ja,Je,VO,Jg,Jd],[Jb,Jc,Jf,Ja,Je,VO,Jd],[Jb,Jc,Jf,Ja,Je,VP,Jg,Jd],[Jb,Jc,Jf,Ja,Je,VP,Jd],[Jb,Jc,Jf,Ja,Je,Kx,Jg,Jd],[Jb,Jc,Jf,Ja,Je,Kx,Jd],[Jb,Jc,Jf,Ja,Je,0xffffccccccffcccc,Jd],[Jb,Jc,Jf,Ja,Je,0xffffcccceeeecccc,Jd],[Jb,Jc,Jf,Ja,Je,XH,Jg,Jd],[Jb,Jc,Jf,Ja,Je,0xffffccccffcccccc,Jd],[Jb,Jc,Jf,Ja,Je,0xffffccccffff00cc,Jd],[Jb,Jc,Jf,Ja,Je,0xffffccccffff8888,Jd],[Jb,Jc,Jf,Ja,Je,0xffffccccffffcc00,Jd],[Jb,Jc,Jf,Ja,Je,Jg,Y4,Jd],[Jb,Jc,Jf,Ja,Je,Jg,K0],[Jb,Jc,Jf,Ja,Je,Jg,Y9],[Jb,Jc,Jf,Ja,Je,Jg,JB],[Jb,Jc,Jf,Ja,Je,Jg,JC],[Jb,Jc,Jf,Ja,Je,0xffffff0033333300,Jd],[Jb,Jc,Jf,Ja,Je,0xffffff00cccccc00,Jd],[Jb,Jc,Jf,Ja,Je,Jv,JB],[Jb,Jc,Jf,Ja,Je,Jv,JC],[Jb,Jc,Jf,Ja,Je,0xffffffccffffcccc,Jd],[Jb,Jc,Jf,Ja,KY,Jg,Jd],[Jb,Jc,Jf,Ja,KN,Jg,Jd],[Jb,Jc,Jf,Ja,Jg,Q8,Jd],[Jb,Jc,Jf,Jq,Je,KY,Jd],[Jb,Jc,Jf,QD,Je,Jv,Jd],[Jb,Jc,Jf,Ju,Je,Jg,Jd],[Jb,Jc,Jf,Ju,Je,Jd,JW],[Jb,Jc,Jf,Ju,Je,Jd,JF],[Jb,Jc,Jf,Ju,Je,Jd,JG],[Jb,Jc,Jf,JH,Je,XG,Jd],[Jb,Jc,Xn,Ja,Je,Jg,Jd],[Jb,Jc,Xo,Ja,Je,Jg,Jd],[Jb,Jc,YA,Ja,Je,Jg,Jd],[Jb,Jc,Ku,Ja,Vi,Je,Jd],[Jb,Jc,Ku,Ja,Je,J1],[Jb,Jc,Ku,Ja,Je,Jg,Jd],[Jb,Jc,Ku,Ja,Je,JB],[Jb,Jc,Xp,Ja,Je,Jg,Jd],[Jb,Jc,Xq,Ja,Je,Jg,Jd],[Jb,Jc,VG,Ja,Je,Jg,Jd],[Jb,Jc,QZ,Ja,Je,Jg,Jd],[Jb,Jc,Kv,Ja,Vj,Je,Jd],[Jb,Jc,Kv,Ja,Je,Jg,Jd],[Jb,Jc,Kv,Ja,Je,JC],[Jb,Jc,QA,Ja,Je,KZ,Jd],[Jb,Jc,QA,Ja,Je,Jg,Jd],[Jb,Jc,Q0,Ja,Je,Jg,Jd],[Jb,Jc,Vg,Ja,Je,Jg,Jd],[Jb,Jc,Km,Ja,Je,Jg,Jd],[Jb,Jc,Km,Jq,Je,Jd],[Jb,Jc,Km,JH,Je,Jd],[Jb,Jc,Xr,Ja,Je,Jd],[Jb,Jc,0xfc00fcfcfc00fcfc,Ja,Je,Jd],[Jb,Jc,Xs,Ja,Je,Jd],[Jb,Jc,Xt,Ja,Je,Jg,Jd],[Jb,Jc,VH,Jm,Ja,Jg,Jd],[Jb,Jc,Kc,Ja,Ju,Je,Jd],[Jb,Jc,Kc,Ja,Je,Jg,Jd],[Jb,Jc,Kc,Ju,Je,Jd],[Jb,Jc,YE,Ja,Je,Jd],[Jb,Jc,VI,Jm,Ja,Je,Jg,Jd],[Jb,Jc,Vh,Ja,Je,Jd],[Jb,Jc,Xu,Ja,Je,Jd],[Jb,Jc,Xv,Ja,Je,Jg,Jd],[Jb,Jc,Xw,Ja,Je,Jd],[Jb,Jc,Jm,Ja,Xy,Je,Jd],[Jb,Jc,Jm,Ja,K9,Je,Jd],[Jb,Jc,Jm,Ja,Jq,Je,Jg,Jd],[Jb,Jc,Jm,Ja,VK,Je,Jd],[Jb,Jc,Jm,Ja,KV,Je],[Jb,Jc,Jm,Ja,JO,Je,Jg,Jd],[Jb,Jc,Jm,Ja,JO,Je,JF],[Jb,Jc,Jm,Ja,JO,Je,JG],[Jb,Jc,Jm,Ja,J0,Je,Jd],[Jb,Jc,Jm,Ja,Q4,Je,Jd],[Jb,Jc,Jm,Ja,Qa,Je,Jd],[Jb,Jc,Jm,Ja,Je,KW,Jd],[Jb,Jc,Jm,Ja,Je,Qt,Jd],[Jb,Jc,Jm,Ja,Je,Kw],[Jb,Jc,Jm,Ja,Je,J1],[Jb,Jc,Jm,Ja,Je,KN,Jd],[Jb,Jc,Jm,Ja,Je,KZ,Jd],[Jb,Jc,Jm,Ja,Je,Y3,Jd],[Jb,Jc,Jm,Ja,Je,VN,Jd],[Jb,Jc,Jm,Ja,Je,KC,Jg,Jd],[Jb,Jc,Jm,Ja,Je,Q6,Jd],[Jb,Jc,Jm,Ja,Je,Q7,Jd],[Jb,Jc,Jm,Ja,Je,Jg,Jd,JD],[Jb,Jc,Jm,Ja,Je,Jg,Jd,J2],[Jb,Jc,Jm,Ja,Je,K0],[Jb,Jc,Jm,Ja,Je,JB],[Jb,Jc,Jm,Ja,Je,Ko],[Jb,Jc,Jm,Ja,Je,JC],[Jb,Jc,Jm,Ju,Je,Jd],[Jb,Jc,Kn,Ja,Je,Jg,Jd],[Jb,Jc,Kn,Jq,Je,Jd],[Jb,Jc,Kn,Je,Jv,Jd],[Jb,Jc,Xx,Ja,Je,Jd],[Jb,Jc,KK,Ja,Je,Jg,Jd],[Jb,Jc,Ja,0xff33f030ff33f030,Je,Jd],[Jb,Jc,Ja,XB,Je,Jd],[Jb,Jc,Ja,Jq,Je,Jg,Jn,Jd],[Jb,Jc,Ja,Jq,Je,Jg,Jt,Jd],[Jb,Jc,Ja,YO,Je,Jd],[Jb,Jc,Ja,KM,Je,Jd],[Jb,Jc,Ja,KV,Je,Jn],[Jb,Jc,Ja,KB,Je,Jg,Jd],[Jb,Jc,Ja,Vk,Je,Jg,Jd],[Jb,Jc,Ja,JO,Je,Jg,Jt,Jd],[Jb,Jc,Ja,JO,Je,Jn,JF],[Jb,Jc,Ja,Je,KW,Jn,Jd],[Jb,Jc,Ja,Je,KW,0xfffff0f0fffffcfc,Jd],[Jb,Jc,Ja,Je,Qt,Jn,Jd],[Jb,Jc,Ja,Je,Qt,0xfffff0fcfffff0fc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 845) (nx := stop_x_6) (decHints stop_P 1503 [0x42424242424245bf,0xdf70104270270742,0x21b5a07b425122b1,0x90b0df2fb13033b4,0xf28d33b28d21b8da,0x1ba8f12690dfa93d,0x4b2023b1df1612d2,0x031616ab013b1616,0x40530b3403b01b02,0x0b4b17954b32af0b,0x52dfa0fbafb031dc,0xb3531a3204304356,0xb0a79dc230a03439,0xf5750b50b3fb0baf,0x50b50b50b7c3df47,0xb3b0bd2fdf3df30b,0x8c3df402df770df0,0x0bc93df10b40b00b,0x70b7502df50b3d2f,0x034a0b00b30bdca9,0x9dc2304a0b9b0b0a,0x01b401b401ba1b0a,0x051b011b0601b01b,0x752dfa3a6f3df1b4,0xdf7f3df1b972dfa5,0x0b10bea3df1b6ef3,0xd12d11b6602df1b1,0x0b401b03b01b01b2,0x92fb0a9ab1b04010,0xdf0200bab0a939ab,0xa34b214253df0d40,0x059c3dfa16dbf1fb,0x56702df5757c0303,0xa1937c37c5045450,0x977c0304b57ac3df,0xd714041470802df7,0xfa40df13b353df13,0xfa3dfd40df0bdc3d,0x0b453df3b0ba40df,0xf902dfa40df17c3b,0x0a40df0cc3dfbc3d,0x640aeca4b257c804,0xf7c1614104b164b4,0xb24b061ab0a1553d,0x30a939dc4031425a,0x40df0ab2a9ab7ca4,0xf35a307c4653df0d,0x74bfb5ab0a8b753d,0xdcfb3ab034b853df,0xb614b7ca1b32a3b9,0x247c0b11b124b170,0x4242525424242424,0xa2df35852dfa8d35,0x2690df205a21b32c,0x6721b2d212d0b22d,0x4b210a0cf93df22d,0x3fb160ba4a034b63,0x039b03fb9a019310,0xb6ab2b0309b04b9b,0x9a9ab6ab2bab2b2a,0xd3df9d3dfab6ab3b,0x0e3df650b50b40ba,0xb5470b50b512df79,0x074640b43b43b493,0x932ab2bab2b9c509,0x160c7c6c850dfa3b,0xbd53df30c7c6c9bf,0x3dfa99b7c6c54fa3,0xc050f0902a0a3c39,0xd292329020add19d,0x160c25ab0319ab2b,0x1e53df30c203ab03,0x1f53df70c203ab03,0xc3a3df18bfb3ab03,0x6ccd16cd3020601a,0xb21b2613d2624b20,0xab031930f40df404,0x206cab03160c206c,0x06cab031163df30c,0x63dfa10185a3df12,0x0808020aabebaec3,0x3dfb33dfd32df03c,0xb7d3df952dff3f5a,0xf2b82b51515082b4,0xf6a3df520208bd3d,0xa52b52ca5820a52d,0xdf7a3df5082b8020,0xab03193e41df0b52,0x95b6cdd35eb9520a,0xda50df62f4a3df7b,0x0c025b05b070b564,0x5b57b590206ceb16,0x62f7ba50df970b56,0x87b0f0b8a3df5656,0x06c52b5c52df352b,0x1b201b052fb52152,0xdf524f13df22c1b0,0xdf22bea2df22c9a3,0x2dfaa3df0b0405b1,0xcfb03193051df0d5,0xe52dfba3df0b8fb6,0x971df2c19c101802,0x78f2c51546c80208,0x38a71df2c05af2c0,0x3df5a3df563df108,0xda3df31a0df86f7a,0xc3c2c7b137b802c8,0x04b51504022c7b82,0xbfb5791df15f71df,0x3af525891df09420,0x1df2c2b2df20b46c,0x23df2030d6f30299,0x81df2c26b2c29290,0x00b1515402c22c22,0x0381df2c0691df2c,0x322c3c52521b0303,0x982fb0b81df6c91b,0x06c9c10c81df6c93,0x050f0f52df350402,0xb90b6c0b4050f094,0x4b0ab2e81df6c4b0,0xc1b0135409d89f6c,0x2fb850df151b81b6,0xc94031506b50154b,0xf0b0801b32091df6,0xf201aa3dfd50df99,0xa3dfab96f0b1fa3d,0xdf0062df3581401b,0x3032bd291b329681,0x2bd2162df3521b30,0xb21b2cea3df1b24b,0xb5898a81df210b10,0x857b491df5ad3df7,0xfa10180b3df140b4,0x8020aabebaec663d,0x3dfc33df6d3df080,0xc9f03c262df5cf0b,0x087378d3df2b82b8,0x1b3df72087282b42,0x1ab2b3df120521df,0xaabebaec763dfa10,0x80203b3dfa04b3df,0xdf08078427db172b,0xb0806cfdb3df7232,0xdf30a2df863df171,0xb1db3df0bb3df0b3,0x3df30a2df963df1a,0x6f1eb3df0cb3df2b,0xb8420721df172b88,0xb04b6d3df2b4b782,0xf1a63dfd33df2b04,0xf2b4b20a62df821d,0x41dfdd1fb3df8d3d,0x2df07cf17020201f,0x0c203ab03160c4f8,0xc0203ab031c63df3,0x0db435a91dfd8f72,0xdb30c6f3b1b192df,0xdb31bfb2292dfa13,0x2081321b292df213,9235]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[Jb,Jc,Ja,Je,KX,Jd],[Jb,Jc,Ja,Je,J7,Jg,Jd],[Jb,Jc,Ja,Je,J7,Jd,JF],[Jb,Jc,Ja,Je,J7,Jd,JG],[Jb,Jc,Ja,Je,0xffff0f0fffff0a0a,Jd],[Jb,Jc,Ja,Je,J1,Jn],[Jb,Jc,Ja,Je,KN,Jn,Jd],[Jb,Jc,Ja,Je,KZ,Jn,Jd],[Jb,Jc,Ja,Je,KZ,0xfffff4f4fffff4f4,Jd],[Jb,Jc,Ja,Je,VN,Jn,Jd],[Jb,Jc,Ja,Je,KC,Jg,Jn,Jd],[Jb,Jc,Ja,Je,KC,Jg,Jt,Jd],[Jb,Jc,Ja,Je,Q6,Jn,Jd],[Jb,Jc,Ja,Je,Q6,0xfffffcfcfcfcfcfc,Jd],[Jb,Jc,Ja,Je,Q7,Jn,Jd],[Jb,Jc,Ja,Je,Q7,0xfffffcfcfffff0f0,Jd],[Jb,Jc,Ja,Je,Jg,Vl,Jd],[Jb,Jc,Ja,Je,Jg,VQ,Jn,Jd],[Jb,Jc,Ja,Je,Jg,XJ,Jd],[Jb,Jc,Ja,Je,Jg,Jn,Jd,JD],[Jb,Jc,Ja,Je,Jg,Jn,Jd,J2],[Jb,Jc,Ja,Je,Jg,XL,Jt,Jd],[Jb,Jc,Ja,Je,Jg,Y6,Jd],[Jb,Jc,Ja,Je,Jg,Jt,Jd,JD],[Jb,Jc,Ja,Je,Jg,Jt,Jd,J2],[Jb,Jc,Ja,Je,Vm,Jd],[Jb,Jc,Ja,Je,XI,Jd],[Jb,Jc,Ja,Je,XK,Jd],[Jb,Jc,Ja,Je,Jn,K0],[Jb,Jc,Ja,Je,Jn,JB],[Jb,Jc,Ja,Je,Jn,JC],[Jb,Jc,Ja,Je,Jn,Kp],[Jb,Jc,Ja,Je,KO,Jd],[Jb,Jc,Ja,Je,Jt,K1,Jd],[Jb,Jc,Ju,Je,Jn,Jd],[Jb,KS,Jf,Ja,Je,Jg,Jd],[Jb,KJ,Jf,Ja,Je,Jg,Jd],[Jb,Jf,Ja,Q3,Je,Jg,Jd],[Xb,Jc,Jf,Ja,Je,Jg,Jd],[0xcc888888cc888888,Jc,Jf,Ja,Qg,Je,Jd],[Xf,Jc,Jf,Ja,JJ,Je,Jd],[Jh,Jc,Yx,Jr,Jf,Ja,Je,Jd],[Jh,Jc,Jr,Jf,Ja,Jq,Je,Jd],[Jh,Jc,Jr,Jf,Ja,YT,Je,Jd],[Jh,Jc,Jy,Jf,Ja,Jq,Je,Jd],[Jh,Jc,Jy,Jf,Ja,Je,JA,Jd],[Jh,Jc,Jf,Ja,JJ,Je,Jd],[Jh,Jc,Jf,Ja,Jq,Je,JA,Jd],[Jh,Jc,Jf,Ja,Jq,Je,Jd,JD],[Jh,Jr,Jf,Ja,Jg,Jd],[Jc,KT,Jf,Ja,Je,JA,Jd],[Jc,0xeeaa0000eeaa0000,Qf,Jf,Ja,Je,Jd],[Jc,Qf,Jf,Ja,Je,Jg,Jd],[Jc,Qf,Jf,JH,Je,Jd],[Jc,Jr,Jf,Ja,Je,Jg,Jd],[Jc,Jr,Jf,Ja,Je,Jd,JW],[Jc,Jr,Jf,Ja,Je,Jd,JF],[Jc,Jr,Jf,Ja,Je,Jd,JG],[Jc,Jr,Jf,Ju,Je,Jd],[Jc,Jr,Kc,Ja,Je,Jd],[Jc,Jr,Jm,Ja,Je,Jd],[Jc,Jr,Ja,Je,Jn,Jd],[Jc,0xeeeeeeaaeeeeeeaa,Jf,Ja,Je,Jd],[Jc,Jy,Jf,Ja,Je,KZ,Jd],[Jc,Jy,Jf,Ja,Je,JA,Jg,Jd],[Jc,Jf,Ja,Xz,JJ,Je,Jd],[Jc,Jf,Ja,Qg,Je,Jg,Jd],[Jc,Jf,Ja,Qs,Je,Jg,Jd],[Jc,Jf,Ja,JJ,Je,Jg,Jd],[Jc,Jf,Ja,Jq,Je,Jg,Jd,JD],[Jc,Jf,Ja,0xffeeaaaaffeeaaaa,Je,Jd],[Jc,Jf,Qg,Je,Jv,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 845) (nx := stop_x_6) (decHints stop_P 750 [0xe33df2b0303035bf,0x562df362df5d3df3,0x0208f62df34e33df,0xf3d4f21c3df0202b,0x272df31d63df043d,0x41420301ab63fa8b,0x62df324321c24042,0x2df083df24172df6,0x72df43b33b42343b,0x2df073701b42b1b3,0xf7041f7013736b39,0x70404b0ab0a0c750,0xbf1278701b701373,0x3454f57e63df1fb9,0x1b4b061a2df04b70,0x13db0850315042c0,0xb6b07013db06b070,0x8f3272df1f63df34,0xb3163fb27f4f140f,0x50df2a2df3b08fbe,0x3bfc3df1bc3df20d,0xf0d3df140ab3a2df,0xdf70c454f057073d,0x73df09dfbeb31173,0xc3df20499f2a2df2,0xa2df473df3d3df1d,0x3df120496f3b3df3,0xdf201b0701b01b4d,0x22b23bec3dfdb123,0xf3b06b1df24fa2df,0xb08c72df0d5ffc3d,0x3706b02e5f0d3df3,0xb293df36b592df07,0xb792df23b33b232d,0x0c2623d262620c21,0x3d288f1723b1b070,0x32b7d3df030321b2,0x3dff33dfbd3df2b0,0xa73df462df12f314,0x02b020acb72df3eb,0x1573df31039d3202,0x80210101eb34b3df,0xba92df7ad3df7b76,0x61a034b4164b7843,0xb0a161610a034b21,0x10afb034b1e3df74,0x06861040b1f870df,0xdf5057a510404014,0xf0405b5cc4f50b62,0xf5780df504086e3d,0x5c9e3dff32dfb42d,0x2df0408d9f6212df,0x0dfae3dff32df5b4,0x09b0bd9f7712df78,0x3b6f5c515c42df04,0x454d05ee3df4b040,0x0642df542df7057b,0xd50f3dfa432df525,0xdf8ba40f91df77b4,0xf04065ca042dfd42,0xf1f3df113df2e42d,0xdf61d1af7b5c1b2d,0x6e3df6bfff3df203,0x3dfd12df7afae3df,0xb5322df1dbe3df7e,0xfde3dfb02df6bf50,0xd1df65fce3df8e3d,0x53dc0dc050b50b50,0x1940a0406c040151,0xb4909020a410a018,0x05b05c4b63b93942,0x4f3df046c02df6bf,0xdf650b00b40406bf,0xbd02df70b50b5ff3,0x97400b3b4093b570,0x6591df0940409464,0x4b00c409065a2df0,0xf75170806ee3df98,0x16170704040a0ff5,0x3dfa120a018a410a,0x3df1014a410aecfe,0xca10f3df7120a0af,0x0210a09f3df1fb06,0xf041407a0df1f3df,0x2b0406401201bf3d,1178776676]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1151 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[Jw,JS,Jb,Jc,Jf,Ja,Je],[Jw,JX,Jb,Jc,Jf,Ja,Je,Jd],[Jw,Jl,Jb,Jc,Ja,Je,Jd],[Jw,Jj,Jb,Jc,Jf,Ja,Je,Jd],[Jw,JT,Jb,Jc,Jf,Ja,Je],[Jw,Kb,Jb,Jc,Jf,Ja,Je,Jd],[Jw,JE,Jb,Jc,Jf,Ja,Je],[Jw,Jb,Jc,Jy,Jf,Ja,Je,Jd],[Jw,Jb,Jc,Jf,K8,Ja,Je],[Jw,Jb,Jc,Jf,Ja,Jq,Je,Jd],[Jw,Jb,Jc,Jf,Ja,JH,Je,Jd],[Jw,Jb,Jc,Jf,Ja,Je,JA,Jd],[Jw,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Jw,Jb,Jc,Jf,Ja,Je,Jv,Jd],[Jw,Jb,Jc,Jm,Ja,Je,Jd],[Jw,Jb,Jc,Ja,Je,Jn,Jd],[Vn,Jb,Jc,Jm,Ja,Je,Jd],[K2,Ji,Jb,Jc,Jf,Ja,Je,Jd],[K2,Jj,Jb,Jc,Jf,Ja,Je,Jd],[K2,Jb,Jh,Jc,Jf,Ja,Je,Jd],[K2,Jb,JN,Jc,Jf,Ja,Je],[K2,Jb,Jc,Jf,Ja,JO,Je],[K2,Jb,Jc,Jf,Ja,Je,Jg,Jd],[KD,Jb,Jc,Jf,Ja,Je],[Jx,Ji,Jb,Jc,Jf,Ja,Je,Jd],[Jx,JS,Jb,Jc,Jf,Ja,Je],[Jx,Kr,Jb,Jc,Jf,Ja,Je,Jd],[Jx,Jl,Jb,Jc,Ja,Je,Jd],[Jx,JT,Jb,Jc,Jf,Ja,Je],[Jx,Kl,Jb,Jc,Jf,Ja,Je,Jd],[Jx,JE,Jb,Jc,Jf,Ja,Je],[Jx,Jb,Jc,Jy,Jf,Ja,Je,Jd],[Jx,Jb,Jc,Jf,K8,Ja,Je],[Jx,Jb,Jc,Jf,Ja,Jq,Je,Jd],[Jx,Jb,Jc,Jf,Ja,JH,Je,Jd],[Jx,Jb,Jc,Jf,Ja,Je,JA,Jd],[Jx,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Jx,Jb,Jc,Jf,Ja,Je,Jv,Jd],[Jx,Jb,Jc,Jm,Ja,Je,Jd],[Jx,Jb,Jc,Ja,Je,Jn,Jd],[J4,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Vo,Jb,Jc,Ja,Je,Jn,Jd],[KE,Jb,Jc,Jf,Ja,Je],[QG,Jb,Jc,Ja,Je,Jd],[Qv,Jb,Jc,Jf,Ja,Je,Jg,Jd],[VX,Jb,Jc,Jf,Ja,Je,Jg,Jd],[0x0000444400004444,Jb,Jc,Jf,Ja,Je,Jd],[Ji,JR,Jb,Jc,Jf,Ja,Je,Jd],[Ji,JS,Jb,Jc,Jf,Ja,Je,Jd],[Ji,JX,Jb,Jc,Jf,Ja,Je,Jd],[Ji,Kf,Jb,Jc,Jf,Ja,Je,Jd],[Ji,Jl,Jb,Jc,Ja,Je,Jd],[Ji,Kj,Jb,Jc,Jf,Ja,Je,Jd],[Ji,Jj,Jb,Jc,Jf,Ja,Je,Jd],[Ji,Jj,Jb,Jc,Jf,Ja,Jd],[Ji,Jj,Jb,Jf,Ja,Je,Jd],[Ji,JT,Jb,Jc,Jf,Ja,Je,Jd],[Ji,KH,Jb,Jc,Jf,Ja,Je,Jd],[Ji,Kb,Jb,Jc,Jf,Ja,Je,Jd],[Ji,JE,Jb,Jc,Jf,Ja,Je,Jd],[Ji,Jb,Qm,Jc,Jf,Ja,Je,Jd],[Ji,Jb,Jh,Jf,Ja,Je,Jd],[Ji,Jb,Jc,Jy,Jf,Ja,Je,Jd],[Ji,Jb,Jc,Jf,JU,Ja,Je,Jd],[Ji,Jb,Jc,Jf,YF,Ja,Je,Jd],[Ji,Jb,Jc,Jf,K8,Ja,Je,Jd],[Ji,Jb,Jc,Jf,Ja,Vi,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1151) (nx := stop_x_7) (decHints stop_P 1918 [0x1bf22df6bcb235df,0xb052c0fa4f6b6cb0,0x04070f6b01b01b01,0x4080f21f6b3b31f5,0x42b3b49a32df3b40,0x423b1b3b2910f43b,0x2b2824242424246b,0x782dfa82df248202,0xb01b01b01b53f23f,0xf241f84fbba0f201,0xd2dfd13df3b21f90,0xb16f2dfc80df94b8,0x0df23b93b1b03b18,0x1f3b6b3b23b040c8,0x3b41fc80df793b95,0x53df9763df6b93b1,0x971f6b26b213f6b8,0x0ed90f6b901b01b0,0x03b402e73df3b404,0x06b01b01b23b933f,0xdf1b01b3b401b03b,0x40b0f1b6b1b6b583,0x07da0f1b51f00f50,0x034df1b408bf9404,0x03b063f91b0e24df,0x201b01b406b12e2f,0xbd4f43f2515734df,0x1515120f6b201b01,0x28204082030f26b2,0x44dfd44df2744df0,0x94f0504021b01b0b,0x11f03b0426b01b02,0xfa54df9042b9426b,0x21b49c4f0924854d,0x081b426b60f43b24,0xbb64df01b01b6364,0x1bf2f05403b01b01,0x3093df96b0201b40,0x61ab1694df850df9,0x3f874df774df7c63,0x4f900f7c01b01b96,0x1f84f850dffb93bc,0x514040850df2b4f8,0x2b242b246b131f7c,0x4242784df4282632,0x23b21b424261f452,0xf4c4df26b82026b4,0xb0f201b01b091c4d,0x26b82070f74f2929,0xb305df22b266e4df,0xb7d23b1b01b01b01,0xf21bed03f23b81fd,0x1b02026bc40df080,0x90277f0273f91f50,0x471df0b40b00b40b,0x2a40b00b800ba0b3,0x6ec416a5a0ba0b0a,0xc01803b14b9d2df1,0x3df3bec1a10123be,0x7b0b67b40b7b5b19,0xb4d00b80b800b03b,0x93fa0b20b03b7b40,0xf0204cb43b4d7b0b,0x404cb4010b10b4a1,0x93df7c403ba3b83f,0x101ab417c410a132,0xc0afb1410a193f3b,0xb1f87f05f15f8cb7,0xb379f1af0bd1fc1f,0x0b5a9b689fb80df0,0x0b040b80df20b1b0,0x0b6d0f0b6b0b20b6,0x6b6566c6e1fb80df,0x5f6bd12dfcb032df,0x055f6b303032e7fb,0x32df0b46a7f6b604,0x41b0b24242b0b466,0x420b00b46b426c5f,0x72df282022b28242,0x1b38f02f20b72dfe,0xc65f21c1b01b01b0,0xcba7fb7f2e1f75f1,0xbf6bcb9cb863df6b,0x01b00bd3f6b26b2f,0xf0b04095f6b01b07,0xb4040f1fb7f6b7c7,0xb01b400b02a73df0,0x6b01b6801df01b20,0x3df1b00b400b1b0b,0x7f1b6b1b6b1bfb48,0x65f1bd0fa3f7040d,0x01b91981b4040a5f,0xb01b01b4b24df01b,0x01b406b0225f0601,0xb3f01b01b02f3df2,0xa72c3f6b20a70cf2,0xf3df2820f7f26b27,0x4df02820403f3dfd,0x00b04021b01b0264,0xf060426b01b0285f,0x2b242b2912426b45,0x0b24242654df4282,0x426b97f462421b42,0xdf6404f3dfef3df6,0xb608f40601b06b40,0x6b3201b401bdbf00,0xdf9bf69163393df6,0x4df574df61ab1794,0xf7c01b01b608f367,0x7f7c60b69bf28fa3,0x9bf48f24675f9bfc,0xb37c60ba4040618f,0x42b5f3dfff3df646,0xebf40b618f242460,0x82026b42621b4242,0x205b4df22b295bf2,0x7f22c1b01b01b00b,0xf95f22c28f0b21bd,0xdf204df282055f35,0x5f2601b01b26b6f3,0xc261bf1f8f0df26a,0xf54f7c9193493df7,0xf1b1fb361ab1894d,0xdf711df7ce3f911d,0xb811df3b0b54fb11,0xfc11df58f54f13b0,0x11df2cf254f2d11d,0x0311dffb17c30b14,0x21df3b0e40df0202,0x8cb021b04cf23cf0,0x8ff3f521df5cf6cf,0x808304df2b721df7,0xf98f12f080808080,0xdf4b0202b0288fe5,0x14c84dfd5faebd05,0xc1034bf5f34bfb7c,0xc015df320a8fa019,0xfb2d84df3e05df1f,0xb10afb034bc8f74b,0x9fc03c2b90311dff,0x9b8305409496b9cb,0x0323038383036303,0xa3c399a1dfa71df3,0xb30a1d8fa350be5f,0x303cba430530329c,0xfa53535dc5a9c9f5,0xdf2a9b2ba69b542d,0xa3c99fa6a9b4a932,0x2325004fa6a6c0b5,0x59b0525ab59b059b,0xe8f9b75639b3c96f,0xccf39b8151df3035,0xf09fbb9b03039b2b,0xadf41df30a9b0382,0x2df2e41dfb41df03,0xb82df0ecffcf2339,0x3cbb06f3c71df9b3,0xcf9b39be5fb91df3,0xba541df19f39bbbd,0xf8ff41df309fbba9,0x41dfbb341df241df,0xa16f9ba9ba441dfd,0xa98909803c2dfe1f,0x3ca9b671dfa092a8,0x9a9a6c39f50b06fa,0xd94bad2df9c63df6,0x2df3b918b17f2df0,0x3771df6de2df790f,0x1df0b6a9b6a6f0d6,0x4b926f3b71df56e8,0x46f966f0d96b51df,0x6f8f0d73b7e0f39a,0x0b6c51df10df51df,0x0f4be63df5d2df95,0x4f549f0b159f0d9e,0xdf0d950b5122f4b1,0x3df271df650b1241,0x3b36e0fa0d32f307,0x3a36f3656f7461df,0x3ba0d6341df0d73b,0x4049091b0473df57,0x0b9b5350b309cb91,0x071df441df570b35,0x9b0a7ba9b0a9b00b,0x0ba9a9b59b0a2a0a,0xcfc3a3ca1a9b6c9b,0x73df1b30403c0363,0x63c491df3635303d,0xb5033c6dc30b539b,0xc50403c053c05951,0x5635a9b50b051b5f,0x9d0f76f541df5753,0xf593df30403c099b,0x9b393ea1df50693d,0xb91b0df3dc950b3a,0xb0df650b3a34f39e,0xc9893c70ba5609f1,0x134df1b91403c095,0x9e9f3cfa1df53c09,0x5636a9ba3cd9f26f,0xa680886fdcf3c50b,0x1df60a2634dfa8a0,0xfa6c63c631b1df28,0xa3ca91dfa165881d,0xb99b9c9099b0a50b,0x1dfa381df3092a99,0x80a50bccfa3ca9f7,0xa459834df5034505,0x532b1df481df50a2,0xa0b9ba5759b6f53c,0xdfa0a9994df9b99b,0xa3ca99b4a34df934,1353732575]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Ji,Jb,Jc,Jf,Ja,Jq,Je,Jd],[Ji,Jb,Jc,Jf,Ja,JH,Je,Jd],[Ji,Jb,Jc,Jf,Ja,JO,Je,Jd],[Ji,Jb,Jc,Jf,Ja,Je,J1],[Ji,Jb,Jc,Jf,Ja,Je,J1,Jd],[Ji,Jb,Jc,Jf,Ja,Je,JA,Jd],[Ji,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Ji,Jb,Jc,Jf,Ja,Je,Jv,Jd],[Ji,Jb,Jc,Jf,Ja,Je,Jd,JB],[Ji,Jb,Jc,Jf,Ja,Je,Jd,JD],[Ji,Jb,Jc,Jf,Ja,Je,Jd,JF],[Ji,Jb,Jc,Jf,Ja,Je,Jd,J2],[Ji,Jb,Jc,Jf,Ja,Je,Jd,JG],[Ji,Jb,Jc,Jf,Ja,Je,JB],[Ji,Jb,Jc,Jf,Ja,Jg,Jd],[Ji,Jb,Jc,Ku,Ja,Je,Jd],[Ji,Jb,Jc,Jm,Ja,Je,Jd],[Ji,Jb,Jc,Ja,Je,Jn,Jd],[KF,Jb,Jc,Jf,Ja,Je,Jd],[JP,Jb,Jc,Jy,Jf,Ja,Je,Jd],[JP,Jb,Jc,Jf,Ja,Je,Jd],[Jo,Jb,Jc,Jm,Ja,Je,Jd],[Jo,Jb,Jc,Ja,Je,Jd],[JR,JX,Jb,Jc,Jf,Je,Jd],[JR,Jj,Jb,Jc,Jf,Ja,Je,Jd],[JR,Jb,Jh,Jc,Jf,Ja,Je,Jd],[JR,Jb,Jc,Jf,Ja,Je,Jg,Jd],[JR,Jb,Jc,Jf,Jq,Je,Jd],[JR,Jb,Jc,Jf,JH,Je,Jd],[JK,Jb,Jc,Jf,Ja,Je,Jd],[Kd,Jb,Jc,Jf,Ja,Je,Jd],[JS,Jl,Jb,Jc,Ja,Je,Jd],[JS,Jj,Jb,Jc,Jf,Ja,Je,Jd],[JS,Jb,Jh,Jc,Jf,Ja,Je,Jd],[JS,Jb,Jc,Jf,Ja,Je,Jg,Jd],[JS,Jb,Jc,Jm,Ja,Je,Jd],[JS,Jb,Jc,Ja,Je,Jn,Jd],[Ki,Jb,Jc,Jf,Ja,Je,Jd],[Ke,Jb,Jc,Jf,Ja,Je,Jd],[0x0000ffff0000ff00,Jb,Jc,Jf,Ja,Je,Jd],[Kr,Kj,Jb,Jc,Jf,Je,Jd],[Kr,Jj,Jb,Jc,Jf,Ja,Je,Jd],[Kr,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Kr,Jb,Jc,Jf,Ja,Je,Jd,JF],[Kr,Jb,Jc,Jf,Ja,Je,Jd,JG],[Kr,Jb,Jc,Jm,Ja,Je,Jd],[Kr,Jb,Jc,Ja,Je,Jn,Jd],[XT,Jb,Jc,Jf,Ja,Je,Jd],[VZ,Jb,Jc,Jf,Ja,Je,Jd],[JX,Jb,Jc,Jf,Ja,Je,Jg,Jd],[JX,Jb,Jc,Jf,Ja,Je,Jd,JF],[JX,Jb,Jc,Jf,Ja,Je,Jd,JG],[JX,Jb,Jc,Jm,Ja,Je,Jd],[JX,Jb,Jc,Ja,Je,Jn,Jd],[XW,Jb,Jc,Jf,Ja,Je,Jd],[K3,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Kf,Jj,Jb,Jc,Jf,Ja,Je,Jd],[Kf,Jb,Jh,Jc,Jf,Ja,Je,Jd],[Kf,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Kf,Jb,Jc,Jm,Ja,Je,Jd],[Kf,Jb,Jc,Ja,Je,Jn,Jd],[QJ,Jb,Jc,Ja,Je,Jd],[Jl,Jj,Jb,Jc,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1151) (nx := stop_x_7) (decHints stop_P 1892 [0x4f9b0ea1df8235df,0xf71df9b0091df5b3,0x44df181df9b99b30,0x4df2681df0ab42f1,0xa3cfa1df0581dfe4,0x539f691df9b3b1df,0x22f42f34f851df9b,0x251df9b6d9b3c36f,0x9b081df69b3891df,0x99b2b99b0b56acf3,0x4df291154df9b99b,0xa1df46f9a99b49b5,0xf991df29f9b3c9bd,0x0b9b981df59b36d8,0xf504045051b05b1f,0xc81df305cb56674d,0x6f565a81df190df5,0xba6a9b563cf91df1,0x4df50f9d2f909530,0x64df464df90949a9,0x950b3a581df39cb5,0xbac91dfecf50f56f,0x4050f09d2f050b50,0xb39564df5925fb50,0xbd91dffcf5750b50,0x363c0a0b50b50b50,0x64df1b33c038a3c0,0x5b51dfa3a3e9f03e,0x0b5961df861dfa93,0x4df7caebb94df363,0x0f69dc464dffb358,0xb5a3c52f3ddb9fae,0x032b39b2b3630b50,0xb343984df232b39b,0xdf69fa935c51dfa9,0x451dfa3c8a1dff61,0x3df5f3f0b3d81df5,0x52934df5bd291b59,0x0b50b30564df597c,0x0b0a1dfb41df53b5,0xc00b3c30b50b50b5,0x0b00b20b7c0b0403,0x1df664df0b0300b9,0x19f3c0b3b0b53c3b,0xf9b0ba551df0ba9f,0xb3b81df0b60ba81d,0x91401b9291b0bcf0,0x50bd9f764df56b92,0x1dfd41df53bda1df,0x00b9b50b50b50b2a,0x9b0300b20bab0b9b,0x1df9b0b3b0b9b00b,0xb650b651df9b3c3a,0x56b32a1b0b20b3a0,0x90b30bdc6b325230,0x93df9635a171df0b,0x34df9c94dfbd91b6,0x96b564df584df92a,0x61df950b3a681df3,0x0ba4a1dfe41dfbd4,0x142f39eb9eb950b5,0xff41dfdde0f950b3,0x3c90910b50b17a1d,0xb94df90994df93c9,0xf39a94df09c94df2,0xdfa32f950b3a091d,0x50ba56d52fccfe71,0x9098982f98909a0b,0x7c4df092d4df29ad,0x93c50b36c691df39,0x52f06f591df6c66f,0x303830b50b6c536d,0xb9f30a838a0363c0,0xdf036d2b52f33cad,0x23705df24a1df0a1,0xfe4df0c91dfd91df,0x33ca891df3db86f3,0x991dfdb76fa9f33c,0xdfdbf51df6b9f36a,0x61dfa61df52f3971,0x2a1dfdb24fc61dfb,0xdf04f8a1dfa071df,0x3ce8f3a1dfe5f791,0x60df3cfe91df3636,0x90406b2b9d60df0d,0x60d60df056b969eb,0x496b1df6b6d60df0,0x0400af5b1df6b969,0xf5c903cf9f83f6b6,0x03c234df6c1df0d6,0x64af3c4d6f01403c,0xbac1df8c1df0403c,0xe6f3c6b7c1df023c,0xf3af5af4afa406af,0x2af3ce2f9c1df0c6,0x25f34040ec1df7af,0x09af2b956d3c03c0,0xf27f03d4df7e1df2,0xd1df2b3c03036c4d,0xd1dfaaf352b3c03d,0x77f17f9af2b507f7,0xd731df0e1df3c020,0x7cf9e1df2b1e1df6,0xbbf2bf2f1df2d1df,0xe1df3cde1dfee1df,0xf3c2bae1dfcd1df3,0xd1df3f1dfed1dfda,0xaf1e1dff6fbaf2bf,0xdfad1df62f6d3bfe,0x2bbd1df74f0bf2e1,0x8af5f1df5d1dffaf,0xf63d1df35f1bfcaf,0x82002df8062b642d,0xf273df176020682b,0xb1688f1ac14bbd2d,0xf012606ec0630173,0xb793df7b6ec13144,0x5a3df7b504df67b5,0x350b5612f7beb7b5,0xb35b7b37f0863060,0xbf4d7b0267b864d7,0x5df1364d7b72f614,0xab098faeb4e3dfd0,0x72f61dcfb7c18101,0x4df0203810a81031,0x1df80808082b3c70,0x2b4068044f337fbf,0x8f14bf9c2b8082b9,0x380208682b9c020d,0xfb8f3804df802df9,0xf082bf21df89702d,0xdfd02df80232902d,0x602df502df47fb02,0xfa02df0402dfacf3,0x38045f30c02df811,0x6112df032b212df9,0x232312df482b8cf8,0x2df3112df612df84,0x2df4012dff02df51,0x7fdc4712df860f41,0x4042572df082df09,0x21f0812df3912df0,0x173b73b673df7a7f,0x60404606303b8b79,0xf73b757a12df06cb,0xbf04df55b53b812d,0x970df0fd530503b5,0x2df7562605454605,0x05df13912df73bc1,0xb3fb7c0a1e3df93e,0x1ffb6c12df35a36c,0x14df0cb3fbafb033,0xf0a12df350402090,0xf114df55f3d1df70,0xfb12df0636020e3d,0x14df3b93fd066b80,0x1dfb50df93b9cf32,0xd122dfcb24042b13,0x222dfb50df422dff,0x3bbcf3f12df3b040,0x12dfb50df022dfcb,0x2dfcb3b040322dfe,0x36b5931b03031b12,0xcb2434a2460df650,0x2df35822df3b22df,0x60dfcb3b1b31b292,0xf352a22df5d22df4,0x2dfcb622df3bc22d,0x22df522df460df72,0x9314df0b22dfcbae,0x80803b33b8082b08,0xbbb2df808773df2b,0xb873df102082b982,0x3b7918bac8f2df18,0x432df2198b2b18b7,0xf1ab8b19232df141,0x9c34df13abebd94d,0xb2b1ab19191ab17c,0x240214141b92425a,0x341b0b2451524191,0x0b00b4044df0b246,0xdf5c4df89c820242,0x42232df92b8029b4,0x8e4df808020f6f2b,0xb8020bd4df2b82b6,0x20332df2b1db1db2,0xf60df0f60df02084,0xf096b6164df99c2b,0x99c2b0f60df0f60d,0xb09b6b9c2b0532df,0x9b902069eb99c2b9,0x09c2b920690909b0,0xdfaebe94dfa1ab02,0x8ba6a6caba7c6634,0xb3b2914206aab2ba,0x424b34df3b263b41,0x1b620b4a43b24202,0xf87a272727a24026,0x8ca4df2b82b9514d,0xf2b4202c6c2c8020,0x714df80202b85d1d,0xb04f680209c2a3df,0x87242b6420832df2,0xc2b9814df6e60df0,0x60e60df0e60df6b9,0xc2b6bb32df69c2b0,0xb0aebf94df1ab6b9,0xa8bc32dfa1ab17ca,0xf14a8fa41abd32df,0x7918b68b278b411d,0x7ab78b73bac9f2df,0xb757f32df07278b0,0x3df565b255b3b178,0x5b055b05070beb3b,0x55b75b142df75705,0x3abeb0a4dfab91ab,0xab12534dfab21ab6,0xab75142df75242df,0x5fbab0442df342df,0x202ba4df02b90202,0x8af0f32df242df58,0x79d4df02b6026202,0x08042df0e8f342df,0x08080808ae4df2b8,0xf06f942df842df08,0xf81ec0202b02742d,0x0c8bf42df2b16d2d,0xf8b1ac742df5e2df,0x8b18b18b88f1c03d,0xcadc52df18b0100c,0x182f352df1cec8be,0x92df2b52df852df0,0xdf0552df652df214,0x8b1c752df8b0cf72,0x2df1c1252df952df,0x241dff8fc52df135,0x18b41f452df341df,0xfa52df1c8b18b18b,33069]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Jl,JT,Jb,Jc,Ja,Je,Jd],[Jl,Kl,Jb,Jc,Ja,Je,Jd],[Jl,Kb,Jb,Jc,Ja,Je,Jd],[Jl,JE,Jb,Jc,Ja,Je,Jd],[Jl,Jb,Jh,Jc,Ja,Je,Jd],[Jl,Jb,JN,Jc,Ja,Je,Jd],[Jl,Jb,Jc,Jy,Ja,Je,Jd],[Jl,Jb,Jc,Ja,JO,Je,Jd],[Jl,Jb,Jc,Ja,Je,JA,Jd],[Jl,Jb,Jc,Ja,Je,Jg,Jd],[Jl,Jb,Jc,Ja,Je,Jd,JD],[Jl,Jb,Jc,Ja,Je,Jd,JF],[Jl,Jb,Jc,Ja,Je,Jd,JG],[Qb,Jb,Jc,Ja,Je,Jd],[QK,Jb,Jc,Ja,Je,Jd],[QL,Jb,Jc,Ja,Je,Jd],[K5,Jb,Jc,Ja,Je,Jd],[QN,Jb,Jc,Ja,Je,Jd],[0x1111000011110000,Jb,Jc,Jf,Ja,Je,Jd],[J5,Jh,Jc,Jf,Ja,Je,Jd],[Kj,Jj,Jb,Jc,Jf,Ja,Je,Jd],[Kj,Jb,Jh,Jc,Jf,Ja,Je,Jd],[Kj,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Kj,Jb,Jc,Jf,Jq,Je,Jd],[Kj,Jb,Jc,Jf,Je,Jv,Jd],[JL,Jb,Jh,Jc,Jf,Ja,Je,Jd],[JL,Jb,Jh,Jc,Jf,Je,Jd],[JL,Jb,Jc,Jf,Je,Jd],[JM,Jb,Jc,Jf,Ja,Je,Jd],[Jj,JT,Jb,Jc,Jf,Ja,Je,Jd],[Jj,Kl,Jb,Jc,Jf,Ja,Je,Jd],[Jj,KH,Jb,Jc,Jf,Ja,Je,Jd],[Jj,JE,Jb,Jc,Jf,Ja,Je,Jd],[Jj,Jb,Qn,Jc,Jf,Ja,Je,Jd],[Jj,Jb,Vz,Jc,Jf,Ja,Je,Jd],[Jj,Jb,Yj,Jc,Jf,Ja,Je,Jd],[Jj,Jb,Jh,Jc,Jf,Ja,Jd],[Jj,Jb,JN,Jc,Jf,Ja,Je,Jd],[Jj,Jb,Jc,JZ,Jf,Ja,Je],[Jj,Jb,Jc,JZ,Jf,Ja,Je,Jd],[Jj,Jb,Jc,Jy,Jf,Ja,Je,Jd],[Jj,Jb,Jc,Jf,K8,Ja,Je,Jd],[Jj,Jb,Jc,Jf,Ja,Vj,Je,Jd],[Jj,Jb,Jc,Jf,Ja,Jq,Je,Jd],[Jj,Jb,Jc,Jf,Ja,JH,Je,Jd],[Jj,Jb,Jc,Jf,Ja,Je,JA,Jd],[Jj,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Jj,Jb,Jc,Jf,Ja,Je,Jv,Jd],[Jj,Jb,Jc,Jf,Ja,Je,Jd,JC],[Jj,Jb,Jc,Jf,Ja,Je,Jd,JD],[Jj,Jb,Jc,Jf,Ja,Je,Jd,JF],[Jj,Jb,Jc,Jf,Ja,Je,Jd,J2],[Jj,Jb,Jc,Jf,Ja,Je,Jd,JG],[Jj,Jb,Jc,Jf,Ja,Je,JC],[Jj,Jb,Jc,Kv,Ja,Je,Jd],[Jj,Jb,Jc,Jm,Ja,Je,Jd],[Jj,Jb,Jc,Ja,Je,Jn,Jd],[Jj,Jb,Jf,Ja,Je,Jg,Jd],[KG,Jb,Jc,Jf,Ja,Je,Jd],[JQ,Jb,Jc,Jf,Ja,Je,JA,Jd],[JQ,Jb,Jc,Jf,Ja,Je,Jd],[Jp,Jb,Jc,Ja,Je,Jn,Jd],[Jp,Jb,Jc,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1151) (nx := stop_x_7) (decHints stop_P 1932 [0xf0860df0404235df,0xf1f52df672dfc82d,0x42b08b7f90f0441d,0x862dfd82df05b040,0x042b0800cbb0cbb8,0xc808662df182df04,0x2df282df04041c31,0x62df762dfe82df56,0x252df541df462df3,0xa3df5b7b5b65fa0f,0xb7b5b2bb42df7b86,0xbbb842df7b7a3df5,0xb12f7bdb3df5b7be,0xf0962df5b7b5b7b5,0x052df5b692df592d,0xf5bbba62df5b0bb8,0x2dfd62df5b1cb62d,0x2df5b7b6d09fbb36,0x1c2b152df7b5b827,0x2e62df0bbac352df,0xf7b5b7b0262df2bb,0xdf372df172dfc62d,0xb352df1c09fbb472,0xb5b7bf52dff62dfb,0x2df1c5b7b5b7b5b7,0x04042b080912df07,0xd52df192df0c40df,0x2df4452df872dfbb,0xf1bc08040a72df97,0x2af382df4dcfa62d,0xb1df092df042b080,0x82df016f482df1c5,0x2df08040682df425,0xdf772df0752df3b6,0x42df914df0c08e52,0xf81098fbe4df3eb9,0x1ab1abd5f2b1af4d,0xf303ab0183ab0cab,0xfc62df1462df292d,0xf3472df372df172d,0x52dfacc52df1f41d,0x1ab0a84f0c872dfc,0x41df6d3ab1ab1ab0,0x0f82df75f3482dff,0xdf082b0404158f21,0x952df19f292dfd62,0x2df20062dfc72df2,0xe4dfa14dfe12df88,0xf1428201b01b00cc,0x4972df2d41dff62d,0x522df982df582df2,0x230303de4dfb14df,0x2a52df3072df2428,0xf162dfd72dfa72df,0x2df82b82b820682d,0x92df251dfa92df99,0xf82b89c842084208,0x92df29ff92dfe92d,0xf89c82b84208420d,0xdf451df2a2df1a2d,0x14df2b42084200a2,0xdf2bbc2bbcee4dfc,0x2df551df8a2df5a2,0x2dfcb2b6a2dfcb4a,0xdfaa2df82b82b87a,0x8cb9a2df651dfba2,0xb6cb608c2b6fc0cb,0x5ca2f5c4064068c6,0x0b2df6864b2df5c9,0xdf62b2df91b1b2df,0xb5656052df5c93b2,0xdf1ac4b6ec81ec70,0xb161f2dfce2df742,0x1219ec84bec04b73,0xf7b7b2dfec1a14b0,0x5b154df97b5ba93d,0xda3df842df7beb7b,0xdf5b0898090850b7,0x2017b894d097b8b2,0x4d7b1ab2dfa95b90,0xf942dfaeb4b9b2df,0x8101ab0414dfc84d,0xecab2dfa14bfb7c1,0xdf080209810a810a,0xb8b2df0980808f84,0xb62b847f09c039f4,0x2dfa9b2df82b8082,0xb8a2082b0208987b,0xdf7babf95bb93df7,0xf65b060650b56b42,0x097bdb2df92f0b2d,0x690260c2df5b6abf,0x6152df4dabfeb2df,0xf692fcb2df7b50b5,0x56a42dfabf980c2d,0xf992f2c2df60650b,0xf2b970b56abf1b2d,0x769fb2df690626ab,0x2b092f06092f092b,0x9c2b02061c2df99c,0xdf6182bc42df8020,0xc2dfb8f1364dfcc2,0x2df80212dc2df06b,0xc2df9c2dffc2df1d,0x4f108c2df851df1a,0xdf0bf1df0d2df809,0xb0126cb10685fec2,0xdf714b01cb714104,0xc4b713b174b762f2,0xdf0b4b90408c04bf,0x1accf2df4b04b973,0xc4b94b3b794b618b,0xec8b018bec8b04b0,0x3b718b18b01215b1,0x671b7018b18ca18b,0xb70408c07fc78c07,0x74b718b79173b071,0x6252df51f757d2df,0xe93df60408c04b8b,0x4b6213df4b0f93df,0x0c4b64b73b78c18b,0x219ec0c34df18016,0x14b313df6e2df101,0xe2df1acef2df198c,0x018b01ec19173b7e,0xdf17e2df4b0126ec,0x73b16f42df1accd2,0xd2df4b6eb686ec61,0x52df790df970b51f,0x79874df71b070b13,0x2df4b07cb7040470,0x3b70e2dff80df78e,0x979718b1ac103df7,0xf6c2f60671452df7,0xf40f6cba04df904d,0x4b73b4b60646b04d,0xdf40f73b7612e2df,0x0f3b73b714f613e2,0x27fb6c2f06552df4,0x6a04df7604040f06,0x54e2df73b73b73b7,0x73b652df718b73b7,0x918c018c01618c01,0x3df14b01334df1b1,0xc6f3af1626f18c41,0xdf1ec018014b13b7,0x9e2df10127ec6d34,0x7ec1a18c14b513df,0xa4df18b78b64f2df,0xf34dfe34df6ec641,0x6792df8bac1618b4,0x3df8b0213df8b3b1,0xd2df8b0bf2dfabe0,0x3dfed2df8b68b10c,0x2ae2df05bfd2df4a,0xdf8b102e2dff44df,0x94b203df713df613,0xf8c2df8b1dd2df8b,0xc36f22fe03dffd2d,0x03df892df8bac8b8,0xb3b7402df8b644fb,0xb18bec2b4b8b2b18,0xdf18b41c54df2192,0x8bd92df1ac46ff03,0xdf7012dff02df161,0x06368c1c1f3b1be2,0xf64df1b65c60408c,0xf6613df8c413df06,0xc919b51df68c303d,0xf8b18b18c6752df8,0x2a4df4b73b763f2d,0xffb1684df7c191eb,0x161cd013df4b904d,0xcd03df4b13b7e0f3,0x68b2b638b13b791a,0x84df26504df8b68b,0x67b2df403df8b46a,0xac8b68b18b9c51df,0x5f2df18b60a2df8b,0x78f3b8bfe2df78b6,0x63d267c61be93df7,0xb70a04df762e34df,0x73b70b503df73b73,0x8c73b73b852df73b,0xb23b0408c03b7c3b,0x04df3b0103b63b03,0x8c603df78c713dfe,0xdf3b90e2df3b0b3b,0x2df8c4d2df3b11e2,0x3b14a2df3b8c3b95,0x123b11b3b24b3b8b,0x13b4b6b12621066b,0xb622df3b63b13b17,0x03b23b8b03b7c3b8,0x3b703df8b03b8b01,0xac8b3b8b13b93b0b,0x26303b8b79a2df8b,0x04df76b6260401b6,0x0b803df73b3f2dff,0xf2dfa52df73b73b7,0x4df61bf93df673b5,0x2f34df63a4df3d68,0x1ae2df4b6ba04df6,0x9f61903df3d73b76,0x3d6b52df3d0c3b74,0x2a4df68c60673b16,0x3a4df2601a4df6ac,0x61bf2df4bb04df06,0x9f61acd03df173b7,0xcf42dfaf2df13b75,0x8c0104b8c73b167a,0xd03df1acad013df1,0xf01901818101ac2b,0x14d4df2903df503d,0x04df03e2df4e2df2,0x4b1203df4b8c18cc,0xdf603df8c2c303df,0x19232dff03df17d2,0xf2df19166f9013df,0xdf1ff2df2c742dfd,0xdf62f07f7d1dfd03,0x403df73f003dfad1,0xf2cf32df703df12c,0xad68606a12df803d,0x6805df2682f60686,0xc61b03df0cd04df0,0x03df1f51df6173b0,0xfa03df160c3b7acd,0xf36cdeb67ac73b88,0xc52dfcd73b31e03d,0xe0f673ba113dfcd6,0x96eb6760df0873b7,0x0df096b60406b2b6,0x3df913df6b607076,0xfa13df6b696040b1,0x6a1f6b6406b6d52d,0x3df0323df5c608c0,0xf3408c08c074df52,0x408c08c04b40323d,0xf623df06223df8c0,0x6b423df021cb823d,0x23df923dfd23df8c,0xfb23df1223df040c,0xc0f2f10961df861d,0xf4040a23dfe52df8,0xac2b8c08cdbf723d,0x343df20633df2b67,0x404df933df0905df,0x33df2b8c08c0700c,0xfa61dfb43df17102,0xb0c202b633dfc61d,0x8c4cf2b243df7ac2,0x33df2bda2df433df,0x3df533dfac132dfc,0xf64fa43df543dfe2,0xb33df8c833dfa33d,0xdf8c2bd33df033df,0x3df643df133df043,0xdf332dfe33df2b33,0x1dfd43df143df533,0x43df733dfac24fb6,0x443df2bf23df03f7,0xf042df843df832df,0xdf8f0df943dff33d,2834]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Kg,Jb,Jc,Jf,Ja,Je,Jd],[JT,Jb,Jh,Jc,Jf,Ja,Je,Jd],[JT,Jb,Jc,Jf,Ja,Je,Jg,Jd],[JT,Jb,Jc,Jm,Ja,Je,Jd],[JT,Jb,Jc,Ja,Je,Jn,Jd],[Kk,Jb,Jc,Jf,Ja,Je,Jd],[0x3333333333003300,Jb,Jc,Jf,Ja,Je,Jd],[Kh,Jb,Jc,Jf,Ja,Je,Jd],[Qd,Jb,Jh,Jc,Jf,Ja,Je,Jd],[0x33ff000033ff0000,Jb,Jc,Jf,Ja,Je,Jd],[0x4444000044440000,Jb,Jc,Jf,Ja,Je,Jd],[Kl,Jb,QS,Jc,Jf,Ja,Je,Jd],[Kl,Jb,Jc,Jf,Ja,Je,KZ,Jd],[Kl,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Kl,Jb,Jc,Jf,Ja,Je,Jd,JF],[Kl,Jb,Jc,Jf,Ja,Je,Jd,JG],[Kl,Jb,Jc,QA,Ja,Je,Jd],[Kl,Jb,Jc,Jm,Ja,Je,Jd],[Kl,Jb,Jc,Ja,Je,Jn,Jd],[Kl,Jc,Jy,Jf,Ja,Je,Jd],[V6,Jb,Jc,Jm,Ja,Je,Jd],[KH,Jb,Jh,Jc,Jf,Ja,Je,Jd],[KH,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Kb,QP,Jb,Jc,Jf,Ja,Je,Jd],[Kb,Jb,Jc,KT,Jf,Ja,Je,Jd],[Kb,Jb,Jc,Jf,Ja,Je,Jg,Jd],[Kb,Jb,Jc,Jf,Ja,Je,Jd,JF],[Kb,Jb,Jc,Jf,Ja,Je,Jd,JG],[Kb,Jb,Jc,Q0,Ja,Je,Jd],[Kb,Jb,Jc,Jm,Ja,Je,Jd],[Kb,Jb,Jc,Ja,Je,Jn,Jd],[Kb,Jc,Jf,Ja,Je,JA,Jd],[KP,Jb,Jc,Jf,Ja,Je,Jg,Jd],[KP,Jb,Jc,Jf,Ja,Je,Jd],[X9,Jb,Jc,Ja,Je,Jn,Jd],[JE,Jb,Jh,Jc,Jf,Ja,Je,Jd],[JE,Jb,Jc,Jf,Ja,Je,Jg,Jd],[JE,Jb,Jc,Jm,Ja,Je,Jd],[JE,Jb,Jc,Ja,Je,Jn,Jd],[0x5555555544444444,Jb,Jc,Jf,Ja,Je,Jd],[0x5555555555550000,Jb,Jc,Jf,Ja,Je,Jd],[V7,Jb,Jc,Jf,Ja,Je,Jd],[QP,Jb,Jc,Jf,Ja,Je,Jd],[V8,Jb,Jc,Jf,Ja,Je,Jd],[Jb,V9,Jc,Jf,Ja,Je,Jd],[Jb,QQ,Jc,Jf,Ja,Je,Jd],[Jb,Xa,Jc,Jf,Ja,Je,Jd],[Jb,Qm,Jc,Jf,Ja,Je,Jd],[Jb,QR,Jc,Jf,Ja,Je,Jd],[Jb,Vw,Jc,Jf,Ja,Je,Jd],[Jb,Xd,Jc,Jf,Ja,Je,Jd],[Jb,QS,Jc,Jf,Ja,Je,Jd],[Jb,Qn,Jc,Jf,Ja,Je,Jd],[Jb,Vy,Jc,Jf,Ja,Je,Jd],[Jb,Vz,Jc,Jf,Ja,Je,Jg,Jd],[Jb,Vz,Jc,Jf,JH,Je,Jd],[Jb,0xcc00cc00cccccccc,Jc,Jf,Ja,Je,Jd],[Jb,Xe,Jc,Jf,Ja,Je,Jd],[Jb,Qe,Jc,Jf,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1151) (nx := stop_x_7) (decHints stop_P 1248 [0x6182bd42df8235df,0x46053dfec2b153df,0xf453df84212253df,0x1df69f653df1053d,0xf4553df861f0c4f6,0xdf55b50b5ebf353d,0x1f51b05070b5b764,0x705454909a70df00,0x2df7bb753df75920,0x3df61d84df314bf5,0xf74b9cb1fb7cfb2e,0xb51fb04b17c1753d,0xf8c4df020cb1c7ff,0x1df0901515043e3d,0x0f4df0860df95fbd,0xdf23df0071df1706,0xfc50df001ff1f04e,0xdf0b6104042be42d,0x53dfcb60b9cf1864,0xdfc50dfe53df01fa,0x0b1953df0b040c53,0x0dfa53dfcb4d2df1,0x4040d53df062dfc5,0x64df02b08cbb53df,0xb1b08010b10b8069,0x41412360df1b0100,0x53dfcb67016b7612,0x1b1063df4b1b11bf,0x3df360dfcb7263df,0x71df0b663df17146,0xdf360dff53dfcb11,0xb7363df1563df162,0x5b520b50b5163dfc,0x2b2df9c70df0503b,0x373df69560545460,0xb86eb68b06262df5,0xc2b0608b090209c2,0xa2f6209c2b027969,0xb409462b6865c2b9,0xb04b0c93df8c9fc4,0xa4df925df4b09404,0x0400c064b0f40df4,0x361ab1eb5a4df4b4,0xc4b94b94b7c98c4b,0x4b0b544b044b04b0,0x94b01f53b04b01b2,0x301b20b050b50b40,0x00b1b1a3df0b1b06,0xf4a4df0800bfd0b4,0xc4df080409bcc93d,0x8cd1df09bcd93df9,0x0a3df02b061f4df0,0x33df00cdb0cdb0bc,0x409fc925df0fc080,0xbc993dfac4df0bc2,0x65bdd1df04b35040,0x7b5b65b7b5b97b5b,0xb6c5b0c73df5b0b7,0x17b5b7b02017b5b7,0xb7b5b7b5c1b73dfa,0x1ab7c1ab01ab0a1a,0x0a890df1b73dfa10,0x630fc3120a0141ab,0xdc3064030b83df3c,0xf050df6930c15df3,0x34340dc03030d14d,0x3c3ab1eb6a4df316,0x4303dc8c36dc37c6,0x1b23b9101b063430,0x01b893df3b1b63b0,0x701b230303b401b4,0xf07037371b7dc3fd,0x4060808b83dfd14d,0xb09e14df0050df06,0xc32c0bc08d83df02,0x83df024dfed1df02,0xdf06133df060608c,0x4df4b06406408c15,0x3137cfb83ab1eb7a,0x083df34b183dffc0,0x0e3f30343043034b,0xc060fc0802b080fc,0x404b3f73df40fc0f,0xbc0bca83df124df0,0x050b08233df07370,0x5077b5b561b051b5,0x0705455c055b55c0,0x362df5383df751b5,0xfb6361abfb9197c7,0xfbfc1bf83dffb1b1,0x5383df75683dffb3,0x783df462df00ffb7,0xffb54040fb0883df,0x9224df01b711dfa3,0xdf504e83dfbc4df0,0xd1dfb0f07d2df683,0xdf983df324dfd7ff,0xf076f783df7063f4,0x0806ba5f087d333d,0x04b54b5401b0601b,0x606b0901b91b40cb,0x91b40cb0737401b0,0x1b6a64df90406b2b,0x040983df562df1b9,0xeb90403c2b93c1b4,0x2df3c9693c09293c,0xf1b00b430c83df66,0xf1b0406b2b69a24d,0x6762df1b6040e83d,0x401b060801b01b64,0x01b408d2df093df9,0x93df401b0601b01b,0x9d2df471df293df1,0x1b090601b0cb40cb,0x079f393df6408060,0xdf39403c0603c094,0xea2df09080840ad2,0xdf3793df04082b6b,0x2df090fd0fd40bd2,0x33b40fd1b02b08fa,0xb82808b5f4a4f03b,0xba93df4831df0602,0x8ceb68c040671df4,0xdf8c06260408c2b6,0xf8c0c3b796040d93,0x80608c070646862d,0x771df4b6408c08c0,0xb01f1b001f001f40,0xb0b4931df0602b06,0xdf1fbf413f04b0b4,0x0181fc13e15df424,0x7c873dfaebea4df1,0x2b4120a810a191fb,0xdf9773df898f15df,0xb9802082b9c90594,0x6b29826174df26b2,0x9092969eb982b982,0x9840b42a3df89694,0x74df90982b98982b,0x80dd2df949092962,184787935]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[Jb,Jh,Jc,Jr,Jf,Ja,Je,Jd],[Jb,Jh,Jc,Jy,Jf,Ja,Je,Jd],[Jb,Jh,Jc,Jf,K8,Ja,Je,Jd],[Jb,Jh,Jc,Jf,Ja,Jq,Je,Jd],[Jb,Jh,Jc,Jf,Ja,Ju,Je,Jd],[Jb,Jh,Jc,Jf,Ja,JH,Je,Jd],[Jb,Jh,Jc,Jf,Ja,Je,JA,Jd],[Jb,Jh,Jc,Jf,Ja,Je,Jg,Jd],[Jb,Jh,Jc,Jf,Ja,Je,Jv,Jd],[Jb,Jh,Jc,Jf,Ja,Je,Jd,JD],[Jb,Jh,Jc,Jf,Ja,Je,Jd,JW],[Jb,Jh,Jc,Jf,Ja,Je,Jd,JF],[Jb,Jh,Jc,Jf,Ja,Je,Jd,J2],[Jb,Jh,Jc,Jf,Ja,Je,Jd,JG],[Jb,Jh,Jc,Jf,Ja,Jg,Jd],[Jb,Jh,Jc,Jf,Ju,Je,Jd],[Jb,Jh,Jc,Kc,Ja,Je,Jd],[Jb,Jh,Jc,Jm,Ja,Je,Jd],[Jb,Jh,Jc,Ja,Je,Jn,Jd],[Jb,Jh,Jf,Ja,Je,Jg,Jd],[Jb,Jh,Jf,Ja,Jg,Jd],[Jb,VA,Jc,Jf,Ja,Je,Jd],[Jb,VB,Jc,Jf,Ja,Je,Jd],[Jb,Ym,Jc,Jf,Ja,Je,Jd],[Jb,Qo,Jc,Jf,Ja,Je,JA,Jd],[Jb,Qo,Jc,Jf,Ja,Je,Jd],[Jb,VC,Jc,Ja,Je,Jn,Jd],[Jb,VD,Jc,Jf,Ja,Je,Jd],[Jb,JN,Jc,Jf,Ja,Je,Jg,Jd],[Jb,JN,Jc,Jf,Ja,Je,JD],[Jb,JN,Jc,Jf,Ja,Je,JF],[Jb,JN,Jc,Jf,Ja,Je,JG],[Jb,JN,Jc,Jm,Ja,Je,Jd],[Jb,JN,Jc,Ja,Je,Jn,Jd],[Jb,JY,Jc,Jf,Ja,Je,Jd],[Jb,0xcccccccc00cc00cc,Jc,Jf,Ja,Je,Jd],[Jb,QW,Jc,Jf,Ja,Je,Jd],[Jb,0xcccccccccc00cc00,Jc,Jf,Ja,Je,Jd],[Jb,K7,Jc,Jf,Ja,Je,Jd],[Jb,Jc,0xccccccccffccffcc,Jf,Ja,Je,Jd],[Jb,Jc,KQ,Jf,Ja,Je,Jd],[Jb,Jc,KS,Jf,Ja,Je,Jd],[Jb,Jc,JZ,Jf,Ja,Je],[Jb,Jc,KJ,Jf,Ja,Je,Jd],[Jb,Jc,Yv,Jf,Ja,Je,Jd],[Jb,Jc,Qp,Jf,Ja,Je,Jd],[Jb,Jc,0xccffccffcccccccc,Jf,Ja,Je,Jd],[Jb,Jc,J6,Ja,Je,Jd],[Jb,Jc,KT,Jf,Ja,Je,Jd],[Jb,Jc,VE,Jf,Ja,Je,Jd],[Jb,Jc,Qf,Jf,Ja,Je,Jd],[Jb,Jc,Qr,Jy,Jf,Ja,Je,Jd],[Jb,Jc,Qr,Jf,Ja,Je,Jd],[Jb,Jc,Jr,Jf,Ja,Je,Jd],[Jb,Jc,Xm,Jf,Ja,Je,Jd],[Jb,Jc,Jy,Jf,Ja,Je,Jg,Jd],[Jb,Jc,Jy,Jf,Ja,Je,Jd,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1151) (nx := stop_x_7) (decHints stop_P 1792 [0xf415df5c95c235df,0x5c061d950b56c73d,0x3df690924df60646,0xc50b567b5b7b5c3c,0xdf55c095c6962df5,0xc093c9715df5c615,0x3df95b01b0109495,0x77b5b7b5c5c3df4c,0x2df5c50b4afea3df,0xf585805058a3dfa6,0x055c55b815df9a3d,0x77b457b6354df54d,0x74d7b57c3dfa5250,0x15df5b415df0875b,0x9b34fa15df915df6,0xb50db2df5b06b3df,0xdf3d2df2d2df5b65,0xf5b7b3df0208bfd2,0xf9c2df5b95b58b2d,0xdf8c3dfaa3dfac2d,0xb5b5cfd2df34f9c3,0x37fbb3df992df5be,0x0b5602df502df5b6,0xb60b4df5b95b465b,0xf694454df60c2df7,0x272df5ba50dfac3d,0xb650b56b92df5beb,0x5be4f0b5bba3df55,0xf5b92b95b2b95b49,0xad3df7b902013c2d,0x5bcc3dfbc3df97b9,0xbfcb3dfe92df5beb,0xbca3df5112df5b64,0x5df5c0605b05f0b5,0x6465c0637915df71,0xf5c8b3df01b08c60,0xea3df5dc3df60b3d,0xb5c6b62df5c223df,0x24df650b55b7b5b7,0xc3df36fc63025df8,0xa3df5b60b3df4b94,0xb61b4dfeb9f73dfe,0xdf61c2dfa6194dfa,0xfeb9fb7cc63dfb63,0x3b769abc3df9bd3d,0xeb0c3df6c62dfeb7,0x1b3df1fb3dfeb3df,0x50b50b55b7b5b7b6,0x62b65b2b635b465b,0xb9b3df020273df5b,0xd3df61b3df9b2df5,0xb2c3df6053df5b50,0x5b67b61a2df5beb5,0x05b5cf0b5bfa3df5,0x5c00b5a15df5c00b,0xb60b20b03b00b40b,0x3df3b573df0b0500,0xdf5c953df0b90b2d,0x7b5a2df0b5c3bd62,0xdff12df3b63b5b0b,0x0b51b51b125df924,0x294df454df51b625,0x2df793d3df650562,0x51b225df50570be6,0x94df451b9250b51b,0xf3b473df52591253,0xb0b53bf62df54d3d,0x0b5b00b5b00b03b5,0x3df3b0b00b5b03b0,0xdf5beb5b3b5b0b5d,0x3325df603b50baa2,0xf461b620b70b71b6,0x673df0b27626494d,0x0b072df70b6d3df3,0xa3df4b91d5c3df97,0x3dfd63df950b4b1a,0xfcc3df9cd3dfebe6,0x753df4d3df96ab2d,0x50b11c3df172dfeb,0xb9868425df64610b,0xb4dfa50df970b565,0x4294df62b0c2df62,0x2dfa50df98d3df69,0xf4f0b2b3df5656c9,0x2df95c525df6065b,0x67b6b3df5c57b54b,0x4df0b4df6eb970b5,0x99d3df6906262b2b,0x5656b42df4b3df7b,0x9bc98625df90970b,0xc7b7b3df5c57b55c,0x96d950b52c8b3df5,0x0929ac92b95d4df8,0x3dfbd3dfad3df9eb,0xb5842df5b3df7bcd,0xb57b1e1df5fb3df7,0x650b50b52c9b3df7,0xdf5c6bc68725df60,0xc67bbb3df5cdb8a3,0x5df866d673b77b75,0xdfdb0626ac62b6c0,0xed3df0c3df67bcb3,0x3b533df7fb3df7b7,0x2fab3df7b2c3df67,0x6a8c3df367eb73b1,0x3df673b361ddc3df,0xf6372dfeb073dff6,0xd3df6dd3dfebed3d,0xf6d3df6973ba72f0,0xf3c3df1d33b7c12d,0xdf1deb63b2dfb15d,0x3dffc3dfb73df9c3,0xdfeb383df2d3df08,0xdf8d3dfac3df69d3,0x3df963dffb2dfeb2,0x73df3d3df173dfa6,0x3dffd3df472dfeb3,0xfc32dff5f1d3df6c,0x42df93f5d3df7c3d,0x811df7d3dfec3df1,0x09590df0590dfc8f,0x406b2b90590df03b,0x6b1e3df96b69cb90,0x3b40400e3df572df,0x580df00b0580df08,0x0406b2b696cb6060,0x2e3df60403e3df6b,0xb05b6b646672df6b,0x92b99c2b05b05b95,0x4e3df9092b020698,0x05c05c05c0209c2b,0xdf0340323df8c604,0x95ca2f95c05b4323,0x695c2b9895c2b95c,0xdf9097e3df090929,0x5e3df772df5c06e3,0x00c05c05c00b4040,0x3df16182f2b05c07,0xb8e3df171020ac63,0x20633df2b7971dfd,0x98825df987eb2b0c,0x490929692b90982b,0x40b49e3df8ae3df9,0x3df01b01b9c24df3,0x1eb7b4dffb7cfbbe,0x3dfc13dffb6361ab,0xe3df872dffb179d1,0xf514040fb0fe3dfe,0x3df0201cb1fbce3d,0x00e2dfbe3df0b491,0x022df6a2df4a53df,0x13df90cb01b01b09,0x972df6b9763dfcba,0x22dfcb040400f3df,0x0cb01b0701b00b07,0xf6b863dfcb6b66b2,0xb7ce3df0b040de3d,0x3dfa72df6bf53dfc,0xc40df90cb040401f,0xdf094b13dfec4df0,0xdf0c40dfde3df2e1,0xdbe43df02b6b68f4,0xf3df733df07ee3df,0xf1b91b091f3df040,0xfcb64f3df1b23f3d,0x0949840df2b9483d,0xdf9cb6909cb69eb9,0xdf26f3dfb72df840,0xd12df2f3dfcb65f3,0x09cb6f74df49c2b4,0x70df2b98bf42bcb9,0x909cb6084df9040f,0x72dff70dfcb1e2df,0x82b90240407f3dfc,0xb090809806184df0,0xf1b28f3df1b91b91,0x9070df2b9cb79f3d,0xcf3df9cb696b9094,0xf3dfd72df070dfcb,0x0b42b4cb7af3df2b,0xb4b1df464cb410b1,0x00b1b0184bcb42bc,0x6ef3df1b1df3df1b,0x60b1615bf650dfcb,0xdf2b104df650dfcb,0x90beb16241412650,0x4dfe72df650dfcb6,0xb084bcb6ff3df120,0xb04b04b2b704df08,0xdfd05df15a3df9c2,0xf2b9c0209a1dfa71,0xf061212df8165a3d,0xc2b0cb67f26b604d,0x2f060c2f0c2f0209,0x4df6040c04df6b6c,0xdff72df6bb71df90,0x3b081084b4040d04,0xf151014df6b3b4b0,0x40c0f6b1c9f5e05d,0xfc0f6b61cb521650,0x6b3b040114df082d,0x605b05b05b05be7f,0x414df69c2b696860,0xc2b0202b69c2b020,0x146a6514df862b69,0xeb1682b614df810f,0x714df84cbf21469a,0x151582846a4002df,0x826bbb1df26582b2,0x1df914df7a3df82b,0x23fa14df45e2dfc7,0xc02fb14df4cb1df8,0x14df050df0c15dff,0xf050df33f106361e,0xfc040050df2bf14d,0x50df0cd0df210693,0x63430024df182df0,0xb15151224df6b1b0,0x8db1df1b61b401b6,0x4040324df282df1b,0x0408080898091b6b,0xdf0606e2df424df9,0x05b95c05c05c4eb1,0x5c4d6f0403cd6f14,0x4df5c965c65ca2f6,0x603b0524df604062,0x5c6b6262b6865c2b,0x64040724df6382df,0x4080905c0605c090,0xbf09405c06824df9,0xc24df9401b8bf6b8,0x4b40c1df0608e2df,0x4c3df101fca25df1,0x31524df663f5c3df,0x04b17cfb01fc65af,0xf1081b04b1b09141,0xb6b9c1df13b01bd9,0xdff24df1b401b811,2082]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[Jb,Jc,Jy,Jf,Ja,Je,Jd,JG],[Jb,Jc,Jy,Jm,Ja,Je,Jd],[Jb,Jc,Jy,Ja,Je,Jn,Jd],[Jb,Jc,Jf,JU,Ja,Je,Jg,Jd],[Jb,Jc,Jf,JU,Je,Jv,Jd],[Jb,Jc,Jf,0xff000000ffff0000,Ja,Je,Jd],[Jb,Jc,Jf,QC,Ja,Je,Jg,Jd],[Jb,Jc,Jf,K8,Ja,Je,Jg,Jd],[Jb,Jc,Jf,Ja,Xy,Je,Jd],[Jb,Jc,Jf,Ja,K9,Je,Jd],[Jb,Jc,Jf,Ja,Qg,Je,Jd],[Jb,Jc,Jf,Ja,JJ,Je,Jd],[Jb,Jc,Jf,Ja,Jq,Je,Jg,Jd],[Jb,Jc,Jf,Ja,Jq,Je,Jd,JF],[Jb,Jc,Jf,Ja,Jq,Je,Jd,JG],[Jb,Jc,Jf,Ja,VK,Je,Jd],[Jb,Jc,Jf,Ja,QD,Je,Jd],[Jb,Jc,Jf,Ja,KV,Je],[Jb,Jc,Jf,Ja,Q3,Je,Jd],[Jb,Jc,Jf,Ja,JH,Je,Jg,Jd],[Jb,Jc,Jf,Ja,JH,Je,Jd,JF],[Jb,Jc,Jf,Ja,JH,Je,Jd,JG],[Jb,Jc,Jf,Ja,JO,Je,Jg,Jd],[Jb,Jc,Jf,Ja,JO,Je,JD],[Jb,Jc,Jf,Ja,JO,Je,JF],[Jb,Jc,Jf,Ja,JO,Je,JG],[Jb,Jc,Jf,Ja,0xffff000000ff0000,Je,Jd],[Jb,Jc,Jf,Ja,J0,Je,Jd],[Jb,Jc,Jf,Ja,Q4,Je,Jd],[Jb,Jc,Jf,Ja,Qa,Je,Jd],[Jb,Jc,Jf,Ja,0xffff0000ff000000,Je,Jd],[Jb,Jc,Jf,Ja,Je,KW,Jd],[Jb,Jc,Jf,Ja,Je,0xffff0000ffffff00,Jd],[Jb,Jc,Jf,Ja,Je,Qt,Jd],[Jb,Jc,Jf,Ja,Je,0xffff00ffffff0000,Jd],[Jb,Jc,Jf,Ja,Je,KY,Jd],[Jb,Jc,Jf,Ja,Je,J1],[Jb,Jc,Jf,Ja,Je,KN,Jd],[Jb,Jc,Jf,Ja,Je,KZ,Jd],[Jb,Jc,Jf,Ja,Je,VN,Jd],[Jb,Jc,Jf,Ja,Je,XF,Jd],[Jb,Jc,Jf,Ja,Je,JA,Jg,Jd],[Jb,Jc,Jf,Ja,Je,JA,Jd,JF],[Jb,Jc,Jf,Ja,Je,JA,Jd,JG],[Jb,Jc,Jf,Ja,Je,XG,Jd],[Jb,Jc,Jf,Ja,Je,KC,Jg,Jd],[Jb,Jc,Jf,Ja,Je,Q6,Jd],[Jb,Jc,Jf,Ja,Je,Q7,Jd],[Jb,Jc,Jf,Ja,Je,Jg,Qu,Jd],[Jb,Jc,Jf,Ja,Je,Jg,Jv,Jd],[Jb,Jc,Jf,Ja,Je,Jg,K1,Jd],[Jb,Jc,Jf,Ja,Je,Jg,Jd,JD],[Jb,Jc,Jf,Ja,Je,Jg,Jd,JF],[Jb,Jc,Jf,Ja,Je,Jg,Jd,J2],[Jb,Jc,Jf,Ja,Je,Jg,Jd,JG],[Jb,Jc,Jf,Ja,Je,Jg,Jd,XM],[Jb,Jc,Jf,Ja,Je,Qu,Jd],[Jb,Jc,Jf,Ja,Je,K0],[Jb,Jc,Jf,Ja,Je,Q8,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1151) (nx := stop_x_7) (decHints stop_P 1628 [0xb91b401b01b235df,0x4df1b01b6b036011,0x0bc0bc1bfd1b40d2,0x1df6af624df01919,0x86f8a3df1bc0bc3e,0x7af0724df6b33df0,0x5df244df108ec1df,0x4df1610181fc13c2,0x7c542dfa810aeb2e,0x2b4135df68020afb,0x8682b4208094df68,0x254df282862642df,0x44df12826b2b2629,0x101ab1fc13d25df5,0x0aeb3e4df16c3dfa,0x434dfafb7c14a9c1,0x3e25df844df120a0,0x2dff05df10181fc1,0xdfafb0a17c3df753,0x0b84df10b32dfe84,0x0210a7c1abe32df1,0x13b7969eb69b4df8,0x2b68606268682b68,0x69d54df6ab4df868,0x8682b6803b0081df,0x60808066b6268646,0x44df64c2df094080,0x0808082b40281df2,0xa3df6c2df0940808,0x9e2df481df844df9,0xf102df0642beb43f,0x25dfab01abafc1b3,0xa3df1ab94bbb4dff,0xdf42f9c3df8c3dfa,0xb1a0dfe03df8be03,0xfdd4dfa92dfabeba,0x403ab31a0df0ed4d,0xf1444df344dfab36,0x042f9bab7cfbabb8,0xf2010504021b0102,0x2df03b0426b01b01,0xfc44df20944df2a0,0x0b04021b01b0922d,0x3df8f3df1bec2df0,0x44df20360426b006,0xdf8035df682fd20a,0xb4054df6962b6cb4,0x62686468682b6843,0xb04b060ab0ab4b60,0xb0c206881df169c2,0xdd16094df9c2b9c2,0xb4df8020206881df,0x1df554dfca3df6bd,0xb6b1e4df8be2df98,0x2b04b04b08108504,0x6b1b6f5f05df159c,0x5b84df1659c2b20f,0xbc3f20f6b61e02df,0xbc4fcc3dfbc3df1a,0x2b1ab2b4bf92df1e,0x1512df31054df6ab,0x1554dffbab01ab2b,0xa1df124209187f7c,0xdf13b42b1421b10d,0x54df2422b126b412,0x92400b2424a22df9,0x2426b4362421b412,0x6c64df32024754df,0x4dffbe54df01b01b,0xdffbf54df65691eb,0x4df046ebcf4df482,0xdf6a404061abfb4e,0x03cb3fb3531af9b1,0x1dfe54df3b6b1df4,0x027a2df4b53df0a8,0x01b01b01b05122df,0x96b240fb4df6b0cb,0xf582df6b3bf54df5,0xfcb6bcb040405e4d,0xcb60303b22dff22d,0xbf9f62400c4df6b0,0x6b6682df6b163dfc,0x42b4032dfcb6cb06,0x2b69c2bcb69b74df,0xb44df1b9e24df1b4,0x0df583dfcb61b062,0xb62854df91c4df74,0x40df853dfcb6969e,0xf6740df2b6782df7,0x6734dfcb6246740d,0x4dfd70dfb40df6cb,0x1df69c74df60402c,0xb6882dfd70dfcbb8,0xbcb6060406d70df2,0x62c44df1b5f24df1,0xdf470dfcb61b61b0,0x6956b62954df53c4,0x82df470dfcb064df,0x62461b6470df2b69,0x82b069e74df080cb,0xd44df39034df3080,0x750dfcb031b03832,0xb9392a54df94c4df,0x750dfcb63b9eb393,0xb7e4df6e4dfa82df,0x4cb4a2430a750df2,0xb813df493b33b42b,0xc4df8cb4cb49c2bc,0x19eb191919bb2df5,0x9e4df8e4df819146,0x011df214c5f3482b,0x28e13df297378284,0x32bf84df0303282b,0xf3da3df9c2b09b08,0xdf1f2dfce2dfc84d,0x208153df939b6da3,0xb264df0202b9c2b0,0x0d2f090cb111df26,0x07c4df6b0d2f0d2f,0xf6bde2df464df904,0x36b4040fe4dfb82d,0x8c4df6b083083030,0x2f2df7d84df37040,0x2df71f6bcb793236,0x3f6b4040a0f4dfc8,0xf40df925dffcd3fd,0xfc4b94b90409c4df,0xdff40df0c94b064b,0xf2b2f4df1f4dfd82,0x0801df34040af40d,0x040bc4df1b01cf23,0xf1b6b023df1b9737,0x6b81b0a3f4dfe82d,0x64060b40df01b81b,0x3df090c81dfc64df,0xa25df01bb40df412,0x3df0b3dfa30383a3,0xb23df316e3df39dc,0xfb03fc08fa430a8c,0x05403b01b01b037c,0x031b61b01b401b01,0x01b0d64df1b01b6b,0xdf00b3f2dfa083a3,0xa263df9f3df1b723,0x3030301b831b6b30,0x39594df9c2b0ab08,0x6ee2df9eb3ee2df9,0x020209c2b9c2b020,0xdf0d40dffb284df3,0xcc4dffb374df0d40,0xb17191975ec3df75,0x005df4f4dff82dff,0xb1abfb05f4dffbeb,0xb17c35363614040a,0x504b060105474dff,0x6040dc4df6b08108,0xf6f4df092df6b651,0x404040406b2b7f4d,0xa0703036b956eb16,0x40ec4df6b0830830,0xdf6b679eb3979390,0xb2b9f4df8f4df192,0x01fc16b404040406,0x3b23df4bfc3df34b,0xb911df1085afa410,0xd3df1b3dfaab37cf,0x653dfa1ae3df3960,0xab2b2a2dfaebab2b,0xdffb3201ab2b18f3,0x4bfc3521df7c3384,0x3df4b1d3df3283df,0x2df1ebabb05df365,0x0512df3ab434df3a,0xf7c1484dffb2cf14,0x83dffcf25df1821d,0xd50dffc4dffbfc01,0x3df3b0b2d3df3b0b,0x2dfd50df17c97cbe,0x0df0105dfdf4df29,0x7c140408a2df7cd5,0xf37c67ce54df0bab,0x74df974df7c0374d,0xd3df3b14b9cf7c1a,0x4df511b124b1fb14,0x2df13064df167cf5,0xab9fb7c6b17c6bc2,0x0b5d3df3b0b0d4df,0x5dfef4dfab1ab93b,0xfbba2dfabebab020,0x0d74df7c3ab60bab,0x66d3df30ba3101ab,0xa1cf3df397cce3df,0xc6b3fba1b32663df,0x3df3b4b6fb7c6b37,0xfa1b123663df4b7d,0x07cfb474df7cc22d,0x803c408c13ea3df4,0xf384dffa3df1d4df,0x05df86bfe2dfd81d,0xc2b08308303036b6,0x394f2df7e84df379,0x0f6bf43df79b84df,0x000f7ff7f6b9c2b3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[Jb,Jc,Jf,Ja,Je,Jv,Jd,JF],[Jb,Jc,Jf,Ja,Je,Jv,Jd,JG],[Jb,Jc,Jf,Ja,Je,JB],[Jb,Jc,Jf,Ja,Je,JC],[Jb,Jc,Jf,Ju,Je,Jd],[Jb,Jc,Xn,Ja,Je,Jd],[Jb,Jc,Xo,Ja,Je,Jd],[Jb,Jc,Ku,Ja,Je,Jd],[Jb,Jc,Xp,Ja,Je,Jd],[Jb,Jc,Xq,Ja,Je,Jd],[Jb,Jc,QZ,Ja,Je,Jd],[Jb,Jc,Kv,Ja,Je,Jd],[Jb,Jc,QA,Ja,Je,Jd],[Jb,Jc,Q0,Ja,Je,Jd],[Jb,Jc,Km,Ja,Je,Jd],[Jb,Jc,Xt,Ja,Je,Jd],[Jb,Jc,VH,Jm,Ja,Je,Jd],[Jb,Jc,Kc,Ja,Je,Jd],[Jb,Jc,VI,Jm,Ja,Je,Jd],[Jb,Jc,Xv,Ja,Je,Jd],[Jb,Jc,Jm,Ja,Jq,Je,Jd],[Jb,Jc,Jm,Ja,JH,Je,Jd],[Jb,Jc,Jm,Ja,JO,Je,Jd],[Jb,Jc,Jm,Ja,Je,JA,Jd],[Jb,Jc,Jm,Ja,Je,Jg,Jd],[Jb,Jc,Jm,Ja,Je,Jv,Jd],[Jb,Jc,Jm,Ja,Je,Jd,JD],[Jb,Jc,Jm,Ja,Je,Jd,JF],[Jb,Jc,Jm,Ja,Je,Jd,J2],[Jb,Jc,Jm,Ja,Je,Jd,JG],[Jb,Jc,Kn,Ja,Je,Jd],[Jb,Jc,Ja,Jq,Je,Jn,Jd],[Jb,Jc,Ja,JH,Je,Jn,Jd],[Jb,Jc,Ja,KB,Je,Jd],[Jb,Jc,Ja,JO,Je,Jn,Jd],[Jb,Jc,Ja,Je,J7,Jd],[Jb,Jc,Ja,Je,JA,Jn,Jd],[Jb,Jc,Ja,Je,Jg,Jn,Jd],[Jb,Jc,Ja,Je,Jg,Jt,Jd],[Jb,Jc,Ja,Je,VQ,Jn,Jd],[Jb,Jc,Ja,Je,XJ,Jd],[Jb,Jc,Ja,Je,Jn,Jv,Jd],[Jb,Jc,Ja,Je,Jn,Jd,JD],[Jb,Jc,Ja,Je,Jn,Jd,JF],[Jb,Jc,Ja,Je,Jn,Jd,J2],[Jb,Jc,Ja,Je,Jn,Jd,JG],[Jb,Jc,Ja,Je,Jt,Jd],[Jh,Jc,Jr,Jf,Ja,Je,Jd],[Jc,Qf,Jf,Ja,Je,Jd],[Jc,Jr,Jf,Ja,Je,Jd],[Jc,Jy,Jf,Ja,Jq,Je,Jd],[Jc,Jy,Jf,Ja,Je,JA,Jd],[Jc,Jf,Ja,Qg,Je,Jd],[Jc,Jf,Ja,JJ,Je,Jd],[Jc,Jf,Ja,Jq,Je,JA,Jd],[Jc,Jf,Ja,Jq,Je,Jd,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1151) (nx := stop_x_7) (decHints stop_P 1276 [0x20241452424235df,0x426b4326240421b4,0x5f2dfa4324884df2,0xdfaf3df2353df40b,0x6b30342ba21b3363,0xb9134df1b3422b32,0xdfe64df1b2e44df1,0xb54df92d4dfbdd73,0xbdcb0f2df584df92,0x984df2705df392df,0xdf334df1bcb932df,0xf64df1b2f44df973,0xc54df24d4df3dcb6,0xe81df684df6432df,0xf2805df492df3dcb,0xdf95d4df8cb6a84d,0x05df84394df96194,0x01b01b094494df6c,0xdf694df92b82b01b,0x1bcb0d1df2bcb6f2,0x5b2df2b01b0601b0,0x2b82bcb89f794df6,0x82b03c03c03c09cb,0xb027f2dfb94df92b,0x4df98ac80202b6d2,0x802082b028f2dfd9,0xb02099fe94df682b,0xdf3b3df82b802082,0x82b6b9f2df96f0a4,0xc2b08c0608c08c6b,0xb020a6f2a4df62ba,0xa4df92bbc0202b82,0x01d1df2b02cf2df5,0xa4df66b2df2bbc02,0x02b6b2b020491df6,0x8089a4df2b080802,0xb3dfaa4df2bac2b0,0xdf2df591df8a4df5,0x808020a05df2b020,0xfea4df99c2b08080,0x3030209c2b02ef2d,0xbeb9382f0305c085,0x5ff2df2cfa4df352,0x09af2b0202b6d9af,0xb82b05c0605c0902,0x2b82b02061b4df92,0x3df4b4df506b2020,0x0df09017f2020200,0xb0f50df0f50df0f5,0xb103df7b4df92b82,0x08280806b2b6b2b6,0xb4df7b3dffc2df09,0x9a4df203df691dfb,0xdf08ae1df2bda4df,0xdf9092b8b02dfab4,0x2b420f03df191ad3,0x2b8baf2bac8aa4df,0xb4df0612dfcb4df8,0xdc4df0402015f28d,0xfb4df02ceb4df509,0x4df02cafaf1df02b,0x38b3df040bc0bc0c,0x3df7e3df090303df,0xdf4b08dafc23df92,0x4df3038101831bb4,0xbd3df91eb683dffc,0x3dfac013df1cd3df,0x942df8a4df191901,0xfeafaaf3adfa4df3,0x91f6c4b4df01ad3b,0x2df0d4df18101810,0xc4df28f3eb4df924,0xdf2b801b11df210c,0x53df898403df39b3,0xb3b4df8faf2b4204,0xcf281d4df0832082,0x603dffc4df0b0406,0xdf3f1dfc53df0920,0x22df2c4df202b6b4,0x1b028501b01b04b2,0x4df0bf26b2915152,0xf0b8d22df3c4dffb,0xf1df029703df0d4d,0x303030202b8b4df5,0x2803df30b21b0282,0xf1bf463df29de3df,0xd4df2b0808200c4d,0xb3df0e4df2b08087,0xa03df791df6d4dfa,0x208d4df2bac2b020,0x2df3a3df08080bc0,0x91dfdd4dfbb3df0d,0x4df08d33dfb03df8,0xcd4df2bc02df867d,0xdf1cb3df082b8080,0x2b8020e33df2b991,0x8fd4df2b712df868,0x80208d1f281e4df0,0xe4df69c2b0806080,0x0206b2b020a91df2,0xff33df060af6f4df,0xf8066be40df65e4d,0xdfb91dfbe4dfdb3d,0x3fce4df4f13dfc03,0xc0838fde4df42b85,0x3df5e3df0636060b,0xdd4df0c08043dfa2,0xfdf4df3038101831,0xed3df0c3df61783d,0xf0cad8e3df16b9f3,0xdfd43dfb43df143d,0xfa8101810a81fee3,0x42dfef4df98f6d4d,0x01ad3636ebb9f6d3,0x1c11df2104f4dfeb,0x4df021df0cbf4df0,0xdf3039d1019d31ed,0xdfeb3df1883df105,0xdf3fd3dfdd3df1c3,0xfd03df113df4b7a1,0xdfc43df143df113d,0xdf10ab4ffe3dfd43,0xfad4dfd32dfa0b05,0xf52f442df205dfd5,0xf3bf8f1dfeaf7a1d,0x105f4dfeb48f4e4d,0x8f1ff4df01d11df2,0xb20e91dfbf4df706,0x0df026b20243df26,0xe50df060e50df0e5,0x2bf91dfcf4df62b4,0x32c3df62b86b2b6b,0xdf8443df2b68a1df,0x2b62b420553df9e3,0x2bac82b02088d4df,0xb0721df28605df08,0x2643df0a9fdf4df3,0xf06208d53df7f3df,0xb00c02b405df322d,0xdf13b102823b1b01,0x6b0f3df743df22a1,0xe22df265e4df21b2,0xdf03a1dfef4df3b0,0x2b505df020802843,0xdf26362028230303,0x3dfbf3df1f3df943,0x9d09d09d20261b56,0x52fadfb3df2b09d0,0x2b0202bac2bd03df,0xdfa2f65c90202b6d,0xc2df06425df46525,0x9b15df690125df62,0x2df515df315dfa2f,0xfa2f50b56ca2df73,0x2b80970b5656592d,0x3dfe15df9f15df9c,0x2bfb1dfd15df0231,0x25dfa2f5c090209c,0x25df96025df90406,0xf692dfa2f05c0602,0xc06325df4040725d,0xa1df1615df09040f,0x2df040bce6f02b0f,0xa25df715df40fcd0,0x0a2f0609413dfe9f,0x2df0115df9c2b084,0x0201b1dfc25df65c,0xb020806135df9c2b,0xdf7c2df0215df9c2,0x3df2b1dfe25df815,0x5df9c2b9cd4f6b51,0x0400cf6b202df0b2,0x613dfa915df1d2df,0x82b06040bcd23df0,0x1dff25dfa15df040,0x0bce53df2713df3b,0x00422df202b042b4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 424 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Jw,Jb,Jc,Jf,Ja,Je,Jd],[K2,Jb,Jc,Jf,Ja,Je,Jd],[Jx,Jb,Jc,Jf,Ja,Je,Jd],[Ji,Jb,Jc,Jf,Ja,Je,Jd],[JR,Jb,Jc,Jf,Ja,Je,Jd],[JS,Jb,Jc,Jf,Ja,Je,Jd],[Kr,Jb,Jc,Jf,Ja,Je,Jd],[JX,Jb,Jc,Jf,Ja,Je,Jd],[Kf,Jb,Jc,Jf,Ja,Je,Jd],[Jl,Jb,Jc,Ja,Je,Jd],[Kj,Jb,Jc,Jf,Ja,Je,Jd],[Jj,Jb,Jc,Jf,Ja,Je,Jd],[JT,Jb,Jc,Jf,Ja,Je,Jd],[Kl,Jb,Jc,Jf,Ja,Je,Jd],[KH,Jb,Jc,Jf,Ja,Je,Jd],[Kb,Jb,Jc,Jf,Ja,Je,Jd],[JE,Jb,Jc,Jf,Ja,Je,Jd],[Jb,Vz,Jc,Jf,Ja,Je,Jd],[Jb,Jh,Jc,Jf,Ja,Je,Jd],[Jb,JN,Jc,Jf,Ja,Je,Jd],[Jb,Jc,Jy,Jf,Ja,Je,Jd],[Jb,Jc,Jf,JU,Ja,Je,Jd],[Jb,Jc,Jf,K8,Ja,Je,Jd],[Jb,Jc,Jf,Ja,Jq,Je,Jd],[Jb,Jc,Jf,Ja,JH,Je,Jd],[Jb,Jc,Jf,Ja,JO,Je,Jd],[Jb,Jc,Jf,Ja,Je,JA,Jd],[Jb,Jc,Jf,Ja,Je,Jg,Jd],[Jb,Jc,Jf,Ja,Je,Jv,Jd],[Jb,Jc,Jf,Ja,Je,Jd,JD],[Jb,Jc,Jf,Ja,Je,Jd,JF],[Jb,Jc,Jf,Ja,Je,Jd,J2],[Jb,Jc,Jf,Ja,Je,Jd,JG],[Jb,Jc,Jm,Ja,Je,Jd],[Jb,Jc,Ja,Je,Jn,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 424) (nx := stop_x_8) (decHints stop_P 1409 [0xb6b80a1dfcbb52df,0xcb8cb822dfc40dfc,0x1f1b47f702dfcb2b,0x60f90f1b280f1b93,0x1f994fc40df21fcb,0xdf11fcb74fa0f924,0x64f84f251fe2fc40,0xaf2b8a9fbbfcb70f,0x202df802df2d1df8,0x7ded9c2b08080808,0xb9c2b00fcb61f03f,0xd1dfcb82a1dfb0fc,0x922dfe40df1d1df7,0x71f1bcb6b2bcb8cb,0xfcb6b4f1b253f43f,0x0f81f2d4fe40df20,0x0df33fcb13f63f61,0xfcb6c4f267f23fe4,0x93a1df45f3cc0f30,0x3f6d82f97f93ca1f,0xf89875f2b9a22dfc,0xf6b9adb3ff1f2bb7,0xfcb9522dfcb02fd7,0x7f3cc02df6bebfc7,0x25f95fd0f85f3c9a,0xfdbf9c5f6d35fa5f,0x5f87fb3ff1f97f05,0xfc1f6de1fb5fd1f1,0x5ff4f93fa3f55fd3,0xf8f0dfb1f03ffbf6,0x84a1df2be4f13fe7,0x3f2bac6c1df07f2b,0xdf08086b2bcb2b87,0x1cf9c2b08082b111,0x2048f93f011df0cf,0x52f6b02038f9c2b0,0x2b6b84afad1df6b8,0x0fd0fd0fd0fd6bcb,0xf711df040911df6b,0xfbbf6be3fe4f811d,0xb8c0f6b40402cf58,0xf902df8acb22df82,0xf93cf78f86b8cbea,0x45cf8468f4cf021d,0xa1dfcd1df810ff3f,0xb8cb82b8acc22dfd,0xf4f4f721df6d5f86,0xf638fe5f864f821d,0x22dfb6fdd1df847c,0x2bde1dfa02df8acd,0x1f8cff21df131df8,0x82b86ba8f86b98fb,0x82bac8f5f2bed1df,0x2b82b873f2b642df,0xf731df04f9cfacf8,0x31df2b82b831df06,0xccfd8fb8fc1fe8f9,0x82b82b82b8c8fe2f,0x9f2b58f23ff8fbcf,0xb02dff5f2bac2b8b,0xf08086b2bcbbd1df,0xf3cf9c2b08082b19,0x020ecf05fb41dffc,0xdf8c020d41df9c2b,0x6f8cdcf68a1df651,0x2dfb61dfacad69f5,0x1df868f51df2b6e2,0x0f6b682f14f62b85,0xcb6622dfcba61dfe,0xc62f6bb51dfc51df,0xf451df26f29f49f8,0xfac551df32f8c646,0xecf4cf36f39fc61d,0x15f87f69f56f14f6,0x51df74f66f22fd1f,0xf461df624fb8fac2,0x98f61f861df59f48,0x89a1df6be3f961df,0xd02df6b2b6b86bcb,0xf001f001f001fd6f,0x79f040771df6b001,0xf6b251dfe1f671df,0x3f6b404034fc8f11,0xf22df481df42fbc3,0x1dfe71df02b082b0,0xff71dfa1fe02df08,0xc6b0cb0cb06b7a1d,0x1df9040581df42fb,0x9cfbc0281df29f18,0x3f381df4040681df,0x6b82b82b82b82b84,0xdf981df2b82b8cb8,0xbc020451dfd0fa81,0xdf0bca6f0202b82b,0xdcffd1dfc81dfe71,0x91dfbce91dfb81df,0xb082b082b0032df0,0xfa6fbc6b0cb0cb06,0xf025fd81df604099,0x6f731dfbc60fe81d,0xdf6bcb0689f40409,0xdf6b2b08d91df0e1,0xdfbc6bbcf91dff02,0x891df791df040991,0x1df21f6b551df35f,0x20f6b8040a91df83,0xc2b8352df1e1df2b,0xdf2b8080898082bb,0xb86f412df2bac232,0xc9f9d9f9c2b6b2bc,0xdf5c0209c2b0239f,0x452df252df9affa1,0xe9f5ce71df6bc16f,0x1df981df2b1df5c9,0x7f9791df0af5c65b,0x432dffb1df82f6d9,0xdf8eb1df3b1df2b6,0xbf41dfe41df86722,0xf6b6ac14f6051df2,0x6bc71dfcb6cb9b1d,0xcf4b1df90c1df82f,0x6f3afdb1df6b1dff,0xf79f1af914f697fc,0xcff9f62af931df82,0x1dfedbb1df1b1df0,0x7f6b711dfcb1dff2,0xbf08bf08bf096b81,0x632df6bcb6b6af08,0x712df6b2b6b86bac,0xf5af9040e6ff61df,0x00d1dfd8f7af6b22,0xfbcec1df00f6b404,0xf652df552df42f42,0xa7f27fe9f0409e1d,0x2b0bc31f7e1df49f,0xf03e1df2e1df2b08,0x06bdcf08ff7f022d,0x1dfacfbc6b0cb0cb,0x080871faaf4040ae,0xc2b8752df2f1df2b,0x8f1df9c2b08062bb,0xf2b02055fbaf66cf,0xbcb2b89c2bac442d,0xb0808020caf2b6b2,0xbc2b8852df3f1df2,0xfaf1df9c2b08086b,0xf65fdaf1b1df521d,0x222df9c2b70f6b59,0x52df830f6b2b888f,0x732dfa52df952df5,0x1df151dfea1df19f,0xf1df026f85f0bf2b,0xf241df8ac8bc80f5,0x11dffaf111df242d,0xf853f1bf08cb86b3,0xdf4b1df2bd9f832d,0x41f44f436fdbfbf1,0xcf342df341df8ac8,0xb83bf6b411df2bf1,0x40df81f37f48a4fc,0x8012df6b0b40df0b,0xf72f6b6b40df066b,0xdf612df6b040932d,0xdf6b8f0df4bf6801,0xf6bacb42dfbcf002,0x6b60406b2b08542d,0xdfbc102df6bcbb0f,0xdfa6fa6f952df652,0x112df5b1df040a32,0x8c1df7c1df46f95f,0x1df071dfa1f022df,0xf04fbc90f212df17,0x082b082b4040742d,0x0cb06bb4f312df08,0xd181df27ffc6b0cb,0x112dfa81df0bffca,0xf022df812dfd81df,0xdfb12df591df491d,0x1dfc9fb32dfad891,0xb1dfb41df021dfbf,0xff1fc6f3afdb1df6,0x69fac56f69f56fb3,0x671dfa0fc12df5af,0xf942df842dfe8fad,0x11df912dfbaf152d,0x2df2bee1df721df0,0xfdaf812f2b91f8a1,0x3f6df1f8cf7dd12d,0x11df63fe12df4bfb,0xfcbf12df6b512df8,0x1dfc32df86b83fcb,0x1dfa3f912dff9fd4,0x2df4471dfac1df46,0xdf8acc42df884f32,0x4f422df42bcaf441,0x877fcb8122df6b8c,0xd32dfbc6ba52dfbc,0x2fa5fb12df0af240,0x971df3d1df6afcb3,0x41dfcbd42df06fbc,0xf72fcb8cb2b40405,0x7e1df1bb11df402d,0x2df1b25f1df281df,0xfb91dfcb8e81df21,0x68f44f2e32df860d,0xcb66fb5fc12df1af,0x2dfccf860df6b7af,0xb2b821df322df2e4,0xdf502df002dfcb8c,0xdfbb1dff32df8c11,0xf6fcb861dffbfd12,0x9f8acf42df8a71df,0xd11df602dfcb86b0,0x1b21bf381dfaaf1b,0xc91dfcb889f312df,0x3f37f2042dfb60df,0xdfe7fe12dfcb1dff,0xf5d1dfec1dfcb961,0x52dff8fb60dfb71d,0xb8cb2b7cf422df20,0xe1dfbccb6b102dfc,0x2df881df2b581df9,0x99fa32dfbc2bbc73,0x32df2b991dfd32df,0x5fb32df0c1df78f8,0x4fe32dfe6fc61dfc,0xdff5f132df771df9,0xdf28f18f152df332,0xdfd5fc32dff2f532,0x2df932df131dff32,0xe1dfbc911dfd4f04,0xfbc2b242df681dfa,0xbc691df2b96f742d,0x42df2ba91dfd42df,0xfd3f842df2af5cf3,0x71df152df9c1df24,0x1fe42df0d1df76f2,0x42dfe5fc42df34f5,0xdfaca8ff42df73f1,0xdf2cf67f052df542,880702306882]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 35 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jb,Jc,Jf,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 35) (nx := stop_x_9) (decHints stop_P 38 [0x4fa4f84f00fbcb4f,0x0dff2f43f51f10f9,0x1f21f13f03f53fa3,0xfed90f74f23f61f4,0x0f81f80fa0fbbf20,0xf71f7d31f11f33fb,0x0fe2f30fc0f70f64,6]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18441955186032442760
def wit : Circuit := ⟨[⟨.or, [0,3]⟩,⟨.or, [1,4]⟩,⟨.and, [6,7]⟩,⟨.or, [0,5]⟩,⟨.not, [9]⟩,⟨.or, [2,10]⟩,⟨.and, [11,3]⟩,⟨.or, [12,8]⟩,⟨.and, [1,4]⟩,⟨.or, [14,13]⟩,⟨.not, [14]⟩,⟨.or, [16,5]⟩,⟨.and, [17,15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 9) (p2 := 11) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133860__k13

theorem PEqualNP.Outside.V_meta_133860__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441955186032442760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441955186032442760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133860__k13.upper, PEqualNP.Outside.V_meta_133860__k13.lower⟩
