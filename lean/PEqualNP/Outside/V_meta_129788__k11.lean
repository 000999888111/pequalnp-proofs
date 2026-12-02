import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129788__k11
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
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 2459565876494606882
def w4 : Nat := 14757395258967641292
def w5 : Nat := 10127624197330734220
def w6 : Nat := 4919131752989213764
def w7 : Nat := 1012762419733073422
def w8 : Nat := 17216961135462248174
def w9 : Nat := 723401728380766730
def w10 : Nat := 3472328296227680304
def w11 : Nat := 11574427654092267680
def w12 : Nat := 14699973487531969536
def w13 : Nat := 18422818335611355050
def w14 : Nat := 14738254668489084040
def w15 : Nat := 18374966859414961920
def w16 : Nat := 6124988953138320640
def w17 : Nat := 17294086455919964160
def w18 : Nat := 18442521884633399280
def w19 : Nat := 11577242446809702570
def w20 : Nat := 13892690936171643084
def w21 : Nat := 67555025218437360
def w22 : Nat := 14124629856088278020
def w23 : Nat := 17654379923751630080
def w24 : Nat := 18446462603027742720
def w25 : Nat := 790956753599204090
def w26 : Nat := 13835283235048836300
def w27 : Nat := 14757174497648575492
def w28 : Nat := 18374691981507953920
def w29 : Nat := 275951648832250
def w30 : Nat := 13892743927478153470
def w31 : Nat := 57421771435671756
def w32 : Nat := 13889382454143287232
def w33 : Nat := 868349255382531852
def w34 : Nat := 4543286552172494604
def w35 : Nat := 14178727752332801476
def w36 : Nat := 17361657973812822000
def w37 : Nat := 17361377598347673840
def w38 : Nat := 1152651755159227050
def w39 : Nat := 14757183328101338124
def w40 : Nat := 1085097073538173450
def w41 : Nat := 14703140132560309260
def w42 : Nat := 17361387605621475850
def w43 : Nat := 187647121205930
def w44 : Nat := 18446742978492890880
def w45 : Nat := 1083689698654292490
def w46 : Nat := 4539697694678990592
def w47 : Nat := 18085043209519168250
def w48 : Nat := 4195941955474750202
def w49 : Nat := 18446674533894045888
def w50 : Nat := 18084831278652865082
def w51 : Nat := 13835338433968537344
def w52 : Nat := 4557361348983324672
def w53 : Nat := 13889313184910721216
def w54 : Nat := 18084778295936289290
def w55 : Nat := 3673524398578137850
def w56 : Nat := 225176545447116
def w57 : Nat := 3617229403222899450
def w58 : Nat := 14612502982425184778
def w59 : Nat := 1080880403494997760
def w60 : Nat := 3675217672255110912
def w61 : Nat := 723613659247069898
def w62 : Nat := 18374742559042843392
def w63 : Nat := 18446474671885847290
def w64 : Nat := 12068858104570
def w65 : Nat := 17361376567555522560
def w66 : Nat := 280375465148160
def w67 : Nat := 791220636389931770
def w68 : Nat := 18446726485818470400
def w69 : Nat := 14757184152735059148
def w70 : Nat := 18084779326728440570
def w71 : Nat := 17294098524778068730
def w72 : Nat := 1152640029898506240
def w73 : Nat := 723666641963645690
def w74 : Nat := 1081144286285725440
def w75 : Nat := 18374702976624234240
def w76 : Nat := 17293822573129236480
def w77 : Nat := 14757450449297407742
def w78 : Nat := 14757451334060670924
def w79 : Nat := 14757170958595522764
def w80 : Nat := 14902128587360370430
def w81 : Nat := 14178461945396724740
def w82 : Nat := 13892479829939060940
def w83 : Nat := 14757448241684217084
def w84 : Nat := 274877907008000
def w85 : Nat := 18446467018254124036
def w86 : Nat := 14757175356642034892
def w87 : Nat := 18017224301510003210
def w88 : Nat := 70644695842880250
def w89 : Nat := 14771524198136217342
def w90 : Nat := 14700879502293337092
def w91 : Nat := 723665611171494410
def w92 : Nat := 18446473641093696010
def w93 : Nat := 216346092684484
def w94 : Nat := 868082074056920076
def w95 : Nat := 14757170082422194176
def w96 : Nat := 14757178912874956808
def w97 : Nat := 14703351238792891404
def w98 : Nat := 18446463633819894000
def w99 : Nat := 18378908608601456640
def w100 : Nat := 18378919646667409930
def w101 : Nat := 14699974363705298124
def w102 : Nat := 17294087486712115440
def w103 : Nat := 14757179754688547020
def w104 : Nat := 14699974329345559748
def w105 : Nat := 922126094231669964
def w106 : Nat := 868294004923223244
def w107 : Nat := 18446463479201071308
def w108 : Nat := 18377512271783528970
def w109 : Nat := 57646071807790284
def w110 : Nat := 13889102078678139072
def w111 : Nat := 14699749187159851008
def w112 : Nat := 14901859258551110154
def w113 : Nat := 14846690163102976522
def w114 : Nat := 17361430374905819376
def w115 : Nat := 17361377392189243584
def w116 : Nat := 18391304545645562378
def w117 : Nat := 13902613083721826544
def w118 : Nat := 13889101254044418048
def w119 : Nat := 269380348867840
def w120 : Nat := 72056494543077120
def w121 : Nat := 868068879917383692
def w122 : Nat := 868293180289502220
def w123 : Nat := 792363097690933770
def w124 : Nat := 14123504780814894276
def w125 : Nat := 4611451454157171370
def w126 : Nat := 211930866303168
def w127 : Nat := 4557407708860328490
def w128 : Nat := 264913582878960
def w129 : Nat := 3472540227093983472
def w130 : Nat := 18446650250148948650
def w131 : Nat := 14987925609999486702
def w132 : Nat := 13835273854840259652
def w133 : Nat := 1085361987121052410
def w134 : Nat := 67818908009165040
def w135 : Nat := 71963766199134890
def w136 : Nat := 14699824246008333380
def w137 : Nat := 17307597460963651632
def w138 : Nat := 17361652519204354810
def w139 : Nat := 67566063284390650
def w140 : Nat := 263882790727680
def w141 : Nat := 18374686483949813760
def w142 : Nat := 17361640450346250240
def w143 : Nat := 13889359544787725034
def w144 : Nat := 13835316074368789162
def w145 : Nat := 18446531872260308736
def w146 : Nat := 17307609048785418938
def w147 : Nat := 17294098181180684970
def w148 : Nat := 67741985144875770
def w149 : Nat := 14703201670851740676
def w150 : Nat := 71776119077928960
def w151 : Nat := 14757263832968353092
def w152 : Nat := 16927600444109941482
def w153 : Nat := 3038499190065523434
def w154 : Nat := 258290743306986
def w155 : Nat := 16927388513243638314
def w156 : Nat := 16927353191432587786
def w157 : Nat := 18446508962904746538
def w158 : Nat := 3038287259199220266
def w159 : Nat := 4557573279849627840
def w160 : Nat := 922112900092133580
def w161 : Nat := 4611405420697682124
def w162 : Nat := 768438411859724970
def w163 : Nat := 12297652773417781770
def w164 : Nat := 17510262536618963712
def w165 : Nat := 3529961173895934204
def w166 : Nat := 1012758004506692106
def w167 : Nat := 17506330657267317498
def w168 : Nat := 768702294650452650
def w169 : Nat := 275608051448490
def w170 : Nat := 18062524867779689130
def w171 : Nat := 18062260984988961450
def w172 : Nat := 14757174772526482500
def w173 : Nat := 18446474328288463530
def w174 : Nat := 768702638247836410
def w175 : Nat := 1152903912689233920
def w176 : Nat := 12297917343403276970
def w177 : Nat := 12297653460612549290
def w178 : Nat := 13835282410415115276
def w179 : Nat := 12297917687000660730
def w180 : Nat := 18432387806216912652
def w181 : Nat := 3675204478115574528
def w182 : Nat := 17294102948594384640
def w183 : Nat := 187990718589690
def w184 : Nat := 14757244866392769540
def w185 : Nat := 14703126938420772876
def w186 : Nat := 14770695157778746620
def w187 : Nat := 13892743918888218876
def w188 : Nat := 13892479005305339916
def w189 : Nat := 14973360233434058700
def w190 : Nat := 18084954904991541930
def w191 : Nat := 723578337436019370
def w192 : Nat := 18446727516610621680
def w193 : Nat := 1085350949055099120
def w194 : Nat := 13889114499723561996
def w195 : Nat := 13889102130217746636
def w196 : Nat := 14699762432838994956
def w197 : Nat := 12297653804209933050
def w198 : Nat := 14757394434333920268
def w199 : Nat := 14757184358893489404
def w200 : Nat := 14699762381299387392
def w201 : Nat := 17348129651460993024
def w202 : Nat := 17307598285597372656
def w203 : Nat := 18374704007416385520
def w204 : Nat := 18422724877122972330
def w205 : Nat := 17364467268972116730
def w206 : Nat := 48038393173158570
def w207 : Nat := 12320435685142756090
def w208 : Nat := 12252616777133591050
def w209 : Nat := 18378344610675883788
def w210 : Nat := 14699750063333179596
def w211 : Nat := 14757187451269943244
def w212 : Nat := 14757434841386250444
def w213 : Nat := 17510275730758500096
def w214 : Nat := 17361394091022094320
def w215 : Nat := 768437724664957450
def w216 : Nat := 13835269164735971328
def w217 : Nat := 224300372118528
def w218 : Nat := 17361429550272098352
def w219 : Nat := 18084767257870336000
def w220 : Nat := 220761319065800
def w221 : Nat := 18374697479066094080
def w222 : Nat := 18446743021442563850
def w223 : Nat := 71776162027601930
def w224 : Nat := 18389041707765399552
def w225 : Nat := 281105609588650
def w226 : Nat := 14757170374479970372
def w227 : Nat := 16909585770718358186
def w228 : Nat := 3074316605982386858
def w229 : Nat := 18446673709260324864
def w230 : Nat := 211106232582144
def w231 : Nat := 69269232566016
def w232 : Nat := 4539908800911572736
def w233 : Nat := 18446720893771049706
def w234 : Nat := 46359877003818
def w235 : Nat := 18374897590182395904
def w236 : Nat := 12297900026095135466
def w237 : Nat := 12297688095228832298
def w238 : Nat := 18374755753182379776
def w239 : Nat := 18446479095702163200
def w240 : Nat := 18374950366740541440
def w241 : Nat := 18428941610357145792
def w242 : Nat := 54255126407332032
def w243 : Nat := 18446729784353354496
def w244 : Nat := 267181325611776
def w245 : Nat := 17509995355293351936
def w246 : Nat := 936467247734390784
def w247 : Nat := 18446475848706886668
def w248 : Nat := 18374699678089350144
def w249 : Nat := 864971504121609984
def w250 : Nat := 18378077429350272012
def w251 : Nat := 3526583422635012336
def w252 : Nat := 864915429028580352
def w253 : Nat := 14699960293392433152
def w254 : Nat := 13835282358875507712
def w255 : Nat := 13889326430589865164
def w256 : Nat := 759431075163933322
def w257 : Nat := 18446726691976900656
def w258 : Nat := 264088949157936
def w259 : Nat := 54308109123907824
def w260 : Nat := 2459715994191571626
def w261 : Nat := 17364755143450165452
def w262 : Nat := 18389305796714557488
def w263 : Nat := 14757382013288497344
def w264 : Nat := 57685860384829692
def w265 : Nat := 1139130107186577612
def w266 : Nat := 17216886076613765802
def w267 : Nat := 13455342791504362234
def w268 : Nat := 9982802564410378762
def w269 : Nat := 3459028397416574976
def w270 : Nat := 14915938461998386944
def w271 : Nat := 18216198479838769152
def w272 : Nat := 14973359357260730112
def w273 : Nat := 18374953665275425536
def w274 : Nat := 1081091509727579904
def w275 : Nat := 67766131451019504
def w276 : Nat := 14070312864972
def w277 : Nat := 211982405910732
def w278 : Nat := 18446476673340607692
def w279 : Nat := 18446738211079191210
def w280 : Nat := 11725260720810
def w281 : Nat := 14757381188654776320
def w282 : Nat := 14757448035525786828
def w283 : Nat := 1152641060690657520
def w284 : Nat := 18374967890207113200
def w285 : Nat := 1152656522572926720
def w286 : Nat := 281406257299440
def w287 : Nat := 14757170133961801740
def w288 : Nat := 186959926438410
def w289 : Nat := 67835400683585520
def w290 : Nat := 18446674585433653452
def w291 : Nat := 13892478953765732352
def w292 : Nat := 4553983649262010368
def w293 : Nat := 14757183276561730560
def w294 : Nat := 17365598692207165440
def w295 : Nat := 1081145317077876720
def w296 : Nat := 18442520853841248000
def w297 : Nat := 14973624116224786380
def w298 : Nat := 1085366410937368320
def w299 : Nat := 17361656943020670720
def w300 : Nat := 3675006566022528768
def w301 : Nat := 72041032660807920
def w302 : Nat := 18374951397532692720
def w303 : Nat := 57434965575208140
def w304 : Nat := 1030792151280
def w305 : Nat := 1085086035472220160
def w306 : Nat := 57420946801950732
def w307 : Nat := 57632877668253900
def w308 : Nat := 54044071714357452
def w309 : Nat := 14770959040569474300
def w310 : Nat := 723402415575534250
def w311 : Nat := 16492674420480
def w312 : Nat := 3472539402460262448
def w313 : Nat := 18229710361055785212
def w314 : Nat := 14757382064828104908
def w315 : Nat := 18084955248588925690
def w316 : Nat := 723577650241251850
def w317 : Nat := 18446738554676574970
def w318 : Nat := 18422537230001766400
def w319 : Nat := 18446556061516125440
def w320 : Nat := 12321567108377804800
def w321 : Nat := 17578393774649966592
def w322 : Nat := 18229710309516177648
def w323 : Nat := 13245679143948
def w324 : Nat := 18442240478376099840
def w325 : Nat := 12320347724212513530
def w326 : Nat := 12659524727630441130
def w327 : Nat := 18379188984066604800
def w328 : Nat := 18442505391958978800
def w329 : Nat := 12321754755499010730
def w330 : Nat := 17365863605790044400
def w331 : Nat := 5787213827046133840
def w332 : Nat := 6148820867675914240
def w333 : Nat := 18446744069414584320

def s0_T : Nat := 8680820740569200760
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64]
def s0_QM : List Nat := [2,4,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,3,1]]
def s1_d_1 : List (List Nat) := [[w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w4,w1],[w6,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 14033993530586874562
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,64,128]
def s2_QM : List Nat := [1,4,8,16,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,2,1]]
def s2_d_1 : List (List Nat) := [[w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w8,w1],[w9,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 10416984888683040912
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [16,128]
def s3_QM : List Nat := [1,8,32,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 2 4 16 17 255 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,2,1]]
def s3_d_1 : List (List Nat) := [[w10,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w11,w4,w1],[w10,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 2 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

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
def s4_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 11047498457388456272
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,4,[1,3,0],true) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(17361641481138401520,4,[1,3,0],true),(1085102592571150095,4,[0,1,3],false),(14757395258967641292,4,[2,0,3],false),(6148914691236517205,3,[1,3,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(3,0,2),(0,1,2)]),(2,[]),(0,[]),(1,[]),(1,[(3,0,2)]),(1,[(0,1,2)]),(3,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[4,6,8,11,15],[0,1,2,3,5,7,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [16,64,256,2048,32768]
def s5_QM : List Nat := [1,2,4,8,32,128,512,1024,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 8 8 1023 5 10 1024 1100586419201 1125899906842623 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[2,4,0,3,8,10,6,9,7,1,5]]
def s5_d_3 : List (List Nat) := [[w2,w12,w1,w13],[w2,w14,w1,w15],[w16,w2,w12,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 3 [2338]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 3 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w2,w4,w1,w15,w13],[w16,w2,w4,w1,w15],[w2,w12,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 22 [442837265797951604,2499104]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 23 [3316765340455735776,73334332933]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 9220135025229725684
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[2,3,0],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[2]],[2,4,7,8,11,12,13,14],[0,3,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,16,128,256,2048,4096,8192,16384]
def s6_QM : List Nat := [1,8,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 7 8 3 8 2396745 16777215 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,7,6,3,4]]
def s6_d_3 : List (List Nat) := [[w2,w4,w17,w18],[w19,w4,w1,w15],[w2,w20,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 3 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w2,w4,w17,w1,w15],[w2,w4,w1,w15,w18],[w21,w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 3) (nx := s6_x_3) (decHints s6_P 6 [3227682]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 10 [59727393972240]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 17655505840838604036
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[2,8,13],[0,3,6,7,9])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,256,8192]
def s7_QM : List Nat := [1,8,64,128,512]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 4611673942053090564
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (14699973487531969536,4,[0,2,4],true) := mkSlice (w := 10) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (14757395258967641292,6,[4,3,0,2],true) := mkSlice (w := 2) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (4919131752989213764,4,[3,4,2],true) := mkSlice (w := 2) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SliceProp true s8_R s8_T (225176545447116,3,[3,2,0],true) := mkSlice (w := 2) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_9 : SliceProp true s8_R s8_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(9838263505978427528,4,[2,3,4],false),(12249977906276641280,4,[1,2,4],false),(11574427654092267680,4,[1,3,4],false),(14699973487531969536,4,[0,2,4],true),(14757395258967641292,6,[4,3,0,2],true),(6148914691236517205,6,[2,1,3,4],false),(4919131752989213764,4,[3,4,2],true),(5787213827046133840,4,[1,3,4],false),(225176545447116,3,[3,2,0],true),(281470681808895,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_9
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(0,[]),(2,[(0,0,1)]),(3,[(2,0,1)]),(2,[]),(4,[(1,2,3),(0,1,3)]),(5,[]),(1,[(3,0,2)]),(1,[(0,0,2)]),(5,[(0,0,1),(1,1,3)]),(2,[(3,0,2)]),(2,[(0,0,2)]),(2,[(3,0,2),(3,3,1)]),(4,[(2,2,3),(0,1,3)]),(5,[(0,2,3),(1,2,3)]),(5,[(3,2,3),(3,4,1)]),(5,[(2,2,3),(3,4,0)]),(6,[(0,0,2)]),(3,[(2,0,2)]),(4,[(3,0,2),(3,0,3)]),(7,[(0,0,2)]),(7,[(0,0,1)]),(5,[(2,0,3),(3,4,1)]),(4,[]),(4,[(3,0,2),(2,4,3)]),(4,[(1,2,3)]),(4,[(3,0,2),(1,4,3)]),(4,[(2,2,3)]),(3,[(1,0,1),(2,3,2)]),(5,[(2,0,3),(1,4,1)]),(5,[(2,2,3),(3,4,1)]),(4,[(2,2,3),(1,4,0)]),(5,[(1,1,3)]),(5,[(3,2,3)]),(5,[(0,2,3)]),(5,[(2,2,3)]),(5,[(1,2,3)]),(3,[(1,0,1)]),(2,[(3,0,1)]),(4,[(2,1,3),(1,2,3)]),(5,[(0,0,1),(2,1,2)]),(5,[(0,0,1),(2,1,3)]),(5,[(3,2,3),(3,4,0)]),(1,[(0,0,1)]),(3,[(1,0,2),(2,3,1)]),(8,[]),(9,[]),(7,[]),(4,[(0,1,3)]),(4,[(1,0,3),(0,4,1)]),(4,[(3,0,3)]),(4,[(3,0,3),(0,1,3)]),(3,[]),(5,[(0,0,2)]),(4,[(0,1,3),(1,0,3)]),(5,[(0,1,3)]),(6,[]),(5,[(0,0,1)]),(5,[(0,1,2)]),(5,[(2,1,2)]),(5,[(2,1,3)]),(3,[(1,0,2)]),(4,[(3,0,2)]),(4,[(1,0,3)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,8,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],[0,1,3,4,5,6,7,9,11,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,256,1024,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912]
def s8_QM : List Nat := [1,2,8,16,32,64,128,512,2048,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 65 65 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[5,1,7,2,24,47,12,4,46,53,48,26,9,51,6,49],[28,31,35,44,3,36,23,54,58,56,32,21,17,18,61,11],[593,63,59,19,301,64,0,27,37,10,78,34,43,303,313,69],[71,77,305,60,67,73,82,42,65,70,74,75,22,92,129,146],[181,16,76,79,80,87,117,131,164,166,167,173,175,177,179,182],[226,229,389,68,72,83,88,93,95,97,128,161,39,165,180,186],[193,198,199,201,206,209,214,215,221,225,241,250,252,262,283,300],[312,320,66,13,14,20,81,85,86,89,90,91,94,98,106,114],[119,120,121,30,130,137,141,148,149,156,157,168,192,195,196,200],[205,217,222,251,259,261,269,278,282,284,292,304,52,315,321,393],[15,84,96,100,101,102,103,104,105,107,108,109,112,113,115,116],[118,122,125,127,145,147,150,151,152,153,154,163,170,41,174,178],[183,184,187,190,194,197,202,203,204,210,211,212,218,219,220,228],[236,237,242,244,245,253,254,255,256,260,265,266,267,274,277,279],[281,285,287,290,291,298,302,314,316,317,318,322,333,346,347,349],[361,381,387,390,391,392,406,407,415,422,497,597,598,620,622,623],[630,647,99,110,111,123,124,126,133,140,142]]
def s8_d_3 : List (List Nat) := [[w22,w17,w23,w24],[w25,w26,w15,w24],[w27,w17,w28,w24],[w29,w30,w15,w24],[w31,w9,w32,w24],[w9,w33,w12,w24],[w9,w34,w15,w24],[w35,w36,w15,w24],[w35,w37,w15,w24],[w38,w39,w15,w24],[w40,w41,w15,w24],[w39,w42,w15,w24],[w43,w39,w17,w44],[w43,w41,w1,w44],[w34,w2,w17,w24],[w45,w41,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [188]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 16 = s8_d_3.length := rfl
def s8_d_4_0 : List (List Nat) := [[w46,w4,w17,w47,w24],[w48,w4,w1,w15,w24],[w29,w4,w1,w15,w49],[w4,w1,w50,w15,w24],[w51,w4,w1,w47,w24],[w29,w52,w4,w1,w15],[w53,w4,w54,w15,w24],[w55,w4,w1,w15,w24],[w56,w57,w1,w15,w24],[w58,w4,w1,w15,w24],[w57,w27,w1,w15,w24],[w57,w4,w17,w15,w24],[w59,w57,w4,w15,w24],[w60,w4,w17,w47,w24],[w61,w4,w1,w15,w24],[w4,w17,w47,w62,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0 : LevelN true s8_T 4 s8_d_4_0 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 3 [48177]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1 : List (List Nat) := [[w25,w22,w1,w15,w24],[w4,w1,w15,w24,w63],[w64,w4,w1,w15,w24],[w25,w4,w65,w15,w24],[w66,w25,w4,w1,w24],[w67,w4,w1,w15,w24],[w4,w65,w47,w15,w68],[w29,w4,w1,w15,w68],[w69,w1,w47,w15,w24],[w4,w1,w70,w15,w24],[w26,w1,w47,w15,w24],[w4,w71,w1,w15,w24],[w29,w72,w4,w1,w15],[w73,w4,w17,w15,w24],[w74,w4,w17,w47,w24],[w39,w17,w47,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1 : LevelN true s8_T 4 s8_d_4_1 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 5 [62064539]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_2 : List (List Nat) := [[w4,w17,w47,w75,w24],[w25,w22,w17,w15,w24],[w25,w4,w17,w23,w24],[w4,w17,w15,w24,w63],[w64,w4,w17,w15,w24],[w25,w4,w76,w15,w24],[w25,w72,w4,w15,w24],[w66,w25,w4,w17,w24],[w67,w4,w17,w15,w24],[w4,w76,w47,w15,w68],[w29,w4,w17,w15,w68],[w66,w4,w17,w47,w68],[w69,w17,w47,w15,w24],[w4,w17,w70,w15,w24],[w26,w17,w47,w15,w24],[w4,w17,w71,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_2 : LevelN true s8_T 4 s8_d_4_2 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 11 [4544255667267100125,7]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_3 : List (List Nat) := [[w29,w72,w4,w17,w15],[w66,w72,w4,w17,w47],[w29,w77,w17,w15,w24],[w29,w27,w17,w15,w24],[w29,w4,w17,w28,w24],[w29,w66,w4,w17,w24],[w66,w78,w17,w47,w24],[w66,w79,w17,w47,w24],[w29,w59,w77,w15,w24],[w29,w59,w27,w15,w24],[w73,w80,w1,w15,w24],[w73,w81,w1,w15,w24],[w82,w1,w47,w15,w24],[w83,w1,w54,w15,w24],[w39,w1,w54,w15,w24],[w29,w39,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_3 : LevelN true s8_T 4 s8_d_4_3 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 11 [13879279989897949628,136264475]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_4 : List (List Nat) := [[w29,w27,w1,w15,w24],[w84,w27,w1,w15,w24],[w27,w1,w28,w15,w24],[w29,w27,w1,w15,w85],[w29,w86,w1,w15,w24],[w29,w79,w1,w15,w24],[w41,w1,w47,w15,w24],[w4,w1,w87,w15,w24],[w66,w88,w4,w1,w24],[w88,w89,w1,w15,w24],[w88,w90,w1,w15,w24],[w91,w4,w1,w15,w24],[w4,w1,w15,w92,w49],[w52,w4,w1,w15,w92],[w53,w4,w15,w92,w49],[w52,w53,w4,w15,w92]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_4 : LevelN true s8_T 4 s8_d_4_4 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 3 [13213]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_5 : List (List Nat) := [[w31,w53,w15,w24,w92],[w56,w53,w15,w24,w92],[w93,w53,w15,w24,w92],[w94,w12,w15,w24,w92],[w94,w95,w15,w24,w92],[w94,w96,w15,w24,w92],[w4,w1,w15,w92,w68],[w72,w4,w1,w15,w92],[w97,w1,w15,w24,w92],[w4,w1,w15,w98,w92],[w4,w1,w15,w99,w92],[w4,w1,w15,w100,w24],[w39,w1,w15,w24,w92],[w79,w1,w15,w24,w92],[w4,w37,w15,w24,w92],[w101,w1,w15,w24,w92]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_5 : LevelN true s8_T 4 s8_d_4_5 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 4 [6376684]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_6 : List (List Nat) := [[w4,w102,w15,w24,w92],[w103,w1,w15,w24,w92],[w104,w1,w15,w24,w92],[w9,w51,w4,w1,w24],[w9,w105,w53,w15,w24],[w9,w106,w53,w15,w24],[w9,w53,w39,w15,w24],[w31,w9,w46,w53,w24],[w53,w58,w4,w15,w24],[w56,w9,w53,w15,w49],[w61,w53,w4,w15,w24],[w9,w51,w53,w4,w24],[w56,w9,w52,w53,w15],[w9,w53,w15,w24,w107],[w66,w31,w9,w53,w24],[w53,w4,w15,w108,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_6 : LevelN true s8_T 4 s8_d_4_6 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 5 [1359856432052287]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_7 : List (List Nat) := [[w109,w9,w53,w15,w24],[w9,w32,w4,w15,w24],[w9,w110,w4,w15,w24],[w9,w53,w79,w15,w24],[w9,w94,w111,w15,w24],[w66,w9,w94,w12,w24],[w94,w95,w112,w15,w24],[w9,w94,w60,w15,w24],[w94,w4,w15,w108,w24],[w9,w33,w4,w15,w24],[w9,w94,w79,w15,w24],[w4,w113,w1,w15,w24],[w9,w4,w114,w15,w24],[w9,w4,w115,w15,w24],[w4,w1,w15,w116,w24],[w31,w112,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_7 : LevelN true s8_T 4 s8_d_4_7 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 5 [63716977997]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_8 : List (List Nat) := [[w56,w112,w1,w15,w24],[w93,w112,w1,w15,w24],[w9,w117,w4,w15,w24],[w9,w69,w1,w15,w24],[w9,w26,w1,w15,w24],[w9,w39,w17,w15,w24],[w9,w97,w65,w15,w24],[w66,w9,w97,w1,w24],[w9,w39,w65,w15,w24],[w9,w82,w1,w15,w24],[w73,w83,w1,w15,w24],[w73,w39,w1,w15,w24],[w9,w118,w39,w15,w24],[w66,w4,w1,w108,w24],[w119,w4,w1,w108,w24],[w4,w1,w108,w24,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_8 : LevelN true s8_T 4 s8_d_4_8 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 2 [22263]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_9 : List (List Nat) := [[w9,w41,w1,w15,w24],[w120,w9,w4,w1,w24],[w9,w78,w36,w15,w24],[w9,w78,w37,w15,w24],[w66,w35,w1,w15,w24],[w9,w79,w36,w15,w24],[w9,w79,w37,w15,w24],[w9,w110,w79,w15,w24],[w9,w121,w79,w15,w24],[w4,w37,w70,w15,w24],[w9,w122,w4,w15,w24],[w66,w123,w4,w1,w24],[w66,w9,w101,w1,w24],[w66,w9,w4,w102,w24],[w123,w124,w1,w15,w24],[w125,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_9 : LevelN true s8_T 4 s8_d_4_9 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 5 [1706088013158687]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_10 : List (List Nat) := [[w40,w4,w15,w24,w49],[w126,w40,w4,w15,w24],[w56,w127,w1,w15,w24],[w128,w127,w4,w15,w24],[w56,w40,w53,w15,w24],[w38,w53,w4,w15,w24],[w40,w129,w4,w15,w24],[w69,w1,w15,w24,w130],[w38,w131,w1,w15,w24],[w38,w132,w1,w15,w24],[w128,w38,w4,w15,w24],[w66,w38,w4,w1,w24],[w39,w17,w15,w24,w130],[w82,w1,w15,w24,w130],[w128,w40,w83,w15,w24],[w128,w40,w39,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_10 : LevelN true s8_T 4 s8_d_4_10 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 6 [30031059814]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_11 : List (List Nat) := [[w40,w39,w4,w15,w24],[w40,w39,w15,w24],[w128,w133,w4,w15,w24],[w134,w40,w4,w15,w24],[w40,w79,w1,w15,w24],[w40,w4,w37,w15,w24],[w41,w1,w15,w24,w130],[w135,w136,w1,w15,w24],[w4,w137,w138,w15,w24],[w129,w4,w138,w15,w24],[w139,w4,w17,w15,w24],[w4,w138,w15,w24,w68],[w140,w4,w138,w15,w24],[w4,w17,w138,w24,w44],[w66,w4,w17,w138,w24],[w128,w83,w138,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_11 : LevelN true s8_T 4 s8_d_4_11 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 7 [12404415558382054]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_12 : List (List Nat) := [[w128,w39,w138,w15,w24],[w128,w4,w42,w15,w24],[w4,w138,w75,w15,w24],[w134,w4,w138,w15,w24],[w4,w1,w138,w141,w44],[w4,w142,w138,w15,w24],[w79,w1,w138,w15,w24],[w101,w1,w138,w15,w24],[w4,w102,w138,w15,w24],[w31,w143,w1,w15,w24],[w56,w143,w1,w15,w24],[w143,w4,w17,w15,w24],[w128,w143,w4,w15,w24],[w144,w4,w1,w15,w24],[w43,w4,w1,w15,w145],[w4,w146,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_12 : LevelN true s8_T 4 s8_d_4_12 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 4 [11835340559]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_13 : List (List Nat) := [[w128,w4,w147,w15,w24],[w4,w147,w1,w24,w44],[w66,w4,w147,w1,w24],[w43,w69,w1,w15,w24],[w43,w39,w17,w15,w24],[w43,w128,w4,w17,w44],[w148,w149,w1,w15,w24],[w66,w148,w4,w1,w24],[w43,w66,w97,w1,w24],[w43,w82,w1,w15,w24],[w43,w39,w1,w15,w44],[w43,w150,w39,w1,w15],[w43,w4,w1,w75,w44],[w43,w41,w1,w15,w24],[w43,w134,w4,w1,w44],[w66,w151,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_13 : LevelN true s8_T 4 s8_d_4_13 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 9 [13978227624045367661,15]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_14 : List (List Nat) := [[w4,w102,w71,w15,w24],[w46,w4,w152,w17,w24],[w153,w4,w1,w15,w24],[w154,w4,w1,w15,w49],[w4,w155,w1,w15,w24],[w51,w4,w152,w1,w24],[w154,w52,w4,w1,w15],[w53,w4,w156,w15,w24],[w154,w27,w1,w15,w24],[w4,w1,w15,w157,w49],[w52,w4,w1,w15,w157],[w158,w51,w4,w1,w24],[w2,w69,w1,w15,w24],[w159,w2,w4,w1,w15],[w2,w82,w1,w15,w24],[w52,w2,w39,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_14 : LevelN true s8_T 4 s8_d_4_14 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 1 [1]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_15 : List (List Nat) := [[w2,w39,w17,w15,w24],[w31,w2,w51,w1,w24],[w160,w2,w51,w1,w24],[w161,w2,w1,w15,w24],[w31,w2,w32,w1,w24],[w56,w2,w53,w15,w68],[w162,w105,w53,w15,w24],[w163,w53,w39,w15,w24],[w2,w41,w1,w15,w24],[w134,w2,w4,w164,w24],[w128,w2,w39,w164,w24],[w2,w69,w1,w164,w24],[w2,w26,w1,w164,w24],[w33,w2,w12,w1,w24],[w34,w2,w1,w15,w24],[w94,w60,w2,w17,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_15 : LevelN true s8_T 4 s8_d_4_15 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 7 [580824670448061517]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_16 : List (List Nat) := [[w94,w2,w95,w15,w68],[w33,w2,w4,w17,w24],[w2,w39,w137,w15,w24],[w165,w2,w1,w15,w24],[w166,w129,w4,w15,w24],[w129,w4,w167,w15,w24],[w129,w2,w20,w15,w24],[w2,w4,w1,w62,w68],[w168,w4,w1,w15,w24],[w169,w4,w1,w15,w68],[w69,w1,w170,w15,w24],[w4,w1,w171,w15,w24],[w26,w1,w170,w15,w24],[w169,w72,w4,w1,w15],[w39,w17,w170,w15,w24],[w169,w172,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_16 : LevelN true s8_T 4 s8_d_4_16 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 2 [96]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_17 : List (List Nat) := [[w4,w1,w15,w173,w68],[w72,w4,w1,w15,w173],[w162,w69,w1,w15,w24],[w162,w26,w1,w15,w24],[w174,w4,w17,w15,w24],[w162,w39,w17,w15,w24],[w2,w41,w17,w15,w24],[w175,w2,w4,w1,w15],[w2,w69,w1,w15,w68],[w2,w4,w37,w15,w68],[w2,w4,w1,w75,w68],[w2,w39,w17,w15,w68],[w2,w39,w1,w15,w68],[w2,w79,w1,w15,w68],[w72,w2,w69,w1,w15],[w176,w69,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_17 : LevelN true s8_T 4 s8_d_4_17 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 0 []) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_18 : List (List Nat) := [[w177,w69,w1,w15,w24],[w72,w2,w39,w17,w15],[w72,w2,w39,w1,w15],[w72,w2,w79,w1,w15],[w2,w178,w17,w15,w24],[w179,w39,w17,w15,w24],[w179,w4,w17,w75,w24],[w163,w39,w17,w15,w24],[w2,w39,w102,w15,w24],[w2,w39,w17,w75,w24],[w2,w39,w17,w180,w24],[w181,w2,w39,w17,w24],[w2,w39,w17,w24,w44],[w66,w2,w39,w17,w24],[w2,w78,w17,w37,w24],[w2,w79,w182,w1,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_18 : LevelN true s8_T 4 s8_d_4_18 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 5 [50590474511]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_19 : List (List Nat) := [[w183,w184,w1,w15,w24],[w74,w2,w97,w1,w24],[w66,w2,w185,w1,w24],[w2,w186,w1,w15,w24],[w2,w51,w20,w1,w24],[w128,w2,w187,w15,w24],[w128,w2,w188,w15,w24],[w134,w2,w20,w15,w24],[w59,w2,w41,w15,w24],[w2,w189,w1,w15,w24],[w82,w1,w190,w15,w24],[w191,w82,w1,w15,w24],[w163,w39,w65,w15,w24],[w128,w2,w82,w15,w24],[w2,w82,w15,w24,w192],[w193,w2,w194,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_19 : LevelN true s8_T 4 s8_d_4_19 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 5 [202132599]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_20 : List (List Nat) := [[w2,w195,w1,w15,w24],[w2,w196,w1,w15,w24],[w197,w4,w1,w15,w24],[w179,w69,w1,w15,w24],[w163,w118,w39,w15,w24],[w163,w69,w1,w15,w24],[w163,w198,w1,w15,w24],[w2,w199,w1,w15,w24],[w2,w39,w142,w15,w24],[w193,w2,w39,w15,w24],[w128,w2,w194,w15,w24],[w128,w2,w39,w182,w24],[w2,w200,w1,w180,w24],[w2,w39,w201,w15,w24],[w2,w39,w202,w15,w24],[w2,w4,w1,w203,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_20 : LevelN true s8_T 4 s8_d_4_20 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 2 [3084]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_21 : List (List Nat) := [[w41,w1,w15,w204,w24],[w134,w45,w4,w15,w24],[w134,w4,w205,w15,w24],[w206,w41,w1,w15,w24],[w66,w2,w41,w1,w24],[w207,w41,w1,w15,w24],[w208,w41,w1,w15,w24],[w2,w41,w1,w209,w24],[w181,w2,w41,w1,w24],[w2,w41,w1,w24,w44],[w120,w2,w210,w1,w24],[w2,w211,w1,w15,w24],[w2,w212,w1,w15,w24],[w120,w2,w79,w1,w24],[w66,w2,w210,w1,w24],[w66,w2,w79,w102,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_21 : LevelN true s8_T 4 s8_d_4_21 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 4 [67772676367]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_22 : List (List Nat) := [[w2,w79,w1,w213,w24],[w2,w4,w214,w15,w24],[w66,w215,w4,w102,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_22 : LevelN true s8_T 4 s8_d_4_22 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 0 []) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_d_4 : List (List Nat) := ((((s8_d_4_0 ++ s8_d_4_1) ++ (s8_d_4_2 ++ (s8_d_4_3 ++ s8_d_4_4))) ++ ((s8_d_4_5 ++ (s8_d_4_6 ++ s8_d_4_7)) ++ (s8_d_4_8 ++ (s8_d_4_9 ++ s8_d_4_10)))) ++ (((s8_d_4_11 ++ (s8_d_4_12 ++ s8_d_4_13)) ++ (s8_d_4_14 ++ (s8_d_4_15 ++ s8_d_4_16))) ++ ((s8_d_4_17 ++ (s8_d_4_18 ++ s8_d_4_19)) ++ (s8_d_4_20 ++ (s8_d_4_21 ++ s8_d_4_22)))))
set_option maxRecDepth 16384 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s8_l_4_0 s8_l_4_1) (LevelN_append s8_l_4_2 (LevelN_append s8_l_4_3 s8_l_4_4))) (LevelN_append (LevelN_append s8_l_4_5 (LevelN_append s8_l_4_6 s8_l_4_7)) (LevelN_append s8_l_4_8 (LevelN_append s8_l_4_9 s8_l_4_10)))) (LevelN_append (LevelN_append (LevelN_append s8_l_4_11 (LevelN_append s8_l_4_12 s8_l_4_13)) (LevelN_append s8_l_4_14 (LevelN_append s8_l_4_15 s8_l_4_16))) (LevelN_append (LevelN_append s8_l_4_17 (LevelN_append s8_l_4_18 s8_l_4_19)) (LevelN_append s8_l_4_20 (LevelN_append s8_l_4_21 s8_l_4_22)))))
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 355 = s8_d_4.length := by decide +kernel
def s8_d_5_0 : List (List Nat) := [[w29,w2,w27,w1,w15,w24],[w2,w27,w1,w15,w24],[w216,w4,w1,w47,w15,w24],[w46,w4,w1,w47,w15,w24],[w118,w4,w1,w47,w15,w24],[w4,w1,w47,w15,w24,w49],[w126,w4,w1,w47,w15,w24],[w52,w4,w1,w47,w15,w24],[w56,w53,w1,w47,w15,w24],[w53,w4,w17,w47,w15,w24],[w128,w53,w4,w47,w15,w24],[w29,w53,w4,w1,w15,w24],[w111,w4,w1,w47,w15,w24],[w217,w4,w1,w47,w15,w24],[w56,w12,w1,w47,w15,w24],[w29,w12,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_0 : LevelN true s8_T 5 s8_d_5_0 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 58 [13489155424061178811,11345690956190653235,14699943255971270128,13677726030298535121,11315594092137483123,15063961429339014125,20779231]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_1 : List (List Nat) := [[w66,w12,w4,w1,w47,w24],[w56,w95,w1,w47,w15,w24],[w129,w4,w1,w47,w15,w24],[w57,w95,w4,w1,w15,w24],[w57,w4,w1,w15,w24],[w60,w4,w1,w47,w15,w24],[w95,w4,w17,w47,w15,w24],[w59,w95,w4,w47,w15,w24],[w29,w95,w4,w1,w15,w24],[w4,w218,w1,w47,w15,w24],[w4,w1,w47,w62,w15,w24],[w56,w4,w17,w47,w15,w24],[w56,w59,w4,w47,w15,w24],[w56,w29,w4,w1,w15,w24],[w105,w4,w1,w47,w15,w24],[w25,w4,w17,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_1 : LevelN true s8_T 5 s8_d_5_1 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 47 [68463088619934219,1097421669634605090,4322355095825135319,10444288405930194640,8055165755]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_2 : List (List Nat) := [[w25,w4,w1,w15,w24],[w4,w76,w1,w47,w15,w24],[w4,w1,w47,w15,w24,w68],[w140,w4,w1,w47,w15,w24],[w72,w4,w1,w47,w15,w24],[w4,w17,w65,w47,w15,w24],[w128,w4,w17,w47,w15,w24],[w29,w4,w17,w1,w15,w24],[w66,w4,w17,w1,w47,w24],[w216,w4,w17,w47,w15,w24],[w105,w4,w17,w47,w15,w24],[w25,w4,w17,w15,w24],[w4,w76,w17,w47,w15,w24],[w4,w17,w47,w15,w24,w68],[w140,w4,w17,w47,w15,w24],[w72,w4,w17,w47,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_2 : LevelN true s8_T 5 s8_d_5_2 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 113 [8799960004907021303,18176264655389857552,17346211047397789651,148338433457078243,2238658042527685663,2243072023820956605,16624619066433290,8591462310757254128,8750360999892091471,18189787586328790807,8013297160428527574,17329634770769506062,78796075397160844,18507889519]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_3 : List (List Nat) := [[w29,w4,w17,w15,w24],[w66,w4,w17,w47,w24],[w29,w59,w4,w15,w24],[w106,w4,w1,w47,w15,w24],[w128,w4,w65,w47,w15,w24],[w73,w4,w65,w1,w15,w24],[w73,w4,w1,w15,w24],[w74,w4,w1,w47,w15,w24],[w29,w4,w65,w1,w15,w24],[w128,w83,w1,w47,w15,w24],[w128,w39,w1,w47,w15,w24],[w39,w4,w1,w47,w15,w24],[w39,w1,w47,w15,w24],[w128,w4,w1,w54,w15,w24],[w4,w1,w54,w15,w24],[w4,w1,w47,w75,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_3 : LevelN true s8_T 5 s8_d_5_3 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 89 [12750137984029291391,1333037933206946048,7273563766058745617,1463659922203939296,17294154649522468223,14916521324525375757,792634973233528058,850324910283622271,14771559827741501567,17303392864437282943,225]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_4 : List (List Nat) := [[w128,w29,w4,w1,w15,w24],[w29,w4,w1,w219,w15,w24],[w29,w4,w1,w15,w24],[w29,w27,w1,w47,w15,w24],[w27,w1,w47,w15,w24],[w220,w29,w4,w1,w15,w24],[w29,w77,w1,w15,w24],[w29,w27,w4,w1,w15,w24],[w29,w27,w1,w15,w24],[w84,w29,w4,w1,w15,w24],[w29,w4,w1,w28,w15,w24],[w29,w4,w1,w141,w15,w24],[w29,w66,w4,w1,w15,w24],[w109,w4,w1,w47,w15,w24],[w134,w4,w1,w47,w15,w24],[w88,w4,w1,w141,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_4 : LevelN true s8_T 5 s8_d_5_4 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 84 [9623969981210418,3463042761094070579,3679213241640268643,17545811084836614927,9227303894182022260,17526900982282380035,12805535287328589837,797067836074610481,17344909274515452641,7405247334938637]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_5 : List (List Nat) := [[w88,w4,w1,w15,w24],[w66,w4,w1,w47,w141,w24],[w66,w78,w1,w47,w15,w24],[w66,w79,w1,w47,w15,w24],[w79,w4,w1,w47,w15,w24],[w79,w1,w47,w15,w24],[w4,w37,w1,w47,w15,w24],[w53,w4,w1,w15,w24,w92],[w53,w4,w15,w24,w92],[w94,w4,w15,w24,w92],[w12,w4,w1,w15,w24,w92],[w31,w4,w1,w15,w24,w92],[w95,w4,w1,w15,w24,w92],[w56,w4,w1,w15,w24,w92],[w96,w4,w1,w15,w24,w92],[w93,w4,w1,w15,w24,w92]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_5 : LevelN true s8_T 5 s8_d_5_5 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 60 [16212996832437633247,816543214954718449,14945210695954118223,16081794891989184974,13366678415672737664,70650264251220223,1133640450800860239,18252967303962412272,2954465287831360]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_6 : List (List Nat) := [[w4,w17,w1,w15,w24,w92],[w21,w4,w1,w15,w24,w92],[w4,w65,w1,w15,w24,w92],[w128,w4,w1,w15,w24,w92],[w4,w1,w141,w15,w24,w92],[w4,w1,w15,w24,w92,w44],[w66,w4,w1,w15,w24,w92],[w150,w4,w1,w15,w24,w92],[w4,w1,w221,w15,w24,w92],[w4,w1,w15,w24,w92,w222],[w119,w4,w1,w15,w24,w92],[w223,w4,w1,w15,w24,w92],[w9,w216,w4,w1,w15,w24],[w9,w46,w4,w1,w15,w24],[w9,w118,w4,w1,w15,w24],[w9,w4,w1,w15,w24,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_6 : LevelN true s8_T 5 s8_d_5_6 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 50 [18338652185393888383,12817496309868060663,16793359720403498239,3386883803648167408,1004348956516988848,1004354396365774073,4273757515628452706,50]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_7 : List (List Nat) := [[w126,w9,w4,w1,w15,w24],[w9,w52,w4,w1,w15,w24],[w31,w9,w53,w1,w15,w24],[w56,w9,w53,w1,w15,w24],[w9,w53,w4,w17,w15,w24],[w9,w53,w4,w65,w15,w24],[w128,w9,w53,w4,w15,w24],[w9,w216,w53,w4,w15,w24],[w9,w46,w53,w4,w15,w24],[w9,w118,w53,w4,w15,w24],[w9,w53,w4,w15,w24,w49],[w126,w9,w53,w4,w15,w24],[w9,w52,w53,w4,w15,w24],[w31,w9,w53,w15,w24],[w56,w9,w53,w15,w24],[w9,w53,w4,w141,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_7 : LevelN true s8_T 5 s8_d_5_7 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 95 [14776049861046528015,2518413450590334980,16136665612347103551,1006905927232894496,17987622128331981698,17307772090170865376,218721382405487117,515926174556884471,9162845069428454192,14829528900655589625,4682860501476275968,17510189823073292237,33]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_8 : List (List Nat) := [[w66,w9,w53,w4,w15,w24],[w9,w94,w12,w15,w24],[w9,w94,w95,w15,w24],[w9,w94,w4,w141,w15,w24],[w66,w9,w94,w4,w15,w24],[w9,w111,w4,w1,w15,w24],[w217,w9,w4,w1,w15,w24],[w56,w9,w12,w1,w15,w24],[w66,w9,w12,w4,w1,w24],[w9,w4,w137,w1,w15,w24],[w9,w4,w1,w15,w24,w107],[w9,w4,w1,w15,w224,w24],[w31,w9,w95,w1,w15,w24],[w66,w31,w9,w4,w1,w24],[w95,w4,w112,w1,w15,w24],[w4,w112,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_8 : LevelN true s8_T 5 s8_d_5_8 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 84 [8291442692654757007,11203187427713333147,6410370776560897843,3931450012492689894,3477609391243070963,13046695783687124879,10309093534458765062,7724512348182476467,18111492339517043039,18092648239398369679,35652911]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_9 : List (List Nat) := [[w56,w9,w95,w1,w15,w24],[w9,w129,w4,w1,w15,w24],[w9,w60,w4,w1,w15,w24],[w9,w4,w218,w1,w15,w24],[w9,w4,w1,w62,w15,w24],[w9,w105,w4,w1,w15,w24],[w9,w4,w76,w1,w15,w24],[w9,w4,w1,w15,w24,w68],[w140,w9,w4,w1,w15,w24],[w9,w72,w4,w1,w15,w24],[w128,w9,w4,w17,w15,w24],[w9,w4,w17,w1,w24,w44],[w66,w9,w4,w17,w1,w24],[w9,w97,w1,w15,w24],[w9,w4,w1,w15,w24,w98],[w9,w4,w1,w15,w99,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_9 : LevelN true s8_T 5 s8_d_5_9 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 63 [10314914865646359282,9189610373471306230,9160634135099535900,1231223315106533181,9194961866350201151,17409635164330883518,16081878301800365893,68496]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_10 : List (List Nat) := [[w21,w9,w4,w65,w15,w24],[w66,w21,w9,w4,w1,w24],[w4,w65,w1,w54,w15,w24],[w9,w106,w4,w1,w15,w24],[w128,w9,w4,w65,w15,w24],[w9,w74,w4,w1,w15,w24],[w128,w73,w4,w1,w15,w24],[w128,w9,w83,w1,w15,w24],[w128,w9,w39,w1,w15,w24],[w9,w39,w4,w1,w15,w24],[w9,w39,w1,w15,w24],[w9,w4,w1,w75,w15,w24],[w4,w1,w141,w15,w108,w24],[w4,w1,w15,w108,w24],[w109,w9,w4,w1,w15,w24],[w134,w9,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_10 : LevelN true s8_T 5 s8_d_5_10 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 53 [5042974982522730095,2069671382704254978,4435883519646877938,6876802354307336239,16080436069021396837,13897962217620238512,4549183357317877247,667453]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_11 : List (List Nat) := [[w66,w9,w4,w1,w141,w24],[w9,w4,w1,w141,w24,w44],[w9,w4,w142,w1,w15,w24],[w66,w9,w78,w1,w15,w24],[w66,w9,w79,w1,w15,w24],[w9,w79,w4,w1,w15,w24],[w9,w79,w1,w15,w24],[w66,w9,w4,w36,w15,w24],[w66,w9,w4,w37,w15,w24],[w9,w4,w37,w1,w15,w24],[w9,w4,w37,w15,w24],[w66,w150,w9,w4,w1,w24],[w123,w4,w1,w15,w24],[w9,w101,w1,w15,w24],[w9,w4,w102,w1,w15,w24],[w9,w4,w102,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_11 : LevelN true s8_T 5 s8_d_5_11 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 88 [2202074335103914738,17536187851177785009,13226846637822586802,16793349850060142262,12898185525941297003,1016955831267139356,2241940552809562527,8502003597675801075,8223802786261569015,17730409044427120407,8150722678421916173,17399407583853351197,117]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_12 : List (List Nat) := [[w225,w2,w226,w1,w15,w24],[w2,w226,w1,w15,w24],[w216,w4,w1,w15,w24,w130],[w46,w4,w1,w15,w24,w130],[w4,w1,w15,w24,w130,w49],[w126,w4,w1,w15,w24,w130],[w127,w53,w4,w1,w15,w24],[w127,w4,w1,w15,w24],[w56,w53,w1,w15,w24,w130],[w53,w4,w17,w15,w24,w130],[w128,w53,w4,w15,w24,w130],[w40,w53,w4,w15,w24],[w217,w4,w1,w15,w24,w130],[w56,w12,w1,w15,w24,w130],[w40,w12,w4,w1,w15,w24],[w66,w12,w4,w1,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_12 : LevelN true s8_T 5 s8_d_5_12 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 66 [7724547899684766571,17439662766100975088,1005300180144414801,3899904031913013310,3479593333231057856,5908211511218647520,15136017881522714803,923]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_13 : List (List Nat) := [[w129,w4,w1,w15,w24,w130],[w60,w4,w1,w15,w24,w130],[w40,w95,w4,w1,w15,w24],[w56,w40,w4,w1,w15,w24],[w105,w4,w1,w15,w24,w130],[w4,w1,w15,w24,w130,w68],[w140,w4,w1,w15,w24,w130],[w38,w4,w17,w1,w15,w24],[w38,w4,w1,w15,w24],[w128,w4,w17,w15,w24,w130],[w66,w4,w17,w1,w24,w130],[w74,w4,w1,w15,w24,w130],[w128,w83,w1,w15,w24,w130],[w128,w39,w1,w15,w24,w130],[w39,w4,w1,w15,w24,w130],[w39,w1,w15,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_13 : LevelN true s8_T 5 s8_d_5_13 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 66 [17298240097063271174,3602987386691550733,18005636570073850079,16203707367966158349,11482474523537707014,3556138074218819606,7205211845717582047,16603082078859165519,112949746]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_14 : List (List Nat) := [[w4,w1,w75,w15,w24,w130],[w128,w40,w4,w15,w24],[w40,w4,w1,w141,w15,w24],[w66,w40,w4,w1,w15,w24],[w134,w4,w1,w15,w24,w130],[w135,w4,w1,w15,w24],[w66,w78,w1,w15,w24,w130],[w66,w79,w1,w15,w24,w130],[w79,w4,w1,w15,w24,w130],[w79,w1,w15,w24,w130],[w4,w37,w1,w15,w24,w130],[w12,w4,w1,w138,w15,w24],[w31,w4,w1,w138,w15,w24],[w95,w4,w1,w138,w15,w24],[w56,w4,w1,w138,w15,w24],[w4,w17,w138,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_14 : LevelN true s8_T 5 s8_d_5_14 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 62 [16140353460980936927,5710002578531741936,8002316656913805326,17909125008604585777,17416294219248602893,16070797163572718489,9651991094186936816,13398490412022493184,3231]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_15 : List (List Nat) := [[w128,w4,w138,w15,w24],[w4,w1,w138,w141,w15,w24],[w4,w1,w138,w15,w24,w44],[w66,w4,w1,w138,w15,w24],[w150,w4,w1,w138,w15,w24],[w53,w143,w4,w1,w15,w24],[w143,w4,w1,w15,w24],[w43,w216,w4,w1,w15,w24],[w43,w46,w4,w1,w15,w24],[w43,w4,w1,w15,w24,w49],[w43,w126,w4,w1,w15,w24],[w43,w31,w53,w1,w15,w24],[w43,w56,w53,w1,w15,w24],[w43,w53,w4,w17,w15,w24],[w43,w128,w53,w4,w15,w24],[w43,w217,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_15 : LevelN true s8_T 5 s8_d_5_15 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 76 [11457722459543698847,18041157229209490938,135051526929530809,576988297934449143,5533803273704640415,12667584290946466508,13112982389080652992,145786574333673951,923711824112319410,17561206394823901663,27555]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_16 : List (List Nat) := [[w43,w56,w12,w1,w15,w24],[w43,w66,w12,w4,w1,w24],[w43,w4,w137,w1,w15,w24],[w43,w4,w1,w15,w24,w107],[w43,w31,w95,w1,w15,w24],[w43,w66,w31,w4,w1,w24],[w43,w129,w4,w1,w15,w24],[w43,w60,w4,w1,w15,w24],[w4,w17,w147,w1,w15,w24],[w4,w147,w1,w15,w24],[w43,w105,w4,w1,w15,w24],[w43,w4,w1,w15,w24,w68],[w43,w140,w4,w1,w15,w24],[w43,w128,w4,w17,w15,w24],[w43,w4,w17,w1,w24,w44],[w43,w66,w4,w17,w1,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_16 : LevelN true s8_T 5 s8_d_5_16 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 51 [11461082713339279553,13524379101384061803,17370911116068136246,17438502077278052138,12614896953258275753,18185354559524462355,12022919453]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_17 : List (List Nat) := [[w148,w4,w1,w15,w24],[w43,w97,w1,w15,w24],[w43,w4,w1,w15,w24,w98],[w43,w66,w21,w4,w1,w24],[w43,w74,w4,w1,w15,w24],[w43,w4,w65,w1,w15,w44],[w43,w128,w83,w1,w15,w24],[w43,w128,w39,w1,w15,w24],[w43,w39,w4,w1,w15,w24],[w43,w39,w1,w15,w24],[w43,w4,w1,w75,w15,w24],[w43,w128,w4,w1,w15,w44],[w43,w128,w150,w4,w1,w15],[w43,w134,w4,w1,w15,w24],[w43,w4,w1,w141,w44],[w43,w4,w142,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_17 : LevelN true s8_T 5 s8_d_5_17 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 84 [1287766778904358796,1783726287434610888,12649627418991374097,13536123174114910005,12944453847268421407,4543070970583981675,17527753215781627379,2380785609855070314,17685489493347352223,8860134151441506134,37691413]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_18 : List (List Nat) := [[w43,w66,w78,w1,w15,w24],[w43,w66,w79,w1,w15,w24],[w43,w79,w4,w1,w15,w24],[w43,w79,w1,w15,w24],[w43,w4,w37,w1,w15,w24],[w43,w101,w1,w15,w24],[w43,w4,w102,w1,w15,w24],[w43,w4,w102,w15,w24],[w216,w4,w152,w1,w15,w24],[w46,w4,w152,w1,w15,w24],[w118,w4,w152,w1,w15,w24],[w4,w152,w1,w15,w24,w49],[w126,w4,w152,w1,w15,w24],[w52,w4,w152,w1,w15,w24],[w56,w53,w152,w1,w15,w24],[w154,w53,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_18 : LevelN true s8_T 5 s8_d_5_18 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 57 [2159110000833733087,17730421182250576752,1103682491857887072,2094769697099587362,17724390819760656657,17369200689634211360,201636169516016157,14799470431]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_19 : List (List Nat) := [[w53,w4,w152,w17,w15,w24],[w128,w53,w4,w152,w15,w24],[w154,w4,w1,w15,w24],[w53,w4,w1,w15,w24,w157],[w158,w216,w4,w1,w15,w24],[w158,w46,w4,w1,w15,w24],[w158,w118,w4,w1,w15,w24],[w158,w4,w1,w15,w24,w49],[w126,w158,w4,w1,w15,w24],[w158,w52,w4,w1,w15,w24],[w31,w158,w53,w1,w15,w24],[w56,w158,w53,w1,w15,w24],[w158,w53,w4,w17,w15,w24],[w128,w158,w53,w4,w15,w24],[w105,w2,w53,w1,w15,w24],[w46,w2,w216,w4,w1,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_19 : LevelN true s8_T 5 s8_d_5_19 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 52 [9375914669023883531,1225316649294503411,2157241816684821167,16078056943872814930,3484386451526978337,2349115610099]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_20 : List (List Nat) := [[w216,w4,w227,w1,w15,w24],[w228,w216,w4,w1,w15,w24],[w105,w2,w216,w1,w15,w24],[w2,w4,w1,w15,w24,w229],[w230,w2,w4,w1,w15,w24],[w56,w2,w216,w1,w15,w24],[w2,w216,w4,w15,w24,w192],[w128,w2,w216,w4,w15,w24],[w66,w2,w216,w4,w1,w24],[w31,w46,w2,w53,w1,w24],[w46,w2,w53,w4,w17,w24],[w46,w2,w20,w1,w15,w24],[w2,w4,w1,w15,w24,w145],[w231,w2,w4,w1,w15,w24],[w56,w46,w2,w1,w15,w24],[w46,w2,w4,w17,w1,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_20 : LevelN true s8_T 5 s8_d_5_20 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 24 [17633095959057662466,5693076676547656453,318624384]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_21 : List (List Nat) := [[w46,w2,w4,w15,w24,w192],[w128,w46,w2,w4,w15,w24],[w106,w2,w53,w1,w15,w24],[w2,w118,w4,w1,w15,w49],[w232,w2,w4,w1,w15,w24],[w31,w2,w118,w1,w15,w24],[w126,w2,w4,w1,w15,w49],[w56,w2,w53,w1,w15,w49],[w128,w2,w53,w4,w15,w49],[w4,w1,w15,w24,w49,w233],[w234,w4,w1,w15,w24,w49],[w2,w4,w17,w15,w24,w49],[w59,w2,w4,w15,w24,w49],[w2,w4,w65,w1,w15,w49],[w128,w2,w4,w1,w15,w49],[w2,w4,w1,w235,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_21 : LevelN true s8_T 5 s8_d_5_21 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 20 [17450654412280111184,2306030969699577624,32]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_22 : List (List Nat) := [[w2,w53,w39,w1,w15,w24],[w126,w52,w2,w4,w1,w15],[w126,w236,w4,w1,w15,w24],[w126,w237,w4,w1,w15,w24],[w126,w2,w39,w1,w15,w24],[w2,w39,w1,w15,w24],[w2,w4,w1,w238,w15,w24],[w126,w2,w4,w17,w15,w24],[w126,w59,w2,w4,w15,w24],[w2,w51,w53,w4,w1,w24],[w56,w52,w2,w53,w1,w15],[w128,w52,w2,w53,w4,w15],[w2,w51,w4,w1,w15,w24],[w2,w51,w4,w1,w24],[w31,w52,w2,w1,w15,w24],[w128,w52,w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_22 : LevelN true s8_T 5 s8_d_5_22 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 49 [503188227762486198,9059947649623109730,17599893749608054022,3593736171659708941,17894438444445172722,2157758051455546141,477330535491]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_23 : List (List Nat) := [[w2,w53,w1,w15,w24,w107],[w31,w2,w53,w15,w24,w192],[w128,w31,w2,w53,w15,w24],[w66,w31,w2,w53,w1,w24],[w56,w2,w53,w17,w15,w24],[w56,w59,w2,w53,w15,w24],[w56,w2,w53,w15,w24,w192],[w56,w128,w2,w53,w15,w24],[w53,w4,w17,w170,w15,w24],[w162,w53,w4,w17,w15,w24],[w105,w2,w53,w17,w15,w24],[w2,w53,w4,w15,w24,w68],[w140,w2,w53,w4,w15,w24],[w66,w2,w53,w4,w17,w24],[w2,w53,w4,w15,w24,w239],[w2,w53,w4,w240,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_23 : LevelN true s8_T 5 s8_d_5_23 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 39 [16070014392611423119,9669755948835665201,8159251215361576144,17037994747786375647,18357975257165738463,8973]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_24 : List (List Nat) := [[w128,w179,w53,w4,w15,w24],[w128,w163,w53,w4,w15,w24],[w128,w2,w53,w39,w15,w24],[w2,w53,w4,w75,w15,w24],[w2,w4,w1,w15,w241,w24],[w242,w2,w4,w1,w15,w24],[w109,w2,w53,w1,w15,w24],[w134,w2,w53,w4,w15,w24],[w2,w32,w4,w1,w15,w24],[w2,w110,w4,w1,w15,w24],[w2,w53,w79,w1,w15,w24],[w2,w95,w1,w209,w24],[w128,w2,w4,w164,w15,w24],[w2,w4,w1,w15,w24,w243],[w244,w2,w4,w1,w15,w24],[w2,w4,w1,w164,w141,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_24 : LevelN true s8_T 5 s8_d_5_24 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 51 [2324619641272583148,4920451887921118496,17776186150475734517,868661884520345650,11259028873202572134,13299872]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_25 : List (List Nat) := [[w66,w2,w4,w1,w164,w24],[w128,w2,w4,w164,w24],[w2,w4,w1,w245,w164,w24],[w2,w4,w1,w164,w24,w243],[w244,w2,w4,w1,w164,w24],[w246,w2,w4,w1,w164,w24],[w2,w12,w1,w15,w24,w247],[w2,w95,w1,w15,w24,w247],[w2,w39,w1,w15,w24,w247],[w2,w4,w17,w15,w24,w247],[w2,w4,w1,w248,w15,w24],[w249,w2,w4,w1,w15,w24],[w94,w2,w111,w1,w15,w24],[w128,w94,w2,w12,w15,w24],[w66,w94,w2,w12,w1,w24],[w2,w95,w39,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_25 : LevelN true s8_T 5 s8_d_5_25 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 45 [720578616529387579,12626862842515861258,18017859824012818702,17658362613509225750,52745905303648016]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_26 : List (List Nat) := [[w94,w129,w2,w95,w15,w24],[w94,w60,w2,w1,w15,w24],[w94,w2,w95,w17,w15,w24],[w128,w94,w2,w95,w15,w24],[w94,w2,w216,w17,w15,w24],[w94,w2,w4,w15,w24,w68],[w140,w94,w2,w4,w15,w24],[w66,w94,w2,w4,w17,w24],[w128,w94,w2,w39,w15,w24],[w94,w2,w4,w75,w15,w24],[w2,w4,w1,w15,w250,w24],[w134,w94,w2,w4,w15,w24],[w33,w2,w4,w1,w15,w24],[w94,w2,w79,w1,w15,w24],[w251,w2,w4,w1,w15,w24],[w217,w2,w79,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_26 : LevelN true s8_T 5 s8_d_5_26 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 46 [15438173435153473292,1495409959472513463,13783890057208336267,12630912314635455616,13889095702501670956,2461561057721]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_27 : List (List Nat) := [[w2,w79,w1,w15,w24],[w2,w4,w114,w1,w15,w24],[w56,w66,w2,w12,w1,w24],[w252,w2,w4,w1,w15,w24],[w106,w2,w12,w1,w15,w24],[w74,w2,w12,w4,w1,w24],[w2,w253,w4,w1,w15,w24],[w2,w200,w4,w1,w15,w24],[w2,w12,w39,w1,w15,w24],[w2,w254,w4,w1,w15,w24],[w2,w255,w12,w1,w15,w24],[w2,w12,w4,w182,w1,w24],[w66,w2,w12,w79,w1,w24],[w256,w4,w137,w1,w15,w24],[w2,w4,w1,w15,w24,w257],[w258,w2,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_27 : LevelN true s8_T 5 s8_d_5_27 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 27 [2139455153329892123,2310509341159199444,640032]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_28 : List (List Nat) := [[w2,w4,w137,w15,w24,w192],[w128,w2,w4,w137,w15,w24],[w66,w2,w4,w137,w1,w24],[w2,w95,w1,w15,w24,w107],[w2,w79,w1,w15,w24,w107],[w2,w4,w115,w1,w15,w24],[w259,w2,w4,w1,w15,w24],[w2,w95,w79,w1,w15,w24],[w31,w260,w95,w1,w15,w24],[w31,w129,w2,w1,w15,w24],[w31,w60,w2,w95,w1,w24],[w66,w31,w2,w95,w1,w24],[w2,w4,w1,w261,w15,w24],[w31,w74,w2,w4,w1,w24],[w2,w4,w1,w15,w262,w24],[w31,w2,w263,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_28 : LevelN true s8_T 5 s8_d_5_28 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 25 [10313367645218529041,4746630640034464264,541251428]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_29 : List (List Nat) := [[w264,w2,w4,w1,w15,w24],[w31,w2,w39,w1,w15,w24],[w265,w2,w4,w1,w15,w24],[w31,w2,w255,w1,w15,w24],[w31,w2,w4,w182,w1,w24],[w66,w31,w2,w79,w1,w24],[w129,w4,w266,w1,w15,w24],[w60,w4,w266,w1,w15,w24],[w166,w95,w4,w1,w15,w24],[w95,w4,w1,w167,w15,w24],[w260,w129,w4,w1,w15,w24],[w260,w60,w4,w1,w15,w24],[w56,w129,w2,w1,w15,w24],[w56,w60,w2,w1,w15,w24],[w129,w267,w4,w1,w15,w24],[w129,w268,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_29 : LevelN true s8_T 5 s8_d_5_29 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 36 [452612051418704324,2157276661807177723,2157843273431844436,13476495993615399780]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_30 : List (List Nat) := [[w129,w2,w39,w1,w15,w24],[w269,w2,w4,w1,w15,w24],[w2,w4,w270,w1,w15,w24],[w129,w2,w4,w17,w15,w24],[w59,w129,w2,w4,w15,w24],[w60,w2,w79,w1,w15,w24],[w2,w117,w4,w1,w15,w24],[w60,w2,w4,w17,w1,w24],[w2,w4,w1,w271,w15,w24],[w105,w2,w95,w1,w15,w24],[w2,w95,w4,w1,w15,w68],[w2,w4,w272,w1,w15,w24],[w2,w20,w95,w1,w15,w24],[w56,w2,w39,w1,w15,w24],[w56,w2,w263,w1,w15,w24],[w56,w2,w4,w1,w273,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_30 : LevelN true s8_T 5 s8_d_5_30 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 35 [1653239995592477622,18159681318878134751,45110142913500735,640106975]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_31 : List (List Nat) := [[w274,w2,w4,w1,w15,w24],[w56,w2,w79,w1,w15,w24],[w275,w2,w4,w1,w15,w24],[w2,w4,w17,w1,w62,w24],[w276,w2,w4,w1,w15,w24],[w56,w2,w4,w1,w15,w68],[w277,w2,w4,w1,w15,w24],[w56,w2,w20,w1,w15,w24],[w216,w4,w1,w170,w15,w24],[w105,w4,w1,w170,w15,w24],[w4,w76,w1,w170,w15,w24],[w4,w1,w170,w15,w24,w68],[w140,w4,w1,w170,w15,w24],[w72,w4,w1,w170,w15,w24],[w128,w4,w17,w170,w15,w24],[w169,w4,w17,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_31 : LevelN true s8_T 5 s8_d_5_31 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 41 [17334623058146304724,7142133432354636829,3605766880182005872,79925442051260895,12690934704814026955,8516678088257580]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_32 : List (List Nat) := [[w66,w4,w17,w1,w170,w24],[w169,w4,w1,w15,w24],[w4,w17,w1,w15,w24,w173],[w162,w216,w4,w1,w15,w24],[w162,w105,w4,w1,w15,w24],[w162,w4,w76,w1,w15,w24],[w162,w4,w1,w15,w24,w68],[w140,w162,w4,w1,w15,w24],[w162,w72,w4,w1,w15,w24],[w128,w162,w4,w17,w15,w24],[w162,w4,w17,w1,w24,w44],[w66,w162,w4,w17,w1,w24],[w2,w4,w1,w15,w24,w278],[w105,w2,w4,w15,w24,w192],[w128,w105,w2,w4,w15,w24],[w66,w105,w2,w4,w1,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_32 : LevelN true s8_T 5 s8_d_5_32 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 47 [1225016504017424572,1094374868867174879,2160674349195849729,14074276022398689301,91512314747810305,1165325529574101471,3866780]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_33 : List (List Nat) := [[w140,w2,w4,w1,w15,w24],[w134,w2,w4,w17,w15,w24],[w74,w2,w4,w17,w1,w24],[w2,w4,w76,w1,w15,w68],[w134,w2,w4,w1,w15,w24],[w74,w2,w4,w1,w15,w24],[w140,w2,w4,w1,w15,w68],[w128,w2,w4,w17,w15,w68],[w66,w2,w4,w17,w1,w68],[w4,w1,w15,w24,w68,w279],[w280,w4,w1,w15,w24,w68],[w2,w281,w4,w1,w15,w24],[w2,w4,w65,w1,w15,w68],[w128,w2,w4,w1,w15,w68],[w2,w4,w1,w141,w15,w68],[w66,w2,w4,w1,w15,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_33 : LevelN true s8_T 5 s8_d_5_33 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 38 [17454588013392282656,4887567251709054929,16078905290230193965,17383659549092150353,4320288640530912541,149248351730]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_34 : List (List Nat) := [[w2,w69,w17,w1,w15,w24],[w2,w4,w17,w37,w15,w24],[w2,w4,w17,w1,w75,w24],[w140,w72,w2,w4,w1,w15],[w140,w176,w4,w1,w15,w24],[w140,w177,w4,w1,w15,w24],[w140,w2,w282,w1,w15,w24],[w140,w2,w69,w1,w15,w24],[w2,w69,w4,w1,w15,w24],[w2,w69,w1,w15,w24],[w140,w2,w4,w37,w15,w24],[w2,w4,w37,w1,w15,w24],[w140,w2,w4,w1,w75,w24],[w2,w4,w1,w75,w15,w24],[w2,w4,w1,w15,w24,w68],[w2,w26,w17,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_34 : LevelN true s8_T 5 s8_d_5_34 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 45 [2157364087623467487,2246154928761462677,3409752155722333998,2023838010990534131,4711291902571954883,10236105121255215583,2432509768661995999,11309754582922560447]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_35 : List (List Nat) := [[w128,w72,w2,w4,w17,w15],[w66,w72,w2,w4,w17,w1],[w2,w26,w1,w15,w24],[w128,w72,w2,w4,w1,w15],[w66,w72,w2,w4,w1,w15],[w128,w2,w4,w17,w15,w24],[w2,w263,w4,w17,w15,w24],[w283,w2,w4,w17,w15,w24],[w2,w4,w17,w24,w192,w44],[w66,w2,w4,w17,w24,w192],[w2,w39,w17,w1,w15,w24],[w128,w179,w4,w17,w15,w24],[w128,w163,w4,w17,w15,w24],[w128,w2,w83,w17,w15,w24],[w128,w2,w39,w17,w15,w24],[w2,w39,w4,w17,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_35 : LevelN true s8_T 5 s8_d_5_35 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 45 [16548741054022705631,107246784529964531,16091824783343694047,13790857068219008816,1253722513468694004,15835175679676604895,17708019723089862519,384935453]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_36 : List (List Nat) := [[w2,w39,w17,w15,w24],[w128,w2,w4,w102,w15,w24],[w128,w2,w4,w17,w284,w24],[w128,w2,w4,w17,w75,w24],[w128,w2,w4,w17,w24,w44],[w128,w66,w2,w4,w17,w24],[w66,w2,w4,w17,w1,w24],[w285,w2,w4,w17,w1,w24],[w2,w79,w17,w1,w15,w24],[w66,w2,w78,w17,w1,w24],[w66,w2,w79,w17,w1,w24],[w66,w2,w4,w182,w1,w24],[w66,w2,w4,w17,w36,w24],[w66,w2,w4,w17,w37,w24],[w286,w2,w287,w1,w15,w24],[w2,w287,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_36 : LevelN true s8_T 5 s8_d_5_36 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 57 [17771035239108264415,16097771750156263226,2160991007252806737,17825774084608348646,17421596635480303133,1418919412432496157,5052473984568486683,512833892646264312,4753019375275968079,1862686324251]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_37 : List (List Nat) := [[w183,w4,w1,w15,w24],[w2,w97,w65,w1,w15,w24],[w128,w2,w97,w1,w15,w24],[w66,w2,w97,w1,w24],[w288,w4,w1,w15,w24,w98],[w2,w4,w65,w1,w15,w98],[w128,w2,w4,w1,w15,w98],[w128,w2,w4,w1,w15,w99],[w21,w74,w2,w4,w1,w24],[w21,w2,w39,w1,w15,w24],[w21,w2,w4,w1,w75,w24],[w66,w289,w2,w4,w1,w24],[w66,w21,w2,w79,w1,w24],[w2,w4,w1,w15,w24,w290],[w128,w2,w20,w4,w15,w24],[w2,w216,w20,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_37 : LevelN true s8_T 5 s8_d_5_37 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 46 [1220758074077683187,4427336480576182063,1467910778758592889,18137810382681544111,17813739774112778013,2046834461]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_38 : List (List Nat) := [[w2,w291,w20,w1,w15,w24],[w2,w20,w1,w15,w24,w290],[w277,w2,w20,w1,w15,w24],[w292,w2,w20,w1,w15,w24],[w128,w2,w20,w15,w24],[w2,w20,w1,w141,w15,w24],[w66,w2,w20,w1,w15,w24],[w2,w293,w4,w1,w15,w24],[w2,w4,w1,w141,w15,w239],[w66,w2,w4,w1,w15,w239],[w66,w2,w4,w1,w294,w15],[w128,w295,w2,w4,w15,w24],[w128,w59,w2,w83,w15,w24],[w128,w59,w2,w39,w15,w24],[w59,w2,w39,w4,w15,w24],[w59,w2,w39,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_38 : LevelN true s8_T 5 s8_d_5_38 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 41 [16108127511037997216,536455464611349873,3039235346199611904,7381926888172805898,55869924164361996]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_39 : List (List Nat) := [[w134,w59,w2,w4,w15,w24],[w59,w2,w79,w1,w15,w24],[w59,w2,w4,w37,w15,w24],[w74,w4,w1,w190,w15,w24],[w191,w4,w1,w15,w296,w24],[w191,w74,w4,w1,w15,w24],[w2,w39,w65,w1,w15,w24],[w128,w179,w4,w65,w15,w24],[w128,w163,w4,w65,w15,w24],[w128,w2,w39,w65,w15,w24],[w128,w74,w2,w4,w15,w24],[w128,w2,w39,w1,w15,w24],[w2,w82,w65,w1,w15,w24],[w74,w2,w297,w1,w15,w24],[w74,w2,w82,w1,w15,w24],[w2,w82,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_39 : LevelN true s8_T 5 s8_d_5_39 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 28 [12042054146624790000,8205430367284370221,7403678914338339692,16120386328149783007,4595197541489]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_40 : List (List Nat) := [[w2,w82,w1,w15,w24],[w74,w2,w4,w15,w24,w192],[w193,w2,w4,w15,w24],[w2,w4,w65,w15,w192,w44],[w298,w2,w4,w1,w15,w24],[w2,w79,w65,w1,w15,w24],[w2,w4,w1,w299,w15,w24],[w300,w2,w4,w1,w15,w24],[w301,w2,w4,w1,w15,w24],[w2,w4,w1,w141,w192,w44],[w2,w4,w142,w15,w24,w192],[w2,w4,w1,w240,w24,w44],[w2,w79,w1,w15,w24,w192],[w2,w4,w37,w15,w24,w192],[w66,w2,w4,w1,w240,w24],[w2,w101,w1,w15,w24,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_40 : LevelN true s8_T 5 s8_d_5_40 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 37 [16129077882276870015,11533562377188278129,108613354822049272,17305114502517254939,2463714309320676694,24817]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_41 : List (List Nat) := [[w2,w4,w102,w15,w24,w192],[w2,w4,w1,w302,w15,w24],[w303,w2,w4,w1,w15,w24],[w126,w179,w4,w1,w15,w24],[w128,w179,w83,w1,w15,w24],[w128,w179,w39,w1,w15,w24],[w179,w39,w4,w1,w15,w24],[w179,w39,w1,w15,w24],[w140,w179,w4,w1,w15,w24],[w179,w4,w1,w75,w15,w24],[w126,w163,w4,w1,w15,w24],[w128,w163,w83,w1,w15,w24],[w128,w163,w39,w1,w15,w24],[w163,w39,w4,w1,w15,w24],[w163,w39,w1,w15,w24],[w140,w163,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_41 : LevelN true s8_T 5 s8_d_5_41 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 47 [13504130768218227153,8932439189956290147,4301911940026342899,6973048896268596923,14439067124871132406,8035174085061616]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_42 : List (List Nat) := [[w163,w4,w1,w15,w284,w24],[w304,w163,w4,w1,w15,w24],[w163,w4,w1,w75,w15,w24],[w140,w2,w83,w1,w15,w24],[w2,w83,w1,w75,w15,w24],[w140,w2,w39,w1,w15,w24],[w2,w39,w1,w15,w284,w24],[w304,w2,w39,w1,w15,w24],[w2,w39,w1,w75,w15,w24],[w128,w2,w118,w39,w15,w24],[w128,w305,w2,w39,w15,w24],[w181,w2,w4,w1,w15,w24],[w2,w118,w39,w1,w15,w24],[w2,w200,w39,w1,w15,w24],[w2,w39,w1,w15,w180,w24],[w306,w2,w39,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_42 : LevelN true s8_T 5 s8_d_5_42 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 39 [13800423009288699677,18137796421568936810,3130558514265878443,9358400989432545759,9358206201642052044,16120104890862103485,1065654578817]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_43 : List (List Nat) := [[w181,w2,w39,w1,w15,w24],[w2,w39,w1,w141,w15,w24],[w2,w39,w1,w15,w24,w44],[w66,w2,w39,w1,w15,w24],[w150,w2,w39,w1,w15,w24],[w128,w2,w69,w1,w15,w24],[w128,w2,w4,w37,w15,w24],[w140,w2,w4,w1,w284,w24],[w128,w2,w198,w1,w15,w24],[w128,w2,w4,w142,w15,w24],[w304,w2,w4,w1,w75,w24],[w307,w2,w4,w1,w15,w24],[w2,w4,w1,w75,w24,w44],[w66,w2,w4,w1,w75,w24],[w128,w193,w2,w4,w15,w24],[w128,w2,w255,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_43 : LevelN true s8_T 5 s8_d_5_43 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 47 [15428755353494118879,13526251547137631343,2161269719760903666,1193980712383463240,17334881788301298111,13267035513011438186,87964019194016]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_44 : List (List Nat) := [[w128,w2,w4,w182,w15,w24],[w128,w2,w4,w182,w24],[w128,w2,w79,w1,w15,w24],[w128,w2,w101,w1,w15,w24],[w2,w254,w255,w1,w15,w24],[w308,w2,w255,w1,w15,w24],[w2,w255,w1,w15,w24,w44],[w66,w2,w255,w1,w15,w24],[w160,w2,w4,w1,w15,w24],[w2,w4,w182,w1,w24,w44],[w2,w254,w4,w182,w1,w24],[w160,w2,w4,w182,w1,w24],[w305,w2,w79,w1,w15,w24],[w134,w4,w1,w15,w204,w24],[w45,w4,w1,w141,w15,w24],[w4,w1,w205,w141,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_44 : LevelN true s8_T 5 s8_d_5_44 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 38 [7717850350717106336,17881575268795095884,12790750255028115485,17847792939691351537,16069566807416711453,66449]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_45 : List (List Nat) := [[w206,w134,w4,w1,w15,w24],[w2,w41,w1,w141,w15,w24],[w66,w134,w2,w4,w1,w24],[w134,w207,w4,w1,w15,w24],[w134,w208,w4,w1,w15,w24],[w134,w2,w309,w1,w15,w24],[w134,w2,w41,w1,w15,w24],[w2,w41,w4,w1,w15,w24],[w2,w41,w1,w15,w24],[w134,w2,w4,w1,w24,w44],[w2,w79,w1,w141,w15,w24],[w66,w2,w79,w1,w141,w24],[w66,w2,w79,w1,w15,w24],[w120,w2,w4,w1,w24],[w310,w4,w142,w1,w15,w24],[w140,w2,w78,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_45 : LevelN true s8_T 5 s8_d_5_45 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 50 [2158510510588419873,10511218040498151193,15187206611899511589,3420499242718837747,9880332510238281210,17974393281919422943,17413482374756280605,1986614669135780730,905750380972154511]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_46 : List (List Nat) := [[w2,w78,w1,w36,w15,w24],[w311,w2,w78,w1,w15,w24],[w2,w78,w37,w1,w15,w24],[w140,w2,w79,w1,w15,w24],[w2,w79,w1,w36,w15,w24],[w311,w2,w79,w1,w15,w24],[w2,w79,w37,w1,w15,w24],[w66,w2,w111,w79,w1,w24],[w66,w150,w2,w79,w1,w24],[w312,w2,w4,w1,w15,w24],[w2,w110,w79,w1,w15,w24],[w2,w79,w1,w313,w15,w24],[w121,w2,w79,w1,w15,w24],[w312,w2,w79,w1,w15,w24],[w2,w111,w79,w1,w15,w24],[w66,w2,w69,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_46 : LevelN true s8_T 5 s8_d_5_46 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 40 [3616636624382168975,17776199631289491244,8205473851457394973,16112805703898963440,13385261737744006801,17411442943814661809,7678349718264677]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_47 : List (List Nat) := [[w140,w2,w4,w36,w15,w24],[w66,w2,w314,w1,w15,w24],[w311,w2,w4,w37,w15,w24],[w4,w37,w1,w315,w15,w24],[w316,w4,w37,w1,w15,w24],[w122,w2,w4,w1,w15,w24],[w66,w120,w2,w4,w1,w24],[w66,w2,w101,w1,w24],[w66,w2,w4,w102,w1,w24],[w66,w2,w4,w102,w24],[w215,w4,w102,w1,w15,w24],[w215,w4,w102,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_47 : LevelN true s8_T 5 s8_d_5_47 := levelStep_fast (nl := 355) (nx := s8_x_4) (decHints s8_P 47 [13991028116326850042,13828617082510515201,6851414496101908365,1414657022357528455,15001240842945368325,15600654193]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_d_5 : List (List Nat) := (((((s8_d_5_0 ++ (s8_d_5_1 ++ s8_d_5_2)) ++ (s8_d_5_3 ++ (s8_d_5_4 ++ s8_d_5_5))) ++ ((s8_d_5_6 ++ (s8_d_5_7 ++ s8_d_5_8)) ++ (s8_d_5_9 ++ (s8_d_5_10 ++ s8_d_5_11)))) ++ (((s8_d_5_12 ++ (s8_d_5_13 ++ s8_d_5_14)) ++ (s8_d_5_15 ++ (s8_d_5_16 ++ s8_d_5_17))) ++ ((s8_d_5_18 ++ (s8_d_5_19 ++ s8_d_5_20)) ++ (s8_d_5_21 ++ (s8_d_5_22 ++ s8_d_5_23))))) ++ ((((s8_d_5_24 ++ (s8_d_5_25 ++ s8_d_5_26)) ++ (s8_d_5_27 ++ (s8_d_5_28 ++ s8_d_5_29))) ++ ((s8_d_5_30 ++ (s8_d_5_31 ++ s8_d_5_32)) ++ (s8_d_5_33 ++ (s8_d_5_34 ++ s8_d_5_35)))) ++ (((s8_d_5_36 ++ (s8_d_5_37 ++ s8_d_5_38)) ++ (s8_d_5_39 ++ (s8_d_5_40 ++ s8_d_5_41))) ++ ((s8_d_5_42 ++ (s8_d_5_43 ++ s8_d_5_44)) ++ (s8_d_5_45 ++ (s8_d_5_46 ++ s8_d_5_47))))))
set_option maxRecDepth 16384 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s8_l_5_0 (LevelN_append s8_l_5_1 s8_l_5_2)) (LevelN_append s8_l_5_3 (LevelN_append s8_l_5_4 s8_l_5_5))) (LevelN_append (LevelN_append s8_l_5_6 (LevelN_append s8_l_5_7 s8_l_5_8)) (LevelN_append s8_l_5_9 (LevelN_append s8_l_5_10 s8_l_5_11)))) (LevelN_append (LevelN_append (LevelN_append s8_l_5_12 (LevelN_append s8_l_5_13 s8_l_5_14)) (LevelN_append s8_l_5_15 (LevelN_append s8_l_5_16 s8_l_5_17))) (LevelN_append (LevelN_append s8_l_5_18 (LevelN_append s8_l_5_19 s8_l_5_20)) (LevelN_append s8_l_5_21 (LevelN_append s8_l_5_22 s8_l_5_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s8_l_5_24 (LevelN_append s8_l_5_25 s8_l_5_26)) (LevelN_append s8_l_5_27 (LevelN_append s8_l_5_28 s8_l_5_29))) (LevelN_append (LevelN_append s8_l_5_30 (LevelN_append s8_l_5_31 s8_l_5_32)) (LevelN_append s8_l_5_33 (LevelN_append s8_l_5_34 s8_l_5_35)))) (LevelN_append (LevelN_append (LevelN_append s8_l_5_36 (LevelN_append s8_l_5_37 s8_l_5_38)) (LevelN_append s8_l_5_39 (LevelN_append s8_l_5_40 s8_l_5_41))) (LevelN_append (LevelN_append s8_l_5_42 (LevelN_append s8_l_5_43 s8_l_5_44)) (LevelN_append s8_l_5_45 (LevelN_append s8_l_5_46 s8_l_5_47))))))
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 764 = s8_d_5.length := by decide +kernel
def s8_d_6_0 : List (List Nat) := [[w6,w2,w95,w1,w15,w24],[w2,w4,w1,w219,w15,w24],[w29,w2,w4,w1,w15,w24],[w53,w4,w1,w47,w15,w24],[w12,w4,w1,w47,w15,w24],[w95,w4,w1,w47,w15,w24],[w56,w4,w1,w47,w15,w24],[w4,w17,w1,w47,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_0 : LevelN true s8_T 6 s8_d_6_0 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 278 [16083228613602619972,3682646981863487792,563242465978091,2320272188151693906,16150648303827091488,2338480763193995938,1158234551756120322,1224980417210220704,2238743504042909872,12685245496942318808,6557431322540441776,11316163841891434749,15037715969279581952,12733401142820736502,9291120305706315961,846030155115860279,3922353814323003469,13118435769487645759,6560545137323871024,15040859743690137843,5697612286755336197,13262831731549974704,13975249316959271888,1139618646761215219,1017540214152434608,3317305226008929520,8006849759055642625,880412]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_1 : List (List Nat) := [[w4,w17,w47,w15,w24],[w59,w4,w47,w15,w24],[w4,w65,w1,w47,w15,w24],[w128,w4,w1,w47,w15,w24],[w4,w1,w219,w47,w15,w24],[w4,w1,w15,w24,w317],[w29,w4,w1,w47,w15,w24],[w29,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_1 : LevelN true s8_T 6 s8_d_6_1 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 246 [4472075786768331599,17794068615431589691,1727640136310521857,16213661319495159809,1153484464458908913,2270392534358169056,2166292958528278012,6336759223577152333,17429041544480904432,17714714523672248486,17834180834812103527,17372758192232919216,1084082181104402673,229880441678536203,13902775808206832130,3593891234321400289,17501021244149129310,17530276877752807616,3459293418893746396,17298343761184764672,1005261550922162324,2319629027587781496,9286160370147741472,3546882880482246667,2881300126795775551,13774713066614800,76050144975]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_2 : List (List Nat) := [[w4,w1,w47,w141,w15,w24],[w66,w4,w1,w47,w15,w24],[w4,w1,w47,w15,w24],[w4,w1,w15,w24,w92],[w9,w53,w4,w1,w15,w24],[w9,w53,w4,w15,w24],[w9,w94,w4,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_2 : LevelN true s8_T 6 s8_d_6_2 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 228 [166377759135697773,1004585295973155039,3320296335609528073,14191089517460198415,128335033428081999,17414042341841571600,1445572960663695830,1143352464085224209,17865795664025346316,5763451935165308923,13803779130930364351,11591984171950149119,40251819049389826,18379155935097573616,18131737398153895685,12682148692583696909,1225524662584733696,10313789264102552463,17523324945255575044,12911917920592883792,12743903658002199296,61883875220721085,10323087833945303280,8481260721891118583,18090385438964136079,9152156700180420083,3979369490786496015,3888211057572797275,502007]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_3 : List (List Nat) := [[w9,w12,w4,w1,w15,w24],[w31,w9,w4,w1,w15,w24],[w9,w95,w4,w1,w15,w24],[w56,w9,w4,w1,w15,w24],[w9,w4,w17,w1,w15,w24],[w21,w9,w4,w1,w15,w24],[w9,w4,w65,w1,w15,w24],[w128,w9,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_3 : LevelN true s8_T 6 s8_d_6_3 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 275 [16103870283759731314,17525476483275410320,1412153025668249442,1304023552059897649,10312274559537971223,8709486196670303613,8457499728404869919,15051025616733377265,16936699773966281504,80884073932738539,6571869995606730992,17704589073871496630,2259578799332795298,6705280502100258818,1005362374241966899,6627906614728539369,25670997880627035,3467490439963083024,113708464677534511,1870787754648678144,131435204076110080,105261828819459615,16144857047153635584,17293847928471424499,17573290937178591458,5328622506749321351,16073842882753085939,17321389585552377568,10236103744465960461,16117835483276326323,405061621008956384,2234523211352837982,6]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_4 : List (List Nat) := [[w9,w4,w1,w141,w15,w24],[w9,w4,w1,w15,w24,w44],[w66,w9,w4,w1,w15,w24],[w150,w9,w4,w1,w15,w24],[w2,w4,w1,w15,w318,w24],[w225,w2,w4,w1,w15,w24],[w2,w4,w1,w15,w24,w319],[w2,w320,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_4 : LevelN true s8_T 6 s8_d_6_4 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 270 [16203786496867662715,6880131273813293870,3404687092606776817,1232507656639405836,18284915600603150239,1401032341099568352,11461678914660809203,8282871416180383255,17793967980046661791,17293979859233505037,1711138635731934989,12389678254638414513,18243962210150315311,11460836503586811729,13400200498650423578,12759218898340937745,8578519397068508535,2860348721924927761,1302068346778791936,4841932558682816786,2162292829202800452,3010325697794593,9249091831595793,1251442368699182530,16150139161225990674,148937509513134290,17826608]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_5 : List (List Nat) := [[w53,w4,w1,w15,w24,w130],[w12,w4,w1,w15,w24,w130],[w95,w4,w1,w15,w24,w130],[w56,w4,w1,w15,w24,w130],[w4,w17,w1,w15,w24,w130],[w4,w65,w1,w15,w24,w130],[w128,w4,w1,w15,w24,w130],[w40,w4,w1,w15,w24],[w4,w1,w141,w15,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_5 : LevelN true s8_T 6 s8_d_6_5 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 265 [11958721607274267392,2157347495441617471,17298219759626616960,13547354474077421578,3738847440248189197,12911823822656835061,16083266872030729017,375267442028388097,3833454922751352304,2157755642942808940,13112230469495417649,2158343464220309521,17526955446720746464,124992528875975573,2158033825794749696,60218057130963073,4050157389997871105,5767427774217262341,16083258820120301568,5399904059630747153,15056061457338851089,12632039559807479586,134826651821269160,1287802165135351308,17501007806605680435,6017743643859415178,5841548800104209904,416805392883185]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_6 : List (List Nat) := [[w66,w4,w1,w15,w24,w130],[w4,w1,w138,w15,w24],[w4,w1,w15,w24,w130],[w43,w53,w4,w1,w15,w24],[w43,w12,w4,w1,w15,w24],[w43,w31,w4,w1,w15,w24],[w43,w95,w4,w1,w15,w24],[w43,w56,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_6 : LevelN true s8_T 6 s8_d_6_6 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 232 [9375917401538689887,2157229374044709343,1157951907777549746,120240486910858047,14752381473059520350,9033658379328998445,3593629639165146848,16365523807668215283,12817840482868592133,12887937853805501949,3683396598761439469,3830026363080873279,18086086035631424256,17359057127346397098,4089274230082075715,1238788330481486931,1336760671462160067,6686351627685261,17659812465182196191,1640790065601932506,13524287601425924575,1545893488812118846,16099256426802978289,13845123365957088577,175617653073957827,17784344614276579200,9398784453686]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_7 : List (List Nat) := [[w43,w4,w17,w1,w15,w24],[w43,w21,w4,w1,w15,w24],[w43,w4,w65,w1,w15,w24],[w43,w128,w4,w1,w15,w24],[w43,w4,w1,w141,w15,w24],[w43,w4,w1,w15,w24,w44],[w43,w66,w4,w1,w15,w24],[w43,w150,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_7 : LevelN true s8_T 6 s8_d_6_7 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 278 [4746675388786330571,14627813690195495722,12626758407190151182,14131720586395397295,16133052724744835519,1521637927293943617,14056016603500909074,1156493977302122806,17370385463928639967,6161913115742586141,17317747964971520346,2318244611218564381,16079803445444389536,5899580400563140433,16872082152696825,4746692827477389791,8884472118487549358,4050194119198367611,17658924978828074757,14065269250932995357,10095044797893041181,7286245802932114190,17658631757378638303,12694154327420433693,4544429627721775802,17465486256213728758,16068874206885918237,7214186881540117857,959571582205841887,15362305051089575409,1612815887637880336,1756931028052675073,22818491052948241]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_8 : List (List Nat) := [[w53,w4,w152,w1,w15,w24],[w4,w152,w1,w15,w24],[w158,w53,w4,w1,w15,w24],[w2,w216,w53,w4,w1,w15,w24],[w2,w216,w4,w1,w15,w24],[w46,w2,w53,w4,w1,w15,w24],[w46,w2,w4,w1,w15,w24],[w2,w118,w53,w4,w1,w15,w24],[w2,w118,w4,w1,w15,w24],[w2,w53,w4,w1,w15,w24,w49],[w2,w4,w1,w15,w24,w49],[w126,w2,w53,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_8 : LevelN true s8_T 6 s8_d_6_8 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 286 [1250857963217072304,18186062743578763743,795730576846870045,861909298415972528,8205284871260274699,144675986906935297,72118195856608032,809997069472358750,3675178394426126427,8205390424495714783,12042055246135369207,2158837694147014659,18280365003442143175,17806653934789582683,2157264562022226359,15616425370161455128,8410401196524634617,8211330816874651127,17632640069514410421,4630059930059653003,11172857219520011760,16116164221965562159,9358273914523888513,17675230087286374412,2273063674960664605,10461601298026281208,656962053933152651,16130489315894042105,2157985287418805089,2328402003316058937,13079954228377968677,13800829526317404498,10342268039090609755,2158855847673846535,1008476504144675977,761635015090659083,4629890271716908530,18343688880860729823,9358216838116541659,1881930540471233310,14631625031878581752,706608319]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_9 : List (List Nat) := [[w126,w2,w4,w1,w15,w24],[w52,w2,w53,w4,w1,w15,w24],[w52,w2,w4,w1,w15,w24],[w31,w2,w53,w1,w15,w24],[w56,w2,w53,w1,w15,w24],[w2,w53,w4,w17,w1,w15,w24],[w2,w53,w4,w17,w15,w24],[w59,w2,w53,w4,w15,w24],[w2,w53,w4,w65,w1,w15,w24],[w2,w53,w4,w15,w24,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_9 : LevelN true s8_T 6 s8_d_6_9 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 299 [2470820262199303666,1666200934121054687,2447102545466367473,11105305630282805823,18059961807485455792,5538035536085640733,14564073442638437877,4613168504274681938,11664130694799708165,17951150530464718333,6195297189670704456,39125368344368472,1953986406376847536,3598631994036030347,16108121620068481167,13312537005833894529,2159673597858881016,13310389269924675659,15914720389941294152,12680447360962329818,10511225066711938126,12817063248754515448,12739285530999201270,10511142132701528029,8205277368474001216,14533643677207019281,18082144922112826878,18123011642107368448,12817045839845247261,16090019563165137739,11363109398306096561,12683337247438582239,45564457119325684,10055300046633688849,4990548797150666233,12939368695768937515,13763241383307512322,12817152216307146233,13969954957116177090,11008]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_10 : List (List Nat) := [[w128,w2,w53,w4,w1,w15,w24],[w128,w2,w53,w4,w15,w24],[w2,w53,w4,w1,w141,w15,w24],[w66,w2,w53,w4,w1,w15,w24],[w2,w4,w1,w209,w24],[w2,w4,w1,w164,w15,w24],[w2,w4,w1,w164,w24],[w2,w4,w1,w15,w24,w247],[w2,w4,w1,w321,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_10 : LevelN true s8_T 6 s8_d_6_10 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 225 [11536566330685832624,3129200418025487,13745762176681770688,4331886983946453693,8205277373013012959,17518423859477814770,11033244219073019648,17488517350073082335,16095214251688430365,558973318030292417,2159970661734859231,2160533611030372328,2157583715367850203,747036297833602891,682713990644883790,11808473544808029697,4628375760091264075,2158632541789282368,16109606624418717676,13020716450747290065,6774456948419179699,5556865597960278495,3072264655078805983,16080994710829662240,5674426807431117009,4630228926049989675,2440985915567100383,6090091903811133440,17371796636367586312,52509]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_11 : List (List Nat) := [[w94,w2,w12,w1,w15,w24],[w94,w2,w95,w1,w15,w24],[w94,w2,w4,w17,w15,w24],[w128,w94,w2,w4,w15,w24],[w94,w2,w4,w1,w141,w15,w24],[w66,w94,w2,w4,w1,w15,w24],[w2,w111,w4,w1,w15,w24],[w217,w2,w4,w1,w15,w24],[w56,w2,w12,w1,w15,w24],[w2,w12,w4,w65,w1,w15,w24],[w2,w12,w4,w1,w15,w24,w192],[w128,w2,w12,w4,w1,w15,w24],[w305,w2,w12,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_11 : LevelN true s8_T 6 s8_d_6_11 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 285 [1232214201658874675,11211978357964136347,15933159654154678543,15122980697970285465,4928886262017778495,15122918343308079542,6973302793906710120,16275970699093220854,351807876133418050,12474390430247570176,4926408001969627616,4476002661622331723,17977839708698247243,4918698295155002909,784153542900965855,15123048094872120064,16275775875750429954,15122829214511727284,2157309785305789936,17586488237153448142,2098098017581133341,5776114874243218063,6152751421431227680,17903943762291197317,17437975025064598813,2157232055463251741,4590847180645304367,9302356121716097846,3962606780595834692,4548065352738969791,17428727488077846467,16071587285466996501,2268751760152594417,13807787918751561591,2157347900442664714,58298244309841071]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_12 : List (List Nat) := [[w66,w2,w12,w4,w1,w24],[w2,w4,w137,w1,w15,w24],[w2,w4,w1,w15,w24,w107],[w2,w4,w1,w15,w224,w24],[w31,w2,w95,w1,w15,w24],[w31,w2,w4,w65,w1,w15,w24],[w31,w2,w4,w1,w15,w24,w192],[w128,w31,w2,w4,w1,w15,w24],[w31,w305,w2,w4,w1,w15,w24],[w66,w31,w2,w4,w1,w24],[w95,w4,w266,w1,w15,w24],[w4,w266,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_12 : LevelN true s8_T 6 s8_d_6_12 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 270 [2170156536693081161,1228339282943605567,18013587041303237743,211420632745918237,4950372841741152529,306263720109323339,16073716518340206069,17379441475672994050,12816965273275724232,3312847501835964817,17320894715566997328,10309043098445938733,6090086123942449197,4977625548985331800,17871091579273418001,3310625395415129083,6192934384594459456,13403521439374630683,16076518180539724209,13802746831678938114,76611706241806667,16080979849001315824,1153729719438491666,17438745907131533523,5247539301552503581,4940876582300685023,3471696493136653812,12817073144289489233,370398209857740692,16393434632075423216,4112594821274776418,16149954307380601067,7702]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_13 : List (List Nat) := [[w260,w95,w4,w1,w15,w24],[w56,w2,w95,w1,w15,w24],[w2,w95,w4,w1,w322,w15,w24],[w129,w2,w95,w4,w1,w15,w24],[w129,w2,w4,w1,w15,w24],[w60,w2,w95,w4,w1,w15,w24],[w60,w2,w4,w1,w15,w24],[w2,w95,w4,w17,w1,w15,w24],[w59,w2,w95,w4,w1,w15,w24],[w2,w95,w4,w1,w15,w24,w192],[w128,w2,w95,w4,w1,w15,w24],[w66,w2,w95,w4,w1,w15,w24],[w126,w56,w2,w4,w1,w15,w24],[w323,w56,w2,w4,w1,w15,w24],[w2,w4,w218,w1,w15,w24],[w217,w56,w2,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_13 : LevelN true s8_T 6 s8_d_6_13 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 273 [12964633171235614771,6396713656702549086,3312046535889130207,12805530635531015056,3311647259498992705,6823974078092539345,1017237434832020144,6706668747181462239,17294087748740586997,1309971648843219501,16073666125847510827,18343057886915085090,13126694078125117725,3313825650533477874,9236306783266594626,6778726409938932447,17600552365875801589,17294423864456602157,4547258215088615981,2159902760461400317,16132225888150468910,6489664233953138722,2512729465895330527,2160077313660870420,13992103891527748414,16071974470783202384,7233537872297485602,17319156287120527027,1561368096429002269,12457570044232860383,12696456174088694664,18392422160707780706,1261773741084739593,3665675560878682847,34930]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_14 : List (List Nat) := [[w2,w4,w1,w62,w15,w24],[w56,w2,w4,w17,w1,w15,w24],[w56,w59,w2,w4,w1,w15,w24],[w56,w2,w4,w1,w15,w24,w192],[w56,w128,w2,w4,w1,w15,w24],[w56,w66,w2,w4,w1,w15,w24],[w4,w17,w1,w170,w15,w24],[w4,w1,w170,w15,w24],[w162,w4,w17,w1,w15,w24],[w2,w216,w4,w17,w1,w15,w24],[w105,w2,w4,w17,w1,w15,w24],[w105,w2,w4,w1,w15,w24],[w2,w4,w76,w17,w1,w15,w24],[w2,w4,w76,w1,w15,w24],[w2,w4,w17,w1,w15,w24,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_14 : LevelN true s8_T 6 s8_d_6_14 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 281 [5010256794624061519,3665652138727999560,16106877261629724820,4840790193870964018,13092491095279989699,17326242734740286964,16123441038340692509,2158283327205279409,4036355750088597371,1484131652349064252,16086609320063485972,698584858273724722,12911239598334548929,1023126163469120223,4278058010927120,16383533881142297311,162938681148055557,14627974164401402337,8377504320709328048,3183106717579035359,16101545103463481361,3312961646601566274,18208268995226951588,16101552791454978861,4951111715337318545,8022087388872245505,10339471791455230,12989419351307942898,17677523528131235844,2160392873277337553,11686265660747893751,3312947479284211531,17744991442456850437,16083812163019299847,17460176831633314898,2086588249975117250,10157661013377151973,16093422912323583152,1740232525906]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_15 : List (List Nat) := [[w2,w4,w1,w15,w24,w68],[w140,w2,w4,w17,w1,w15,w24],[w140,w2,w4,w1,w15,w24],[w72,w2,w4,w17,w1,w15,w24],[w72,w2,w4,w1,w15,w24],[w2,w4,w17,w65,w1,w15,w24],[w2,w4,w17,w15,w24,w192],[w128,w2,w4,w17,w1,w15,w24],[w128,w2,w4,w17,w15,w24],[w2,w4,w17,w1,w141,w15,w24],[w2,w4,w17,w1,w24,w44],[w66,w2,w4,w17,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_15 : LevelN true s8_T 6 s8_d_6_15 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 298 [14131728693077080015,195112676439023362,18096271916770570719,4986293256353440557,16069127029265355487,16094756829324509010,16091751654760318802,3313860835082629730,2621903627458563972,17448742516211147487,17898113353472204657,14967200965036316205,14948905063313452530,2157716025169118964,8277417975512948699,3314142309168205040,1670259742314954644,4995095618723672799,1247502677871396164,5881585618722820432,3311646865202960469,1567633581495944535,239499014970364639,3312889007897706506,8277461143949205476,8277343929596444679,12683771593196252665,16074773534876759228,16514122176421036898,75561595862020831,18334962817280340703,16075649380910102317,16073690315098231426,739399524382934146,4818759234824951280,17893609804210837247,1622104385627952941,17667041191269171579,12983298751003287301,10380588092434805009,17404211291623764254,7849792865874974509,16070251243031622833,8277341434528076386,4373]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_16 : List (List Nat) := [[w66,w2,w4,w17,w1,w24],[w2,w4,w1,w15,w324,w24],[w286,w2,w4,w1,w15,w24],[w325,w4,w1,w15,w24],[w2,w97,w1,w15,w24],[w2,w4,w17,w1,w15,w24],[w2,w4,w1,w15,w24,w98],[w2,w4,w1,w15,w99,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_16 : LevelN true s8_T 6 s8_d_6_16 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 236 [3311188835068731136,15577376066703122360,16074523483614404352,4547843172070267970,16070301373199359475,10749517341350821553,7506931525176423135,5207656515019735552,4943017258981921760,1288039586499931636,4467871959377698846,16370023425863713282,17789629719178510597,8760312138076071197,10583348250510877049,585570994493875,4953030365611568306,14938440048562189387,7850157811362190788,72678946721566193,16073709122982850034,1178820292578768530,1162175952530182161,932338050205230368,1226404134846127952,69969]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_17 : List (List Nat) := [[w21,w2,w4,w65,w1,w15,w24],[w128,w21,w2,w4,w1,w15,w24],[w66,w21,w2,w4,w1,w24],[w2,w20,w4,w1,w15,w24],[w2,w20,w1,w15,w24],[w2,w4,w1,w15,w24,w239],[w2,w4,w1,w294,w15,w24],[w128,w59,w2,w4,w15,w24],[w59,w2,w4,w1,w141,w15,w24],[w66,w59,w2,w4,w1,w15,w24],[w4,w65,w1,w190,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_17 : LevelN true s8_T 6 s8_d_6_17 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 231 [16091692357861111968,689859013682157202,1914838506687696113,14932016560050246367,14496516085273669109,16213197449984446465,2239721468345900948,46689799810178837,18343969806724317188,16111830772130083629,17955271825875246370,10018870842213011424,11736127938763022219,16095307215845076466,8803966309879448994,18094882898789458059,6774666380685487600,6634875005869597407,11897949816770141697,1247587120686581829,14568577046563258831,16130255565566747360,76757868710067874,6696951799507771182,5781760360465342544,1275326878564590303,16069603093680758000,11736218964796085170,2328452830827523578,360380192988721429]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_18 : List (List Nat) := [[w4,w1,w190,w15,w24],[w191,w4,w65,w1,w15,w24],[w106,w2,w4,w1,w15,w24],[w128,w2,w4,w65,w1,w15,w24],[w128,w2,w4,w65,w15,w24],[w128,w2,w4,w1,w15,w24],[w2,w4,w65,w1,w15,w296,w24],[w74,w2,w4,w65,w1,w15,w24],[w74,w2,w4,w1,w15,w24],[w2,w4,w65,w15,w24,w192],[w2,w4,w65,w1,w15,w24,w44],[w66,w2,w4,w65,w1,w15,w24],[w2,w263,w4,w1,w15,w24],[w2,w4,w1,w141,w15,w24,w192],[w2,w4,w1,w15,w24,w192,w44],[w66,w2,w4,w1,w15,w24,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_18 : LevelN true s8_T 6 s8_d_6_18 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 274 [3161562131382285792,6378596671598497824,30168354328016293,17889471264431670608,11477406350360792861,6367841350072531076,1125908371678562437,12889173687973995003,9431945132215820169,12838106681724055029,17001859019713036978,196520127637838853,1538874210787853775,17632400809756950991,17437978832951798573,12889095763356765981,17295442986696191487,7930265338050008364,3312100517485608543,14042110585799368672,9583748313010351602,17564846709269081589,6219998696635190317,14042088135670377969,2305879682622172662,17428719468881895466,18782701791080727,16137010969809444780,11253915303301613426,3312805306703725279,3313174739115237196,15865612765110268364,16116994384732106224,8525838962]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_19 : List (List Nat) := [[w150,w2,w4,w1,w15,w24,w192],[w2,w4,w1,w240,w15,w24],[w128,w179,w4,w1,w15,w24],[w179,w4,w1,w15,w24],[w128,w163,w4,w1,w15,w24],[w126,w128,w2,w4,w1,w15,w24],[w128,w2,w83,w1,w15,w24],[w128,w2,w39,w4,w1,w15,w24],[w128,w2,w39,w1,w15,w24],[w2,w39,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_19 : LevelN true s8_T 6 s8_d_6_19 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 232 [17425235102880738464,11673332434523467053,9159741151974661634,3521571976466214388,14712680936419450370,3311503481792086751,17857581132492780381,1860794824511163693,13969938388836232689,7928783815042064129,424233419236311554,18145811039753690625,3310929887810604333,12889299032548237277,16347818355041951657,2157453958778334706,43679176765340204,3314015511831879754,5717915605270716237,5750302821784038904,17001859019718200824,5502886335534522248,2159106096025206604,15721501643544144757,17090588646006113480,13969890252095626740,16097785776449658355,18243514458252994770,17848574199526075179,16108863459837308461,2160004747585022434,16275919090803138529,12334794929933331961,13505081559822294886,5899569254811811062,2157985380636958201,2158350451641094543,3310913124553156122,16297949468041358113,275075215580971]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_20 : List (List Nat) := [[w2,w39,w1,w15,w24],[w2,w4,w65,w1,w15,w24],[w140,w128,w2,w4,w1,w15,w24],[w128,w2,w4,w1,w15,w284,w24],[w304,w128,w2,w4,w1,w15,w24],[w128,w2,w4,w1,w75,w15,w24],[w2,w4,w1,w75,w15,w24],[w128,w305,w2,w4,w15,w24],[w128,w2,w4,w1,w141,w15,w24],[w128,w2,w4,w1,w15,w24,w44],[w128,w66,w2,w4,w1,w15,w24],[w128,w150,w2,w4,w1,w15,w24],[w326,w4,w1,w15,w24],[w2,w255,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_20 : LevelN true s8_T 6 s8_d_6_20 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 259 [16203783781179176635,152549247226919787,3311955397155405755,17500986150488301330,11321469891180965360,16096290440561423030,17760840067282070162,17578357689308072749,2675138341646585645,2085471214880772576,17794530456156262880,16113085612136824621,3312084024694796514,16100899590724837263,9430323152924047330,3310913209932197363,3310560439484735391,16122655706505410350,3311802549449652946,17319703835168338334,16069409005966936109,12546453250435182881,14917413946746532319,7124616742531424000,17500952065394873805,17915385485694283262,4258541911597,12776800242258478047,405373641836126087,14840168998911311297,16093663830137045253,3312867086390004466,217262586833269071,1856291634970882783,278989669711869709,2318755999961505540,144711217336693472,1274270153382561886,16108234432804373592,551240958994]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_21 : List (List Nat) := [[w2,w255,w1,w15,w24],[w2,w4,w1,w327,w24],[w2,w4,w182,w1,w15,w24],[w2,w4,w182,w1,w24],[w305,w2,w4,w1,w15,w24,w44],[w66,w305,w2,w4,w1,w15,w24],[w4,w1,w141,w15,w204,w24],[w4,w1,w15,w204,w24],[w206,w4,w1,w141,w15,w24],[w109,w2,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_21 : LevelN true s8_T 6 s8_d_6_21 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 198 [17892869432902946784,279045079775600701,16165675120642094336,16174806833727315983,12618517012629560853,3312625253495094772,4463876819530942545,16166940659330970896,13852501464698626063,279031725919903240,145204933045005818,18015488224354336193,15005422608260103213,6666135692698950321,278960257218139011,554247448040026463,71496719057150750,4465239522642231777,11914419577805699841,2401844782680839135,4942701055398203904,17910781495701750808,9368810060829]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_22 : List (List Nat) := [[w2,w4,w1,w141,w15,w328,w24],[w134,w2,w4,w1,w141,w15,w24],[w134,w2,w4,w1,w15,w24],[w66,w2,w4,w1,w141,w15,w24],[w66,w2,w4,w1,w141,w24],[w66,w2,w4,w1,w15,w24],[w2,w4,w1,w141,w24,w44],[w2,w4,w142,w1,w15,w24],[w217,w66,w2,w4,w1,w15,w24],[w66,w2,w78,w1,w15,w24],[w66,w2,w79,w4,w1,w15,w24],[w66,w2,w79,w1,w15,w24],[w2,w79,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_22 : LevelN true s8_T 6 s8_d_6_22 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 272 [16107037261443871136,6129748729023889939,16068847953852437471,5049625262664328467,1432005309665369924,16073348431321875801,2158668838308020096,5971718259039395813,4465903830417747442,9300402797973207089,17506634217740309471,2306424862357684965,6700223547726644377,1849601423257554688,1230916045327636175,16114229066432060917,2404381099914517186,16073646339444908048,11045439851723822064,17370485248281874449,10165714296900664365,4463844803430440855,1314470703134407121,11058457159400563679,1593701568015366783,16089241101896905193,1360050932185403633,2584865622709089974,8232006327834131956,5700180201430586335,16079572471130331644,3313385846780852259,10537844448783753177,18252837961591357954,16084076075052658445,11690764136716669169,16112685256461816901,10953563060563451617,9581279]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_23 : List (List Nat) := [[w2,w79,w1,w15,w24],[w140,w66,w2,w4,w1,w15,w24],[w66,w2,w4,w1,w36,w15,w24],[w311,w66,w2,w4,w1,w15,w24],[w66,w2,w4,w37,w1,w15,w24],[w2,w4,w37,w1,w15,w24],[w2,w4,w1,w141,w15,w24],[w66,w150,w2,w4,w1,w24],[w329,w4,w1,w15,w24],[w2,w101,w1,w15,w24],[w2,w4,w330,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_23 : LevelN true s8_T 6 s8_d_6_23 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 212 [13510547553970232171,12617796626782555638,18096553035938264762,16132524972632425021,206992057350340387,1988389783412420088,14042061107765632795,12771642311363804669,16112385237896650523,4463175944654155827,7124434292333338370,1386533794715155963,16129692612643728624,14041980912248036482,7079080425186536959,8232003029297217008,16116996804992970224,3737709411967261168,14735527302091633156,7052551383276258289,3311380743773232629,16069142661906652342,3314300639817626210,12754892472306872703,5972142597371888727,4465566686697962993,16073655156134437266,5842278474563057971,1576363442181254624,8725268940329820062,3311586187404239225,9456980742627385101,9750822256086416897,31546887]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_24 : List (List Nat) := [[w2,w4,w102,w1,w15,w24],[w2,w4,w102,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_24 : LevelN true s8_T 6 s8_d_6_24 := levelStep_fast (nl := 764) (nx := s8_x_5) (decHints s8_P 68 [17501272595800129794,5280881909039996873,16235482158793324921,16074798622764621649,16099836727012497715,1695413813575751777,16236183501402928414,27475441]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_d_6 : List (List Nat) := ((((s8_d_6_0 ++ (s8_d_6_1 ++ s8_d_6_2)) ++ (s8_d_6_3 ++ (s8_d_6_4 ++ s8_d_6_5))) ++ ((s8_d_6_6 ++ (s8_d_6_7 ++ s8_d_6_8)) ++ (s8_d_6_9 ++ (s8_d_6_10 ++ s8_d_6_11)))) ++ (((s8_d_6_12 ++ (s8_d_6_13 ++ s8_d_6_14)) ++ (s8_d_6_15 ++ (s8_d_6_16 ++ s8_d_6_17))) ++ ((s8_d_6_18 ++ (s8_d_6_19 ++ s8_d_6_20)) ++ ((s8_d_6_21 ++ s8_d_6_22) ++ (s8_d_6_23 ++ s8_d_6_24)))))
set_option maxRecDepth 16384 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s8_l_6_0 (LevelN_append s8_l_6_1 s8_l_6_2)) (LevelN_append s8_l_6_3 (LevelN_append s8_l_6_4 s8_l_6_5))) (LevelN_append (LevelN_append s8_l_6_6 (LevelN_append s8_l_6_7 s8_l_6_8)) (LevelN_append s8_l_6_9 (LevelN_append s8_l_6_10 s8_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append s8_l_6_12 (LevelN_append s8_l_6_13 s8_l_6_14)) (LevelN_append s8_l_6_15 (LevelN_append s8_l_6_16 s8_l_6_17))) (LevelN_append (LevelN_append s8_l_6_18 (LevelN_append s8_l_6_19 s8_l_6_20)) (LevelN_append (LevelN_append s8_l_6_21 s8_l_6_22) (LevelN_append s8_l_6_23 s8_l_6_24)))))
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 258 = s8_d_6.length := by decide +kernel
def s8_d_7_0 : List (List Nat) := [[w6,w2,w4,w1,w15,w24],[w2,w4,w1,w47,w15,w24],[w4,w1,w47,w15,w24],[w9,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_0 : LevelN true s8_T 7 s8_d_7_0 := levelStep_fast (nl := 258) (nx := s8_x_6) (decHints s8_P 201 [281481654166082,2461552405671129311,4765373693752782372,6773946953156865600,423903660165177825,2315448489361940514,18211214044364834,2356239333835093003,17293840161672532002,13267356081489707123,12757375079108774656,15645261154393046736,74044411817558282,4542178745900887297,8024897900232424731,13406935526175351334,6625909674247696885,1508919112258400335,14926334476105601520,7]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_1 : List (List Nat) := [[w331,w2,w4,w1,w15,w24],[w2,w4,w1,w15,w13,w24],[w16,w2,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_1 : LevelN true s8_T 7 s8_d_7_1 := levelStep_fast (nl := 258) (nx := s8_x_6) (decHints s8_P 141 [2463539639804359170,2814754062139394,3593910025323564586,16286109296345747550,16365520440998765062,1143947514039501569,7998402211075924512,16154482507002159113,13182036826304553509,2318826309341545186,8470501721759778]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_2 : List (List Nat) := [[w2,w4,w1,w15,w24,w130],[w4,w1,w15,w24,w130],[w43,w4,w1,w15,w24],[w332,w2,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_2 : LevelN true s8_T 7 s8_d_7_2 := levelStep_fast (nl := 258) (nx := s8_x_6) (decHints s8_P 157 [153687682371944994,16150477681960550946,2152790991704186418,55998273548193822,3739943949319788275,10155625887378633472,9156239829440118784,17789857313802158354,17783324512931315511,5723060237516106839,9199674996369555367,4031287854729514231,1152948855768104960,16365520441095358178,31546885]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_3 : List (List Nat) := [[w2,w53,w4,w1,w15,w24],[w94,w2,w4,w1,w15,w24],[w2,w12,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_3 : LevelN true s8_T 7 s8_d_7_3 := levelStep_fast (nl := 258) (nx := s8_x_6) (decHints s8_P 207 [1093734034295489243,585201526195355692,12743794623696879579,2179812897591160589,9286168555533140191,16115278599027166710,14966867629758610048,1005397838621314559,756394681687008265,18194463264593432329,3315223236352405719,833411198931058754,16793342472435420958,1102821041694961664,724503275722403338,189396383562920676,8976289358910885726,5564128269029240882,15488860094178467708,10411706148451979132,17364076830814128496,16434448722063123607,10347598457230067187,17983327001829314033,257]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_4 : List (List Nat) := [[w31,w2,w4,w1,w15,w24],[w2,w95,w4,w1,w15,w24],[w56,w2,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_4 : LevelN true s8_T 7 s8_d_7_4 := levelStep_fast (nl := 258) (nx := s8_x_6) (decHints s8_P 208 [1157728655896675105,1230029229710872336,16424930283558211057,16087798986816295699,2180339521842725008,1517487619230462433,10329269846857228062,15196274520250855094,12964525496089788093,17597058990644390718,1004391197429421122,17388853425087766475,3332715737645113224,11030991436000412191,3889233374800205103,4913218544000508869,8284378313627335311,16465995974296269919,14068172452871877572,17597339716988124211,16447975850276742295,6196266496199080178,143849864]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_5 : List (List Nat) := [[w2,w4,w17,w1,w15,w24],[w2,w4,w1,w15,w18,w24],[w21,w2,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_5 : LevelN true s8_T 7 s8_d_7_5 := levelStep_fast (nl := 258) (nx := s8_x_6) (decHints s8_P 217 [18162436767042285771,1288075875529576671,72076294577903903,16785044440102145200,17603174561732672975,1822596713551658816,13515103564434026827,18099787741867806996,3022372085257265090,6849182285633160095,2174958110873816567,3233607206625473823,10384758546794291200,11385381854694604864,16203670010592354561,1155139077843062790,1006854963707384353,17370665280172134798,72548036102958605,72075190722298112,8760312096493043473,477106266282398073,8288858593]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_6 : List (List Nat) := [[w59,w2,w4,w1,w15,w24],[w2,w4,w65,w1,w15,w24],[w2,w4,w1,w15,w24,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_6 : LevelN true s8_T 7 s8_d_7_6 := levelStep_fast (nl := 258) (nx := s8_x_6) (decHints s8_P 190 [17294953149989314592,16203720565878423053,6775558987005755401,1809897633702600957,16146496052081799057,11644603886286605809,17356713594561122432,4255120989483687,14961097621744779599,5016743869935842570,9552004658713595215,3409576237390059653,3553320686955003,287560773664705839,2314270773882128479,1134907243704155653,13947399605713895938,12454980513098904058,16174097794443810288,2592489993945537011,85014247096386015,319]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_7 : List (List Nat) := [[w128,w2,w4,w1,w15,w24],[w305,w2,w4,w1,w15,w24],[w2,w4,w1,w141,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_7 : LevelN true s8_T 7 s8_d_7_7 := levelStep_fast (nl := 258) (nx := s8_x_6) (decHints s8_P 214 [1943866236156375082,5431107731954196258,16136430441658794676,12647779282200686609,17384208960221945330,723390710275240250,723401741617794816,60794742581995727,12911586734792421519,18234497327092671986,17577794565157478623,6555008907617001219,12610081217387429215,17294953149989264902,152543279839174941,3093982492019782112,17927156603503513568,6346099082293434448,1707281075517389231,16069168588593281855,8222995106389423393,9185962190872383506,5251467151714189079,6378646392780496376,2160231425035449077,16858532448817841586,15195632199626872239,295453682]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_8 : List (List Nat) := [[w2,w4,w1,w15,w24,w44],[w66,w2,w4,w1,w15,w24],[w150,w2,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_8 : LevelN true s8_T 7 s8_d_7_8 := levelStep_fast (nl := 258) (nx := s8_x_6) (decHints s8_P 199 [1302047128010487265,8727440717008343568,16236023393412026745,1850933243185995249,6778710256081965167,9019214786842008495,2158513133442801423,3593682415781011251,274811874496945654,1286615264836123823,5740890072361409201,1765317766999125522,2238572661190926207,17573291595020853140,134995833817862473,1856679271964025842,1161839648018706206,2159776468314231329,3958963235167789555,1715693464637542591,9750822580073209710,16239522241488166423,60147]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_d_7 : List (List Nat) := (((s8_d_7_0 ++ s8_d_7_1) ++ (s8_d_7_2 ++ s8_d_7_3)) ++ ((s8_d_7_4 ++ s8_d_7_5) ++ (s8_d_7_6 ++ (s8_d_7_7 ++ s8_d_7_8))))
set_option maxRecDepth 16384 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := (LevelN_append (LevelN_append (LevelN_append s8_l_7_0 s8_l_7_1) (LevelN_append s8_l_7_2 s8_l_7_3)) (LevelN_append (LevelN_append s8_l_7_4 s8_l_7_5) (LevelN_append s8_l_7_6 (LevelN_append s8_l_7_7 s8_l_7_8))))
def s8_x_7 := toC16 s8_d_7
theorem s8_n_7 : 29 = s8_d_7.length := rfl
def s8_d_8 : List (List Nat) := [[w2,w4,w1,w15,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 29) (nx := s8_x_7) (decHints s8_P 44 [15573212040925139522,18242631968419409188,9292329312314257423,8043987300431204596,16427758842068059126,213245378232127]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

private theorem liftedLower {T : Nat} {E} {R : List Nat} {G L : Nat}
    (hB : baseOK T [0,1,2,3,4,5] E = true)
    (gB : baseOK G R E' = true)
    (gl : LowN true R G (L + 1)) (f : Row → Row)
    (s : supply true ((rootsW R).map observe) ((theInputs.map observe).map (restrictRows f)))
    (out : restrictRows f (observe (W T)) = observe (W G) ∨
      restrictRows f (observe (W T)) = inv (observe (W G))) :
    LowN true [0,1,2,3,4,5] T (L + 1) := by
  apply lowOf hB
  intro k hk h
  have run := list_run h theInputs (baseOK_ok hB).2.2.1 rfl
  have nc : ¬ Constant (restrictRows f (observe (W T))) := by
    have hg := observe_proper (baseOK_ok gB).2.2.2.2.2
    rcases out with ho | ho
    · rwa [ho]
    · rw [ho]
      intro hc
      apply hg
      simpa only [inv_inv'] using inv_constant hc
  have lower : ∀ p bank, Reach true ((rootsW R).map observe) p bank →
      Available true bank (restrictRows f (observe (W T))) → L + 1 ≤ p := by
    intro p bank hr ha
    rcases out with ho | ho
    · exact gl p bank hr (ho ▸ ha)
    · rw [ho] at ha
      apply gl p bank hr
      simpa only [inv_inv'] using avail_inv rfl ha
  have projection := projected_bound f run nc (p := 0) Reach.start s lower
  omega


private def targetPlain : Nat := 26741080620797916
private def targetBase : List (Nat × Nat × Nat) := [(0, 4, 5), (1, 0, 2), (2, 0, 4), (3, 0, 8), (4, 2, 18), (5, 0, 32)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem targetOK : baseOK targetPlain [0,1,2,3,4,5] targetBase = true := by decide +kernel
private def projectRow (y : Row) : Row :=
  let vals : List (Fin 64) := [39, 38, 37, 36, 35, 34, 33, 32, 23, 22, 21, 20, 19, 18, 17, 16, 47, 46, 45, 44, 43, 42, 41, 40, 31, 30, 29, 28, 27, 26, 25, 24, 39, 38, 37, 36, 35, 34, 33, 32, 23, 22, 21, 20, 19, 18, 17, 16, 47, 46, 45, 44, 43, 42, 41, 40, 31, 30, 29, 28, 27, 26, 25, 24]
  vals.getD y.val 0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pinWire0 : restrictRows projectRow (observe (W (xN 0))) = inv (observe (W (xN 0))) := by
  funext r
  revert r
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pinWire1 : restrictRows projectRow (observe (W (xN 1))) = inv (observe (W (xN 1))) := by
  funext r
  revert r
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pinWire2 : restrictRows projectRow (observe (W (xN 2))) = inv (observe (W (xN 2))) := by
  funext r
  revert r
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pinWire3 : restrictRows projectRow (observe (W (xN 3))) = (observe (W (xN 4))) := by
  funext r
  revert r
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pinWire4 : restrictRows projectRow (observe (W (xN 4))) = (observe (W (xN 3))) := by
  funext r
  revert r
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pinWire5 : restrictRows projectRow (observe (W (xN 5))) = inv (observe (W (xN 3))) := by
  funext r
  revert r
  decide +kernel

private theorem supplyInputs : supply true ((rootsW s8_R).map observe) ((theInputs.map observe).map (restrictRows projectRow)) := by
  intro wire hw
  change wire ∈ [restrictRows projectRow (observe (W (xN 0))),restrictRows projectRow (observe (W (xN 1))),restrictRows projectRow (observe (W (xN 2))),restrictRows projectRow (observe (W (xN 3))),restrictRows projectRow (observe (W (xN 4))),restrictRows projectRow (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [pinWire0]
    exact avail_inv rfl (Or.inl (List.mem_map_of_mem (List.mem_map_of_mem (by decide : 0 ∈ s8_R))))
  · rw [pinWire1]
    exact avail_inv rfl (Or.inl (List.mem_map_of_mem (List.mem_map_of_mem (by decide : 1 ∈ s8_R))))
  · rw [pinWire2]
    exact avail_inv rfl (Or.inl (List.mem_map_of_mem (List.mem_map_of_mem (by decide : 2 ∈ s8_R))))
  · rw [pinWire3]
    exact (Or.inl (List.mem_map_of_mem (List.mem_map_of_mem (by decide : 4 ∈ s8_R))))
  · rw [pinWire4]
    exact (Or.inl (List.mem_map_of_mem (List.mem_map_of_mem (by decide : 3 ∈ s8_R))))
  · rw [pinWire5]
    exact avail_inv rfl (Or.inl (List.mem_map_of_mem (List.mem_map_of_mem (by decide : 3 ∈ s8_R))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem sameGoal : restrictRows projectRow (observe (W targetPlain)) =
    inv (observe (W s8_T)) := by
  funext r
  revert r
  decide +kernel

private theorem targetLB : LowN true [0,1,2,3,4,5] targetPlain 9 :=
  liftedLower targetOK s8_B s8_L projectRow supplyInputs
    (Or.inr sameGoal)

def targetRaw : Nat := 18420002993088753699
def targetCircuit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [15, 11]⟩], 16⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf targetRaw) 11 :=
  ⟨targetCircuit, by simp [PEqualNP.MetaComplexity.FanInTwo, targetCircuit], by decide,
    by decide +kernel⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf targetRaw) t) : 11 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := targetRaw) (Tp := targetPlain) (V := 11)
    (p0 := 0) (p1 := 3) (p2 := 19) (p3 := 51)
    (by decide +kernel) (by decide +kernel) targetOK targetLB h hlt
end PEqualNP.Outside.V_meta_129788__k11

theorem PEqualNP.Outside.V_meta_129788__k11 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420002993088753699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420002993088753699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129788__k11.upper, PEqualNP.Outside.V_meta_129788__k11.lower⟩
