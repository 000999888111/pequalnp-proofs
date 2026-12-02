import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127522__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 15914838024376868060
def w5 : Nat := 18085043209519168250
def w6 : Nat := 3472328296227680304
def w7 : Nat := 10127624197330734220
def w8 : Nat := 9838263505978427528
def w9 : Nat := 4919131752989213764
def w10 : Nat := 14699973487531969536
def w11 : Nat := 18446462603027742720
def w12 : Nat := 17216961135462248174
def w13 : Nat := 5787213827046133840
def w14 : Nat := 17506321826814554866
def w15 : Nat := 12731870419501494448
def w16 : Nat := 17072280789786094828
def w17 : Nat := 3038287259199220266
def w18 : Nat := 12153149036796881064
def w19 : Nat := 3617008641903833650
def w20 : Nat := 723401728380766730
def w21 : Nat := 2459565876494606882
def w22 : Nat := 11574427654092267680
def w23 : Nat := 18229723555195321596
def w24 : Nat := 868082074056920076
def w25 : Nat := 11596945995831746800
def w26 : Nat := 18394107449893519172
def w27 : Nat := 13474975696904305408
def w28 : Nat := 12749885092893077744
def w29 : Nat := 6124988953138320640
def w30 : Nat := 17312101129311547456
def w31 : Nat := 19140590478557252
def w32 : Nat := 5764695485306654720
def w33 : Nat := 12610271374108307200
def w34 : Nat := 17294086455919964160
def w35 : Nat := 17721934948970067440
def w36 : Nat := 12320347724212513530
def w37 : Nat := 4629771061636907072
def w38 : Nat := 4899991162510656512
def w39 : Nat := 67555025218437360
def w40 : Nat := 17339123139398922400
def w41 : Nat := 18062524867779689130
def w42 : Nat := 18422818335611355050
def w43 : Nat := 18422724877122972330
def w44 : Nat := 18446742978492890880
def w45 : Nat := 1085102528146640640
def w46 : Nat := 18374686483949813760
def w47 : Nat := 17723342323853948400
def w48 : Nat := 14738254668489084040
def w49 : Nat := 280375465148160
def w50 : Nat := 18226345803934399728
def w51 : Nat := 18446727516610621680
def w52 : Nat := 1085086035472220160
def w53 : Nat := 18442505391958978800
def w54 : Nat := 6148914326164296960
def w55 : Nat := 14757394382794312704
def w56 : Nat := 12297922840961417130
def w57 : Nat := 17361657973812822000
def w58 : Nat := 225176545447116
def w59 : Nat := 18442521884633399280
def w60 : Nat := 1080880403494997760
def w61 : Nat := 17940362863843014904
def w62 : Nat := 14178673876263027908
def w63 : Nat := 3675205508907725808
def w64 : Nat := 13889313184910721216
def w65 : Nat := 17577817561837401072
def w66 : Nat := 18429010879589711808
def w67 : Nat := 17564306556793713600
def w68 : Nat := 3674993371882992384
def w69 : Nat := 6147507294877799760
def w70 : Nat := 18446744009285042160
def w71 : Nat := 281406257299440
def w72 : Nat := 18374967890207113200
def w73 : Nat := 264913582878960
def w74 : Nat := 4557430618215890688
def w75 : Nat := 12288259087233755784
def w76 : Nat := 14754017507706719424
def w77 : Nat := 18433514547937607632
def w78 : Nat := 14465782733441386688
def w79 : Nat := 17361552489416007680
def w80 : Nat := 18446649520004508160
def w81 : Nat := 1085097030588500480
def w82 : Nat := 12249977906276641280
def w83 : Nat := 11719107999768421026
def w84 : Nat := 12286007253059807872
def w85 : Nat := 6143003626529903936
def w86 : Nat := 4539697694678990592
def w87 : Nat := 18374967684048682944
def w88 : Nat := 4340410370284600380
def w89 : Nat := 12295014589755599520
def w90 : Nat := 18446463633819894000
def w91 : Nat := 71777149870080240
def w92 : Nat := 12587190073825341102
def w93 : Nat := 18378344610675883788
def w94 : Nat := 17578660955975578368
def w95 : Nat := 3746767223218188528
def w96 : Nat := 18432388630850633676
def w97 : Nat := 5859272520612467024
def w98 : Nat := 268212117763056
def w99 : Nat := 13902824189954408688
def w100 : Nat := 18446674740052476144
def w101 : Nat := 14771737443262513392
def w102 : Nat := 14757382013288497344
def w103 : Nat := 17361429550272098352
def w104 : Nat := 1148435428713435120
def w105 : Nat := 3688504376926679856
def w106 : Nat := 14757395207428033728
def w107 : Nat := 3675006566022528768
def w108 : Nat := 18432388579311026112
def w109 : Nat := 14757183328101338124
def w110 : Nat := 8102099357864587376
def w111 : Nat := 15046755950319947984
def w112 : Nat := 18446639212082995360
def w113 : Nat := 18082228416801733360
def w114 : Nat := 5832250510525092080
def w115 : Nat := 17364456273855836410
def w116 : Nat := 17316604797659443280
def w117 : Nat := 47851476196393130
def w118 : Nat := 54044020174749888
def w119 : Nat := 18446674533894045888
def w120 : Nat := 211930866303168
def w121 : Nat := 278159262022908
def w122 : Nat := 3377751260921868
def w123 : Nat := 18446475848706886668
def w124 : Nat := 13245679143948
def w125 : Nat := 18446515585744318512
def w126 : Nat := 3526372316402430192
def w127 : Nat := 18446686903399861248
def w128 : Nat := 17348130476094714048
def w129 : Nat := 1084258154755919628
def w130 : Nat := 281251638476748
def w131 : Nat := 876173328588
def w132 : Nat := 18446518678120772352
def w133 : Nat := 17361588498421825728
def w134 : Nat := 1085099281151364108
def w135 : Nat := 17361654726817545468
def w136 : Nat := 18374967735588290508
def w137 : Nat := 18446726485818470400
def w138 : Nat := 14703351238792891404
def w139 : Nat := 1030792151280
def w140 : Nat := 18446479095702163200
def w141 : Nat := 3689345503322124336
def w142 : Nat := 17361640450346250240
def w143 : Nat := 17361377598347673840
def w144 : Nat := 57421771435671756
def w145 : Nat := 18446687779573189836
def w146 : Nat := 730144440490
def w147 : Nat := 8608480056630015744
def w148 : Nat := 3458817978378760352
def w149 : Nat := 3472329120861401328
def w150 : Nat := 18216211673978305536
def w151 : Nat := 17330115802703130752
def w152 : Nat := 49540351826854064
def w153 : Nat := 12297828652328593920
def w154 : Nat := 6872316011595390720
def w155 : Nat := 3674994102027432874
def w156 : Nat := 5787214514240901360
def w157 : Nat := 12297828695278266890
def w158 : Nat := 13511829677408496
def w159 : Nat := 3458817291183992832
def w160 : Nat := 17348129651460993024
def w161 : Nat := 18413248040372076424
def w162 : Nat := 18420003542893920160
def w163 : Nat := 18424507211241815984
def w164 : Nat := 13524516048731159472
def w165 : Nat := 13527611517561453312
def w166 : Nat := 6866968313454157644
def w167 : Nat := 3689348595698578176
def w168 : Nat := 11574426966897500160
def w169 : Nat := 12659529495044140800
def w170 : Nat := 71776849222369450
def w171 : Nat := 18432387754677305088
def w172 : Nat := 3472540227093983472
def w173 : Nat := 12297817657212313600
def w174 : Nat := 17294087486712115440
def w175 : Nat := 14757394966909865096
def w176 : Nat := 17361641137541017760
def w177 : Nat := 14757394674852088900
def w178 : Nat := 11574427997689651440
def w179 : Nat := 18229723503655714032
def w180 : Nat := 14757394434333920268
def w181 : Nat := 16204198715729174752
def w182 : Nat := 17651002172490708212
def w183 : Nat := 45036683478958240
def w184 : Nat := 176609055252640
def w185 : Nat := 71776119077928960
def w186 : Nat := 14468034567615334600
def w187 : Nat := 18397485201154441040
def w188 : Nat := 6196671613727866880
def w189 : Nat := 3684563667122271010
def w190 : Nat := 1083695196212432650
def w191 : Nat := 18446463333172183210
def w192 : Nat := 18446556061516125440
def w193 : Nat := 12321567108377804800
def w194 : Nat := 18422817605466914560
def w195 : Nat := 12297641735351828480
def w196 : Nat := 17361553176610775200
def w197 : Nat := 18446650250148948650
def w198 : Nat := 187647121205930
def w199 : Nat := 18398892232440938240
def w200 : Nat := 6148820867675914240
def w201 : Nat := 6076574518398440532
def w202 : Nat := 9982943851654580874
def w203 : Nat := 3746713415867891712
def w204 : Nat := 13522827173100698538
def w205 : Nat := 9847833801217706154
def w206 : Nat := 14771525306237779968
def w207 : Nat := 18229710309516177648
def w208 : Nat := 3675217672255110912
def w209 : Nat := 14757170082422194176
def w210 : Nat := 13527593556008217258
def w211 : Nat := 9838301035402668714
def w212 : Nat := 768438411859724970
def w213 : Nat := 1152640029898506240
def w214 : Nat := 11577242446809702570
def w215 : Nat := 17365598692207165440
def w216 : Nat := 18442520853841248000
def w217 : Nat := 17361376567555522560
def w218 : Nat := 12297818344407081120
def w219 : Nat := 18379188984066604800
def w220 : Nat := 17294102948594384640
def w221 : Nat := 18446743708637331370
def w222 : Nat := 12297642465496268970
def w223 : Nat := 17365863605790044400
def w224 : Nat := 3689292520605548544
def w225 : Nat := 263882790727680
def w226 : Nat := 4557361348983324672
def w227 : Nat := 13835338433968537344
def w228 : Nat := 17578393774649966592
def w229 : Nat := 864971504121609984
def w230 : Nat := 868349255382531852
def w231 : Nat := 18374702976624234240
def w232 : Nat := 67818908009165040
def w233 : Nat := 17510262536618963712
def w234 : Nat := 267181325611776
def w235 : Nat := 11673508357745975808
def w236 : Nat := 1152903912689233920
def w237 : Nat := 17293822573129236480
def w238 : Nat := 1081144286285725440
def w239 : Nat := 18374950366740541440
def w240 : Nat := 14757170958595522764
def w241 : Nat := 4539628425446424576
def w242 : Nat := 13889366167627297008
def w243 : Nat := 14757448241684217084
def w244 : Nat := 13889382454143287232
def w245 : Nat := 17509995355293351936
def w246 : Nat := 868346987639799036
def w247 : Nat := 4543850550098067456
def w248 : Nat := 17361429344113668096
def w249 : Nat := 3459029428208726256
def w250 : Nat := 2450145114836740608
def w251 : Nat := 12297791853048793224
def w252 : Nat := 3689517697150995660
def w253 : Nat := 1085350949055099120
def w254 : Nat := 12249966911160360960
def w255 : Nat := 18229445395933298688
def w256 : Nat := 2459715994191571626
def w257 : Nat := 18374742559042843392
def w258 : Nat := 17578658688232845552
def w259 : Nat := 18229670572478745804
def w260 : Nat := 3472275313511104512
def w261 : Nat := 14699749187159851008
def w262 : Nat := 1080863910820577280
def w263 : Nat := 12249978593471408800
def w264 : Nat := 12297652773417781770
def w265 : Nat := 14468034567480590528
def w266 : Nat := 18446744073692839680
def w267 : Nat := 18446744069414584320
def w268 : Nat := 18446744070121979904
def w269 : Nat := 1152656586745774080
def w270 : Nat := 18379189048490131200
def w271 : Nat := 67553994427269120
def w272 : Nat := 1085102592318504960
def w273 : Nat := 723401728212336640
def w274 : Nat := 11574427654260697770
def w275 : Nat := 2863311530
def w276 : Nat := 1085367506153045760
def w277 : Nat := 17361641481306831610
def w278 : Nat := 17361376567808163840
def w279 : Nat := 18085043209350738160
def w280 : Nat := 18386788808439561984
def w281 : Nat := 3038240899322216448
def w282 : Nat := 3689348813882916864
def w283 : Nat := 18374966859417714474
def w284 : Nat := 707406378
def w285 : Nat := 14757395255531667456
def w286 : Nat := 4294901760
def w287 : Nat := 12297829379609722880
def w288 : Nat := 18378908608601456640
def w289 : Nat := 1085102592570167040
def w290 : Nat := 723390693009653760
def w291 : Nat := 723401731075648170
def w292 : Nat := 18446479159874027520
def w293 : Nat := 18446744069431296000
def w294 : Nat := 12297829379620864000
def w295 : Nat := 17361376567556505600
def w296 : Nat := 723401731075607050
def w297 : Nat := 18374966859431673600
def w298 : Nat := 723401728391252650
def w299 : Nat := 18377781609193209600
def w300 : Nat := 12297829382304604320
def w301 : Nat := 18446462603011031040
def w302 : Nat := 18377781652142882730
def w303 : Nat := 3038428546443422378
def w304 : Nat := 4557642818603974656
def w305 : Nat := 3038287261355125418
def w306 : Nat := 13889101255105511424
def w307 : Nat := 4557430887737720832
def w308 : Nat := 13889313185971814592
def w309 : Nat := 17578393774852079616
def w310 : Nat := 868082073854803968
def w311 : Nat := 578721385433180842
def w312 : Nat := 868068832470564864
def w313 : Nat := 18229445395731185664
def w314 : Nat := 3689292524041469952
def w315 : Nat := 18432388630837264128
def w316 : Nat := 18432107379198787584
def w317 : Nat := 18229670572276580352
def w318 : Nat := 18442240478376099840
def w319 : Nat := 18446462603026759680
def w320 : Nat := 18446462598748569600
def w321 : Nat := 18446463629540720880
def w322 : Nat := 67555029497610480
def w323 : Nat := 723578340130859690
def w324 : Nat := 14757395258765475840
def w325 : Nat := 18446744073456844800
def w326 : Nat := 71777214293606400
def w327 : Nat := 1085367505901322240
def w328 : Nat := 17361641477096079360
def w329 : Nat := 13889313185112837324
def w330 : Nat := 17294086456171626240
def w331 : Nat := 16711680
def w332 : Nat := 17361641481391042800
def w333 : Nat := 17361641477096141040
def w334 : Nat := 18374966859415944960
def w335 : Nat := 17361658038221602560
def w336 : Nat := 17361641481122672640
def w337 : Nat := 2814792727920810
def w338 : Nat := 1085086039514480640
def w339 : Nat := 18446462602775101440
def w340 : Nat := 71777214293606640
def w341 : Nat := 14757395258765525184
def w342 : Nat := 3689348814691381296
def w343 : Nat := 18446744073456906480
def w344 : Nat := 18374686483950796800
def w345 : Nat := 18446742978491907840
def w346 : Nat := 4557361348781211648
def w347 : Nat := 18446479160126668800
def w348 : Nat := 18442520853842231040
def w349 : Nat := 768437724664957450
def w350 : Nat := 922125269597948940
def w351 : Nat := 1085086035487948800
def w352 : Nat := 11574427654092923050
def w353 : Nat := 67555025219420400
def w354 : Nat := 13889101254044418048
def w355 : Nat := 13889313181676863488
def w356 : Nat := 868068828377776128
def w357 : Nat := 17578661995559780352
def w358 : Nat := 14757170078986272768
def w359 : Nat := 3689573990428311552
def w360 : Nat := 4042322160
def w361 : Nat := 18229723554993205488
def w362 : Nat := 3472328299461538032
def w363 : Nat := 4222124651642880
def w364 : Nat := 18446744073708568560
def w365 : Nat := 4293984240
def w366 : Nat := 18446744069430313200
def w367 : Nat := 18446462598732840960
def w368 : Nat := 868294004923223244
def w369 : Nat := 17361376563513262080
def w370 : Nat := 4042260480
def w371 : Nat := 13889326430589865164
def w372 : Nat := 1085086035219578880
def w373 : Nat := 18446744069667225600
def w374 : Nat := 252641280
def w375 : Nat := 17361658034195005440
def w376 : Nat := 868082077290777804
def w377 : Nat := 18374966859430690800
def w378 : Nat := 18446462598985482240
def w379 : Nat := 225179981368524
def w380 : Nat := 18446727516357980400
def w381 : Nat := 264917625139440
def w382 : Nat := 18446742978476179200
def w383 : Nat := 14757395255531719884

def s0_T : Nat := 6291624682010466128
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[4,6,8,9,10],[0,2,5,11])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [16,64,256,512,1024]
def s0_QM : List Nat := [1,4,32,2048]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 5 4 16 69905 1048575 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 8536140394893047414
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,16,32,64]
def s1_QM : List Nat := [1,8,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,1,3]]
def s1_d_1 : List (List Nat) := [[w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w1,w5],[w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 9186357512620507004
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,3,4,5,6,8,9,11,13,14],[0,1,7,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,64,256,512,2048,8192,16384]
def s2_QM : List Nat := [1,2,128,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 10 4 16 73300775185 1099511627775 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [1504]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 8970181431921507452
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,64]
def s3_QM : List Nat := [1,2,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_1 : List (List Nat) := [[w7,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w8,w1,w2],[w9,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 6300632018706257776
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[4,5,6,8,9,10,12],[0,2,7,11,13])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,32,64,256,512,1024,4096]
def s4_QM : List Nat := [1,4,128,2048,8192]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 7 5 32 1108378657 34359738367 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [0]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 15564677810327967744
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[11,12,14],[3,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2048,4096,16384]
def s5_QM : List Nat := [8,64,256,512,1024,8192]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 3 6 64 4161 262143 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 15625477333024561368
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,16,128]
def s6_QM : List Nat := [2,4,32]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 17872807838624577544
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[2,3,1],false) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[2,3,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,11,13,14],[1,2,7,8])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,2048,8192,16384]
def s7_QM : List Nat := [2,4,128,256]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 17690409270534796672
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[7,8,13],[2,3,5,6,9])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [128,256,8192]
def s8_QM : List Nat := [4,8,32,64,512]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 18068717411758045888
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [64,128,2048,4096]
def s9_QM : List Nat := [4,8,16,32,256]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 4 5 32 33825 1048575 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 18172174034252367872
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (12297829382473034410,4,[2,4,1,3],false) := mkSlice (w := 1) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,2,4,1],false) := mkSlice (w := 8) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (6148820867675914240,3,[1,3,2],false) := mkSlice (w := 16) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,3,2,4],false),(12297829382473034410,4,[2,4,1,3],false),(17361641481138401520,4,[1,0,3,4],false),(18374966859414961920,4,[0,2,4,1],false),(6148820867675914240,3,[1,3,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[11,15,20,26,28,29,30],[3,4,9,10,12,13,14,16,18,22,23,24,25])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2048,32768,1048576,67108864,268435456,536870912,1073741824]
def s10_QM : List Nat := [8,16,512,1024,4096,8192,16384,65536,262144,4194304,8388608,16777216,33554432]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 5 5 8191 7 13 8192 (ofL [4504149450301441,262176]) (ofL [1152921504606846975,2147483647]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[5,0,1,2,6,3,4]]
def s10_d_3 : List (List Nat) := [[w6,w0,w10,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w6,w0,w1,w3,w11],[w0,w10,w1,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 2 [0]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 2 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 2) (nx := s10_x_4) (decHints s10_P 12 [59734456672545]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 8629028554568398784
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [64,128,512,1024,4096,16384]
def s11_QM : List Nat := [2,4,8,16,2048,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 6 6 64 1090785345 68719476735 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 1446803456761533460
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,16]
def s12_QM : List Nat := [1,8,32,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 2 4 16 17 255 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w12,w5],[w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w0,w1,w5],[w9,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [16]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [12306]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 1736164148113840152
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,16]
def s13_QM : List Nat := [1,2,4,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s13_d_2 : List (List Nat) := [[w8,w12,w2],[w0,w1,w14],[w0,w15,w1],[w0,w16,w2],[w17,w1,w2],[w18,w1,w2],[w19,w0,w2],[w20,w13,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 8 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w8,w0,w1,w2],[w0,w1,w12,w2],[w21,w0,w1,w2],[w22,w0,w1,w2],[w0,w1,w2,w5],[w20,w0,w1,w2],[w6,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 8) (nx := s13_x_2) (decHints s13_P 10 [581519483136]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 7 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 7) (nx := s13_x_3) (decHints s13_P 12 [451118976617130256]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 6365935209750747224
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [8,16,64]
def s14_QM : List Nat := [1,2,4,32,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 3 5 32 1057 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w0,w14],[w18,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w8,w0,w2],[w21,w0,w2],[w0,w2,w23],[w24,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [16]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 4 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 4) (nx := s14_x_2) (decHints s14_P 4 [12816]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 1963599399682579264
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,5,[0,3,2],false) := mkSlice (w := 2) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (18374966859414961920,3,[0,2,1],true) := mkSlice (w := 8) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(14757395258967641292,5,[0,3,2],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,3,[0,2,1],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1),(3,0,2)]),(1,[(3,0,1),(3,3,2)]),(2,[]),(2,[(2,1,2)]),(1,[(1,0,2)]),(2,[(0,0,1)]),(1,[]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[]),(0,[(3,0,2)]),(1,[(0,1,2),(1,3,0)]),(1,[(3,0,2)]),(3,[]),(0,[(1,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[6,8,9,11,12],[0,1,2,3,4,7,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [64,256,512,2048,4096]
def s15_QM : List Nat := [1,2,4,8,16,128,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 18 18 1023 5 10 1024 1100586419201 1125899906842623 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,6,10,14,1,8,0,18,24,19,3,26,28,11,20,9],[22,23,25,27,30,31,16,7,21,29,13,17,4,5,12,15],[32,33,34,35,36,37,38]]
def s15_d_2 : List (List Nat) := [[w9,w25,w26],[w9,w25,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [6]) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 2 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w9,w13,w15,w3],[w9,w0,w28,w3],[w9,w29,w2,w26],[w9,w0,w30,w3],[w31,w0,w27,w2],[w9,w29,w27,w2],[w9,w32,w2,w3],[w9,w33,w2,w3],[w9,w13,w34,w3],[w9,w29,w35,w3],[w9,w29,w25,w3],[w9,w25,w2,w3],[w9,w25,w3],[w9,w36,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 2) (nx := s15_x_2) (decHints s15_P 12 [81816812013927]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 14 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w37,w9,w0,w2,w3],[w9,w0,w15,w2,w3],[w38,w9,w0,w2,w3],[w9,w0,w2,w3,w26],[w31,w9,w0,w2,w3],[w9,w0,w27,w2,w3],[w9,w13,w2,w3],[w9,w29,w2,w3],[w9,w0,w34,w2,w3],[w39,w9,w0,w2,w3],[w32,w0,w1,w2,w3],[w0,w33,w1,w2,w3],[w13,w29,w1,w2,w3],[w13,w0,w1,w34,w3],[w0,w1,w40,w2,w3],[w29,w0,w1,w35,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 14) (nx := s15_x_3) (decHints s15_P 58 [12755242377502796828,8435641295038008157,13288780071041480704,12733934955940196792,12970560626223499786,8]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w29,w25,w0,w1,w3],[w25,w0,w1,w2,w3],[w25,w0,w1,w3],[w0,w1,w2,w41,w3],[w0,w36,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 14) (nx := s15_x_3) (decHints s15_P 15 [13016610372288446898,4895689]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := (s15_d_4_0 ++ s15_d_4_1)
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append s15_l_4_0 s15_l_4_1)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 21 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w9,w0,w2,w3],[w13,w0,w1,w2,w3],[w0,w1,w2,w3,w42],[w29,w0,w1,w2,w3],[w0,w1,w34,w2,w3],[w39,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 21) (nx := s15_x_4) (decHints s15_P 128 [483501114618376465,169084046942275630,66202810600591867,16152927179085221808,2721514602848006194,7789902518112419875,8884245309476553250,52832301171804592,13482565329051824300,13912467779903218226,153741037385425456]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 6 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 6) (nx := s15_x_5) (decHints s15_P 17 [16274605735300592353,40576437]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 8603132461567997796
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,5,8,9,10,12],[0,1,3,4,7,11])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,32,256,512,1024,4096]
def s16_QM : List Nat := [1,2,8,16,128,2048]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 6 6 64 1090785345 68719476735 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1504]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 6331902747882778624
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[12,13,14,17,19,20,23,24,25,26,30],[4,7,8,10,15,21,27,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4096,8192,16384,131072,524288,1048576,8388608,16777216,33554432,67108864,1073741824]
def s17_QM : List Nat := [16,128,256,1024,32768,2097152,134217728,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 11 8 256 (ofL [72340172838076673,1052688]) (ofL [1152921504606846975,268435455]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_7 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [102368]) s17_cfg (LevelN_nil true s17_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 6007611723159130888
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (281470681808895,7,[2,1,0,3],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
def s18_Z : List SliceD := [(281470681808895,7,[2,1,0,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[3,9,12,17,18,20,24,30],[1,2,4,7,13,26,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,512,4096,131072,262144,1048576,16777216,1073741824]
def s18_QM : List Nat := [2,4,16,128,8192,67108864,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 127 8 7 128 567382630219905 72057594037927935 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_7 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [110560]) s18_cfg (LevelN_nil true s18_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 6877101567236923248
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[4,5,6,8,9,10,12],[0,2,7,13])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,64,256,512,1024,4096]
def s19_QM : List Nat := [1,4,128,8192]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 15 7 4 16 17895697 268435455 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [1504]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 8391460049216894068
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [4,16,32,64]
def s20_QM : List Nat := [1,128]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 3 4 2 4 85 255 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 3 := lowSearch s20_B s20_l_2 (by decide +kernel)

def s21_T : Nat := 8607636129915893620
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,16,32,256,512]
def s21_QM : List Nat := [1,2,8,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 15 5 4 16 69905 1048575 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 1518862150327866644
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[2,4,8,10,12],[0,3,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,16,256,1024,4096]
def s22_QM : List Nat := [1,8,32,64,512,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 5 6 64 17043521 1073741823 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [2016]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 1393678611127949136
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (4919131752989213764,4,[3,4,2],false) := mkSlice (w := 2) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (18374966859414961920,4,[2,4,1,0],true) := mkSlice (w := 8) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (14757395258967641292,5,[0,3,4,2],false) := mkSlice (w := 2) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (6148914691236517205,5,[1,3,4,2],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
def s23_Z : List SliceD := [(56294136361779,3,[0,2,3],false),(3689348814741910323,4,[0,2,3,4],false),(4919131752989213764,4,[3,4,2],false),(18374966859414961920,4,[2,4,1,0],true),(361700864190383365,4,[1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(868082074056920076,4,[0,3,4],false),(14757395258967641292,5,[0,3,4,2],false),(6148914691236517205,5,[1,3,4,2],false),(281470681808895,4,[0,1,2,3],false),(18446462603027742720,4,[2,3,1,0],true),(14355442858917939,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,1)]),(5,[]),(6,[]),(7,[]),(4,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[],[3]],[6,8,9,10,14,16,17,18,20,22,24,25,28],[0,1,2,7,11,13,19,21,26,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,256,512,1024,16384,65536,131072,262144,1048576,4194304,16777216,33554432,268435456]
def s23_QM : List Nat := [1,2,4,128,2048,8192,524288,2097152,67108864,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 13 13 2047 13 11 2048 (ofL [36046397799139329,1126449931223104,4098]) (ofL [1152921504606846975,1152921504606846975,8388607]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[8,5,7,9,3,6,2,10,1,11,0,14,13,15,16,22],[17,33,20,21,18,23,24,25,26,27,19,4,34,31,12,30]]
def s23_d_4 : List (List Nat) := [[w0,w1,w2,w43,w44],[w45,w0,w1,w2,w46],[w0,w1,w47,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [10]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 3 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w0,w48,w2,w3,w11],[w49,w0,w1,w2,w42,w11],[w0,w1,w35,w3,w11],[w29,w0,w1,w2,w11,w44],[w0,w1,w50,w3,w11],[w0,w1,w2,w46,w3,w51],[w49,w52,w0,w1,w2,w3],[w0,w1,w2,w3,w43,w11],[w0,w1,w2,w3,w53,w11],[w0,w1,w2,w46,w44],[w54,w0,w1,w2,w3,w11],[w0,w55,w2,w3,w11],[w45,w0,w1,w2,w3,w11],[w0,w56,w1,w2,w3,w11],[w0,w1,w2,w57,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 3) (nx := s23_x_4) (decHints s23_P 32 [9536479594815973000,12975068733307466162,755714]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 15 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w0,w1,w2,w3,w42,w11],[w29,w0,w1,w2,w3,w11],[w0,w10,w1,w2,w3,w11],[w58,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w59,w11],[w60,w0,w1,w2,w3,w11],[w0,w1,w2,w46,w3,w11],[w0,w1,w2,w3,w11,w44],[w49,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 15) (nx := s23_x_5) (decHints s23_P 250 [7089258752608768819,7139494521069583874,1806842714369623586,7161589479191556407,1306049757605536038,3577356197619377945,8223929231491625830,361135822681231906,7710180222966244693,5948714391999604,2022117355018459408,7714819004574021555,12975234951226161585,5229739829738286227,5436349443291103931,586051919790818369,18129821989967299051,28945]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 9 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 9) (nx := s23_x_6) (decHints s23_P 40 [12901460202452378403,13487350882444028724,16937387953472152498,1284209659]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 9182979761359585136
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s24_B s20_B s20_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[4,5,6,8,11,13,14],[0,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,32,64,256,2048,8192,16384]
def s24_QM : List Nat := [1,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 3 7 2 4 5461 16383 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 6133996289834112288
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s25_B s14_B s14_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[5,8,10,12],[0,1,2,4,6,7,9,11,13])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [32,256,1024,4096]
def s25_QM : List Nat := [1,2,4,16,64,128,512,2048,8192]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 511 4 9 512 134480385 68719476735 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2784]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 8646761478105298880
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[6,7,9,10,12,14,17,18,19,20,25,26],[1,2,3,4,11,15,27])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,128,512,1024,4096,16384,131072,262144,524288,1048576,33554432,67108864]
def s26_QM : List Nat := [2,4,8,16,2048,32768,134217728]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 127 12 7 128 (ofL [72624976668147841,132104]) (ofL [1152921504606846975,16777215]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2528]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 3761688987579986996
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [4,16,32]
def s27_QM : List Nat := [1,2,8,64,128]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 31 3 5 32 1057 32767 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_1 : List (List Nat) := [[w1,w61],[w62,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 2 = s27_d_1.length := rfl
def s27_d_2 : List (List Nat) := [[w8,w1,w2],[w9,w1,w2],[w1,w2,w5],[w20,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 2) (nx := s27_x_1) (decHints s27_P 2 [16]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 4 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 4) (nx := s27_x_2) (decHints s27_P 4 [12816]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 3829244012798424356
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (71777214294589695,5,[0,2,1],false) := mkSlice (w := 0) s28_B s13_B s13_L (by decide +kernel)
def s28_Z : List SliceD := [(71777214294589695,5,[0,2,1],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[2,5,8,12,13],[0,3,4,6,9,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,32,256,4096,8192]
def s28_QM : List Nat := [1,8,16,64,512,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 5 6 64 17043521 1073741823 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [45024]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 6327654028793632720
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s29_B s13_B s13_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[4,7,8,9,10,14],[0,3,5,11,13,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,128,256,512,1024,16384]
def s29_QM : List Nat := [1,8,32,2048,8192,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 63 6 6 64 1090785345 68719476735 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [36832]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 2107505886741093744
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (18374966859414961920,4,[1,4,2,0],true) := mkSlice (w := 8) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (12297829382473034410,6,[3,2,1,4],false) := mkSlice (w := 1) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (723401728380766730,3,[3,1,4],false) := mkSlice (w := 1) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (17361641481138401520,4,[3,4,1,0],true) := mkSlice (w := 4) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (4919131752989213764,4,[2,4,3],false) := mkSlice (w := 2) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (18374686483949813760,3,[1,2,0],true) := mkSlice (w := 24) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (6148914691236517205,5,[1,2,4,3],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (187647121205930,5,[1,3,2],false) := mkSlice (w := 1) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (56294136361779,3,[0,3,2],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (225176545447116,3,[0,2,3],false) := mkSlice (w := 2) s30_B s20_B s20_L (by decide +kernel)
def s30_Z : List SliceD := [(23925738098196565,4,[1,2,4],false),(57421771435671756,4,[0,2,4],false),(18374966859414961920,4,[1,4,2,0],true),(3689348814741910323,4,[0,3,2,4],false),(12297829382473034410,6,[3,2,1,4],false),(723401728380766730,3,[3,1,4],false),(17361641481138401520,4,[3,4,1,0],true),(4919131752989213764,4,[2,4,3],false),(18374686483949813760,3,[1,2,0],true),(217020518514230019,3,[0,3,4],false),(281470681808895,6,[0,1,3,2],false),(6148914691236517205,5,[1,2,4,3],false),(187647121205930,5,[1,3,2],false),(56294136361779,3,[0,3,2],false),(225176545447116,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_14
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(0,[]),(2,[]),(3,[]),(4,[(1,0,1),(0,4,2)]),(5,[]),(6,[]),(7,[(1,0,2)]),(8,[]),(7,[]),(9,[]),(1,[(3,0,1)]),(10,[(1,1,2),(0,4,0)]),(4,[(2,0,2),(1,4,1)]),(10,[]),(11,[]),(4,[]),(4,[(1,0,1),(2,4,2)]),(12,[]),(12,[(0,0,2)]),(12,[(2,0,2)]),(12,[(1,1,2)]),(13,[]),(10,[(3,1,3)]),(10,[(0,1,3)]),(10,[(0,1,2)]),(4,[(1,0,2),(1,0,3)]),(10,[(1,1,2)]),(10,[(3,1,2),(1,4,3)]),(10,[(3,1,2),(3,4,3)]),(10,[(3,1,2)]),(14,[]),(10,[(3,2,3)]),(10,[(1,2,3),(2,4,1)]),(12,[(2,1,2)]),(4,[(1,1,3),(2,4,0)]),(4,[(3,0,2)]),(10,[(2,1,2)]),(10,[(0,2,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,5,6,8,10,11,14,16,17,18,19,20,21,24,26,27,28],[0,1,2,3,7,9,13,15,22,23,25,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,64,256,1024,2048,16384,65536,131072,262144,524288,1048576,2097152,16777216,67108864,134217728,268435456]
def s30_QM : List Nat := [1,2,4,8,128,512,8192,32768,4194304,8388608,33554432,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 40 40 16383 17 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,17593259851780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[1,2,3,15,17,9,16,19,6,7,4,11,10,23,22,21],[50,0,25,54,47,40,8,43,45,46,20,24,35,37,42,44],[49,60,64,68,41,12,48,51,53,55,59,61,62,63,67,73],[26,84,28,90,31,96,102,104,5,57,65,66,69,70,71,72],[79,81,82,85,86,87,93,94,95,97,99,33,111,135,149,13],[52,56,58,74,75,76,77,78,80,88,89,91,101,103,105,106],[107,108,109,110,112,113,114,115,136,141,18,83,29,30,92,32],[98,100,38,120,121,122,124,125,139,142,145,153,14,27,34,36],[116,117,118,119,123,39,126,127,128,129,130,131,132,133,134,137],[138,140,143,144,146,147,148,150,151,152,154,155,156,157,158,159],[160,161]]
def s30_d_3 : List (List Nat) := [[w63,w0,w64,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w0,w64,w65,w66,w11],[w0,w64,w67,w59,w11],[w68,w69,w64,w59,w11],[w68,w0,w64,w11,w70],[w71,w68,w0,w64,w11],[w63,w0,w64,w3,w11],[w68,w0,w64,w72,w11],[w73,w68,w0,w64,w44],[w73,w74,w0,w1,w3],[w45,w75,w1,w2,w11],[w68,w69,w76,w2,w11],[w63,w0,w1,w2,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 6 [734887850091]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 12 = s30_d_4.length := rfl
def s30_d_5_0 : List (List Nat) := [[w0,w1,w2,w77,w11],[w0,w78,w2,w3,w11],[w0,w1,w79,w2,w3,w80],[w81,w0,w1,w2,w3,w80],[w82,w0,w76,w2,w59,w11],[w83,w64,w2,w3,w11],[w68,w0,w64,w2,w66,w11],[w0,w64,w1,w66,w59,w11],[w84,w64,w1,w2,w66,w11],[w68,w0,w2,w66,w11],[w0,w76,w2,w3,w11],[w84,w1,w2,w66,w11],[w85,w1,w2,w66,w11],[w0,w76,w2,w66,w11],[w0,w1,w2,w66,w11],[w86,w0,w1,w2,w11,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 12) (nx := s30_x_4) (decHints s30_P 48 [13301549215995961826,144128042913086218,5913827448629240352,773860904]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w0,w1,w2,w87,w11],[w88,w0,w2,w3,w11],[w0,w64,w2,w67,w3,w11],[w0,w64,w65,w3,w11],[w68,w0,w64,w2,w59,w11],[w68,w0,w64,w59,w11],[w68,w0,w64,w3,w11,w51],[w73,w68,w0,w64,w3,w11],[w68,w0,w64,w2,w11,w44],[w89,w64,w1,w3,w59,w11],[w69,w64,w1,w3,w59,w11],[w0,w64,w76,w3,w59,w11],[w0,w64,w1,w3,w11,w70],[w71,w0,w64,w1,w3,w11],[w0,w64,w1,w3,w11,w90],[w91,w0,w64,w1,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 12) (nx := s30_x_4) (decHints s30_P 44 [48132880764771106,272098344511997616,13382937489832201392,14636147674875390748,1216]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_2 : List (List Nat) := [[w0,w64,w1,w3,w72,w11],[w73,w0,w64,w1,w3,w44],[w74,w0,w1,w2,w3,w11],[w92,w1,w2,w3,w93,w11],[w83,w1,w2,w3,w93,w11],[w71,w24,w0,w1,w3,w11],[w24,w0,w1,w3,w11,w90],[w91,w24,w0,w1,w3,w11],[w24,w0,w1,w3,w72,w11],[w73,w24,w0,w1,w3,w44],[w0,w1,w2,w94,w3,w11],[w95,w0,w1,w2,w3,w11],[w75,w1,w2,w59,w11],[w75,w1,w2,w11,w44],[w45,w0,w1,w2,w96,w11],[w73,w0,w1,w65,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_2 : LevelN true s30_T 5 s30_d_5_2 := levelStep_fast (nl := 12) (nx := s30_x_4) (decHints s30_P 33 [153329168694362347,4751895745850905120,24715025445]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_3 : List (List Nat) := [[w97,w1,w65,w3,w11],[w98,w0,w1,w65,w3,w11],[w0,w99,w1,w59,w11],[w0,w99,w1,w3,w11,w51],[w0,w99,w1,w3,w11,w100],[w68,w69,w1,w2,w59,w11],[w68,w0,w76,w2,w59,w11],[w68,w0,w76,w2,w11],[w68,w0,w1,w2,w11,w70],[w71,w68,w0,w1,w2,w11],[w0,w1,w101,w2,w3,w11],[w68,w0,w102,w2,w3,w11],[w63,w0,w1,w2,w3,w11],[w68,w0,w1,w2,w72,w11],[w73,w68,w0,w1,w2,w44],[w45,w68,w0,w1,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_3 : LevelN true s30_T 5 s30_d_5_3 := levelStep_fast (nl := 12) (nx := s30_x_4) (decHints s30_P 45 [9226487509915094801,2162326348101278524,12904046967538371275,452023006104781]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_4 : List (List Nat) := [[w0,w1,w103,w2,w3,w44],[w58,w45,w0,w1,w2,w3],[w104,w0,w1,w2,w11],[w89,w76,w1,w2,w3,w11],[w89,w76,w2,w3,w11],[w69,w76,w1,w2,w3,w11],[w69,w76,w2,w3,w11],[w105,w69,w2,w3,w11],[w0,w106,w2,w3,w11],[w107,w0,w1,w2,w11,w51],[w0,w1,w2,w108,w11],[w0,w109,w1,w2,w3,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_4 : LevelN true s30_T 5 s30_d_5_4 := levelStep_fast (nl := 12) (nx := s30_x_4) (decHints s30_P 25 [3301801698576258738,16330882322886478171,20849]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := ((s30_d_5_0 ++ s30_d_5_1) ++ (s30_d_5_2 ++ (s30_d_5_3 ++ s30_d_5_4)))
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append (LevelN_append s30_l_5_0 s30_l_5_1) (LevelN_append s30_l_5_2 (LevelN_append s30_l_5_3 s30_l_5_4)))
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 76 = s30_d_5.length := by decide +kernel
def s30_d_6_0 : List (List Nat) := [[w0,w1,w2,w61,w3,w11],[w110,w0,w1,w2,w3,w11],[w8,w0,w64,w2,w3,w11],[w0,w1,w2,w14,w3,w11],[w0,w1,w111,w2,w3,w11],[w21,w0,w64,w2,w3,w11],[w0,w1,w2,w3,w112],[w0,w1,w2,w113,w3,w11],[w114,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 263 [289519663497758310,5063281098618967657,16610213520186172416,619707381516904465,13288846551989651520,16184044004115375759,2399170751858214033,4629812868948513554,6138706642163820032,5188157218248175891,18086586979779812996,12734031808337157752,16653767942503260544,667173101228138001,4765953436221556992,2902114626269492563,1261289809621763090,13970480512500633063,511489363]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w82,w0,w1,w2,w59,w11],[w0,w1,w2,w115,w3,w11],[w0,w1,w116,w2,w3,w11],[w117,w0,w1,w2,w59,w11],[w24,w0,w64,w2,w3,w11],[w24,w0,w1,w2,w3,w11],[w0,w64,w1,w2,w3,w66,w11],[w0,w64,w1,w2,w66,w11],[w0,w1,w2,w3,w66,w11],[w0,w1,w2,w66,w11],[w118,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 281 [1418916532297207842,4256188345544358724,1288602383114724923,9324250460843225412,3842433892041760928,4774985614771753512,11047929268955456578,9910602254942002057,1306325407289853078,2342347590597162323,14116533623367580176,9800595128973305995,2738787269075528608,2331774038013264454,2455059940371407451,13487858715350736928,11567589287448289996,2486075667131849888,172335413051741568,37599545336322]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := [[w86,w0,w64,w1,w2,w11],[w86,w0,w1,w2,w11],[w0,w1,w2,w3,w11,w119],[w120,w0,w1,w2,w3,w11],[w0,w64,w2,w23,w3,w11],[w0,w64,w10,w2,w3,w11],[w68,w0,w64,w2,w3,w11],[w0,w64,w1,w2,w3,w59,w11],[w0,w64,w1,w3,w59,w11],[w39,w0,w64,w1,w3,w11],[w0,w64,w1,w2,w3,w11,w51],[w0,w64,w1,w3,w11,w51],[w73,w0,w64,w1,w3,w11],[w0,w64,w1,w2,w3,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 260 [36178434013039488,16249744469354097536,5081515646804426991,2391464557542005318,17460884175690552609,2345830959895137,6560085623033097480,12876882668698599426,13105752612965194496,15118584844248046638,9270317889793755074,11173589073862000747,10124901465102090512,1083256448140448015,4523021471647795330,3141692830905831621,800843640006522923,3472337448255356939,831063357809197064,1331742970675233672,10109748268388984915,8]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := [[w121,w0,w1,w2,w3,w11],[w24,w92,w1,w2,w3,w11],[w24,w83,w1,w2,w3,w11],[w83,w1,w2,w3,w11],[w0,w64,w1,w2,w3,w11],[w24,w0,w1,w2,w3,w93,w11],[w0,w1,w2,w3,w93,w11],[w122,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w123],[w124,w0,w1,w2,w3,w11],[w24,w6,w0,w2,w3,w11],[w24,w0,w1,w3,w59,w11],[w39,w24,w0,w1,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 264 [1306384273196147782,11067761335546237920,11072547823859570975,1845836568377473291,11072544681887898143,12734382847287146763,10426362327308312081,2542372707506443,10377231635604615809,10457536426102207200,2378483482394510848,2613251295397683714,158280342444900966,217181262888715846,7373593627498455381,11091531718264460709,10451052638033157001,648687374797111568,13555563428048771358,17858784]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_4 : List (List Nat) := [[w24,w0,w1,w3,w11,w51],[w73,w24,w0,w1,w3,w11],[w24,w0,w1,w2,w3,w11,w44],[w0,w1,w2,w3,w11,w125],[w0,w1,w2,w3,w125],[w6,w0,w1,w2,w3,w11,w51],[w0,w1,w2,w50,w3,w11],[w126,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w127],[w0,w10,w1,w2,w3,w11,w51],[w75,w1,w2,w3,w11],[w0,w1,w2,w96,w59,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_4 : LevelN true s30_T 6 s30_d_6_4 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 240 [5418674998270736793,815425929576385355,835712202156585145,5846082116591519755,5818854544675644051,6160977289607005829,4468153648290281484,71503805704700392,5078711807690982744,1152957082236915782,10771242536739390,2166235085196628240,9609892361619392070,4545558172522322261,2162543806646362800,2238613173464732193,2387215730744620372,2486587336515773037,5644269789714]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_5 : List (List Nat) := [[w0,w1,w128,w2,w3,w11],[w129,w0,w1,w2,w3,w11],[w0,w1,w2,w96,w11,w44],[w130,w0,w1,w2,w3,w11],[w131,w0,w1,w2,w3,w11],[w0,w1,w2,w65,w3,w11],[w0,w1,w65,w3,w11],[w0,w99,w1,w2,w3,w11],[w0,w99,w1,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_5 : LevelN true s30_T 6 s30_d_6_5 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 233 [2887407557323802182,7300372943432909451,6138725228325439044,17663822465728651267,1091416070226452772,7225499151652561705,9625277354553619,2893879584286189525,5279984673946083362,17573360217379372176,1393073682269665555,16221420226722275182,1869549184393223681,1229517890718680606,1734413851145867816,16001922245786145165,17884911297532858848,2066382709027]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_6 : List (List Nat) := [[w0,w1,w2,w3,w11,w132],[w0,w1,w2,w3,w132],[w68,w0,w1,w2,w59,w11],[w68,w0,w1,w2,w3,w11,w51],[w73,w68,w0,w1,w2,w3,w11],[w68,w0,w1,w2,w11,w44],[w0,w1,w133,w2,w3,w11],[w134,w0,w1,w2,w3,w11],[w0,w1,w2,w135,w3,w11],[w0,w1,w103,w2,w3,w11],[w0,w1,w2,w3,w136,w11],[w58,w0,w1,w2,w3,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_6 : LevelN true s30_T 6 s30_d_6_6 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 261 [11313925300714496481,16226806876847250773,17429245026321170447,9300252355519796547,967160179316535693,18073244427899432960,2113297981250927072,1364966990949453583,1306355959217037553,3316831950029918513,316484604559998365,15009511095796483,1306325380610934357,4153555142704117075,5057545757936996400,9444648020324057926,7088891043000844288,2486023493779727396,6148318883388334633,3697460839058833496,85]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_7 : List (List Nat) := [[w58,w0,w1,w2,w3,w44],[w39,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w137],[w0,w1,w34,w2,w59,w11],[w0,w1,w34,w2,w3,w11,w51],[w89,w1,w2,w3,w59,w11],[w89,w1,w2,w3,w11],[w69,w1,w2,w3,w59,w11],[w0,w76,w1,w2,w3,w59,w11],[w0,w76,w1,w2,w3,w11],[w0,w76,w2,w3,w59,w11],[w0,w76,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_7 : LevelN true s30_T 6 s30_d_6_7 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 299 [1224997812301017975,4770212458164191351,14165154631647844,9620779821421371682,10450935069749089059,1301574451308597792,7129852355825963330,5918312797853326114,13371667669152850514,12763785963435532817,1108470114067518803,13990484087776801424,5940848319739797290,2971532570500485879,2495005490501790735,3842432674058797328,5813319187250022666,17500181535400862912,2461500922151320962,839567125174886944,11109066549047069593,3122592196635402240,565189058167328]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_8 : List (List Nat) := [[w105,w0,w2,w3,w59,w11],[w105,w0,w2,w3,w11],[w39,w0,w1,w2,w59,w11],[w0,w1,w2,w3,w11,w70],[w71,w0,w1,w2,w3,w11],[w0,w138,w1,w2,w3,w11],[w0,w1,w2,w3,w59,w11],[w0,w1,w2,w3,w11,w90],[w139,w0,w1,w2,w3,w11],[w39,w60,w0,w1,w2,w11],[w0,w1,w2,w3,w11,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_8 : LevelN true s30_T 6 s30_d_6_8 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 274 [12833886749023281152,2315448419884397089,1967512461789963554,2313536408073018265,2310944883110792962,2572138306668339730,15175094603933180853,6413691195237225402,1414136211226042921,2238558649128723249,1307280164607889243,1306188293857218816,12826568415886205538,2531622371002024485,847224352339821877,3616992015604011173,5918436492654690786,2454743346031198392,6132880151033439713,302448075420217]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_9 : List (List Nat) := [[w0,w1,w2,w3,w140],[w73,w60,w0,w1,w2,w3,w11],[w0,w102,w1,w2,w3,w11,w51],[w0,w102,w1,w2,w3,w11],[w141,w0,w1,w2,w3,w11,w51],[w73,w0,w1,w2,w3,w51],[w91,w0,w1,w2,w3,w11],[w0,w109,w1,w2,w3,w11],[w0,w1,w2,w3,w72,w11],[w73,w0,w1,w2,w3,w44],[w0,w55,w1,w2,w3,w11,w44],[w0,w55,w1,w2,w3,w11],[w0,w1,w142,w2,w3,w11,w44],[w0,w1,w142,w2,w3,w11],[w45,w0,w1,w2,w3,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_9 : LevelN true s30_T 6 s30_d_6_9 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 281 [16145703804803747809,3835692601787031057,5068054834661249915,3398546680123996742,6849880008508381739,817250524313516853,172335619452191203,4968933096508568226,5773494120132702991,3842901194654238290,2186642021008151296,5054766890928245515,3031752482730492482,3828994414498490370,1536032386414998903,3861093227552888689,740356301967667507,1373654192589740066,2475030704570763825,1374496333545096774,37762180129329]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_10 : List (List Nat) := [[w45,w0,w1,w2,w3,w11],[w0,w1,w2,w57,w3,w11],[w0,w1,w143,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_10 : LevelN true s30_T 6 s30_d_6_10 := levelStep_fast (nl := 76) (nx := s30_x_5) (decHints s30_P 79 [10597868372916528198,13992561935812628753,5063753906469876465,2536128388915322897,2463772324231792181,1191066150195]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s30_d_6 : List (List Nat) := (((s30_d_6_0 ++ s30_d_6_1) ++ (s30_d_6_2 ++ (s30_d_6_3 ++ s30_d_6_4))) ++ ((s30_d_6_5 ++ (s30_d_6_6 ++ s30_d_6_7)) ++ (s30_d_6_8 ++ (s30_d_6_9 ++ s30_d_6_10))))
set_option maxRecDepth 16384 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append (LevelN_append s30_l_6_0 s30_l_6_1) (LevelN_append s30_l_6_2 (LevelN_append s30_l_6_3 s30_l_6_4))) (LevelN_append (LevelN_append s30_l_6_5 (LevelN_append s30_l_6_6 s30_l_6_7)) (LevelN_append s30_l_6_8 (LevelN_append s30_l_6_9 s30_l_6_10))))
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 122 = s30_d_6.length := by decide +kernel
def s30_d_7_0 : List (List Nat) := [[w8,w0,w1,w2,w3,w11],[w21,w0,w1,w2,w3,w11],[w22,w0,w1,w2,w3,w11],[w20,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 122) (nx := s30_x_6) (decHints s30_P 193 [7621892305714275428,2180637717936103782,1948373956491103814,16457382781521916385,7018407872594404961,5061560285567086950,4499625021914761118,7377008770999546337,8318542555245724699,3334385848063355766,16249181761454883910,7378132446339997297,7377290245434992224,11001808104222258033,26583859503161737]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w82,w0,w1,w2,w3,w11],[w117,w0,w1,w2,w3,w11],[w0,w64,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 122) (nx := s30_x_6) (decHints s30_P 188 [11197743516323570788,8486865509869667942,16457811526685045534,6562059606512501875,7358994097614254353,4919372691670458907,123537170365605687,1358997602189840411,273110340137942641,18124648857536990640,18362898692298279848,12934849458663390321,10065492405571584722,45216110022291456,1094647397184769932,2164396968856964]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_2 : List (List Nat) := [[w0,w1,w2,w23,w3,w11],[w24,w0,w1,w2,w3,w11],[w6,w0,w1,w2,w3,w11],[w0,w10,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_2 : LevelN true s30_T 7 s30_d_7_2 := levelStep_fast (nl := 122) (nx := s30_x_6) (decHints s30_P 213 [433478064317444576,14835135349505334788,1360105301231742478,13155542485737406512,2263937439737618932,1139957291937663916,15637609184206720918,12685401050627847350,1089317755335410100,17345912551112318472,716618515092648096,3316342590932299917,211672486088082703,16725807922384077631,9292017303938670081,1590298487915776992,1085666581621773844,1273695289673191708,16153866582383194161,2167868310368886289]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_3 : List (List Nat) := [[w0,w1,w2,w3,w96,w11],[w144,w0,w1,w2,w3,w11],[w68,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w145]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_3 : LevelN true s30_T 7 s30_d_7_3 := levelStep_fast (nl := 122) (nx := s30_x_6) (decHints s30_P 242 [6994689571404448001,15082907272311100400,1288080140236037639,9049251280777458,13628174118482858287,14277292828955705857,17438056646459867714,3516502081840218224,13988510376651395777,72639364584254482,8355680612054539777,1157813512108581153,3410053817666055966,2168535391296232982,1165889008330203443,10590725869984092640,11416925990607772207,16383537405522047459,877922527333245697,4503668853657390,51]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_4 : List (List Nat) := [[w58,w0,w1,w2,w3,w11],[w0,w1,w34,w2,w3,w11],[w0,w1,w2,w3,w59,w11],[w39,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_4 : LevelN true s30_T 7 s30_d_7_4 := levelStep_fast (nl := 122) (nx := s30_x_6) (decHints s30_P 261 [827627912038926199,5715357438185395791,11665341676629577048,382862250436911264,16227376825867190067,1225274735225553250,16259104138814427616,16263607872415658289,4255952338403737474,17731195248049369489,5570745713650585524,652898873559462225,17653634527818354465,6845595618322542687,17445606920847832562,2279932559547883809,2620915965190345234,144234098878350883,3260361978791943947,1733907151776538451,148486936789653528,1175451675235323659,141115850262454049,8481]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_5 : List (List Nat) := [[w60,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w51],[w73,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_5 : LevelN true s30_T 7 s30_d_7_5 := levelStep_fast (nl := 122) (nx := s30_x_6) (decHints s30_P 230 [76843842799747425,6878669070290206481,1233423416148827672,2026126349464244496,3707370583061296121,10668799868798269299,4120606608840450553,15349857395425165086,2242292704999421430,14264331390565051955,8959758027245952819,5860084534098284555,16659693743467617887,13326697414104981049,4557455364280481104,16659712563209248563,17615676523865666363,4264647975655493761,15132665391802302238,8011990728184041484,17541488606180419313,89708946246]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_6 : List (List Nat) := [[w49,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_6 : LevelN true s30_T 7 s30_d_7_6 := levelStep_fast (nl := 122) (nx := s30_x_6) (decHints s30_P 50 [76843843169240951,1288987103922155793,1229501518850539123,900589732893155]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := ((s30_d_7_0 ++ (s30_d_7_1 ++ s30_d_7_2)) ++ ((s30_d_7_3 ++ s30_d_7_4) ++ (s30_d_7_5 ++ s30_d_7_6)))
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append (LevelN_append s30_l_7_0 (LevelN_append s30_l_7_1 s30_l_7_2)) (LevelN_append (LevelN_append s30_l_7_3 s30_l_7_4) (LevelN_append s30_l_7_5 s30_l_7_6)))
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 24 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 24) (nx := s30_x_7) (decHints s30_P 40 [12991843362046330027,6583344133162091341,7058245123800637388,2104040209489797101,813]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 5149663452640790432
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (264913582878960,4,[3,1,0],false) := mkSlice (w := 4) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (18374966859414961920,3,[1,0,2],true) := mkSlice (w := 8) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (67555025218437360,4,[1,0,4],false) := mkSlice (w := 4) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (187647121205930,4,[1,3,2],false) := mkSlice (w := 1) s31_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (47851476196393130,3,[1,4,2],false) := mkSlice (w := 1) s31_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (17361376567555522560,3,[1,0,3],true) := mkSlice (w := 20) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SliceProp true s31_R s31_T (5787213827046133840,3,[3,1,4],false) := mkSlice (w := 4) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SliceProp true s31_R s31_T (18374686483949813760,3,[1,0,2],true) := mkSlice (w := 24) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SliceProp true s31_R s31_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s31_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_14 : SliceProp true s31_R s31_T (280375465148160,3,[1,0,2],true) := mkSlice (w := 8) s31_B s6_B s6_L (by decide +kernel)
def s31_Z : List SliceD := [(56294136361779,4,[2,0,3],false),(225176545447116,4,[0,2,3],false),(264913582878960,4,[3,1,0],false),(18374966859414961920,3,[1,0,2],true),(67555025218437360,4,[1,0,4],false),(57421771435671756,4,[0,2,4],false),(187647121205930,4,[1,3,2],false),(47851476196393130,3,[1,4,2],false),(2459565876494606882,4,[2,3,4],false),(17361376567555522560,3,[1,0,3],true),(18446462603027742720,4,[2,3,1,0],true),(5787213827046133840,3,[3,1,4],false),(18374686483949813760,3,[1,0,2],true),(1229782938247303441,3,[2,3,4],false),(280375465148160,3,[1,0,2],true)]
set_option maxRecDepth 16384 in
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_14
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,2)]),(5,[]),(5,[(0,0,1)]),(6,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(7,[]),(4,[(0,0,1)]),(8,[(1,1,2)]),(4,[]),(9,[]),(10,[]),(1,[(2,1,2)]),(5,[(2,1,2)]),(11,[]),(12,[]),(8,[]),(0,[(2,1,2)]),(13,[]),(14,[]),(6,[(3,0,1)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[5,7,8,9,10,14,16,17,18,20,21,22,24,25,26,30],[0,1,2,3,4,6,11,12,13,15,19,23,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [32,128,256,512,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,1073741824]
def s31_QM : List Nat := [1,2,4,8,16,64,2048,4096,8192,32768,524288,8388608,134217728,268435456,536870912,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 27 27 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[2,9,4,7,3,15,17,5,22,16,14,20,6,12,21,11],[8,10,27,24,29,32,34,13,30,33,35,79,28,31,40,43],[44,36,37,38,42,45,46,47,48,50,54,55,56,60,39,41],[51,53,58,59,63,64,66,85,96,97,19,49,52,57,62,65],[67,68,72,76,80,81,82,87,89,90,92,94,98,99,149,150],[0,18,61,69,70,71,73,75,77,78,83,86,88,91,93,95],[101,102,105,107,111,129,23,74,84,26,100,103,104,106,108,109],[110,112,113,114,115,117,118,125,126,127,130,131,136,138,141,162],[163,1,25,116,119,120,121,122,123,124,128,132,133,134,135,137],[139,140,142,143,144,145,146,147,148,151,152,153,154,155,156,157],[158,159,160,161,164,165,166,167]]
def s31_d_3 : List (List Nat) := [[w146,w68,w147,w2],[w148,w0,w1,w44],[w149,w0,w150,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [6616351]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 3 = s31_d_3.length := rfl
def s31_d_4_0 : List (List Nat) := [[w39,w110,w0,w1,w44],[w0,w1,w151,w2,w44],[w68,w147,w0,w2,w44],[w146,w68,w8,w2,w44],[w146,w147,w1,w2,w3],[w39,w0,w15,w1,w44],[w152,w0,w15,w1,w44],[w22,w0,w1,w128,w44],[w22,w153,w1,w34,w44],[w22,w0,w55,w34,w44],[w154,w0,w55,w2,w3],[w0,w55,w128,w2,w44],[w155,w0,w1,w2,w44],[w156,w0,w1,w34,w44],[w0,w55,w2,w150,w44],[w149,w0,w55,w34,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_0 : LevelN true s31_T 4 s31_d_4_0 := levelStep_fast (nl := 3) (nx := s31_x_3) (decHints s31_P 15 [14371685130263558976,41684783601]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_1 : List (List Nat) := [[w157,w0,w1,w34,w44],[w39,w149,w0,w1,w44],[w39,w149,w0,w55,w44],[w158,w149,w0,w1,w44],[w159,w149,w0,w55,w44],[w158,w149,w0,w55,w44],[w0,w55,w160,w2,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_1 : LevelN true s31_T 4 s31_d_4_1 := levelStep_fast (nl := 3) (nx := s31_x_3) (decHints s31_P 4 [463146523]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4 : List (List Nat) := (s31_d_4_0 ++ s31_d_4_1)
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := (LevelN_append s31_l_4_0 s31_l_4_1)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 23 = s31_d_4.length := rfl
def s31_d_5_0 : List (List Nat) := [[w39,w110,w0,w1,w3,w11],[w110,w0,w1,w2,w3,w44],[w0,w1,w151,w2,w3,w11],[w0,w1,w2,w161,w44],[w8,w1,w2,w3,w162,w11],[w6,w8,w22,w3,w11],[w8,w22,w1,w2,w3,w44],[w68,w8,w0,w2,w44],[w39,w8,w0,w1,w2,w44],[w147,w0,w1,w2,w3,w44],[w146,w8,w1,w2,w3,w44],[w0,w15,w1,w3,w59,w11],[w39,w0,w15,w1,w3,w11],[w0,w15,w1,w2,w3,w44],[w0,w15,w1,w3,w163,w11],[w152,w0,w15,w1,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_0 : LevelN true s31_T 5 s31_d_5_0 := levelStep_fast (nl := 23) (nx := s31_x_4) (decHints s31_P 77 [14052075269971720112,7715030559937462385,5430016562752594475,57214463110854066,12846339518440779840,12880647444458652727,259120400935693]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_1 : List (List Nat) := [[w0,w15,w1,w3,w44],[w0,w1,w2,w26,w44],[w9,w1,w2,w3,w162,w11],[w9,w22,w1,w2,w3,w44],[w0,w164,w1,w2,w3,w11],[w39,w9,w0,w1,w2,w44],[w0,w165,w1,w2,w3,w44],[w146,w9,w1,w2,w3,w44],[w22,w0,w1,w34,w162,w11],[w166,w0,w1,w2,w3,w11],[w22,w0,w1,w128,w3,w11],[w22,w0,w1,w2,w96,w44],[w22,w0,w1,w34,w11,w44],[w22,w0,w1,w34,w44],[w154,w0,w1,w2,w3,w11],[w167,w22,w0,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_1 : LevelN true s31_T 5 s31_d_5_1 := levelStep_fast (nl := 23) (nx := s31_x_4) (decHints s31_P 56 [12911263435205585680,4731919058757288050,2493229497719013376,7722542329275053909,841332421]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_2 : List (List Nat) := [[w22,w0,w1,w142,w3,w11],[w168,w0,w1,w2,w3,w44],[w154,w0,w1,w2,w3,w44],[w22,w153,w1,w2,w3,w44],[w54,w22,w1,w2,w3,w44],[w22,w0,w55,w2,w3,w44],[w167,w22,w0,w2,w3,w44],[w22,w0,w1,w142,w3,w44],[w0,w169,w1,w2,w3,w44],[w13,w153,w1,w2,w3,w44],[w167,w13,w0,w2,w3,w44],[w0,w48,w2,w3,w44],[w0,w1,w40,w3,w44],[w170,w0,w1,w2,w44],[w0,w1,w2,w66,w44],[w74,w0,w1,w2,w3,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_2 : LevelN true s31_T 5 s31_d_5_2 := levelStep_fast (nl := 23) (nx := s31_x_4) (decHints s31_P 57 [6587777118501218241,1662138326712320081,1873663763592608346,1126192818185750]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_3 : List (List Nat) := [[w0,w1,w128,w2,w44],[w153,w0,w1,w2,w96,w44],[w0,w55,w2,w96,w44],[w0,w1,w142,w2,w96,w44],[w0,w1,w2,w171,w44],[w68,w153,w0,w1,w2,w44],[w146,w68,w0,w1,w2,w44],[w68,w0,w55,w2,w44],[w172,w0,w1,w3,w44],[w173,w0,w1,w2,w3,w137],[w73,w0,w1,w34,w44],[w153,w0,w1,w34,w2,w44],[w0,w55,w34,w2,w44],[w139,w0,w1,w34,w44],[w39,w153,w0,w1,w2,w44],[w39,w54,w0,w1,w2,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_3 : LevelN true s31_T 5 s31_d_5_3 := levelStep_fast (nl := 23) (nx := s31_x_4) (decHints s31_P 112 [527523983182939579,296676825697092608,15781806339302507520,2594084380510258244,2451367782202474498,13172945081467487269,13344644205119227089,6205716204187076465,8823]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_4 : List (List Nat) := [[w39,w0,w55,w1,w2,w44],[w39,w0,w55,w2,w44],[w39,w167,w0,w2,w44],[w39,w0,w1,w142,w44],[w167,w153,w0,w2,w3,w11],[w153,w0,w1,w2,w3,w44],[w0,w55,w2,w3,w44],[w0,w1,w174,w3,w44],[w0,w1,w174,w44],[w156,w0,w1,w2,w3,w44],[w153,w0,w55,w2,w3,w44],[w167,w153,w0,w2,w3,w44],[w0,w175,w2,w3,w44],[w0,w1,w176,w3,w44],[w0,w177,w2,w3,w44],[w178,w0,w1,w2,w3,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_4 : LevelN true s31_T 5 s31_d_5_4 := levelStep_fast (nl := 23) (nx := s31_x_4) (decHints s31_P 95 [231683812592075813,4626111728881156528,2842674214902805219,16149362913285693490,2625042097769800258,1592585938993691678,34132002315265706,43]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_5 : List (List Nat) := [[w167,w54,w0,w2,w3,w44],[w149,w0,w1,w2,w3,w44],[w149,w0,w1,w3,w44],[w0,w55,w179,w3,w44],[w149,w0,w55,w2,w3,w44],[w149,w0,w55,w3,w44],[w0,w55,w2,w171,w44],[w157,w0,w1,w2,w3,w44],[w0,w180,w2,w3,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_5 : LevelN true s31_T 5 s31_d_5_5 := levelStep_fast (nl := 23) (nx := s31_x_4) (decHints s31_P 64 [7057170702286922758,122072246876414140,1978206252749029403,2829922814635164,13837029429169283325,7276342788]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5 : List (List Nat) := ((s31_d_5_0 ++ (s31_d_5_1 ++ s31_d_5_2)) ++ (s31_d_5_3 ++ (s31_d_5_4 ++ s31_d_5_5)))
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := (LevelN_append (LevelN_append s31_l_5_0 (LevelN_append s31_l_5_1 s31_l_5_2)) (LevelN_append s31_l_5_3 (LevelN_append s31_l_5_4 s31_l_5_5)))
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 89 = s31_d_5.length := by decide +kernel
def s31_d_6_0 : List (List Nat) := [[w110,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w161,w11],[w8,w22,w1,w2,w3,w11],[w117,w8,w1,w2,w3,w11],[w6,w8,w0,w2,w3,w11],[w68,w8,w0,w2,w3,w11],[w39,w8,w0,w1,w2,w3,w11],[w8,w0,w1,w2,w3,w44],[w0,w1,w181,w2,w3,w11],[w0,w1,w182,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelN true s31_T 6 s31_d_6_0 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 263 [2162637165368983828,5201688358002819208,11185590440936079681,2469064251981964210,5423472268586717506,5452464067317541905,3694151587700890571,1205609075497970500,90424123553167409,9847977654593258304,1230613009113743411,14627695163179322180,4273916849583829803,1131304795458769072,3462620501569044484,11761971762087855619,1131301511922462844,4901043462986601488,16146305168711758100,6043863882317828625,0]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := [[w0,w15,w1,w2,w3,w11],[w0,w15,w1,w3,w11],[w0,w1,w2,w3,w26,w11],[w9,w22,w1,w2,w3,w11],[w117,w9,w1,w2,w3,w11],[w9,w0,w1,w2,w3,w59,w11],[w39,w9,w0,w1,w2,w3,w11],[w9,w0,w1,w2,w3,w44],[w22,w0,w1,w2,w3,w162,w11],[w0,w1,w2,w3,w162,w11],[w183,w0,w1,w2,w3,w11],[w22,w0,w1,w2,w3,w11,w112],[w0,w1,w2,w3,w11,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelN true s31_T 6 s31_d_6_1 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 241 [3725518395683176929,4331902863036036576,13105507970016353808,1153005883580073170,13848571307172814910,4688846768466640389,12877115907276194068,3666259448798845890,10073428703159988497,1214913213758682369,6642814689158177248,13547109158139998976,5768481308672791313,1300232709952885515,1418948703791985938,382918141341422098,12731788318427230276,135471953239956312,2387950156811514369,1710511042724097]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_2 : List (List Nat) := [[w184,w0,w1,w2,w3,w11],[w22,w0,w1,w23,w3,w11],[w6,w22,w0,w1,w2,w3,w11],[w6,w22,w0,w1,w3,w11],[w22,w0,w1,w2,w3,w96,w11],[w22,w0,w1,w2,w3,w11,w145],[w22,w0,w1,w34,w3,w11],[w60,w22,w0,w1,w3,w11],[w22,w0,w1,w2,w3,w11,w44],[w22,w0,w1,w2,w3,w44],[w185,w22,w0,w1,w2,w3],[w0,w186,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_2 : LevelN true s31_T 6 s31_d_6_2 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 255 [7184104523965947922,2456189914355904867,2383049938903050752,4661508206619862705,12760580177237516464,6582864536022635046,13093290929685031787,2797029011019051078,1519140383509201148,6130161826223445341,2689160067191822001,2473916715150020875,1109586480204163931,153448739746877618,8211859630363578436,6582524392060861675,13642842898188391932,306264917537784085,7719487594449687313,2174640889724526629,21472]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_3 : List (List Nat) := [[w19,w0,w2,w3,w11],[w22,w0,w1,w2,w3,w11],[w20,w6,w0,w1,w3,w11],[w0,w1,w2,w3,w187,w11],[w13,w0,w1,w2,w3,w44],[w117,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w80],[w0,w1,w2,w3,w80],[w188,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_3 : LevelN true s31_T 6 s31_d_6_3 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 207 [16285295605366792673,1226175444891680273,2387208291321132371,5773657270954304875,16249647735137964578,94877211979678724,1375028420030828561,6491392551095176982,2667327329949549050,1373900333667848530,6130529395956256830,3679458561619022417,1589965493300711729,274157809289813475,2071751680334]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_4 : List (List Nat) := [[w0,w48,w2,w3,w11],[w189,w0,w2,w3,w11],[w0,w1,w40,w2,w3,w11],[w0,w1,w40,w3,w11],[w190,w0,w1,w3,w11],[w0,w1,w2,w3,w42,w44],[w0,w1,w116,w2,w3,w11],[w0,w1,w2,w3,w11,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_4 : LevelN true s31_T 6 s31_d_6_4 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 180 [273535669003751904,16243994440107630398,495819344872283709,1163426313245402116,12529437566020216065,4274445299546962523,1576908693633373499,3536188915349317086,1441593820061987297,3824138420827272099,12768042153026875665,7350456393159163986,1161395644015531344,1225262095693775872,6]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_5 : List (List Nat) := [[w146,w0,w1,w2,w3,w11],[w117,w0,w1,w2,w3,w44],[w117,w185,w0,w1,w2,w3],[w0,w1,w2,w3,w192],[w0,w193,w1,w2,w3],[w0,w1,w2,w3,w194,w11],[w195,w0,w1,w2,w3,w44],[w0,w1,w196,w2,w3,w11],[w0,w1,w2,w3,w197,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_5 : LevelN true s31_T 6 s31_d_6_5 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 207 [1266116228368588822,5783751332067347222,8291464701909472546,85587089268372279,16226807342847643716,3738302365277499423,2945415593091063825,1093208461599006,157064265415990791,2467972669535094530,2595200453772921600,2499516498772693355,73255056989755665,17397705742250251876,1516445433968]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_6 : List (List Nat) := [[w170,w0,w1,w2,w3,w11],[w198,w0,w1,w34,w2,w3,w11],[w198,w0,w1,w2,w3,w44],[w0,w1,w2,w3,w199,w11],[w200,w0,w1,w2,w3,w44],[w0,w1,w2,w3,w66,w11],[w0,w64,w1,w2,w3,w44],[w18,w0,w1,w2,w3,w11],[w18,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_6 : LevelN true s31_T 6 s31_d_6_6 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 208 [1237120159513055233,8138412314477400065,1153080256179344145,1238795635093804548,11053597175601697046,1093180863013120,157064265415990791,2594074584986879746,2604298147744284674,216350138679886592,433242813483713536,153128104703953967,16429729704644186180,2442115647705128481,2575533302154912542,34]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_7 : List (List Nat) := [[w201,w1,w2,w3,w11],[w202,w0,w1,w2,w3,w11],[w0,w1,w50,w3,w11],[w126,w0,w1,w3,w11],[w0,w1,w2,w3,w127],[w203,w0,w1,w2,w3],[w75,w0,w1,w2,w3,w11],[w0,w1,w128,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_7 : LevelN true s31_T 6 s31_d_6_7 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 155 [16293480173328666593,1153519931276606993,3711164281065169665,15997317069953581892,2162261084331704802,269655102214504931,2175291259645715790,16167382665666769888,802215796511350309,4843633785993957377,4636122711879595060,4914276291852774976,72097603]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_8 : List (List Nat) := [[w0,w1,w2,w96,w44],[w204,w1,w2,w3,w11],[w205,w0,w1,w2,w3,w11],[w205,w1,w2,w3,w11],[w0,w1,w2,w3,w132],[w0,w1,w206,w2,w3],[w68,w0,w1,w2,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_8 : LevelN true s31_T 6 s31_d_6_8 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 164 [12109931227641545792,4901273123715825831,884242515134562804,3594257607392559108,5783752498958557470,16509703944789886242,16365609235954015793,4630900251516198465,289358355329312004,3739146800389686276,2441004048940144864,5783831048795972638,17311908066763542302,8141407408]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_9 : List (List Nat) := [[w0,w1,w207,w3,w11],[w172,w0,w1,w3,w11],[w0,w1,w2,w3,w171,w11],[w0,w1,w2,w171,w11],[w208,w0,w1,w2,w11],[w0,w209,w1,w2,w3,w44],[w58,w0,w1,w2,w3,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_9 : LevelN true s31_T 6 s31_d_6_9 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 151 [6043863882317828576,1576293000422494208,16167377308552519710,3458868005423678530,423705614794752192,3445877532132526,5621336889305865744,2307288729866076641,13566874179604255,288511860326531136,4612882305332281856,632482186240]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_10 : List (List Nat) := [[w210,w1,w2,w3,w11],[w211,w1,w2,w3,w11],[w212,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w137],[w0,w1,w2,w3,w137],[w213,w0,w1,w2,w3],[w73,w0,w1,w34,w3,w11],[w0,w1,w34,w2,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_10 : LevelN true s31_T 6 s31_d_6_10 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 184 [3738020873104134624,2171263107565753568,1247571877262537696,2176737462238449957,288849544560191074,2314887811446091300,13145214694151312099,3685392702995898930,423723206944096803,5917818009332867678,3229732002658009634,4117189752683372754,15142560037113889315,841556524]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_11 : List (List Nat) := [[w0,w1,w34,w2,w44],[w89,w0,w1,w2,w3,w11],[w139,w0,w1,w2,w3,w11],[w39,w0,w1,w2,w11,w44],[w39,w0,w1,w2,w44],[w214,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w140],[w0,w1,w2,w215,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_11 : LevelN true s31_T 6 s31_d_6_11 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 233 [13371239336354076131,4327733988924015410,2459298914262721854,153145825271284800,5932843944657455883,2738298818273153378,4910368512669787426,10520446113558823459,16326079271643787817,2315751070144587057,15056978715286156629,1090701456696020855,2676580872453306175,2450821524942242818,3594468653551199024,16150539255082770974,2310311553617894930,196638]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_12 : List (List Nat) := [[w0,w1,w2,w3,w216,w11],[w0,w1,w217,w2,w3,w44],[w218,w0,w1,w2,w3,w11],[w73,w0,w1,w2,w3,w44],[w0,w1,w2,w219,w11],[w0,w1,w220,w2,w11],[w185,w0,w1,w2,w3],[w153,w0,w1,w2,w3,w11,w44],[w153,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_12 : LevelN true s31_T 6 s31_d_6_12 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 183 [2163168202345808353,9084027916911365,4616752697478152197,5404618849034174724,1591219185391850001,3613331809754161185,3230530519789610274,16347510162367586914,423705623331479041,16154552464232800990,6990483952651755025,12701278366338692630,1238783471427564064,524596175507632]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_13 : List (List Nat) := [[w0,w55,w2,w3,w11,w44],[w0,w55,w2,w3,w11],[w167,w0,w2,w3,w11,w44],[w167,w0,w2,w3,w11],[w0,w1,w142,w2,w3,w11],[w185,w0,w1,w2,w3,w44],[w185,w0,w1,w2,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_13 : LevelN true s31_T 6 s31_d_6_13 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 184 [11044073177168414304,3738040474630948448,18303625292731351520,4173609533813508,3406520119346857028,10838271376035608164,2784186784039684,136201975373235268,4630615228866768964,154881881497768203,2674616048647557152,1233740029371617296,2246979959044694110,16304966195572912130,1]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_14 : List (List Nat) := [[w153,w0,w1,w2,w3,w44],[w0,w1,w2,w3,w44,w221],[w146,w0,w1,w2,w3,w44],[w54,w0,w1,w2,w3,w44],[w0,w55,w1,w2,w3,w44],[w0,w55,w2,w3,w44],[w131,w0,w1,w2,w3,w44],[w167,w0,w2,w3,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_14 : LevelN true s31_T 6 s31_d_6_14 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 277 [522187905628913766,17394616406593564945,1081697543638290304,1181818998427328797,1242740030485565503,15952144669632188705,16254096280234767456,10838492452993550274,8152624874527923735,12277113236651626800,45318699865572090,306020405655822387,13563851459005488,3674990832483619315,1953345124540883699,4547239683355277882,17512035427999624965,4543880355055264688,1067364111601481321,32425561053989122,3765928704416629556,17429917891784863027,7580454404632831586,279702]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_15 : List (List Nat) := [[w0,w1,w142,w2,w3,w44],[w139,w0,w1,w2,w3,w44],[w222,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w44],[w0,w1,w2,w3,w44],[w0,w1,w223,w3,w11],[w0,w1,w174,w3,w11],[w185,w0,w1,w223,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_15 : LevelN true s31_T 6 s31_d_6_15 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 205 [6782210209005801773,16510794378251687577,9507404624283435505,5972431249239979104,2478476433675409405,1226424201661985317,1225314523530924288,2315415513303358992,2400490083569565726,4629735696298488113,5990688280626086916,16347510162636034642,423705623331479041,17298874688130376414,423652846776082465,123486]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_16 : List (List Nat) := [[w185,w0,w1,w174,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_16 : LevelN true s31_T 6 s31_d_6_16 := levelStep_fast (nl := 89) (nx := s31_x_5) (decHints s31_P 15 [1288066812918900704,505798750]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s31_d_6 : List (List Nat) := ((((s31_d_6_0 ++ s31_d_6_1) ++ (s31_d_6_2 ++ s31_d_6_3)) ++ ((s31_d_6_4 ++ s31_d_6_5) ++ (s31_d_6_6 ++ s31_d_6_7))) ++ (((s31_d_6_8 ++ s31_d_6_9) ++ (s31_d_6_10 ++ s31_d_6_11)) ++ ((s31_d_6_12 ++ s31_d_6_13) ++ (s31_d_6_14 ++ (s31_d_6_15 ++ s31_d_6_16)))))
set_option maxRecDepth 16384 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s31_l_6_0 s31_l_6_1) (LevelN_append s31_l_6_2 s31_l_6_3)) (LevelN_append (LevelN_append s31_l_6_4 s31_l_6_5) (LevelN_append s31_l_6_6 s31_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s31_l_6_8 s31_l_6_9) (LevelN_append s31_l_6_10 s31_l_6_11)) (LevelN_append (LevelN_append s31_l_6_12 s31_l_6_13) (LevelN_append s31_l_6_14 (LevelN_append s31_l_6_15 s31_l_6_16)))))
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 141 = s31_d_6.length := by decide +kernel
def s31_d_7_0 : List (List Nat) := [[w8,w0,w1,w2,w3,w11],[w0,w1,w12,w2,w3,w11],[w21,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_0 : LevelN true s31_T 7 s31_d_7_0 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 182 [13835193295249998848,1853281830338494465,200656601672136728,4468673688595639086,423670422048989371,16158986107702480913,3535661132101581585,76594385204084753,2613232444199932688,16429188908186895396,3544756768742645249,4630549515999383809,302867367030103556,4]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_1 : List (List Nat) := [[w9,w0,w1,w2,w3,w11],[w22,w0,w1,w2,w3,w11],[w0,w1,w2,w5,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_1 : LevelN true s31_T 7 s31_d_7_1 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 166 [10122999076800561408,13907588452205187072,14538465113025633811,12718765681139769396,13595299722532490056,13884615088770763787,2459268593345069086,1091509944270394641,2112611336842925777,6401815271125873234,1157955953908126417,2185106823048140575,5841506134130762465,4808237411008785]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_2 : List (List Nat) := [[w20,w0,w1,w2,w3,w11],[w13,w0,w1,w2,w3,w11],[w82,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w42,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_2 : LevelN true s31_T 7 s31_d_7_2 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 234 [2382688024015314210,1729696854995772706,16297987282007302680,1288682681199909586,1445688543351542050,1230625164300980241,6778619030961786899,1320207669101167146,4828792230901824830,135480874177332035,10515959227203587891,4472975003370197779,3536822272485692899,6028315731358200115,1445674284273898211,17415966445348460303,5832972690488746434,810348147962129]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_3 : List (List Nat) := [[w117,w0,w1,w2,w3,w11],[w29,w0,w1,w2,w3,w11],[w195,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_3 : LevelN true s31_T 7 s31_d_7_3 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 203 [14702848381474079539,17487510463505442085,5553815441606708193,4043690535317229835,4274256152355745333,135566421702687505,1247797405475213633,17433467259116916755,2175767889676680161,11505358410429409,1504255055638822944,924328768781160542,16145687263861281070,1153224833455112227,1166168493750166196,3320016049531847214,1118511]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_4 : List (List Nat) := [[w198,w0,w1,w2,w3,w11],[w200,w0,w1,w2,w3,w11],[w0,w64,w1,w2,w3,w11],[w0,w1,w2,w23,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_4 : LevelN true s31_T 7 s31_d_7_4 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 205 [2382945231387562720,1225029748138258705,4620694321757544704,1162969739272667200,10232459897586257921,216175183000633346,135862258864873806,593921002288647998,17293900497939571240,5925013246652186674,6710438340423794178,2387507233144632034,2449993382232187885,158156286637376066,16285053851289125346,8626765825]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_5 : List (List Nat) := [[w24,w0,w1,w2,w3,w11],[w6,w0,w1,w2,w3,w11],[w0,w10,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_5 : LevelN true s31_T 7 s31_d_7_5 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 161 [5764645870649741312,16155910627278204928,4611778240470966311,4611723544081023300,13835091315563709252,4083958288925869122,288793472134299678,298398810867179012,3738128496929555264,16150456430458248784,16164249057547464529,16149406749879722738,51]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_6 : List (List Nat) := [[w0,w1,w2,w3,w96,w11],[w144,w0,w1,w2,w3,w11],[w68,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_6 : LevelN true s31_T 7 s31_d_7_6 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 175 [284885903740765248,18084785508598804,1437807380601389059,17596740239834235940,85007521735001202,16158918761577841408,3593938336407508361,2589884520944885790,2604175921408590868,289431314577416276,2175771901491348799,216247549982409792,4845877872481796100,67389743]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_7 : List (List Nat) := [[w0,w209,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w145],[w58,w0,w1,w2,w3,w11],[w224,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_7 : LevelN true s31_T 7 s31_d_7_7 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 151 [2945457595756843008,9507627076943742527,16161695599414872383,1212841194445348388,3449827772968669970,224621439360315952,4468696736130663486,5621618252045352962,12839797584970322456,670777824825827363,9007353347502366,5395415797343453232,222803404000]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_8 : List (List Nat) := [[w0,w1,w34,w2,w3,w11],[w0,w1,w2,w3,w59,w11],[w39,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_8 : LevelN true s31_T 7 s31_d_7_8 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 187 [5918245665958466787,3760561561860709941,5994910278916125744,3617469105834230242,4550076135058367728,12908229400833765932,17650228520723006256,2450571960498922002,5918391688386200066,5859566591412404706,135727221438689365,2687580162087908693,2532469620161729362,16299057235700687843,1448264313599314]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_9 : List (List Nat) := [[w60,w0,w1,w2,w3,w11],[w0,w1,w217,w2,w3,w11],[w0,w1,w2,w3,w11,w51],[w73,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_9 : LevelN true s31_T 7 s31_d_7_9 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 212 [2468537770311815714,16291193454962336258,3594471676855869185,3882727273055773214,16167377308809560610,13511030541918351,1288052535392738848,17438236914889134596,4630265703639945541,2172182115169591360,2531588492786540576,2306443213379872046,16330881427483526178,1158464491170578690,2441021642764328961,17437973087581514815,131620]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_10 : List (List Nat) := [[w52,w0,w1,w2,w3,w11],[w0,w1,w2,w46,w3,w11],[w0,w1,w2,w3,w11,w44],[w0,w1,w2,w3,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_10 : LevelN true s31_T 7 s31_d_7_10 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 207 [5899759355149946880,6779290067574588767,16163419212421672416,135389532785745428,3738020813538986494,9008347008250212352,2021866437721796897,6996446981515054607,17312967541519290636,17969081247408861347,17565722308209820837,17461041727086219987,2495827772995883044,1159998172508208,4311449893403865907,504227124527298575,3707292845040857455,8013151903697795375,17683088189538844469,72513261532534]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_11 : List (List Nat) := [[w49,w0,w1,w2,w3,w11],[w185,w0,w1,w2,w3,w11],[w185,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_11 : LevelN true s31_T 7 s31_d_7_11 := levelStep_fast (nl := 141) (nx := s31_x_6) (decHints s31_P 153 [8514654270775603,17604345543594730035,1158290497547276372,3593947287690158081,217069984172626723,16183389071437988126,6779289925789052705,8479501857067008,3477324484625571872,8007601288734900480,3243735588672582140,289358482076938529,152116]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s31_d_7 : List (List Nat) := (((s31_d_7_0 ++ (s31_d_7_1 ++ s31_d_7_2)) ++ (s31_d_7_3 ++ (s31_d_7_4 ++ s31_d_7_5))) ++ ((s31_d_7_6 ++ (s31_d_7_7 ++ s31_d_7_8)) ++ (s31_d_7_9 ++ (s31_d_7_10 ++ s31_d_7_11))))
set_option maxRecDepth 16384 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := (LevelN_append (LevelN_append (LevelN_append s31_l_7_0 (LevelN_append s31_l_7_1 s31_l_7_2)) (LevelN_append s31_l_7_3 (LevelN_append s31_l_7_4 s31_l_7_5))) (LevelN_append (LevelN_append s31_l_7_6 (LevelN_append s31_l_7_7 s31_l_7_8)) (LevelN_append s31_l_7_9 (LevelN_append s31_l_7_10 s31_l_7_11))))
def s31_x_7 := toC16 s31_d_7
theorem s31_n_7 : 42 = s31_d_7.length := rfl
def s31_d_8 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 42) (nx := s31_x_7) (decHints s31_P 42 [13541104913770814587,11262724478171114747,13839522951829675084,1089042062706275806,15695906108396328914,106605647315194]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 9 := lowSearch s31_B s31_l_8 (by decide +kernel)

def s32_T : Nat := 2107526296425689088
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s32_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (12249977906276641280,5,[1,4,2],false) := mkSlice (w := 9) s32_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (18446462603027742720,4,[0,3,1,2],true) := mkSlice (w := 16) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (12297829382473034410,7,[1,3,2,4],false) := mkSlice (w := 1) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (18374686483949813760,3,[1,2,0],true) := mkSlice (w := 24) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (3674993371882992384,3,[0,4,2],false) := mkSlice (w := 8) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s32_B s14_B s14_L (by decide +kernel)
def s32_Z : List SliceD := [(14699973487531969536,4,[0,2,4],false),(2459565876494606882,4,[3,2,4],false),(12249977906276641280,5,[1,4,2],false),(3472328296227680304,4,[0,3,4],false),(18446462603027742720,4,[0,3,1,2],true),(12297829382473034410,7,[1,3,2,4],false),(6124988953138320640,4,[1,2,4],false),(18374686483949813760,3,[1,2,0],true),(3674993371882992384,3,[0,4,2],false),(4919131752989213764,4,[2,3,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,1,2)]),(2,[]),(3,[(0,0,1)]),(4,[(0,0,1)]),(5,[]),(5,[(2,0,2),(3,4,1)]),(6,[]),(5,[(0,0,3),(3,4,1)]),(2,[(3,1,2)]),(2,[(0,1,2)]),(5,[(2,1,3),(3,4,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(5,[(1,2,3),(0,4,0)]),(7,[]),(3,[]),(1,[]),(8,[]),(9,[]),(5,[(0,0,2)]),(5,[(2,0,2)]),(5,[(0,0,3)]),(5,[(2,0,3)]),(5,[(0,0,2),(0,1,2)]),(5,[(2,2,3),(0,0,2)]),(5,[(2,0,2),(0,1,2)]),(5,[(3,0,1),(0,2,3)]),(5,[(2,2,3),(3,0,1)]),(3,[(0,0,2)]),(5,[(2,0,3),(3,4,1)]),(5,[(3,0,3),(2,0,3)]),(5,[(1,2,3),(0,4,1)]),(5,[(3,0,1)]),(5,[(0,2,3)]),(5,[(2,2,3)]),(5,[(1,2,3)]),(5,[(3,2,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[12,13,14,17,18,19,20,21,24,26,27,28],[1,3,4,5,6,8,9,10,11,15,22,23,25,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4096,8192,16384,131072,262144,524288,1048576,2097152,16777216,67108864,134217728,268435456]
def s32_QM : List Nat := [2,8,16,32,64,256,512,1024,2048,32768,4194304,8388608,33554432,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 38 38 65535 12 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,2,3,16,15,7,5,10,9,12,4,13,19,8,18,6],[22,20,21,39,17,38,23,11,14,43,47,53,55,40,41,44],[46,56,34,42,45,51,52,54,60,48,49,50,61,35,57,58],[59,87,102,116,119,133,1,62,63,65,80,81,83,85,86,93],[103,110,111,117,127,128,130,131,64,66,67,70,71,72,74,75],[79,82,90,92,97,98,101,114,115,122,125,31,135,32,68,69],[73,76,77,78,84,88,89,91,94,99,100,104,105,106,107,109],[112,113,118,120,121,124,126,129,132,134,136,137,139,142,143,144],[149,150,37,25,95,96,108,123,30,138,140,141,146,147,36,24],[26,27,28,29,145,148,33]]
def s32_d_3 : List (List Nat) := [[w225,w226,w82,w1],[w225,w68,w226,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 2 = s32_d_3.length := rfl
def s32_d_4_0 : List (List Nat) := [[w82,w227,w1,w2,w11],[w226,w82,w1,w34,w11],[w73,w226,w82,w1,w3],[w49,w226,w82,w1,w2],[w82,w64,w1,w11,w137],[w225,w82,w64,w1,w11],[w82,w1,w34,w228,w11],[w229,w82,w1,w2,w11],[w24,w82,w1,w11,w137],[w225,w24,w82,w1,w11],[w230,w82,w1,w2,w11],[w82,w1,w34,w217,w137],[w82,w1,w217,w2,w137],[w213,w82,w1,w34,w217],[w68,w226,w0,w34,w11],[w73,w68,w226,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_0 : LevelN true s32_T 4 s32_d_4_0 := levelStep_fast (nl := 2) (nx := s32_x_3) (decHints s32_P 7 [208407030144683]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_1 : List (List Nat) := [[w49,w68,w226,w0,w2],[w225,w226,w0,w1,w3],[w226,w0,w1,w34,w46],[w226,w0,w1,w231,w3],[w232,w226,w0,w1,w3],[w68,w0,w64,w11,w137],[w225,w68,w0,w64,w11],[w232,w0,w1,w233,w11],[w234,w235,w1,w2,w11],[w236,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_1 : LevelN true s32_T 4 s32_d_4_1 := levelStep_fast (nl := 2) (nx := s32_x_3) (decHints s32_P 4 [2341186443]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4 : List (List Nat) := (s32_d_4_0 ++ s32_d_4_1)
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := (LevelN_append s32_l_4_0 s32_l_4_1)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 26 = s32_d_4.length := rfl
def s32_d_5_0 : List (List Nat) := [[w226,w82,w1,w2,w3,w11],[w82,w64,w1,w34,w11],[w73,w82,w64,w1,w3,w11],[w49,w82,w64,w1,w2,w11],[w82,w1,w2,w233,w11],[w82,w1,w2,w228,w3,w11],[w24,w82,w1,w34,w11],[w73,w24,w82,w1,w3,w11],[w49,w24,w82,w1,w2,w11],[w208,w82,w1,w2,w11],[w49,w82,w209,w1,w2,w11],[w82,w1,w237,w34,w2,w11],[w82,w1,w34,w2,w11,w137],[w82,w1,w2,w11,w137],[w225,w82,w1,w34,w2,w11],[w225,w82,w1,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_0 : LevelN true s32_T 5 s32_d_5_0 := levelStep_fast (nl := 26) (nx := s32_x_4) (decHints s32_P 115 [144697088172337936,16937678383931240977,1225624950657444652,9588920833851562,2286400327842024480,11894008888500074021,10133409369834922280,12295137159522658908,770043770274735783]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_1 : List (List Nat) := [[w213,w82,w1,w34,w2,w11],[w82,w1,w34,w217,w2,w11],[w82,w1,w34,w217,w11],[w73,w82,w1,w34,w2,w11],[w52,w82,w1,w34,w11],[w238,w82,w1,w217,w2,w11],[w238,w82,w1,w2,w11],[w49,w82,w1,w217,w2,w11],[w82,w102,w2,w3,w11],[w82,w1,w2,w239,w11],[w82,w1,w220,w2,w11],[w49,w52,w82,w1,w2,w11],[w49,w82,w240,w1,w2,w11],[w49,w82,w1,w2,w57,w11],[w49,w82,w1,w143,w2,w11],[w82,w1,w143,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_1 : LevelN true s32_T 5 s32_d_5_1 := levelStep_fast (nl := 26) (nx := s32_x_4) (decHints s32_P 84 [8152097108289831450,1905482422027272609,14674533098539524641,10836410717716482833,1905551948411834658,2991885511216037]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_2 : List (List Nat) := [[w241,w0,w1,w2,w3,w11],[w49,w86,w0,w1,w2,w11],[w226,w0,w242,w1,w3,w11],[w0,w227,w1,w2,w3,w11],[w68,w226,w0,w2,w3,w11],[w226,w0,w1,w34,w3,w11],[w73,w226,w0,w1,w3,w11],[w73,w226,w0,w1,w3],[w226,w0,w1,w2,w46,w3],[w49,w226,w0,w1,w2,w3],[w68,w0,w64,w34,w11],[w73,w68,w0,w64,w3,w11],[w49,w68,w0,w64,w2,w11],[w73,w224,w0,w64,w3,w11],[w0,w64,w1,w3,w11,w137],[w225,w0,w64,w1,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_2 : LevelN true s32_T 5 s32_d_5_2 := levelStep_fast (nl := 26) (nx := s32_x_4) (decHints s32_P 60 [10073440470715511584,13633471128711994556,4331456019873119532,14056080784041947340,14826426932837336539,991300648850787372]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_3 : List (List Nat) := [[w0,w64,w1,w34,w46,w11],[w73,w0,w242,w1,w3,w11],[w73,w0,w64,w243,w3,w11],[w0,w64,w1,w231,w3,w11],[w232,w0,w64,w1,w3,w11],[w0,w244,w1,w2,w3,w11],[w0,w1,w2,w245,w3,w11],[w0,w1,w2,w233,w46,w11],[w49,w0,w1,w2,w233,w11],[w235,w1,w2,w233,w11],[w0,w1,w2,w245,w233,w11],[w234,w0,w1,w2,w233,w11],[w73,w0,w1,w228,w3,w11],[w0,w1,w34,w228,w3,w11],[w229,w0,w1,w2,w3,w11],[w24,w0,w1,w3,w11,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_3 : LevelN true s32_T 5 s32_d_5_3 := levelStep_fast (nl := 26) (nx := s32_x_4) (decHints s32_P 30 [2458121302390808684,15118809602875241653,41509182262284]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_4 : List (List Nat) := [[w225,w24,w0,w1,w3,w11],[w24,w0,w1,w34,w46,w11],[w73,w246,w0,w1,w3,w11],[w24,w0,w1,w231,w3,w11],[w232,w24,w0,w1,w3,w11],[w230,w0,w1,w2,w3,w11],[w247,w0,w1,w2,w3,w11],[w73,w0,w99,w1,w3,w11],[w0,w1,w248,w2,w3,w11],[w249,w0,w1,w2,w3,w11],[w0,w1,w206,w34,w2,w11],[w49,w0,w1,w206,w2,w11],[w49,w68,w0,w209,w2,w11],[w68,w0,w1,w2,w11,w137],[w225,w68,w0,w1,w2,w11],[w68,w0,w1,w34,w217,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_4 : LevelN true s32_T 5 s32_d_5_4 := levelStep_fast (nl := 26) (nx := s32_x_4) (decHints s32_P 22 [267120766781039867,21836169859333]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_5 : List (List Nat) := [[w238,w68,w0,w1,w2,w11],[w49,w208,w0,w1,w2,w11],[w49,w68,w0,w240,w2,w11],[w68,w0,w1,w143,w2,w11],[w208,w0,w1,w2,w46,w11],[w250,w208,w1,w2,w11],[w251,w209,w2,w3,w11],[w252,w0,w2,w3,w11],[w251,w1,w217,w2,w3,w11],[w0,w242,w1,w217,w3,w11],[w238,w0,w1,w34,w2,w11],[w0,w1,w237,w2,w3,w137],[w213,w0,w1,w237,w2,w3],[w238,w0,w1,w237,w2,w11],[w0,w1,w34,w217,w3,w137],[w0,w1,w34,w2,w46,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_5 : LevelN true s32_T 5 s32_d_5_5 := levelStep_fast (nl := 26) (nx := s32_x_4) (decHints s32_P 31 [11178590830328481362,6920257672066367515,4234599779]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_6 : List (List Nat) := [[w0,w1,w217,w2,w3,w137],[w0,w1,w34,w2,w231,w11],[w225,w213,w0,w1,w2,w3],[w213,w0,w1,w34,w217,w3],[w213,w0,w1,w34,w2,w46],[w213,w0,w1,w217,w2,w3],[w73,w213,w0,w1,w2,w3],[w238,w0,w1,w34,w217,w11],[w0,w1,w34,w217,w46,w11],[w52,w0,w1,w34,w46,w11],[w238,w0,w1,w2,w46,w11],[w253,w0,w1,w217,w3,w11],[w253,w0,w1,w3,w11],[w0,w1,w217,w239,w11],[w254,w1,w2,w239,w11],[w0,w1,w220,w2,w46,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_6 : LevelN true s32_T 5 s32_d_5_6 := levelStep_fast (nl := 26) (nx := s32_x_4) (decHints s32_P 22 [2442184931045922317,117245122615582]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_7 : List (List Nat) := [[w0,w1,w143,w2,w46,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_7 : LevelN true s32_T 5 s32_d_5_7 := levelStep_fast (nl := 26) (nx := s32_x_4) (decHints s32_P 0 []) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5 : List (List Nat) := (((s32_d_5_0 ++ s32_d_5_1) ++ (s32_d_5_2 ++ s32_d_5_3)) ++ ((s32_d_5_4 ++ s32_d_5_5) ++ (s32_d_5_6 ++ s32_d_5_7)))
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := (LevelN_append (LevelN_append (LevelN_append s32_l_5_0 s32_l_5_1) (LevelN_append s32_l_5_2 s32_l_5_3)) (LevelN_append (LevelN_append s32_l_5_4 s32_l_5_5) (LevelN_append s32_l_5_6 s32_l_5_7)))
def s32_x_5 := toC16 s32_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_5 : 113 = s32_d_5.length := by decide +kernel
def s32_d_6_0 : List (List Nat) := [[w82,w64,w1,w2,w3,w11],[w24,w82,w1,w2,w3,w11],[w82,w209,w1,w2,w3,w11],[w58,w82,w1,w2,w3,w11],[w82,w1,w34,w2,w11],[w82,w1,w217,w2,w3,w11],[w82,w1,w2,w3,w11,w51],[w73,w82,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 113) (nx := s32_x_5) (decHints s32_P 268 [77089098480882962,12691178934839718466,5913527730471444488,12844983027718348837,13979256814831798206,6557827256366029833,1130439863370129440,5841991151936266272,147404927151497730,9085468418951348736,144683369445327362,14754016450945466641,2842177586404861633,3298707580061761568,10508908123382378946,2363578507077964441,15936455802859167776,4755845262172299553,3208852672384911527,11700066074012]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : List (List Nat) := [[w52,w82,w1,w2,w3,w11],[w49,w82,w1,w2,w11],[w86,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w119],[w226,w0,w1,w2,w3,w11],[w68,w0,w64,w2,w3,w11],[w224,w0,w64,w2,w3,w11],[w0,w64,w1,w34,w3,w11],[w73,w0,w64,w1,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 113) (nx := s32_x_5) (decHints s32_P 272 [801941098451849490,16306702060810087695,17296661602915650370,1454437258029484768,11659996370831424750,2310628156922814170,698228367539044848,5015677656490848304,2367558881462478181,2455609979653079872,152878502444684901,12365532337160651248,2176398751654153883,121687316328805935,698087630049247747,3463215556456415520,225232873993469967,1094379399020229166,1225031912520020017,3315494033927770113,220431161372050429,17442212702128701549,3330498977068163762,4770785037317679]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_2 : List (List Nat) := [[w0,w64,w1,w2,w46,w3,w11],[w49,w0,w64,w1,w2,w3,w11],[w0,w1,w2,w255,w3,w11],[w121,w0,w1,w2,w3,w11],[w83,w1,w2,w3,w11],[w0,w1,w2,w233,w3,w11],[w0,w1,w2,w233,w11],[w0,w1,w2,w3,w11,w123],[w0,w1,w2,w228,w3,w11],[w24,w0,w1,w34,w3,w11],[w73,w24,w0,w1,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_2 : LevelN true s32_T 6 s32_d_6_2 := levelStep_fast (nl := 113) (nx := s32_x_5) (decHints s32_P 267 [8210627832112607810,13988446534294774543,7306353675897741075,76598749518758656,1226987364691633408,2946799268194821856,5932123776620896803,5432859830346986034,14830534967166134,153125690179191041,2365216916080183327,5446246906317812224,144680346449883742,10516954403894919203,2450523493996250171,16962074768600991751,17871135588980241307,9363724640907882657,1230010683738763025,161571860754870067,14988828315504597791,13662973442689995767]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_3 : List (List Nat) := [[w24,w0,w1,w2,w46,w3,w11],[w49,w24,w0,w1,w2,w3,w11],[w0,w99,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w132],[w0,w1,w206,w2,w3,w11],[w68,w0,w209,w2,w3,w11],[w68,w0,w1,w34,w2,w11],[w68,w0,w1,w217,w2,w3,w11],[w73,w68,w0,w1,w2,w3,w11],[w49,w68,w0,w1,w2,w11],[w256,w1,w2,w3,w11],[w208,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_3 : LevelN true s32_T 6 s32_d_6_3 := levelStep_fast (nl := 113) (nx := s32_x_5) (decHints s32_P 291 [2590204141702890065,17388723420279022863,2162026890001734866,845202122321937,1449600963592602611,1157425259491561488,1153032672692102400,31791432482175760,17429022848226179857,229753962692194403,3459627700033618352,2305925679249366784,18244134867326726144,252475207725417216,1113498529788309563,17599840351252921096,4785259452305269,17293890847264016447,2676635765555208035,3626051025262251602,6030853315102057778,2531638790198799205,12694241052755759360,707313570998837298]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_4 : List (List Nat) := [[w208,w0,w1,w2,w11],[w0,w209,w2,w3,w11,w145],[w0,w209,w1,w2,w46,w3,w11],[w49,w0,w209,w1,w2,w3,w11],[w251,w1,w2,w3,w11],[w0,w1,w217,w2,w3,w11,w145],[w0,w1,w133,w2,w3,w11],[w0,w1,w2,w257,w3,w11],[w58,w224,w0,w2,w3,w11],[w0,w1,w258,w3,w11],[w0,w242,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_4 : LevelN true s32_T 6 s32_d_6_4 := levelStep_fast (nl := 113) (nx := s32_x_5) (decHints s32_P 213 [2464032091662995243,12836017601628459011,3616425835508212450,216184047841313586,1175723176809852976,2217196121726513409,16518642566804807581,17603233241639120385,16169441258340737157,4899954082935070773,75803687313761637,4538999858282497,16155541014339142657,1963010001453965348,158243776041594910,16148557079981155614,15244957281035616534,54]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_5 : List (List Nat) := [[w0,w242,w1,w3,w11],[w224,w0,w1,w217,w2,w3,w11],[w73,w224,w0,w1,w2,w3,w11],[w0,w1,w237,w34,w2,w3,w11],[w0,w1,w237,w2,w3,w11],[w0,w1,w34,w2,w3,w11,w137],[w0,w1,w2,w3,w11,w137],[w225,w0,w1,w34,w2,w3,w11],[w225,w0,w1,w2,w3,w11],[w213,w0,w1,w34,w2,w3,w11],[w213,w0,w1,w2,w3,w11],[w0,w1,w34,w217,w2,w3,w11],[w0,w1,w34,w217,w3,w11],[w73,w0,w1,w34,w2,w3,w11],[w52,w0,w1,w34,w3,w11],[w0,w1,w34,w2,w46,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_5 : LevelN true s32_T 6 s32_d_6_5 := levelStep_fast (nl := 113) (nx := s32_x_5) (decHints s32_P 279 [16149375541805325851,17519069483811394357,18172322933052158096,8536145451370024840,842445538489016359,2107415572735268109,7298533637712227595,4814904019420932457,2418789577730032131,5228997152152523809,2911171711158267767,9803360660343177728,799815838802104847,16496773344365890578,12759280627774281317,13785260008393912560,1247466248203255984,17812712258920479247,5711923286049386880,1761557313730056560,4845678876764870513,16191796017710047529,3526618345522864688,4948651372130075919,77492638697401935]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_6 : List (List Nat) := [[w0,w1,w2,w3,w11,w140],[w0,w1,w2,w215,w3,w11],[w60,w0,w1,w217,w3,w11],[w0,w1,w217,w2,w259,w3,w11],[w260,w0,w1,w217,w2,w3,w11],[w73,w0,w1,w217,w2,w3,w11],[w73,w0,w1,w217,w3,w11],[w0,w1,w237,w217,w2,w3,w11],[w238,w0,w1,w217,w2,w3,w11],[w238,w0,w1,w2,w3,w11],[w0,w1,w217,w3,w11,w51],[w0,w1,w217,w2,w46,w3,w11],[w49,w0,w1,w217,w2,w3,w11],[w218,w1,w2,w3,w11],[w0,w102,w2,w3,w11],[w141,w0,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_6 : LevelN true s32_T 6 s32_d_6_6 := levelStep_fast (nl := 113) (nx := s32_x_5) (decHints s32_P 254 [4765936514140498056,8223996817843519815,2824180759913789046,8378723388086489458,184913804816093735,1455564160653017635,13904256101986538740,12760984739102787063,8610257376805110012,2458480808128739135,2734882751229403716,2662828386079044068,6166031682045297675,3621547841179280793,13669152286811826469,15799979736880569133,3621512313214551054,71496723454960675,2162207490398237219,31466531]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_7 : List (List Nat) := [[w0,w1,w2,w239,w3,w11],[w0,w1,w2,w239,w11],[w73,w0,w1,w243,w2,w3,w11],[w0,w1,w2,w231,w3,w11],[w73,w52,w0,w1,w3,w11],[w0,w1,w220,w2,w3,w11],[w52,w0,w1,w2,w46,w3,w11],[w49,w52,w0,w1,w2,w3,w11],[w0,w261,w1,w2,w46,w3,w11],[w0,w1,w237,w2,w46,w3,w11],[w232,w0,w1,w2,w3,w11],[w262,w0,w1,w2,w46,w3,w11],[w49,w0,w1,w2,w46,w11],[w49,w0,w240,w1,w2,w3,w11],[w49,w0,w1,w2,w57,w3,w11],[w49,w0,w1,w143,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_7 : LevelN true s32_T 6 s32_d_6_7 := levelStep_fast (nl := 113) (nx := s32_x_5) (decHints s32_P 251 [17431707483682465097,2387244880163386146,10706209225790728483,5306914022055158674,2531641554224751353,2734574629887816258,7900142797842559554,2315201721351440003,2889134237304324464,4842251700174800001,851444971337044766,8223891859739640331,1662145700565224209,368963422763885903,7513142469108698655,1738812873169175174,6122437569943117704,1153450786685928487,5206052446695129601,229513106277072050]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_8 : List (List Nat) := [[w0,w1,w143,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_8 : LevelN true s32_T 6 s32_d_6_8 := levelStep_fast (nl := 113) (nx := s32_x_5) (decHints s32_P 31 [14684904642008889035,1689157193426207234,508136027937]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_d_6 : List (List Nat) := (((s32_d_6_0 ++ s32_d_6_1) ++ (s32_d_6_2 ++ s32_d_6_3)) ++ ((s32_d_6_4 ++ s32_d_6_5) ++ (s32_d_6_6 ++ (s32_d_6_7 ++ s32_d_6_8))))
set_option maxRecDepth 16384 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append (LevelN_append (LevelN_append s32_l_6_0 s32_l_6_1) (LevelN_append s32_l_6_2 s32_l_6_3)) (LevelN_append (LevelN_append s32_l_6_4 s32_l_6_5) (LevelN_append s32_l_6_6 (LevelN_append s32_l_6_7 s32_l_6_8))))
def s32_x_6 := toC16 s32_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 100 = s32_d_6.length := by decide +kernel
def s32_d_7_0 : List (List Nat) := [[w82,w1,w2,w3,w11],[w0,w64,w1,w2,w3,w11],[w0,w1,w2,w23,w3,w11],[w24,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_0 : LevelN true s32_T 7 s32_d_7_0 := levelStep_fast (nl := 100) (nx := s32_x_6) (decHints s32_P 234 [1192058285476701665,16942006065485065246,7733278358999178316,7721052153982375606,3620448801072573218,3669361676817268859,882908058562499,881509396602683395,7782715813359989248,432352182824743648,16175766591099509566,4395514340120343090,7384631607162097664,2305960873271982946,3684469800576291587,12837424976681448141,2162611724065748919,3603109444025720323,67818843349529379]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_1 : List (List Nat) := [[w6,w0,w1,w2,w3,w11],[w0,w10,w1,w2,w3,w11],[w68,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_1 : LevelN true s32_T 7 s32_d_7_1 := levelStep_fast (nl := 100) (nx := s32_x_6) (decHints s32_P 151 [1885526351175680,2162575544656199937,233626299566928419,1230010614770697038,3458817307526435094,216176080699064576,2530479695204704542,216175949138682147,18841231523262208,12394435821265027568,1288049216690590176,16227348195630256671,82417]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_2 : List (List Nat) := [[w0,w209,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w145],[w58,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_2 : LevelN true s32_T 7 s32_d_7_2 := levelStep_fast (nl := 100) (nx := s32_x_6) (decHints s32_P 201 [2751476564011408210,13092568514680609574,2534316182084780741,17523788806243951395,3472310711823642482,3459649753826062336,3314665886370116096,122795330660676379,9080952295810014981,10588020177986520351,842190722854564576,3628549294256470866,2374540565278765618,14680523311083954176,16149956316933894147,4769875174635733794,16450]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_3 : List (List Nat) := [[w224,w0,w1,w2,w3,w11],[w0,w1,w34,w2,w3,w11],[w60,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_3 : LevelN true s32_T 7 s32_d_7_3 := levelStep_fast (nl := 100) (nx := s32_x_6) (decHints s32_P 159 [16171639974983131136,2162010395813847793,13285515465961563,846679967011904318,4336745572968107998,10110042476137812448,3462195003789620961,16213806527807556879,17964809384278225201,17527479989702303652,284097258209353714,1378629466596664545,2590469271934079774,152577244364017633,1378984665249034498,30]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_4 : List (List Nat) := [[w0,w1,w217,w2,w3,w11],[w0,w1,w2,w3,w11,w51],[w73,w0,w1,w2,w3,w11],[w52,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_4 : LevelN true s32_T 7 s32_d_7_4 := levelStep_fast (nl := 100) (nx := s32_x_6) (decHints s32_P 313 [14300472975081045107,14374500963328684919,16358269234982105975,1112937837064550258,1663870009407795446,8872076917302490687,8139710770921553719,2464094787955297587,10706005424615279769,3630861527150752595,15218281350735995682,3644036892537856041,5280825920938365427,4697697657041140031,5707277709118620461,17617080044485805068,15578853414784211089,15193043548816027010,17907225620333692034,6986077520704848689,5946023582738106127,2531058325902468619,14067907341262205491,13096661995533568807,825549301818388704,2670409330060210914,10448103965268849163,12193547]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_5 : List (List Nat) := [[w0,w1,w2,w46,w3,w11],[w49,w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_5 : LevelN true s32_T 7 s32_d_7_5 := levelStep_fast (nl := 100) (nx := s32_x_6) (decHints s32_P 97 [1081365156355729633,15123369247029083918,13903795403294180367,17602549907941571903,7017419304121061776,17951141286016726033,16261671765085995794,3319417840774029244,5192401950523585567,198018441460]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7 : List (List Nat) := ((s32_d_7_0 ++ (s32_d_7_1 ++ s32_d_7_2)) ++ (s32_d_7_3 ++ (s32_d_7_4 ++ s32_d_7_5)))
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := (LevelN_append (LevelN_append s32_l_7_0 (LevelN_append s32_l_7_1 s32_l_7_2)) (LevelN_append s32_l_7_3 (LevelN_append s32_l_7_4 s32_l_7_5)))
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 19 = s32_d_7.length := rfl
def s32_d_8 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 19) (nx := s32_x_7) (decHints s32_P 29 [10105000641008678630,18225218167239348715,13915221303745056017,22]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 6292187640553953106
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s33_B s1_B s1_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,16,64,256,512,1024]
def s33_QM : List Nat := [1,4,8,32,2048,8192]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 63 6 6 64 1090785345 68719476735 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [1504]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 6142722563869988256
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s34_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (9838263505978427528,4,[3,2,4],false) := mkSlice (w := 3) s34_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (13889313184910721216,4,[4,0,3],false) := mkSlice (w := 6) s34_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (18446462603027742720,4,[1,2,3,0],true) := mkSlice (w := 16) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (57421771435671756,4,[2,0,4],false) := mkSlice (w := 2) s34_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s34_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s34_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (17361376567555522560,3,[3,0,1],true) := mkSlice (w := 20) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (67555025218437360,3,[1,4,0],false) := mkSlice (w := 4) s34_B s20_B s20_L (by decide +kernel)
def s34_Z : List SliceD := [(56294136361779,4,[0,2,3],false),(3472328296227680304,4,[0,3,4],false),(9838263505978427528,4,[3,2,4],false),(47851476196393130,4,[1,2,4],false),(13889313184910721216,4,[4,0,3],false),(18446462603027742720,4,[1,2,3,0],true),(57421771435671756,4,[2,0,4],false),(3689348814741910323,5,[0,3,2,4],false),(868082074056920076,3,[0,3,4],false),(17361376567555522560,3,[3,0,1],true),(67555025218437360,3,[1,4,0],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(1,[]),(2,[]),(3,[(0,0,1)]),(0,[(0,0,1)]),(4,[]),(0,[(2,1,2)]),(0,[]),(3,[(3,0,1)]),(4,[(1,0,2)]),(5,[(0,0,1)]),(6,[]),(7,[]),(8,[]),(1,[(1,1,2)]),(0,[(2,0,1)]),(3,[]),(0,[(1,1,2)]),(9,[]),(3,[(0,0,2)]),(10,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[5,7,10,12,17,18,19,20,21,24,30],[1,2,4,6,11,13,22,23,25,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [32,128,1024,4096,131072,262144,524288,1048576,2097152,16777216,1073741824]
def s34_QM : List Nat := [2,4,16,64,2048,8192,4194304,8388608,33554432,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 21 21 1023 11 10 1024 (ofL [1127000493261825,1100586419201]) (ofL [1152921504606846975,1125899906842623]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[16,1,2,7,12,11,5,3,13,9,6,18,21,4,22,23],[25,26,8,14,24,27,20,28,29,30,31,0,10,15,17,19],[32,33,34,35]]
def s34_d_4 : List (List Nat) := [[w263,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [12]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 1 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w22,w0,w64,w3,w11],[w39,w0,w64,w3,w11],[w0,w64,w2,w3,w44],[w0,w2,w3,w171,w11],[w39,w0,w209,w3,w11],[w0,w209,w2,w3,w44],[w0,w242,w3,w11],[w118,w39,w0,w3,w11],[w264,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w72,w11],[w0,w55,w2,w3,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 1) (nx := s34_x_4) (decHints s34_P 131 [1668322163586179617,7429427635627878241,8616291514347643153,3689912923831087561,12944859447062242130,5901578235771433816,1617180613765116182,4323933687078000506,6166331186723096642,51]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 11 = s34_d_5.length := rfl
def s34_d_6_0 : List (List Nat) := [[w22,w0,w1,w2,w3,w11],[w198,w0,w1,w2,w3,w11],[w0,w64,w2,w3,w11],[w6,w0,w2,w3,w11],[w0,w2,w3,w96,w11],[w144,w0,w2,w3,w11],[w0,w209,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_0 : LevelN true s34_T 6 s34_d_6_0 := levelStep_fast (nl := 11) (nx := s34_x_5) (decHints s34_P 189 [15774916129465345,9288820714504193,1748577403135852843,157628392143184001,2821260053218190366,16228127951559074595,2536453697876923313,1865077256395965470,18304097512441386270,16160113248616735236,3332738589361316643,1289223571125632515,1361251621220274706,3320755880766774084,53701427]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_1 : List (List Nat) := [[w224,w0,w2,w3,w11],[w0,w1,w3,w59,w11],[w39,w0,w1,w2,w3,w11],[w39,w0,w1,w3,w11],[w73,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_1 : LevelN true s34_T 6 s34_d_6_1 := levelStep_fast (nl := 11) (nx := s34_x_5) (decHints s34_P 184 [2613251226672523490,3833428680506742430,1154766604841967667,2477617588572394464,12759225753580605444,11529497646595382803,72434093844726145,7018210212147006394,4693355876781145605,1590106986025517364,6007242299024834865,2604264010839438080,2162151695949430821,12339]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_2 : List (List Nat) := [[w0,w1,w2,w3,w44],[w185,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_2 : LevelN true s34_T 6 s34_d_6_2 := levelStep_fast (nl := 11) (nx := s34_x_5) (decHints s34_P 38 [18101058001150098912,3461310504731957561,373300553680040672,158]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6 : List (List Nat) := (s34_d_6_0 ++ (s34_d_6_1 ++ s34_d_6_2))
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := (LevelN_append s34_l_6_0 (LevelN_append s34_l_6_1 s34_l_6_2))
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 15 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 15) (nx := s34_x_6) (decHints s34_P 47 [265768315939144196,483111272815273140,18152843588221020852,631356922969571632]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 16127636353814945744
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,3,[2,1,3],false) := mkSlice (w := 1) s35_B s6_B s6_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,3,[2,1,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[4,7,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [16,128,256,512]
def s35_QM : List Nat := [1,2,4,32]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 15 4 4 16 4369 65535 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 8592999207785232192
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[6,9,10],[2,4,5,7,11])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide)) (by decide +kernel)
def s36_PM : List Nat := [64,512,1024]
def s36_QM : List Nat := [4,16,32,128,2048]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 31 3 5 32 1057 32767 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := []
def s36_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 6872346179445684848
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s37_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (12297829382473034410,5,[2,1,4,3],false) := mkSlice (w := 1) s37_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (280375465148160,4,[1,0,2],false) := mkSlice (w := 8) s37_B s3_B s3_L (by decide +kernel)
def s37_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false),(12297829382473034410,5,[2,1,4,3],false),(14355442858917939,4,[0,2,4],false),(280375465148160,4,[1,0,2],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[4,5,6,9,11,12,13,16,17,18,20,24],[0,1,2,3,7,8,15,21])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [16,32,64,512,2048,4096,8192,65536,131072,262144,1048576,16777216]
def s37_QM : List Nat := [1,2,4,8,128,256,32768,2097152]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 4 4 255 12 8 256 (ofL [72340172838076673,269488144]) (ofL [1152921504606846975,68719476735]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1,2,3]]
def s37_d_6 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 26 [2317629914491248656,9608778650624562]) s37_cfg (LevelN_nil true s37_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 1567064654201443584
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,18,22),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (13889313184910721216,5,[0,4,3],false) := mkSlice (w := 6) s38_B s13_B s13_L (by decide +kernel)
def s38_Z : List SliceD := [(13889313184910721216,5,[0,4,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[],[8,10,14,16,18,20,23,26,28],[0,2,7,9,22,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [256,1024,16384,65536,262144,1048576,8388608,67108864,268435456]
def s38_QM : List Nat := [1,4,128,512,4194304,1073741824,2147483648]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_6 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [147424]) s38_cfg (LevelN_nil true s38_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 7 := lowSearch s38_B s38_l_6 (by decide +kernel)

def stop_T : Nat := 520156922468040448
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,21,23),(2,19,23),(3,0,8),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148820867675914240,4,[2,1,3,5],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085086035472220160,5,[1,0,5,3],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (2459565876494606882,5,[2,3,4,5],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (5787213827046133840,4,[4,1,3,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71776119077928960,5,[1,2,0,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,6,[3,2,0,4,1],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4222189076152335,5,[1,0,4,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (858993459,5,[2,4,0,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (57421771435671756,7,[2,0,4,5],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (868082074056920076,5,[0,5,4,3],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (71777214294589695,8,[1,2,0,4,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3472328296227680304,5,[4,3,0,5],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14757395258967641292,8,[4,0,2,5,3],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (2863311530,5,[2,1,4,3],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18446462603027742720,8,[2,1,3,0,5],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,3,2,1],true) := mkSlice (w := 48) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1229782938247303441,4,[2,4,3,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4042322160,5,[4,1,0,3],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14757395255531667456,3,[2,4,0],true) := mkSlice (w := 34) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,3,4,1],true) := mkSlice (w := 33) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1085102592571150095,6,[1,0,4,5,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12297829382473034410,9,[1,2,4,5,3],false) := mkSlice (w := 1) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (16557098929935,4,[0,1,5,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4294901760,4,[2,1,3,0],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (14757395256390660915,9,[4,2,0,1,3],false) := mkEqSlice (src := 1) (dst := 5) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18374966855153418495,9,[1,2,4,0,3],false) := mkEqSlice (src := 3) (dst := 5) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (11574427654092267680,5,[4,1,3,5],false) := mkSlice (w := 5) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (17298308644996116495,8,[4,1,0,2,5],false) := mkEqSlice (src := 2) (dst := 3) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (187647121205930,4,[1,2,5,3],false) := mkSlice (w := 1) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,1,2,4],true) := mkSlice (w := 40) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (71777214277877760,4,[2,4,0,1],true) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (67555025218437360,4,[1,4,0,5],false) := mkSlice (w := 4) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (723401728380766730,4,[1,5,3,4],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (12249977906276641280,4,[1,5,2,4],true) := mkSlice (w := 9) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (225176545447116,4,[0,2,5,3],false) := mkSlice (w := 2) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (17361641477348724495,7,[4,1,2,0,3],false) := mkEqSlice (src := 2) (dst := 5) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (18374687579166474495,7,[2,0,1,3,5],false) := mkEqSlice (src := 3) (dst := 4) stop_B s38_B s38_L (by decide +kernel)
def stop_Z : List SliceD := [(6148820867675914240,4,[2,1,3,5],false),(1085086035472220160,5,[1,0,5,3],false),(2459565876494606882,5,[2,3,4,5],false),(5787213827046133840,4,[4,1,3,5],false),(71776119077928960,5,[1,2,0,5],false),(18446744069414584320,6,[3,2,0,4,1],true),(4222189076152335,5,[1,0,4,5],false),(858993459,5,[2,4,0,3],false),(57421771435671756,7,[2,0,4,5],false),(868082074056920076,5,[0,5,4,3],false),(71777214294589695,8,[1,2,0,4,5],false),(3472328296227680304,5,[4,3,0,5],false),(14757395258967641292,8,[4,0,2,5,3],false),(2863311530,5,[2,1,4,3],false),(18446462603027742720,8,[2,1,3,0,5],false),(18446462598732840960,4,[0,3,2,1],true),(1229782938247303441,4,[2,4,3,5],false),(4042322160,5,[4,1,0,3],false),(14757395255531667456,3,[2,4,0],true),(12297829379609722880,4,[2,3,4,1],true),(1085102592571150095,6,[1,0,4,5,3],false),(12297829382473034410,9,[1,2,4,5,3],false),(16557098929935,4,[0,1,5,3],false),(4294901760,4,[2,1,3,0],false),(14757395256390660915,9,[4,2,0,1,3],false),(18374966855153418495,9,[1,2,4,0,3],false),(11574427654092267680,5,[4,1,3,5],false),(17298308644996116495,8,[4,1,0,2,5],false),(187647121205930,4,[1,2,5,3],false),(18374966855136706560,4,[0,1,2,4],true),(71777214277877760,4,[2,4,0,1],true),(67555025218437360,4,[1,4,0,5],false),(723401728380766730,4,[1,5,3,4],false),(12249977906276641280,4,[1,5,2,4],true),(225176545447116,4,[0,2,5,3],false),(17361641477348724495,7,[4,1,2,0,3],false),(18374687579166474495,7,[2,0,1,3,5],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2),(1,2,3)]),(3,[]),(4,[]),(5,[(3,1,2),(0,1,3)]),(6,[(0,1,2)]),(2,[(1,2,3)]),(7,[]),(8,[(3,0,1)]),(9,[(0,0,2)]),(2,[(0,0,2)]),(10,[(0,0,1),(3,5,2)]),(11,[]),(12,[(2,1,2),(0,0,2)]),(8,[(3,0,1),(0,0,2)]),(1,[(0,0,2)]),(7,[(0,0,1)]),(9,[(3,1,2)]),(6,[(2,2,3)]),(13,[(0,0,2)]),(14,[]),(15,[]),(8,[(3,0,3),(0,0,2)]),(6,[]),(5,[(0,1,3)]),(16,[(0,0,1)]),(1,[(1,2,3)]),(8,[(0,0,2),(3,4,3)]),(17,[]),(8,[(3,0,3)]),(10,[]),(12,[(0,1,3),(1,3,4)]),(18,[]),(19,[]),(20,[]),(2,[]),(8,[(3,0,2),(3,0,1)]),(2,[(3,0,2)]),(12,[(2,1,2),(2,0,3)]),(8,[(3,0,1),(2,2,3)]),(12,[]),(8,[(3,0,2)]),(21,[]),(12,[(3,2,3),(3,5,0)]),(8,[(3,0,3),(3,4,2)]),(12,[(3,2,3),(0,0,2)]),(8,[]),(8,[(0,0,2)]),(22,[]),(14,[(0,0,1)]),(12,[(2,0,3),(1,5,2)]),(8,[(2,2,3),(1,4,0)]),(16,[]),(8,[(0,0,2),(2,2,3)]),(9,[]),(8,[(0,0,3),(3,4,1)]),(8,[(0,0,3),(3,4,2)]),(14,[(0,1,4),(1,5,0)]),(8,[(1,0,3),(0,4,2)]),(23,[]),(8,[(2,2,3)]),(10,[(0,0,3),(0,5,4)]),(14,[(0,1,4),(1,5,2)]),(8,[(0,2,3)]),(24,[]),(8,[(0,0,2),(1,4,3)]),(25,[]),(25,[(0,2,4)]),(8,[(1,0,3)]),(26,[(1,2,3)]),(27,[(3,3,4),(1,3,4)]),(5,[(3,0,1)]),(8,[(0,0,3)]),(28,[]),(5,[]),(13,[]),(14,[(3,0,4),(1,2,4)]),(14,[(3,0,4)]),(14,[(3,0,4),(1,5,2)]),(25,[(3,1,4),(0,1,2)]),(14,[(1,0,4)]),(6,[(1,2,3)]),(8,[(0,0,2),(1,2,3)]),(8,[(2,0,2)]),(25,[(0,1,2),(3,5,4)]),(14,[(1,2,4),(2,5,0)]),(29,[]),(13,[(3,0,2)]),(7,[(3,0,1)]),(8,[(3,0,2),(3,0,3)]),(5,[(3,1,2)]),(21,[(2,2,4),(1,3,4)]),(30,[]),(24,[(2,0,4),(1,3,4)]),(25,[(2,2,4)]),(25,[(2,2,4),(3,1,4)]),(31,[]),(32,[]),(8,[(1,2,3),(0,4,1)]),(33,[]),(26,[]),(21,[(0,0,1)]),(27,[]),(21,[(0,0,1),(3,5,2)]),(24,[(2,0,3)]),(21,[(0,0,1),(3,5,3)]),(10,[(0,0,1),(3,5,4)]),(21,[(0,1,2),(0,0,1)]),(21,[(3,1,2),(0,0,1)]),(21,[(0,0,1),(2,2,3)]),(21,[(2,0,1),(3,5,2)]),(14,[(3,0,1)]),(24,[(1,0,3)]),(21,[(2,0,1),(3,5,3)]),(10,[(2,0,1),(3,5,4)]),(14,[(3,0,1),(3,5,4)]),(21,[(0,1,2),(2,0,1)]),(21,[(3,1,2),(2,0,1)]),(21,[(2,2,3),(2,0,1)]),(21,[(0,0,2),(1,5,1)]),(14,[(1,0,1)]),(8,[(1,0,2)]),(21,[(0,0,2),(3,5,1)]),(21,[(0,0,2),(3,5,3)]),(10,[(0,0,3),(3,5,4)]),(14,[(3,1,4)]),(8,[(2,0,3)]),(21,[(2,1,3)]),(21,[(2,1,3),(0,0,2)]),(21,[(0,0,3),(1,5,1)]),(12,[(1,2,3)]),(21,[(0,0,3),(3,5,2)]),(14,[(0,1,4)]),(21,[(0,1,2),(0,0,3)]),(25,[(0,1,2)]),(21,[(2,2,3),(0,0,3)]),(21,[(1,1,4),(0,5,2)]),(14,[(1,0,2)]),(21,[(3,1,2),(2,5,4)]),(21,[(1,1,3),(1,5,4)]),(21,[(1,1,4),(2,5,3)]),(21,[(1,1,4)]),(21,[(2,2,3),(1,1,4)]),(21,[(2,1,4),(3,5,2)]),(21,[(2,1,4),(1,5,3)]),(21,[(2,1,4),(1,1,3)]),(21,[(2,1,4)]),(24,[(2,1,4)]),(27,[(1,3,4)]),(21,[(2,1,4),(3,1,3)]),(21,[(1,3,4),(2,1,4)]),(21,[(0,2,3),(2,1,4)]),(25,[(2,1,4)]),(21,[(2,1,4),(2,2,3)]),(21,[(0,1,2),(1,5,4)]),(21,[(0,1,2),(1,5,3)]),(24,[(0,0,1)]),(25,[(0,1,2),(1,5,4)]),(21,[(0,1,2),(2,5,3)]),(21,[(0,1,2),(3,5,3)]),(21,[(3,1,3),(3,5,2)]),(21,[(0,1,2),(0,1,3)]),(21,[(0,1,2),(1,1,3)]),(21,[(0,1,2),(3,1,3)]),(21,[(0,1,2),(2,2,4)]),(21,[(1,3,4),(0,1,2)]),(14,[(1,2,4)]),(21,[(0,1,2),(2,2,3)]),(34,[]),(21,[(3,1,2),(1,5,4)]),(21,[(3,1,2),(1,5,3)]),(10,[(3,1,3),(1,5,4)]),(21,[(3,1,2),(2,5,3)]),(21,[(3,1,2),(0,1,3)]),(21,[(3,1,2),(3,1,3)]),(21,[(1,3,4),(3,1,2)]),(21,[(0,1,3),(3,5,2)]),(35,[]),(21,[(0,1,3),(2,2,4)]),(14,[(1,0,4),(0,5,1)]),(14,[(1,0,4),(2,5,1)]),(36,[]),(21,[(2,2,4),(1,1,3)]),(24,[(2,0,4)]),(21,[(1,1,3),(1,3,4)]),(24,[(1,3,4)]),(14,[(1,0,4),(2,5,2)]),(21,[(1,1,3),(2,5,4)]),(21,[(1,1,3),(0,5,2)]),(21,[(2,1,3),(1,5,4)]),(21,[(2,1,3),(3,5,2)]),(8,[(2,0,3),(3,4,2)]),(21,[(2,2,4),(2,1,3)]),(25,[(3,1,4)]),(25,[(1,2,4)]),(21,[(2,2,4),(3,1,3)]),(21,[(1,3,4),(3,1,3)]),(21,[(2,2,4),(3,5,1)]),(21,[(2,2,4),(1,5,3)]),(8,[(1,2,3)]),(21,[(2,2,3),(2,5,4)]),(21,[(1,3,4),(0,5,1)]),(21,[(1,3,4),(0,5,2)]),(21,[(2,2,3),(3,5,1)]),(21,[(2,2,3),(1,5,4)]),(14,[(3,2,4)]),(21,[(2,0,1)]),(21,[(0,0,2)]),(21,[(0,0,3)]),(21,[(0,1,2)]),(21,[(3,1,2)]),(21,[(0,1,3)]),(21,[(3,1,3)]),(21,[(1,1,3)]),(25,[(1,1,4)]),(21,[(2,2,4)]),(21,[(1,3,4)]),(21,[(0,2,3)]),(21,[(2,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,10,11,12,13,14,15,17,19,21,24,25,26,27,32,33,34,37,38,39,41,42,44,45,47,48,49,50,52,53,56,57,58],[0,1,2,3,5,6,7,16,18,20,23,29,30,35,43,51,54,55,59,60,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,16777216,33554432,67108864,134217728,4294967296,8589934592,17179869184,137438953472,274877906944,549755813888,2199023255552,4398046511104,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,4503599627370496,9007199254740992,72057594037927936,144115188075855872,288230376151711744]
def stop_QM : List Nat := [1,2,4,8,32,64,128,65536,262144,1048576,8388608,536870912,1073741824,34359738368,8796093022208,2251799813685248,18014398509481984,36028797018963968,576460752303423488,1152921504606846976,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 220 220 4194303 33 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,1099511889920,70368760954884,4503600701112576,288230444871204864,4398047559680,281475043819536,18014402804450304,274877972480,17592190238721]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,63]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[8,1,13,35,29,21,47,31,41,49,75,24,36,43,6,0],[69,20,30,60,3,50,48,55,17,4,67,19,61,45,15,40],[64,65,10,42,37,77,76,22,23,25,78,11,70,87,102,18],[73,161,95,127,14,151,53,74,110,103,9,59,56,105,79,81],[27,108,16,39,167,44,140,12,66,101,128,142,149,168,222,46],[84,112,147,92,156,165,223,224,225,232,233,93,210,231,241,227],[228,38,238,131,203,217,221,226,230,262,266,267,270,273,285,138],[160,166,182,214,219,220,54,235,239,245,91,268,274,275,278,279],[150,303,199,209,212,213,229,68,246,251,253,254,259,263,265,271],[276,277,282,284,109,122,135,152,164,292,178,302,202,207,211,216],[26,52,72,234,236,237,243,83,252,256,257,260,86,261,269,272],[98,280,286,104,106,114,124,130,133,144,155,294,198,342,205,208],[33,57,80,240,242,244,247,249,250,255,258,264,96,281,100,283],[132,137,141,287,288,170,171,293,295,298,299,304,305,307,308,188],[189,194,318,323,324,325,329,330,335,337,338,197,218,28,71,248],[82,90,97,111,117,120,145,157,169,289,290,174,176,296,297,300],[301,306,309,310,312,314,315,316,317,319,320]]
def stop_d_4 : List (List Nat) := [[w0,w265,w174,w11,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 1 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w17,w1,w217,w3,w267,w268],[w269,w0,w1,w217,w270,w267],[w271,w272,w0,w1,w217,w266],[w272,w269,w0,w1,w217,w266],[w185,w273,w0,w1,w217,w266],[w185,w274,w0,w1,w217,w266],[w273,w195,w1,w217,w3,w266],[w275,w185,w20,w1,w217,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 7 [16073043171622121803,1280]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w185,w20,w276,w0,w1,w267],[w185,w0,w1,w217,w277,w266],[w271,w276,w0,w1,w2,w267],[w20,w276,w195,w1,w3,w267],[w269,w0,w1,w278,w2,w266],[w0,w1,w174,w279,w11,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 3 [171961323]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 14 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w17,w1,w2,w3,w280,w11,w267],[w17,w1,w2,w3,w11,w267,w268],[w281,w17,w282,w2,w3,w11,w267],[w281,w17,w1,w217,w3,w267],[w17,w1,w2,w3,w283,w11,w267],[w284,w17,w1,w2,w3,w11,w266],[w17,w285,w217,w3,w11,w267],[w286,w17,w1,w217,w3,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 14) (nx := stop_x_5) (decHints stop_P 49 [11817393126932302651,958039617128489340,13902748445192163597,17429988467741429005,869717328081443696,76703011084]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w286,w17,w0,w1,w217,w3,w267],[w287,w0,w1,w2,w288,w11,w266],[w275,w0,w1,w2,w288,w11,w266],[w289,w0,w1,w288,w11,w267,w266],[w290,w291,w1,w217,w3,w267],[w286,w291,w1,w217,w3,w267],[w0,w1,w217,w270,w11,w292,w267],[w0,w1,w217,w278,w3,w292,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 14) (nx := stop_x_5) (decHints stop_P 26 [13021794056464845643,13912943845662857156,352759713984]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w1,w278,w3,w292,w267],[w185,w272,w0,w1,w3,w292,w267],[w185,w272,w0,w1,w217,w270,w267],[w271,w272,w0,w1,w217,w3,w267],[w271,w272,w0,w1,w217,w270,w267],[w272,w0,w1,w217,w278,w3,w266],[w272,w269,w0,w1,w217,w3,w267],[w185,w273,w0,w1,w217,w3,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 14) (nx := stop_x_5) (decHints stop_P 20 [16995655892642614466,3400777108622078751,873500328408497851]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w185,w274,w0,w1,w217,w3,w267],[w185,w272,w0,w1,w217,w267,w266],[w185,w272,w0,w1,w217,w266],[w273,w0,w1,w217,w3,w11,w266],[w274,w0,w1,w217,w3,w11,w266],[w272,w195,w0,w1,w217,w3,w266],[w20,w0,w1,w217,w3,w267,w293],[w294,w1,w217,w2,w3,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 14) (nx := stop_x_5) (decHints stop_P 33 [16983635717743517515,14829734684283286303,15131003770230780092,6266036563737496623,259401460763467]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w185,w20,w0,w1,w217,w267,w266],[w185,w287,w0,w1,w217,w2,w266],[w275,w185,w0,w1,w217,w2,w266],[w185,w276,w0,w1,w2,w267,w266],[w185,w276,w0,w1,w2,w267],[w185,w289,w0,w1,w217,w267,w266],[w276,w0,w1,w295,w2,w3,w267],[w20,w276,w0,w1,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 14) (nx := stop_x_5) (decHints stop_P 21 [18108905885484121119,13055666064746148162,3399425304799685616,21234]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w276,w195,w0,w1,w2,w3,w267],[w286,w296,w1,w217,w3,w267],[w20,w0,w1,w217,w3,w297,w267],[w298,w52,w1,w3,w11,w267,w266],[w291,w1,w2,w3,w299,w11,w267],[w185,w291,w1,w2,w11,w267,w266],[w185,w300,w0,w1,w2,w11,w266],[w185,w0,w1,w278,w2,w270,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 14) (nx := stop_x_5) (decHints stop_P 15 [2166443356273816111,4306582347]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w271,w0,w1,w278,w2,w270,w267],[w269,w0,w1,w2,w270,w11,w267],[w269,w0,w1,w278,w2,w3,w267],[w185,w272,w0,w1,w278,w2,w266],[w271,w272,w0,w1,w278,w2,w266],[w185,w0,w1,w278,w2,w267,w266],[w271,w0,w1,w278,w2,w267,w266],[w272,w269,w0,w1,w2,w11,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 14) (nx := stop_x_5) (decHints stop_P 26 [11235270441275779995,14852838580087476331,8926695968613589501,2847]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w185,w273,w0,w1,w2,w11,w266],[w185,w274,w0,w1,w2,w11,w266],[w185,w272,w0,w1,w2,w301,w266],[w287,w0,w1,w174,w2,w11,w266],[w275,w0,w1,w174,w2,w11,w266],[w185,w298,w1,w2,w11,w267,w266],[w185,w0,w1,w295,w2,w267,w266],[w298,w1,w2,w302,w11,w267,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 14) (nx := stop_x_5) (decHints stop_P 14 [1008559939255017451,13164219670503320322,4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w273,w298,w1,w2,w3,w11,w266],[w22,w0,w1,w295,w3,w267,w266],[w271,w0,w1,w295,w2,w267,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 14) (nx := stop_x_5) (decHints stop_P 5 [3711155406250207]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 67 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w281,w17,w1,w2,w3,w11,w267],[w284,w17,w1,w2,w3,w11,w267],[w17,w285,w2,w3,w11,w267],[w17,w1,w217,w3,w11,w267],[w52,w17,w1,w3,w11,w267],[w286,w17,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 200 [18162789780148965393,5454686057659321251,1953237443504353712,337770048052597535,13555765553891762429,12682166559901991156,15128915724306416817,16149375133706756832,15123120723829071935,2364621037084082671,1954299264961331683,11322580584419416862,15695781111950875090,1361145784525995577,16293481614557851422,3407850639059436721,14042819650256041142,12805055220960468505,1239018749870146737,76855928486150387,18760706748688]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w303,w1,w2,w3,w11,w267],[w304,w0,w1,w2,w3,w11],[w226,w0,w285,w2,w3,w11,w267],[w305,w1,w2,w3,w11,w267],[w0,w306,w1,w2,w3,w11,w267],[w307,w0,w1,w217,w3,w11,w267],[w0,w64,w285,w217,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 196 [2162256815534780896,1865402848454246883,16149404550490611742,16263029325830299153,6787453632420978193,10119861591369429473,3317114580603351776,2175766514750304739,2175641255489180128,13020668148760576481,3202922660129017602,1225316740270982956,1383208432694264076,2408090983649359189,15785639910541832498,2453913330383901217,2767977515018543752,988276079652991218]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w286,w0,w64,w1,w217,w3,w267],[w0,w308,w1,w2,w3,w11,w267],[w286,w0,w1,w2,w228,w3,w267],[w0,w1,w2,w309,w3,w11,w267],[w0,w1,w2,w309,w3,w267],[w310,w0,w1,w217,w3,w11,w267],[w311,w1,w2,w3,w11,w267],[w312,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 220 [869717327105054457,12983619542636538636,13668738991533003997,3521536408742572317,1699668470859335683,2309178094593061205,346870705414942210,576990384881840560,8269390866811264520,2172388815468318720,13970269536438476315,2507135141925487074,8138581829774103890,15784795783673553951,7731409848028487694,14627769518094248779,8955342421408658912,5409089097992719307,5416470579542822731,34173883089361025,2088502608]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w286,w24,w0,w1,w217,w3,w267],[w0,w1,w2,w313,w3,w11,w267],[w314,w0,w1,w2,w315,w11,w267],[w0,w285,w1,w2,w316,w315,w11,w267],[w314,w0,w1,w217,w2,w3,w267],[w0,w1,w2,w317,w3,w11,w267],[w286,w0,w1,w2,w3,w318,w267],[w0,w1,w2,w3,w319,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 218 [18104226783932963661,13032778167358263731,13023764561739718077,577070091654575282,8719240654223331416,1964864872131014690,440380116095623198,13082712826383302752,3521783082728685576,146852267755460863,5558947944500175362,12887894916794942029,9710442623251296948,13052218020375623788,15059209714973823068,11210815136866653479,6129683845425663010,13342840970329243840,8074798148634544137,19232332353962233]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w1,w2,w288,w11,w267,w266],[w0,w1,w2,w3,w320,w11,w267],[w39,w0,w1,w278,w2,w3,w267],[w39,w272,w0,w1,w2,w11,w266],[w39,w289,w0,w1,w11,w267,w266],[w39,w0,w1,w2,w301,w11,w267,w266],[w0,w1,w2,w3,w11,w321,w267],[w322,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 165 [826283591294188367,52648065343229707,13020668182728850511,11056354064026044418,1304268640640906065,1229504766100969744,810902700527651906,4259921136449488143,3403582616173284155,8571578444052461298,5459766068731660212,2816745932617108267,3110662788378349863,5868796631088398411,463742195989871381]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w323,w1,w2,w3,w11,w267],[w0,w324,w217,w2,w3,w11,w267,w325],[w272,w0,w1,w217,w3,w11,w267,w325],[w286,w0,w1,w217,w2,w3,w325],[w326,w0,w1,w2,w3,w11,w267],[w0,w1,w217,w278,w2,w3,w267],[w286,w327,w0,w1,w217,w2,w3],[w327,w0,w1,w2,w3,w11,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 177 [16229648606353568224,2162256815111478785,1125088544035838435,1147334952345432311,10529067607467045159,14182342192999219601,3110663444950488286,15058418396641656907,13164532959874094425,1302121942854777113,13911935994476694545,13889454198641479872,1286644180799131968,12682267394442267584,12397058766921971379,39168]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w291,w1,w217,w3,w11,w267],[w286,w0,w1,w217,w328,w3,w267],[w0,w329,w1,w217,w3,w11,w267],[w272,w0,w1,w217,w3,w11,w292,w267],[w272,w0,w1,w3,w11,w292,w267],[w272,w0,w1,w217,w3,w270,w11,w267],[w272,w0,w1,w217,w270,w11,w267],[w272,w0,w1,w330,w217,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 181 [13165343202905652443,5434678297753490356,2167284442822992859,805601050334797531,12822295566448528347,2166443419303483062,15785421661071864171,6135062823510548690,12749059621673770803,2243852479408566509,7718669962599866660,16346884289981104747,8284568395248102833,2788359071032260495,2463742443253165858,17923690664855780786,13988861181737537416,7771843166020438829,3292392748785298396,126386]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w272,w0,w1,w217,w278,w3,w267],[w185,w272,w0,w1,w217,w3,w267],[w272,w0,w1,w217,w3,w11,w267,w266],[w272,w0,w1,w217,w3,w11,w266],[w286,w272,w0,w1,w217,w3,w267],[w0,w1,w217,w2,w3,w267,w293],[w331,w0,w1,w217,w2,w3,w267],[w185,w0,w1,w217,w2,w267,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 193 [2671082064142542514,17923690664855777554,13371165145372144083,17010415319286273022,13434199053755445228,4601794859368215280,16427508204413179134,14177253556300328155,3435363027769937357,796816818755056563,14825213698260261956,17044755059466903242,13669567325461535505,10330129166241808669,17708132414150068669,1075310191100882118,13371404304381045794,10432883354377527961,14042447109799349484,17344873712989419390,2236915428527919062,17357082351744770229,16955529901199331]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w276,w0,w1,w2,w3,w11,w267,w266],[w276,w0,w1,w2,w3,w11,w267],[w289,w0,w1,w217,w3,w11,w267,w266],[w289,w0,w1,w217,w3,w11,w267],[w286,w0,w1,w278,w2,w3,w267],[w286,w0,w1,w217,w332,w3,w267],[w286,w0,w1,w217,w333,w3,w267],[w286,w0,w1,w217,w2,w3,w297,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 159 [5471008132609099771,17821347393900849963,6191366516177065229,9157490070917361551,4470715376682604528,17572109979679650175,5417494792089872955,11183323347266089506,15914670099745481246,2382718700629702980,78057701091511314,13011208883528698768,4690703362500631997,12765437532079964353,652049478853924189]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w0,w1,w217,w2,w3,w297,w267],[w0,w1,w2,w219,w11,w267,w266],[w0,w1,w2,w3,w334,w11,w267],[w291,w52,w1,w3,w11,w267],[w52,w272,w0,w1,w3,w11,w266],[w0,w1,w2,w335,w3,w11,w267,w266],[w52,w0,w1,w336,w3,w11,w267,w266],[w337,w291,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 172 [915339898481684236,5822812423946248766,8614414557455920453,18107769879302042084,14528527718241252623,194977173030951369,10685233092193560584,5461541565724981623,813890452657295583,1383552951788024289,2169812877488884510,14043382600238502372,17344176267265392925,17508715840911359851,8936466238320623952,1246207692649017419,5448156304134357067,82788653677342]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w290,w291,w1,w2,w3,w11,w267],[w185,w291,w1,w2,w3,w11,w267],[w291,w1,w2,w3,w11,w267,w266],[w286,w291,w1,w2,w3,w11,w267],[w338,w0,w1,w2,w3,w11,w267,w266],[w0,w1,w328,w3,w339,w11,w267],[w185,w0,w1,w328,w2,w11,w267,w266],[w340,w0,w341,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 186 [11478322033037131793,5405651886406874288,16280821292325855677,560628108788189969,1197745300422340883,1221424450896990385,483211947395804011,1221658780828910686,12689200912945644383,3536203138010100915,17372268192616516411,1496769074713072113,3680163428806889753,13237028741471780273,2315426153679802551,213656485107999232,11843127954156175364,68]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w0,w341,w2,w3,w339,w11,w267],[w342,w0,w2,w3,w339,w11,w267],[w272,w0,w1,w3,w339,w11,w267],[w185,w0,w1,w2,w11,w343,w266],[w185,w0,w1,w2,w3,w339,w267],[w340,w0,w1,w2,w3,w339,w11,w267],[w0,w1,w2,w344,w3,w11,w267],[w0,w1,w2,w3,w11,w345,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 198 [2315021298956049341,6614762204520521758,508695798933736493,2133331400618158148,69282572754131867,2612224398765981942,11734329724884886306,13093580114113536731,922884691637678256,13713706934149640948,10913608139432572341,10761816571179508379,1680282533517301549,577222381885832393,8761509467738239608,5416506319820740369,2709337938099965739,6033995942739437861]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w346,w0,w1,w2,w3,w11,w267],[w0,w1,w2,w3,w270,w347,w267],[w0,w1,w278,w2,w3,w270,w11,w267],[w0,w1,w278,w2,w3,w270,w267],[w185,w272,w0,w1,w2,w270,w11,w267],[w271,w272,w0,w1,w2,w3,w11,w267],[w0,w1,w2,w270,w347,w267],[w0,w1,w278,w2,w270,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 182 [9378755570303707931,151716696343155415,5434520300893739822,2171596410640863083,13308997817072558369,1373410080076083448,1352618894593339648,3182938347876944684,16171189773471095659,14033511297064678085,9221989813855526434,13199773375317215187,18248352803871776439,7753909497418080281,17153022102412136347,135724758508372751,13105528760456908574,484337868693092025,4469743296611213918,2161815281897042402]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w0,w1,w278,w2,w270,w267],[w271,w272,w0,w1,w2,w270,w11,w267],[w0,w1,w330,w2,w347,w267],[w0,w1,w330,w278,w2,w11,w267],[w0,w1,w330,w278,w2,w267],[w272,w0,w1,w2,w3,w347,w266],[w185,w272,w0,w1,w278,w2,w3,w267],[w272,w0,w1,w278,w2,w3,w11,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 191 [11177413899961610720,3179013776970849131,6773943933164605323,11495702271777489791,7776480415146778113,848568674829316578,12817840538046753598,12826267888075192510,13166751535207554606,6918310474236409528,14033430599586406496,135739116582257344,10046293870128139358,13892725431154631275,2305891388230910146,16933538996990435358,522017825276139,3037680391439532,18285388815235465535,3394016150368824389,73346115]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w271,w272,w0,w1,w278,w2,w3,w267],[w272,w0,w1,w278,w2,w3,w266],[w185,w0,w1,w278,w2,w3,w267],[w0,w1,w278,w2,w3,w11,w267,w266],[w0,w1,w278,w2,w3,w348,w267],[w271,w0,w1,w278,w2,w3,w267],[w0,w1,w278,w2,w3,w267,w266],[w272,w269,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 175 [9210972570679046463,864695572672552196,5184421844110852140,5551168911614939460,1306339043976593485,4571938077435412497,17492346350010725058,7749405897706286115,14487002531601646800,10415436785731637472,868074140255087467,1012194925783618081,13383502013223977673,774987662859090358,9324976445034764,16999742734195613708,17982609957693534527,36]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w185,w272,w0,w1,w2,w11,w267,w266],[w185,w272,w0,w1,w2,w11,w266],[w272,w0,w1,w2,w3,w301,w11,w267],[w272,w0,w1,w2,w3,w301,w11,w266],[w349,w1,w2,w3,w11,w267],[w350,w0,w2,w3,w11,w267],[w0,w1,w174,w2,w11,w267,w266],[w294,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 208 [16426266386815286763,8929259267896110028,17680851192425155451,12997296559887186789,5740976634358445520,12410601920845380291,13241905956389242809,16229648194036710580,4259901118380242097,14751484168835419004,12732716151938838071,1288062692990259379,135422565617360926,1288062555601167134,5906022260338789150,539218858500645046,12733100062519855883,13023236650664440752,16482810417391449273,3895046165323467682,16954728501242358717,16977422275209583293,13446527748985372239,13468910438472531641,19364]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w185,w0,w1,w336,w2,w11,w267,w266],[w185,w289,w0,w1,w2,w11,w267,w266],[w185,w0,w1,w2,w301,w267,w266],[w298,w1,w2,w3,w11,w267,w266],[w351,w0,w1,w2,w3,w11,w267,w266],[w298,w1,w2,w3,w11,w267],[w352,w0,w1,w2,w3,w11,w267,w266],[w0,w1,w295,w2,w3,w11,w267,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 151 [795775904810841339,4881758307884251063,1728484434660253612,14754812638763150199,12442378130687047109,17579905671868931164,15123385894129581899,6848579825851684811,11461935601456033970,4544412671055819698,5499590808182034847,5412830549020815761,13780815977328718095,1422213633473206260,16363516421226679070,16217730199951449617,8202378781947277473,10907485249551403645,1571308]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w0,w1,w295,w2,w3,w267,w266],[w289,w22,w0,w1,w3,w11,w267,w266],[w289,w0,w1,w2,w3,w301,w11,w267],[w0,w1,w295,w2,w3,w11,w267],[w0,w1,w295,w2,w3,w267],[w353,w0,w1,w2,w3,w11,w267],[w286,w296,w1,w2,w3,w11,w267],[w296,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 222 [13968391268032856895,14033827916671626306,5732975401440671730,4918146349456821278,3192941816135486476,5416505488159028491,16321186447192828203,14137405250947326547,2180517112290861620,2174692341437010402,359762283576699916,6783621757261327372,9244530125054198796,5744716447732606728,13369862676778201012,10032666555751103636,10453557398518993849,5412830549020815633,5472987017010432779,2167283343143592843,1288899084665191627,529463084006174]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)))) ++ (((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12)) ++ ((stop_d_7_13 ++ stop_d_7_14) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17)))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12)) (LevelN_append (LevelN_append stop_l_7_13 stop_l_7_14) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 141 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w17,w64,w1,w2,w3,w11,w267],[w17,w1,w2,w3,w11,w267],[w24,w0,w64,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 175 [16416498314040249917,16149376168808530160,4327734116157162289,3473172734059688243,3329250969310473776,16221404974220914226,18284879348413381889,17415449521621307389,868930639941062834,3620841324685622545,17307962422100434738,17366092368096072128,9836627430841647569,1289857104556724710,3543827022012866590,1577981916017321502,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w354,w1,w2,w3,w11,w267],[w226,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 170 [4336739611774726963,12817721603017269291,12913823648873054698,13971198706563563227,280141201249416902,2210033987795987230,12766324502752309728,4231897846773715218,10092873632661068472,77140709577274225,14056069272433703039,17415453479291843001,12365769397927751815,1408500805723613872,12327218231070372627,33719952392222]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w355,w1,w2,w3,w11,w267],[w307,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 171 [4273689216991540019,1288506556948799531,18100936547157270558,3834026971025617915,2162256815111471921,2166759315495655139,9223539094624317440,12713805784635605120,15199738150717029135,9165426715346731827,121906698630197689,2543972020093190942,229739936086160163,2163891693057433823,69649]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w64,w285,w2,w3,w11,w267],[w0,w64,w1,w217,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 151 [2313493424524866272,7812705223569434142,3399659057378756288,2162341377624244229,2586905127367893094,3594011461478657567,964036655997914926,989399094993795853,6985326778268389291,4050205391365813005,16394002247315699022,16281109325322769025,12913565289554760349,4376158237560086074,11815977135067]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w52,w0,w64,w1,w3,w11,w267],[w286,w0,w64,w1,w2,w3,w11,w267],[w356,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 221 [3702259479862150881,4332209262870863379,13387167800144478690,2384145373866181098,3536358506908291859,12361305800431493697,15645130775941913630,1118847187269047251,2401952727174930,15064165848304726291,134265565108624669,120284009259450641,2281940455355650049,193654846976080575,13866618482966245419,13865457402964803592,1950390807431298566,1360105976748839392,630813735504450066,65838]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w1,w2,w228,w3,w11,w267],[w310,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 172 [2002830876601332144,12804792234109029163,12689844063176724923,14990252323472706545,707083835829506185,1234304616473186590,14680528878689132818,1661261682769644471,13524796849470443388,14121425794315893515,2513038290432229377,535945608473280624,16187900165771777310,8863126811758501412,16317371452897080800,351416011376500225]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w0,w1,w2,w357,w3,w11,w267],[w24,w0,w209,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 159 [12694239981957792224,13438507148989071106,1992827143433463793,14627832329338373856,14412372042803099104,18713879966284839,1987577637182978,17541765739844666629,1994538090661627661,136946935257190400,12818953324951049473,3463268324404736273,7057490681166070758,72345554432106769]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w24,w0,w1,w217,w3,w11,w267],[w24,w52,w0,w1,w3,w11,w267],[w286,w24,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 263 [8949563614651325426,14201277049557142475,15047313447223504679,989399095505376032,15974503307210913311,2558933668908080112,15066263868054616989,4340263025364511673,1995443022215717398,17427764236926106555,5874243268563574625,16333167607902560898,1302123329327550994,13484165555331105409,11280499991495447058,7130432911805847071,13970883067735346210,4704231675004502297,1081444225221312513,612697473449525250,14992765054355911203,13871351469924474637,16196062486250671105,5569911020538888209,18710172726815]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w0,w1,w2,w207,w3,w11,w267],[w172,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 194 [2500249799318635040,1809228730027944738,5769113326048706993,16150207468897653122,1301849739856318996,1740406369085235218,1265516039903913237,12910469043424609289,16381055859565081138,9462999066074096497,3515941454980784947,2166718989195754270,229734367760347568,7943417357360042498,16214002228244061745,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w0,w358,w1,w2,w3,w11,w267],[w359,w0,w1,w2,w3,w11,w267],[w0,w209,w285,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 197 [1954002243716034560,9066437022522912,8074867253192978480,16167395033582989319,193702673022421905,144965145058413439,578448329940599552,12836397479310656773,1997330747355805681,4774451398951574411,10055367047895851010,3318714080076656863,1954106911644377115,16163537833180782622,7784120114479359522,1801027426722272,16149382587813463301,31489633]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w360,w0,w209,w1,w2,w3,w11,w267],[w0,w1,w2,w361,w3,w11,w267],[w362,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 249 [3545460370346676657,10187441430859943937,9286405870262243681,12721827894764810241,76842681008783619,2459724918340846112,13582605546740809515,153122669458081777,9397895484979020320,3395751511568085506,2819255703294856712,2473129962235910946,6575288834302550656,3653311221580694532,3971672134740306994,4049076042591580978,12818102923641238322,3477254030499566003,16365520162329210910,528880997884170]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w0,w285,w1,w2,w315,w11,w267],[w314,w0,w285,w1,w2,w3,w11,w267],[w314,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 236 [2442646445417934848,2305948982706051870,17513918410690797568,7351534862592307200,12173757962734558816,16263026288008072075,9809113132965365937,36035514823991916,2314850324434328328,497804081306624,16150175308109308043,3106175293983932961,9804173685216193307,5492454358756919311,13267049575758283207,1953253752875126616,1953466352058667036,2307425322439061945,580683430744879136,16427206353658872048,5484342026833854354,9280634057661449]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w0,w285,w1,w217,w2,w3,w11,w267],[w286,w0,w285,w1,w2,w3,w11,w267],[w0,w1,w2,w3,w318,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 277 [13599659378215969010,15561767258441235409,3603457288211476514,18136597625969980195,17952849097240879797,2914101672186335971,3148784847328305650,306282620767317170,13638059360859114274,13841547306534247195,7215407379990415046,1008190627332365340,2017630504422736008,9276923675672701,2036785925668740160,1306364690594564864,3101585117424630588,17372248065057398539,2387493197801539907,2899195025007297084,5845990333485300753,2387225638968906098,13480332613666453308,2462259308764314545,4545262370215211067,1806228]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w363,w0,w1,w2,w3,w11,w267],[w0,w1,w2,w3,w11,w267,w364],[w365,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 234 [195921917547557410,13484359003878359682,2454992840131096498,2182294846633986497,2387239997068677665,10093019906016678177,13106059944092535964,2182855605754638821,14907525142160781554,17161010527032470566,17446454965657935451,4662266037174161995,9491414014864603947,8337072697921222338,6055999492044090683,2572273974417573179,2196054268557112242,15171821969460830692,2572192770101093416,13318184389446971963,1095369354361043]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w286,w0,w1,w2,w3,w59,w11,w267],[w0,w1,w2,w3,w288,w11,w267],[w0,w1,w2,w3,w11,w267,w366]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 267 [2532820258334449563,2468170204857878322,1004606460006019620,13943408882926568696,17945737358604127252,4689377786086868408,10132027221709986956,3103282173544864908,2205691875697357281,14540084571242856705,3825584782200355272,1662135100083614483,14541155130957114898,12961818296955648200,17430535038348082357,12375791352359621051,13597971755405322795,12996204679956642997,10139509008548800197,4841705220313266267,12760298939056862259,8480919412991220549,12272829028252277595,209745]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w39,w0,w1,w2,w3,w11,w267,w343],[w39,w272,w0,w1,w2,w3,w11,w267],[w39,w0,w1,w2,w11,w267,w266],[w39,w0,w1,w2,w3,w367,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 270 [3617287917983215859,18424842022003355953,5264129789305956621,12840381778287273510,6589454697101336389,4157784759360238049,3761404201149870130,2478709666803032115,2513421055263486579,8877477855574090993,16621954637540677364,1084049131850921843,4661541251470117109,17374618140881695007,15038716188525591313,15284844722255778042,4918128752442892778,12844581747948798239,6865578550447370816,7716767676154990832,12768849604284368369,1536009029848462367,7089312736252002625,10439139182588936465,22188101235833]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w286,w39,w0,w1,w2,w3,w11,w267],[w368,w0,w1,w2,w3,w11,w267],[w0,w1,w2,w3,w216,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 259 [17956724837807395633,3536212337600887153,10439095248533033415,1248926535182192410,4739879252912050202,16364676626639749393,3290221227573329,486389563050692615,12759508853783257196,16193537104187432449,3544951046499139858,85018298135097393,14054339413186694065,12875985620514356147,4895716531469285360,12953412162183884671,844490916863656907,14678299583429982268,6013349161392649011,3688644955467757372,14678291388531063612,4260606557369383859,4899829192578436091,82929]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w52,w0,w1,w217,w2,w3,w267],[w0,w1,w369,w2,w3,w11,w267],[w0,w1,w217,w2,w3,w11,w267,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 190 [2167732440252408097,4265575365412531730,16299193569782766347,16159958054218192213,17794773478611301169,16229578237340955315,136096464860552705,4590137665495621918,2169014298405467131,4116169057573409248,17951292920495575539,12915405310003847008,15176510617787287500,1427908311306190009,5863473620843709411,13898304146323493715,1188928384687915187,13776459029]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w0,w1,w2,w3,w11,w267,w325],[w370,w0,w1,w2,w3,w11,w267],[w327,w0,w1,w217,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 270 [1095574903647418655,17371527052882055677,13443801867459667008,18211729185295805090,14684915333401136080,7829731619698821962,11759234202325264587,11548692094167696180,17640875323781356815,18049600106487867661,5854954507863127079,1005194638600130852,8206521934716257273,14752159687028981459,4254506621519837127,14662659487730123233,12313823019565965627,1099407464898736609,6026733971065618246,6896686944529668917,3392430226162304075,1531016294305575742,8970285570118075711,16375988826934391603,1230620740549862161,9716]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w327,w0,w1,w2,w3,w11,w267],[w0,w1,w217,w328,w3,w11,w267],[w0,w1,w217,w2,w3,w11,w267,w343]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 245 [9223464327833628672,31616457399009408,5769119300542594043,4836306569256566865,1248612780025252660,16154415162000867435,3680306500104749330,44755603914687280,13242779389663379758,4265857943101992509,12817572253843262315,14822414404229183165,3833441634273705399,10248560188625072949,13668621552736679221,12750569257245193136,17447966261432693659,2174322873453257568,235052887933399995,12825164471589927971,5859536106260545712,3363361]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w272,w0,w1,w217,w2,w3,w11,w267],[w272,w0,w1,w217,w3,w11,w267],[w185,w0,w1,w217,w2,w3,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 284 [2598351459849494770,1996152551400403491,11199101240557589841,3612784253394428467,3616447886771030814,798036754439549234,6875631850898068491,9152704496670289709,9213278928468328691,3685062376750563620,4422371222700171043,1285214497729899484,4752383286223531004,4751599156299166258,3612410477861875122,18167452576157770079,18283987074627252559,2274711405842258808,12953420953505602778,16974472893519346459,10614961873344991890,800431012306662479,13491687304377078027,13964996126909086907,4331261847537785779,13192544402779454238,1202754772038062259,1508900536157716795,3302605547617084]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w0,w1,w217,w2,w3,w11,w267,w266],[w286,w0,w1,w217,w2,w3,w267],[w0,w371,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 273 [4495701494808423691,16984769667772184079,8627579605509905699,795101324373593019,806341188562652074,13507969422269133738,17460189721832113163,13285418730339218261,4885195885938536683,18359309558818456763,17951895807112496452,17950714028503473953,8643551255515246387,11439030837981418050,17641956672334251087,4909470128944574753,17585467968761631263,17433738536804294433,15798430732095802701,13910516805164354884,13907783332185161744,893388471915318288,3103456416763219180,16911546229853368800,6536319046345891329,12338375413192552833,7788624887222602424,16158540658437630721,138118319028510227,2009886]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w0,w1,w2,w3,w219,w11,w267],[w372,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 164 [12247761021177547202,1230240991685680268,2167544214550864171,16249288176304925122,1663261261590338593,14969838289355443733,18091829515915937993,193654913357685009,152568267830706219,33496600529580039,11174030038210276717,80509201044708203,16222283814235463696,4524355343679746]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w0,w1,w2,w3,w11,w267,w373],[w374,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 164 [3294930551800052210,3104125714620456749,11592022251717964049,7789000574833401372,1518580662939869569,1447644596004986389,2500098204202374510,2918938126813360683,2440712533511160360,2171035466007519779,10455420561971155489,1360668927241359844,10529737059756806674,5388519697]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w0,w1,w2,w375,w3,w11,w267],[w52,w0,w1,w328,w3,w11,w267],[w52,w272,w0,w1,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 200 [13558961619598184928,9574967276192119915,1374125781078278401,2283882565713859349,16149363035185943319,12831914306094497297,4494329434887892156,2180271132202028811,2441455865840144659,2382777286038467620,2473128351332450785,2382987021654299217,1005114230074053372,2382723410520892154,2094625853162756894,13916055649804755428,22067085440079]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w52,w0,w1,w2,w3,w11,w267,w266],[w291,w1,w328,w2,w3,w11,w267],[w291,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 201 [14156010335593515732,4903211044875074552,17368397100439643168,6889264954655851548,2182215857141442761,2531544106647282860,10108831607597009956,4306318696085034388,2167270144440656683,1288097870115975648,1221376047328649246,3561837351220220723,12690600454251471619,3241396627868683452,849984868665061647,914530663610200131,16569078611857064734,18010152131437200195,89373278479]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w376,w0,w1,w2,w3,w11,w267],[w360,w0,w1,w328,w3,w11,w267],[w338,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 224 [7790719038103138304,8070673763286614144,578712606614835456,16148519778589483838,1237940897680720689,1377172549565025456,85011838538887218,3665986270073163313,2162256939825445694,568330971399455203,12761809305894519265,3679864761607072530,3969871469394219345,917802012501934387,10311851146814107923,12695949765918072342,3680306340093348620,10330395725960254257,31523078]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w272,w0,w1,w328,w2,w3,w11],[w0,w1,w328,w2,w3,w11,w343],[w0,w1,w328,w3,w11,w267,w343]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 146 [16230413419234211296,1421368040412622338,805636226287002398,12950068851796483555,2332356504261474736,805636496936788256,16293478636288157411,7713313625781313041,2468500821239425980,236403869851254836,1206787965990408963,17586574421141619409,13741859078]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w185,w0,w1,w328,w2,w3,w11,w267],[w0,w1,w328,w2,w3,w11,w267,w266],[w286,w0,w1,w328,w2,w3,w11,w267],[w0,w341,w2,w3,w11,w267,w343]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 279 [560628038500791993,3688867120065149745,2076451486324298513,15425367421007821343,5870179869431107941,1237664235985023253,12469007617872695611,7757093884466426044,18090879921023901792,12716758371985524731,2531867433777776567,1808476741204070237,13948176410350425008,4294379827173077791,1499447771740839440,1513513771033563137,1225280308745605461,12814343899008995600,2324985342133384633,2314885530735488527,2332345784086831136,4624453325640565280,4900109007314894922,2604400957125144352]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w342,w0,w2,w3,w11,w267,w343],[w360,w0,w1,w2,w3,w11,w343],[w272,w0,w1,w3,w11,w267,w343]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 127 [11177471510237437922,3327613812908858141,4908461035058245135,16454787591638893659,2604682432102190881,2175768769960561379,16365555347162336059,16224186038621380129,194226521464970785,10046294280251349790,12695417414693806187,16149380500853807288,2199528845089]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w185,w0,w1,w2,w3,w11,w267,w343],[w0,w1,w2,w3,w11,w343,w266],[w340,w0,w1,w2,w3,w11,w267,w343]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 210 [917802606812401563,15639488970227790371,12888935073330197490,3268431551192043006,795841593053065439,1563130796572480209,13212283355085655131,1248639873088171413,16077387823703596635,5309989846956235184,1007309173682814628,12975422156725503147,813516260183903040,5023584218096450115,6570369545260391284,18090849151506216795,3252214807832599472,6558139033111768849,2355139479669182322,5351879317529975582,13478695516879332788,36]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w340,w0,w1,w2,w3,w11,w267],[w0,w1,w2,w3,w339,w11,w267,w343],[w0,w1,w2,w3,w339,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 275 [3398860010262146861,6557951034252217072,17497085391410494247,3593594279715417971,13092654819428382535,17631344442556418853,12889947155497005024,12980977605509536549,4774390790021820965,11837067007612806578,11212750283900689226,1941651781550485007,2396233873612403170,4680037969538756386,4621411139183397421,17442743593994621203,18217077063253233408,18217831068626587482,5278483838720457050,2310100383216833706,1092423250528960752,1163356029171405856,10569703273647968545,1834083732963523783,2467989794944783375,119804183147357506]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w0,w1,w2,w3,w377,w11,w267],[w0,w1,w2,w3,w378,w11,w267],[w360,w185,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 261 [10176785247720164237,12949048169646996365,2183877341446082034,4628358522239398979,3595221678797598792,18102003177329210291,3689647954885424955,4270603510896988475,4878039666270490891,15905798750343533684,863299133055897916,2180271269710311745,2067364296379805971,3544865199621216272,3545198450347152177,2167382682841125649,16235794489907818980,1482019854225584449,8149499238297760205,11461544164480610701,1373932672539279583,1419428696546087857,9292817]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w0,w329,w1,w2,w3,w11,w267],[w272,w0,w1,w2,w3,w270,w11,w267],[w272,w0,w1,w2,w270,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 193 [1954002243716034560,486535958454017568,1970357861908588,578715890143397125,135675280498754078,848330923716803358,8867516962006294716,48680941752135803,8906830864093871055,2530501686437047195,10050627001999507235,17429048139013017467,3460928881113895291,179593954415345667,2165896279935186864,11177411870008934351,16171172181289180011,2513041733637251119,17294457947430812656,319594]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w272,w0,w1,w330,w2,w11,w267],[w272,w0,w1,w2,w3,w347,w267],[w272,w0,w1,w278,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 215 [6944551432859926528,18352696384818754016,8885050864183664778,4469462775150797374,8863117580801204347,16150717633769971712,17428974404104096709,13837503279452311468,13380513428063459039,1136790706043926966,16211833943502094622,4821435731284497,7214186128572661777,1288149369455907296,3170812296108712017,11173713317659019695,16171172181289175915,12649339432591964341,2467844090397460407,4746561508522131758,12356689399]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w272,w0,w1,w278,w2,w3,w267],[w0,w1,w278,w2,w3,w11,w267],[w0,w1,w278,w2,w3,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 231 [6901731712725078016,16146563535673885184,13310029935254631105,3449806360595406374,14677102732224118560,12610081353260736002,10046845364797906444,15186456882285742891,15667203767434135254,17296251321576156422,724809124587640992,2164559754802368272,13897980300137456209,6435979218679266707,2288147344272728320,10575010557549613586,787533240418783,11599600283243487169,14327871015896671952,724809124577897730,3395162228793475586,4746745757364634158,16497296777481552590,3082427580930]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w185,w272,w0,w1,w2,w3,w11,w267],[w272,w0,w1,w2,w3,w11,w267,w266],[w272,w0,w1,w2,w3,w11,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 244 [12654745868653296393,699947700741650391,556107774739643259,13898053256716611754,13677280004331169716,17678313639791540183,18161629387596330013,1707657200463294799,556123841285828987,17271432116026720429,2157234184425338624,765872920341622724,2662832308886399899,16931197252750935044,1392138996626258688,13771165231638622234,13188151900882631424,16117265377216457463,795952926766859841,8866255105573761117,12253153133048413982,13236215073182072861,4676900780504021767,17585225444512067451,12623162333448047561,3037556864122895]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w286,w272,w0,w1,w2,w3,w11,w267],[w0,w1,w2,w223,w3,w11,w267],[w0,w1,w174,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 254 [10024459401415995665,34806929073259171,9007272787736121361,17943841749290713213,72414273769574707,1090190045001879562,1810066562038770478,180709210878764177,6850574671349473922,1302123111082828074,5914659464671470871,16469972809760768626,12912888292131410962,12922267635742354226,16229655795392519730,17510984375668185329,14662659618680046376,2177434034642215227,3978144357117408567,3557349832436955699,13209584725128241438,129203393011]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w0,w1,w2,w3,w11,w267,w293],[w331,w0,w1,w2,w3,w11,w267],[w185,w0,w1,w2,w11,w267,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 251 [16946611075397646159,13440181624498219614,8037814771106163362,3361355189994655228,16972530344989739628,11719261928377503534,6519781996090012323,12080245394433006202,16114646013882014885,7790247451254626752,14596670089851382073,18219624881524091557,12435777509051177997,10584798075159488940,5497800358330375244,11065618699834935580,5484342648020191898,16639443736357087516,5899692619328516819,1044250087388968823,18111181739223907835,12442479239173709413,9366586484917926159,1081143633732488206,5733356171359447033,16139492245634743494,12451508617986492753,9032755555152473213,32070759852]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w0,w1,w336,w2,w3,w11,w267,w266],[w0,w1,w336,w2,w3,w11,w267],[w289,w0,w1,w2,w3,w11,w267,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 268 [2157419314713177355,1655661039218002885,15547804520976580522,18108894343456667589,15047966649690929147,6727573308676208501,12253126838978567435,16095094358799551243,12795171037109270865,3112898527471907763,3116018011235889843,1420276362724700643,16393950930594866206,4747141227373870257,18104386328781966204,3995224016596185971,11759767120675799863,2167422592281874915,8376807522893253332,5264615899477897140,8624465175023853044,11836130381991774068,13005123896819169947,18397058536022637351,13448914125424182345,2158425417640648183,529379863094]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w289,w0,w1,w2,w3,w11,w267],[w0,w1,w2,w3,w367,w11,w267,w266],[w0,w1,w2,w3,w301,w11,w267,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 199 [9368297505594454562,12897178083263644290,2157828013681701423,2533036334438801222,2133332362626207534,2484587307985018267,424497779119630431,30301147986181293,1171010688225665120,6699966153515627540,13402714423259037900,15649828409189597358,3434328746532461770,16556927701937347241,4980411918747108852,13257319426562062761,5899658398940251391,535959873681155531,6655384197956000428]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w0,w1,w2,w3,w301,w11,w267],[w379,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 154 [10513030538310786652,10572643214793955631,12291160734125705519,6631865309278357965,2187788195717514696,16801022734101157321,6700050546295699874,12190783018738776983,11144538566189406492,16148503844525968074,1618962957738033,577875551046364167,17151362910029481224,136728533100912732,94]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w0,w1,w2,w3,w11,w380,w267],[w381,w0,w1,w2,w3,w11,w267],[w0,w1,w2,w3,w367,w11,w382,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 237 [2133331400351351328,3108084844512579865,2382439524960633920,1302122898214912512,5067649127093263,11028737634518339865,1175758710097708096,3653320146537304084,8206406809375949611,3545798775709843155,2175375492124979765,3477906879106714427,16365520162780594206,16214001003626947350,13530708566955786561,18367360000097798,563759855321462208,360299813923719004,80]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w286,w0,w1,w2,w3,w367,w267],[w286,w0,w383,w1,w2,w3,w11,w267],[w286,w0,w1,w2,w332,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 164 [10057070260541372089,16437581553306261689,16431099595381455809,12807064529326579201,1082771290521140177,2025578092875091714,13838928185897189452,6126232619639377921,2373398966429876751,11004827761603624704,2470815010307043979,10454058080151351569,17961560443257293124,3745100196367950967,1144867909555525]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w0,w1,w2,w332,w3,w11,w267],[w286,w0,w1,w333,w2,w3,w11,w267],[w0,w1,w333,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 249 [2462112263803376098,1267323057155273394,9368193120289758793,18167838798986154722,2460973384521093649,1519638122372424159,10455390562490057298,14396191171922891492,12950691248676620471,1008192639223479192,16215227026018005452,5842665495912518353,1230635747080343813,3112747327505071307,3653411185930014195,12268334503638547230,8951781911004984116,16392200478263425995,3834026969951818609,11759301255371240241,2167422240094556979]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w286,w0,w1,w2,w3,w297,w11,w267],[w0,w1,w2,w3,w297,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 141) (nx := stop_x_7) (decHints stop_P 156 [13410677680182634682,16486020798340500392,997756019303943024,10059339609848875023,12706062291213791721,11473185878143255016,17636590666599315699,3402742964965052162,12156235240888136368,126915260400650426,13962497810768185420,13961656669168779716,17438768486140805876,17009524840006151181,11655818014632100063,14179371342567840844,8414726293364165793,8197989864055831435,2333903755]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ (stop_d_8_6 ++ stop_d_8_7)) ++ (stop_d_8_8 ++ (stop_d_8_9 ++ stop_d_8_10)))) ++ (((stop_d_8_11 ++ (stop_d_8_12 ++ stop_d_8_13)) ++ (stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16))) ++ ((stop_d_8_17 ++ (stop_d_8_18 ++ stop_d_8_19)) ++ (stop_d_8_20 ++ (stop_d_8_21 ++ stop_d_8_22))))) ++ ((((stop_d_8_23 ++ stop_d_8_24) ++ (stop_d_8_25 ++ (stop_d_8_26 ++ stop_d_8_27))) ++ ((stop_d_8_28 ++ (stop_d_8_29 ++ stop_d_8_30)) ++ (stop_d_8_31 ++ (stop_d_8_32 ++ stop_d_8_33)))) ++ (((stop_d_8_34 ++ (stop_d_8_35 ++ stop_d_8_36)) ++ (stop_d_8_37 ++ (stop_d_8_38 ++ stop_d_8_39))) ++ ((stop_d_8_40 ++ (stop_d_8_41 ++ stop_d_8_42)) ++ (stop_d_8_43 ++ (stop_d_8_44 ++ stop_d_8_45))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 (LevelN_append stop_l_8_6 stop_l_8_7)) (LevelN_append stop_l_8_8 (LevelN_append stop_l_8_9 stop_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_11 (LevelN_append stop_l_8_12 stop_l_8_13)) (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16))) (LevelN_append (LevelN_append stop_l_8_17 (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append stop_l_8_20 (LevelN_append stop_l_8_21 stop_l_8_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_23 stop_l_8_24) (LevelN_append stop_l_8_25 (LevelN_append stop_l_8_26 stop_l_8_27))) (LevelN_append (LevelN_append stop_l_8_28 (LevelN_append stop_l_8_29 stop_l_8_30)) (LevelN_append stop_l_8_31 (LevelN_append stop_l_8_32 stop_l_8_33)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_34 (LevelN_append stop_l_8_35 stop_l_8_36)) (LevelN_append stop_l_8_37 (LevelN_append stop_l_8_38 stop_l_8_39))) (LevelN_append (LevelN_append stop_l_8_40 (LevelN_append stop_l_8_41 stop_l_8_42)) (LevelN_append stop_l_8_43 (LevelN_append stop_l_8_44 stop_l_8_45))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 130 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w64,w1,w2,w3,w11,w267],[w24,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 130) (nx := stop_x_8) (decHints stop_P 149 [4556865653887929917,4404102450076562170,2198635703000229406,1528316429344106102,3388610638486912031,2198934807195360908,2572946521585562598,8001415700407510531,2270499324624548274,2243619940667367043,7786476426270298198,12835944064888014528,12689779194569104993,17908122477733619441,2245448807936813251,7057244383607418662,1839]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w0,w209,w1,w2,w3,w11,w267],[w0,w285,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 130) (nx := stop_x_8) (decHints stop_P 160 [3099759790387841264,16580884149786134776,17331399791786073681,8541342925191377585,13865460853308420838,9614776457205747462,2314377307311796104,1982973749030685327,16754789377431771947,1982975706549880049,9712021732273010767,15344592897323487728,17327351556487050870,16773925914665647922,6812661492943962865,204899321653921900,4028438545326146]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w0,w1,w2,w3,w59,w11,w267],[w39,w0,w1,w2,w3,w11,w267],[w0,w1,w217,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 130) (nx := stop_x_8) (decHints stop_P 252 [2242352943493935590,3099022035124355568,2189877449637093407,16671877659619647975,2604242433590853329,815950811839851895,16786048252273184549,17144417523014258610,9693547887754130219,1528161542276769638,17144429243874885487,2194222749653788411,2193787580660651807,3544675369941956070,8607081744010522975,18139286739894607407,3392040333114274656,3392044013966273329,1366203752088845105,3895353050722922981,3402522981351275295,2184786450816220085,13201552147775995279,3887439340205454832,5039878948411207743,4552926311861662847,3338679311066788415,2187447301670942303,21583]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w52,w0,w1,w2,w3,w11,w267],[w0,w1,w328,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 130) (nx := stop_x_8) (decHints stop_P 201 [17453402573488862962,1667833141932491042,17464729931200012959,13993794024768139637,10093533382608758984,17969153492387297631,10097535398580261942,2387343384166422722,11466489552993383157,136595394507054680,10732847335268731851,3116420487384644651,10733724223393313859,9282467538975898641,914283790878252528,1145588990623158475,4555212881795266367,11885156701002085648,17615813660841820995,1571913561841782745,18010176788188118257,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w0,w1,w2,w3,w11,w267,w343],[w360,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 130) (nx := stop_x_8) (decHints stop_P 205 [12750297746761548530,12752012007188402011,9509420203015992335,17501599140994294450,17474796148379284098,14015884068143645314,5701943218839287846,8017198821683760929,1106589159682101024,16088460611780539828,17784558823377582032,17461156091328635946,1094497790133014405,9542071045267336015,17614586387816170627,1528146611770676108,13767367654577222111,18379063859939966140,17362767381819002352,14667603368743227151,4846799861006277263,17722798082509443859,4939785360262094687,417]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w272,w0,w1,w2,w3,w11,w267],[w185,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 130) (nx := stop_x_8) (decHints stop_P 189 [5745514515249734896,2968398855001808650,18139649167994385999,8498424219061694715,18361029398588411900,12724059344220577788,5727264750200358839,5763575057179452661,553978076175093509,9162487544603455611,621267785312522016,8932326220625813647,11166867700295105532,8354365324193886331,18352936074526979183,13751529696775267910,16135259432742559230,16135266604785432385,2193181256864495681,5901863907909301359,16618832860269539102,16529887518509112945,8233107458955885809,136646741103375735]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w0,w1,w2,w3,w11,w267,w266],[w0,w1,w2,w3,w367,w11,w267],[w286,w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 130) (nx := stop_x_8) (decHints stop_P 259 [2196307666607993318,11743751400830196271,3146379666711523242,8603970846503838458,8250346544829083239,12582945178883519311,18104997833696321967,15284652922721977373,18104044643917119967,5899593443208854391,8599922259179268848,14726564193312201735,14263391526305383925,6846004881455561771,414432345488100300,16149442138181468975,2158354452056065473,136645038516859957,530575199116394564,2951271511773799931,3160845216863811045,14322026893207874525,1439582281168067713,16106555160720331231,14203780502466198097,2951390250450899423,15654473945809416677,6762506534378116093,17423635162517290782,1088996937500073074,17662033613356278002,2187253717914477892,13038624535857692]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ ((stop_d_9_3 ++ stop_d_9_4) ++ (stop_d_9_5 ++ stop_d_9_6)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append (LevelN_append stop_l_9_3 stop_l_9_4) (LevelN_append stop_l_9_5 stop_l_9_6)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 16 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w3,w11,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 16) (nx := stop_x_9) (decHints stop_P 42 [9766952487692205611,8677463549536313222,17595376565029567519,2266843537179627346,6647128813006167934]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 520156922468040448
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 8]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 35) (p2 := 39) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127522__k13

theorem PEqualNP.Outside.V_meta_127522__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (520156922468040448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (520156922468040448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127522__k13.upper, PEqualNP.Outside.V_meta_127522__k13.lower⟩
