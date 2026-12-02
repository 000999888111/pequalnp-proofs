import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127469__k13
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
def w3 : Nat := 18374966859414961920
def w4 : Nat := 15914838024376868060
def w5 : Nat := 18085043209519168250
def w6 : Nat := 3472328296227680304
def w7 : Nat := 5497853135693827148
def w8 : Nat := 14468034567615334600
def w9 : Nat := 723401728380766730
def w10 : Nat := 5787213827046133840
def w11 : Nat := 14719114078010526788
def w12 : Nat := 17364456273855836410
def w13 : Nat := 17316604797659443280
def w14 : Nat := 9857404096456984780
def w15 : Nat := 17721934948970067440
def w16 : Nat := 11596945995831746800
def w17 : Nat := 18062524867779689130
def w18 : Nat := 768438411859724970
def w19 : Nat := 922126094231669964
def w20 : Nat := 12295014589755599520
def w21 : Nat := 6147507294877799760
def w22 : Nat := 14754017507706719424
def w23 : Nat := 11574427654092267680
def w24 : Nat := 12249977906276641280
def w25 : Nat := 18422818335611355050
def w26 : Nat := 47851476196393130
def w27 : Nat := 6124988953138320640
def w28 : Nat := 17294086455919964160
def w29 : Nat := 18442521884633399280
def w30 : Nat := 67555025218437360
def w31 : Nat := 1080880403494997760
def w32 : Nat := 17940362863843014904
def w33 : Nat := 14178673876263027908
def w34 : Nat := 9838263505978427528
def w35 : Nat := 4919131752989213764
def w36 : Nat := 2459565876494606882
def w37 : Nat := 18384537154654240546
def w38 : Nat := 18446462603027742720
def w39 : Nat := 18229723555195321596
def w40 : Nat := 868082074056920076
def w41 : Nat := 17216961135462248174
def w42 : Nat := 17215835218375274218
def w43 : Nat := 1012762419733073422
def w44 : Nat := 17651002172490708212
def w45 : Nat := 1083695196212432650
def w46 : Nat := 12153149036796881064
def w47 : Nat := 6076574518398440532
def w48 : Nat := 3688504376926679856
def w49 : Nat := 6148633211964773716
def w50 : Nat := 1084258154755919628
def w51 : Nat := 5788339744133107796
def w52 : Nat := 17365019232399323388
def w53 : Nat := 57421771435671756
def w54 : Nat := 3377751260921868
def w55 : Nat := 18374403900871474942
def w56 : Nat := 18441958926089912302
def w57 : Nat := 66992066674950382
def w58 : Nat := 18394107449893519172
def w59 : Nat := 3617008641903833650
def w60 : Nat := 18445336677350834170
def w61 : Nat := 70369817935872250
def w62 : Nat := 18432388630850633676
def w63 : Nat := 3684563667122271010
def w64 : Nat := 18445899635894321148
def w65 : Nat := 70932776479359228
def w66 : Nat := 12587190073825341102
def w67 : Nat := 18378344610675883788
def w68 : Nat := 6144129543616877892
def w69 : Nat := 12316969972951591662
def w70 : Nat := 17506321826814554866
def w71 : Nat := 18413248040372076424
def w72 : Nat := 14973571339666640844
def w73 : Nat := 18446614919747963528
def w74 : Nat := 9982380893111093896
def w75 : Nat := 17289019829028581358
def w76 : Nat := 18446473641093696010
def w77 : Nat := 18446478056320077326
def w78 : Nat := 17149969068787297792
def w79 : Nat := 16208139425533583598
def w80 : Nat := 18446479095702163200
def w81 : Nat := 6510615555426900570
def w82 : Nat := 3674993371882992384
def w83 : Nat := 18446689987186380494
def w84 : Nat := 18446614928337898122
def w85 : Nat := 17072843748329581806
def w86 : Nat := 2315448489361940514
def w87 : Nat := 4991190446555546948
def w88 : Nat := 16204198715729174752
def w89 : Nat := 6845575888801652480
def w90 : Nat := 14902075604643794638
def w91 : Nat := 17207390840222969548
def w92 : Nat := 15982393049595305420
def w93 : Nat := 13455272147882261178
def w94 : Nat := 9982943851654580874
def w95 : Nat := 13522827173100698538
def w96 : Nat := 9847833801217706154
def w97 : Nat := 12658122850304700330
def w98 : Nat := 11577242446809702570
def w99 : Nat := 18446481294725419264
def w100 : Nat := 16126510436727971788
def w101 : Nat := 18446496687888211712
def w102 : Nat := 14757451334060670924
def w103 : Nat := 17361588498421825728
def w104 : Nat := 12297917687000660730
def w105 : Nat := 18446556061516125440
def w106 : Nat := 14757432788391882478
def w107 : Nat := 18446518678120772352
def w108 : Nat := 17361464872083148880
def w109 : Nat := 14757448241684217084
def w110 : Nat := 14973624116224786380
def w111 : Nat := 18446531872260308736
def w112 : Nat := 1224997790627664128
def w113 : Nat := 2233819500556328704
def w114 : Nat := 280375465148160
def w115 : Nat := 17361623820232876256
def w116 : Nat := 17216979827159924718
def w117 : Nat := 17361447211177623616
def w118 : Nat := 4919337361663655748
def w119 : Nat := 12943542831852598176
def w120 : Nat := 13889313184910721216
def w121 : Nat := 18446687779573189836
def w122 : Nat := 225176545447116
def w123 : Nat := 18446706471270866380
def w124 : Nat := 243868243123660
def w125 : Nat := 3689311212303225088
def w126 : Nat := 264913582878960
def w127 : Nat := 15402545749803718080
def w128 : Nat := 6148895926524396612
def w129 : Nat := 6125139362893061580
def w130 : Nat := 16204163393918124224
def w131 : Nat := 13522676909374845696
def w132 : Nat := 12297641735351828480
def w133 : Nat := 18446668941846625194
def w134 : Nat := 18446650250148948650
def w135 : Nat := 3674955988487639296
def w136 : Nat := 3675143635608845226
def w137 : Nat := 187647121205930
def w138 : Nat := 15987159432502824140
def w139 : Nat := 2450014272953004800
def w140 : Nat := 11574515958619894000
def w141 : Nat := 8598835140628919040
def w142 : Nat := 6148820867675914240
def w143 : Nat := 17361376567555522560
def w144 : Nat := 13889382454143287232
def w145 : Nat := 206338818882474
def w146 : Nat := 6148839559373590784
def w147 : Nat := 3689292520605548544
def w148 : Nat := 17577605424812667648
def w149 : Nat := 56075093029632
def w150 : Nat := 1080933180053143296
def w151 : Nat := 1085099281151364108
def w152 : Nat := 11574498297714368736
def w153 : Nat := 2459584568192283426
def w154 : Nat := 4919150444686890308
def w155 : Nat := 8102099357864587376
def w156 : Nat := 18446612720724707464
def w157 : Nat := 8608349214746279936
def w158 : Nat := 1157442765409226768
def w159 : Nat := 18446725308997431022
def w160 : Nat := 262705969688302
def w161 : Nat := 15046755950319947984
def w162 : Nat := 12731870419501494448
def w163 : Nat := 18446537661876225092
def w164 : Nat := 17072280789786094828
def w165 : Nat := 18446550907555369040
def w166 : Nat := 88304527626320
def w167 : Nat := 17216923606038006988
def w168 : Nat := 5787390436101386480
def w169 : Nat := 14757245141270676548
def w170 : Nat := 9838338564826909900
def w171 : Nat := 16927600444109941482
def w172 : Nat := 18446674533894045888
def w173 : Nat := 18446515585744318512
def w174 : Nat := 52982716575792
def w175 : Nat := 3472540227093983472
def w176 : Nat := 12297904441321516782
def w177 : Nat := 17361429550272098352
def w178 : Nat := 13889366167627297008
def w179 : Nat := 18229670572478745804
def w180 : Nat := 12297922840961417130
def w181 : Nat := 14757170082422194176
def w182 : Nat := 13416428008381659696
def w183 : Nat := 12250066897999035120
def w184 : Nat := 18446497924838793248
def w185 : Nat := 2314885530818453536
def w186 : Nat := 14757430580778691820
def w187 : Nat := 14916149568230969088
def w188 : Nat := 2353729670319055018
def w189 : Nat := 48027398056878250
def w190 : Nat := 18446639212082995360
def w191 : Nat := 176609055252640
def w192 : Nat := 18446727516610621680
def w193 : Nat := 18446649520004508160
def w194 : Nat := 12297818344407081120
def w195 : Nat := 12297652773417781770
def w196 : Nat := 18374702976624234240
def w197 : Nat := 13889359544787725034
def w198 : Nat := 11574532107696930720
def w199 : Nat := 12250071364765024000
def w200 : Nat := 13889359364399098560
def w201 : Nat := 4557384438727513344
def w202 : Nat := 14974263155818972416
def w203 : Nat := 13889348506721771744
def w204 : Nat := 17361652519204354810
def w205 : Nat := 3472469583471882416
def w206 : Nat := 17361652476254681840
def w207 : Nat := 17361475910149102170
def w208 : Nat := 17269879238550024106
def w209 : Nat := 9983019717956915082
def w210 : Nat := 18446567056632405760
def w211 : Nat := 11600991167830753280
def w212 : Nat := 275951648832250
def w213 : Nat := 6872222596056680970
def w214 : Nat := 17723248521768181920
def w215 : Nat := 18419899089289257120
def w216 : Nat := 5787401474167339770
def w217 : Nat := 18084855562397962320
def w218 : Nat := 18446655017562648320
def w219 : Nat := 18397292786619535440
def w220 : Nat := 5787406241581039440
def w221 : Nat := 186916976765440
def w222 : Nat := 18082139425079339520
def w223 : Nat := 14757244849212900352
def w224 : Nat := 17721757996317431040
def w225 : Nat := 6125165905790957040
def w226 : Nat := 6149008514797120170
def w227 : Nat := 12657946198299774720
def w228 : Nat := 18374873400926579200
def w229 : Nat := 17365775344212091050
def w230 : Nat := 723578337436019370
def w231 : Nat := 1085273682593426090
def w232 : Nat := 1085097073538173450
def w233 : Nat := 1080968364425240320
def w234 : Nat := 12297642465496268970
def w235 : Nat := 11038065953290
def w236 : Nat := 18374779942438196480
def w237 : Nat := 18374790937554476800
def w238 : Nat := 17361465559277916400
def w239 : Nat := 3472480621537835706
def w240 : Nat := 1081057055499923370
def w241 : Nat := 176652004925610
def w242 : Nat := 6148909172203540560
def w243 : Nat := 18082233914359873520
def w244 : Nat := 5832162549594849520
def w245 : Nat := 6869413300897386240
def w246 : Nat := 17361377598347673840
def w247 : Nat := 2497809674056368298
def w248 : Nat := 193144679346090
def w249 : Nat := 18446639255032668330
def w250 : Nat := 12297652730468108800
def w251 : Nat := 18446655747707088810
def w252 : Nat := 6148826365234054400
def w253 : Nat := 11577066524949217450
def w254 : Nat := 1081144286285725440
def w255 : Nat := 12658210811234942890
def w256 : Nat := 11574515615022510240
def w257 : Nat := 15924971278159633664
def w258 : Nat := 18374686483949813760
def w259 : Nat := 17723071912712929280
def w260 : Nat := 12610271374108307200
def w261 : Nat := 5832250510525092080
def w262 : Nat := 6196671613727866880
def w263 : Nat := 93458488382720
def w264 : Nat := 12321567108377804800
def w265 : Nat := 6125175870115086080
def w266 : Nat := 17361553176610775200
def w267 : Nat := 17723336826295808240
def w268 : Nat := 13527593556008217258
def w269 : Nat := 9838301035402668714
def w270 : Nat := 14700029562624999168
def w271 : Nat := 17365598692207165440
def w272 : Nat := 18084954904991541930
def w273 : Nat := 3689345503322124336
def w274 : Nat := 12659524727630441130
def w275 : Nat := 11574438692158220970
def w276 : Nat := 14974412466062085324
def w277 : Nat := 18422724877122972330
def w278 : Nat := 48038393173158570
def w279 : Nat := 1085086035472220160
def w280 : Nat := 15987160532014452172
def w281 : Nat := 2531642162246988578
def w282 : Nat := 18446724286795214336
def w283 : Nat := 17216699451694776558
def w284 : Nat := 18446464810640933378
def w285 : Nat := 18446499986423095808
def w286 : Nat := 18446705595097537792
def w287 : Nat := 37529424241186
def w288 : Nat := 2459528493099253794
def w289 : Nat := 55190329766450
def w290 : Nat := 14757450449297407742
def w291 : Nat := 227384158637774
def w292 : Nat := 3689294728218739202
def w293 : Nat := 18446725162968542924
def w294 : Nat := 262559940800204
def w295 : Nat := 3689329904000901632
def w296 : Nat := 14757432642362994380
def w297 : Nat := 13489312229022214656
def w298 : Nat := 8589302374813881600
def w299 : Nat := 14771675569963632810
def w300 : Nat := 3689330050029789730
def w301 : Nat := 18432369939152957132
def w302 : Nat := 18432351247455280588
def w303 : Nat := 150263725852842
def w304 : Nat := 18446612866753595562
def w305 : Nat := 12297679118747181568
def w306 : Nat := 12297791999077681322
def w307 : Nat := 18446691078108073932
def w308 : Nat := 228475080331212
def w309 : Nat := 3689295819140432640
def w310 : Nat := 2459583537400132146
def w311 : Nat := 17216923752066895086
def w312 : Nat := 9838300889373780616
def w313 : Nat := 144680345676153346
def w314 : Nat := 2449995581255328256
def w315 : Nat := 18446500132451983906
def w316 : Nat := 15996729581713214668
def w317 : Nat := 17361640450346250240
def w318 : Nat := 18446744069414584320
def w319 : Nat := 14830297277952675020
def w320 : Nat := 11529390971971236080
def w321 : Nat := 14757395259809660668
def w322 : Nat := 18082228416801733360
def w323 : Nat := 18446742978492890880
def w324 : Nat := 5030239309967327232
def w325 : Nat := 12614488001201809920
def w326 : Nat := 17280292859208003276
def w327 : Nat := 6196766165990113280
def w328 : Nat := 4210096880
def w329 : Nat := 12249977907634567920
def w330 : Nat := 18082227386009582080
def w331 : Nat := 18446744073692839680
def w332 : Nat := 13489331139746249264
def w333 : Nat := 3689348813882916864
def w334 : Nat := 12249977907702464252
def w335 : Nat := 18446726485818470400
def w336 : Nat := 18446744073441177600
def w337 : Nat := 18446744073456906480
def w338 : Nat := 18446744069414649600
def w339 : Nat := 13416428009552853552
def w340 : Nat := 13416428005257951792
def w341 : Nat := 14757395259826621644
def w342 : Nat := 17207390840494554876
def w343 : Nat := 720586935679060720
def w344 : Nat := 14757395259776105724
def w345 : Nat := 1085102596360827120
def w346 : Nat := 12249977907618839040
def w347 : Nat := 18373823143983509196
def w348 : Nat := 6196766167348039920
def w349 : Nat := 3689348814691381296
def w350 : Nat := 1239353233469607984
def w351 : Nat := 12249977907719416320
def w352 : Nat := 17207390840511524556
def w353 : Nat := 3616445683360346672
def w354 : Nat := 18082228412591636480
def w355 : Nat := 14465837915181218544
def w356 : Nat := 18081952508102574080
def w357 : Nat := 14757395255599563788
def w358 : Nat := 15728880
def w359 : Nat := 18082228412591700720
def w360 : Nat := 17361641480329937088
def w361 : Nat := 18446744072266754560
def w362 : Nat := 17063273453361888508
def w363 : Nat := 4042322160
def w364 : Nat := 4244438268
def w365 : Nat := 18446739679958006784
def w366 : Nat := 14974187289516638208
def w367 : Nat := 18446744070223048752
def w368 : Nat := 4278255360
def w369 : Nat := 13416223293060415488
def w370 : Nat := 18446744072538339888
def w371 : Nat := 3123755568
def w372 : Nat := 4294901760
def w373 : Nat := 9944099712153979392
def w374 : Nat := 2449995581526913584
def w375 : Nat := 12249790990657781760
def w376 : Nat := 6196671612369960960
def w377 : Nat := 1085102592318504960
def w378 : Nat := 4957412934217913596
def w379 : Nat := 14699973488337288192
def w380 : Nat := 14757170083230646272
def w381 : Nat := 3689292519797096448
def w382 : Nat := 4294914096
def w383 : Nat := 18446744069414596656
def w384 : Nat := 8430867147260982528
def w385 : Nat := 18446744073709486080
def w386 : Nat := 14974415777481818112
def w387 : Nat := 4294963440
def w388 : Nat := 18446744069414646000
def w389 : Nat := 9991951188350372522
def w390 : Nat := 17578661999602102512
def w391 : Nat := 3689348817925239024
def w392 : Nat := 17578450893369508080
def w393 : Nat := 17294086452145032960
def w394 : Nat := 12297829379778152970
def w395 : Nat := 12297829383820475130
def w396 : Nat := 18373840942327987964
def w397 : Nat := 1166450102105018416
def w398 : Nat := 18446744072850558156
def w399 : Nat := 15923845361072659708
def w400 : Nat := 17726157137961349360
def w401 : Nat := 6123863036051346684
def w402 : Nat := 18158790778715962368
def w403 : Nat := 13889313185719185648
def w404 : Nat := 17361641477096079360
def w405 : Nat := 278159262022908
def w406 : Nat := 3689348814741897216
def w407 : Nat := 808464432
def w408 : Nat := 18216212550151634124
def w409 : Nat := 18446515379585888256
def w410 : Nat := 3458817291183992832
def w411 : Nat := 3472555895134682928
def w412 : Nat := 14771750701624246512
def w413 : Nat := 3674993375119995888
def w414 : Nat := 17361641477096091696
def w415 : Nat := 17524617979424206848
def w416 : Nat := 4554053136729247488
def w417 : Nat := 14757382014147490032
def w418 : Nat := 3689560744749232368
def w419 : Nat := 3486306252
def w420 : Nat := 14757395259826633980
def w421 : Nat := 3689348813882929200
def w422 : Nat := 14699973487582301952
def w423 : Nat := 14757395255733783564
def w424 : Nat := 3674993371077673728
def w425 : Nat := 13889365961468866752
def w426 : Nat := 3472331594762564400
def w427 : Nat := 18229670778637176060
def w428 : Nat := 13889313184910733552
def w429 : Nat := 18229723555195309260
def w430 : Nat := 14974415777481870540
def w431 : Nat := 18446744073659022588
def w432 : Nat := 17577817561837401072
def w433 : Nat := 13902824189954408688
def w434 : Nat := 4294954188
def w435 : Nat := 18446727516610560000
def w436 : Nat := 18374966855136706560
def w437 : Nat := 17361657973812822000
def w438 : Nat := 18442521884381737200
def w439 : Nat := 67555029245030640
def w440 : Nat := 17361641481138339840
def w441 : Nat := 1085102592571146240
def w442 : Nat := 17361658038237327600
def w443 : Nat := 17361376567555584240
def w444 : Nat := 281470681743360

def s0_T : Nat := 15336116641672254676
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,4,7],[0,3,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,128]
def s0_QM : List Nat := [1,8,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 15366516403020551488
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[6,10,12,15],[2,4,7,11,13])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [64,1024,4096,32768]
def s1_QM : List Nat := [4,16,128,2048,8192]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 4 5 32 33825 1048575 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [736]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 8536140394893047414
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16,32,64]
def s2_QM : List Nat := [1,8,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w1,w5],[w6,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8579488202741544720
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(17361641481138401520,4,[3,0,1],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[4,8,9,10,13,14],[0,5,6,11,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [16,256,512,1024,8192,16384]
def s3_QM : List Nat := [1,32,64,2048,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 31 6 5 32 34636833 1073741823 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [992]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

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
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 4 2 4 85 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 9169468756315897664
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[6,10,12],[2,3,4,7,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [64,1024,4096]
def s5_QM : List Nat := [4,8,16,128,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 17816511984275879744
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[6,8,9,10,12,13,14,15],[1,2,4,7,11])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [64,256,512,1024,4096,8192,16384,32768]
def s6_QM : List Nat := [2,4,16,128,2048]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 8 5 32 35468117025 1099511627775 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,1,2,4,5,6,7,8,9,10,11,12,13,14,15]]
def s6_d_3 : List (List Nat) := [[w7,w0,w2,w3],[w0,w8,w2,w3],[w9,w10,w1,w3],[w0,w11,w2,w3],[w0,w1,w12,w3],[w0,w1,w13,w3],[w14,w0,w2,w3],[w0,w1,w15,w3],[w16,w0,w1,w3],[w1,w2,w17,w3],[w18,w1,w2,w3],[w19,w0,w2,w3],[w20,w1,w2,w3],[w21,w1,w2,w3],[w0,w22,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 15 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w23,w0,w1,w2,w3],[w0,w1,w2,w5,w3],[w9,w0,w1,w2,w3],[w10,w0,w1,w2,w3],[w24,w0,w1,w2,w3],[w0,w1,w2,w3,w25],[w26,w0,w1,w2,w3],[w27,w0,w1,w2,w3],[w0,w1,w28,w2,w3],[w0,w1,w2,w3,w29],[w30,w0,w1,w2,w3],[w31,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 15) (nx := s6_x_3) (decHints s6_P 22 [13445620267683480352,323115227904]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 12 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 12) (nx := s6_x_4) (decHints s6_P 16 [12213208543785067488,6923]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 3761688987579986996
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16,32]
def s7_QM : List Nat := [1,2,8,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w1,w32],[w33,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w34,w1,w2],[w35,w1,w2],[w1,w2,w5],[w9,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [12816]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 16092169965575266130
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(71777214294589695,4,[1,0,2],false),(12297829382473034410,3,[3,1,2],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(2,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,4,6,8,9,11,12,15],[0,2,3,5,7,13])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,16,64,256,512,2048,4096,32768]
def s8_QM : List Nat := [1,4,8,32,128,8192]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 63 8 6 64 4467856773185 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,5,4,1,6]]
def s8_d_3 : List (List Nat) := [[w36,w0,w2,w37],[w36,w23,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w36,w0,w2,w3],[w23,w0,w1,w2,w3],[w9,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 9 [14245123072]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 16 [6773731741790126560,482]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 17723728329744798978
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,8,10,12,16,17,18,21,23,29],[0,2,3,4,5,9,13,19,25])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,256,1024,4096,65536,131072,262144,2097152,8388608,536870912]
def s9_QM : List Nat := [1,4,8,16,32,512,8192,524288,33554432]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_6 : List (List Nat) := [[w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [126944]) s9_cfg (LevelN_nil true s9_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 6221254864074593878
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16]
def s10_QM : List Nat := [1,8,32]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 3 3 8 73 511 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,1,2,5]]
def s10_d_1 : List (List Nat) := [[w0,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w1,w39],[w0,w39],[w40,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 3 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 3) (nx := s10_x_2) (decHints s10_P 5 [274960]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 1446803456761533460
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,16]
def s11_QM : List Nat := [1,8,32,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 2 4 16 17 255 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w41,w5],[w35,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w0,w1,w5],[w35,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [12306]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1374744763195200276
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,2)]),(2,[(1,0,1)]),(2,[]),(1,[]),(0,[(3,0,1)]),(2,[(1,0,2)]),(1,[(3,1,2)]),(3,[]),(2,[(3,0,2)]),(2,[(3,0,1)]),(0,[(1,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,4,8,9,12],[0,1,3,5,6,7,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,16,256,512,4096]
def s12_QM : List Nat := [1,2,8,32,64,128,1024,2048,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 12 12 1023 5 10 1024 1100586419201 1125899906842623 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,3,4,8,1,12,5,6,18,13,14,16,15,17,20,21],[24,26,30,19,22,27,2,7,25,29,42,23,9,28,32,34],[40,41,47,51,10,31,11,33,35,36,37,38,39,43,44,45],[46,48,49,50,52,53,54,55,56,57,58,59]]
def s12_d_2 : List (List Nat) := [[w42,w39,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w41,w5,w39,w3],[w31,w1,w41,w5],[w0,w41,w39,w29],[w43,w0,w1,w29],[w0,w1,w44,w29],[w35,w0,w39,w29],[w45,w0,w1,w29],[w46,w1,w39,w29],[w47,w1,w39,w29],[w0,w22,w39,w29],[w48,w0,w39,w29],[w49,w1,w2,w3],[w50,w0,w1,w29],[w51,w1,w2,w3],[w0,w1,w52,w29],[w53,w48,w0,w2],[w1,w42,w2,w29],[w49,w1,w2,w29],[w54,w48,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 1) (nx := s12_x_2) (decHints s12_P 6 [5526592]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 19 = s12_d_3.length := rfl
def s12_d_4_0 : List (List Nat) := [[w1,w41,w2,w5,w3],[w1,w41,w2,w3,w25],[w0,w41,w2,w39,w3],[w40,w0,w41,w2,w3],[w0,w1,w2,w55,w3],[w43,w0,w1,w2,w3],[w0,w1,w2,w3,w56],[w57,w0,w1,w2,w3],[w0,w1,w41,w2,w29],[w31,w0,w1,w41,w2],[w0,w1,w2,w44,w3],[w0,w1,w2,w3,w58],[w35,w0,w2,w39,w3],[w35,w0,w1,w2,w29],[w31,w35,w0,w1,w2],[w0,w1,w5,w39,w3],[w59,w0,w1,w2,w3],[w31,w0,w1,w5],[w0,w1,w2,w3,w60],[w61,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 19) (nx := s12_x_3) (decHints s12_P 37 [739183431545239813,12970563406045866267,10978398417921378]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := [[w0,w1,w2,w25,w62],[w63,w0,w1,w2,w3],[w0,w1,w2,w25,w29],[w45,w0,w1,w2,w3],[w46,w1,w2,w39,w3],[w47,w0,w1,w2,w3],[w47,w1,w2,w39,w3],[w47,w1,w2,w3],[w0,w1,w39,w3,w29],[w0,w1,w39,w29],[w0,w1,w2,w3,w64],[w65,w0,w1,w2,w3],[w0,w66,w1,w2,w3],[w0,w1,w2,w3,w67],[w68,w0,w1,w2,w3],[w0,w1,w2,w62,w29],[w50,w0,w1,w2,w3],[w0,w69,w1,w2,w3],[w0,w1,w2,w52,w3],[w53,w0,w1,w2,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 19) (nx := s12_x_3) (decHints s12_P 45 [7366526379792433218,16682388536561972,2715676832032725835,11751142747099]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_2 : List (List Nat) := [[w21,w0,w1,w2,w3],[w48,w0,w1,w2,w3],[w0,w1,w2,w29,w60],[w21,w0,w1,w2,w29],[w0,w22,w1,w2,w29],[w0,w1,w2,w29,w64],[w54,w0,w1,w2,w29],[w48,w0,w1,w2,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_2 : LevelN true s12_T 4 s12_d_4_2 := levelStep_fast (nl := 19) (nx := s12_x_3) (decHints s12_P 26 [13962286425340648449,555831434700063042,506289]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := (s12_d_4_0 ++ (s12_d_4_1 ++ s12_d_4_2))
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append s12_l_4_0 (LevelN_append s12_l_4_1 s12_l_4_2))
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 48 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w1,w41,w2,w3],[w35,w0,w1,w2,w3],[w0,w1,w2,w5,w3],[w0,w1,w2,w3,w25],[w0,w1,w2,w39,w3],[w40,w0,w1,w2,w3],[w0,w1,w2,w3,w62],[w53,w0,w1,w2,w3],[w0,w1,w2,w3,w29],[w0,w1,w2,w29],[w31,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 48) (nx := s12_x_4) (decHints s12_P 246 [12806586050494476834,4258355827259935675,1372489826395366219,7771977326348345906,3184241795036880421,2961899271922647074,14088125779550546882,13094817194950268108,130850413698007562,18090967149550100528,3805826459230871853,15168708218348122545,7858693490854670613,1370093747390894641,12831964887094399281,18100402841857072423,4878524365355748051,13838669664294658267,1152939087898673158,12684032884981371022,19982]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 11 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 11) (nx := s12_x_5) (decHints s12_P 26 [792952057826021970,12755517613530419243,9]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 1537154647974023682
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,7,[1,0,2,4],false) := mkSlice (w := 8) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,7,[1,0,2,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,9,12,16,18,20,22,26,28],[0,2,3,4,5,8,13,14,17,19,25,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,512,4096,65536,262144,1048576,4194304,67108864,268435456]
def s13_QM : List Nat := [1,4,8,16,32,256,8192,16384,131072,524288,33554432,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 4095 9 12 4096 (ofL [281543712968705,68736258049]) (ofL [1152921504606846975,281474976710655]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_7 : List (List Nat) := [[w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [110560]) s13_cfg (LevelN_nil true s13_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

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
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 3 5 32 1057 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w0,w70],[w46,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w34,w0,w2],[w36,w0,w2],[w0,w2,w39],[w40,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [16]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 4 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 4) (nx := s14_x_2) (decHints s14_P 4 [12816]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 6152573921769182562
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,4,[1,0,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[1,2,0],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,6,8,10,12],[0,2,3,4,7,9,11])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,64,256,1024,4096]
def s15_QM : List Nat := [1,4,8,16,128,512,2048]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 6 6 127 5 7 128 270549121 34359738367 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,3,2,6,0,4,5,7,8,9]]
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w71]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [4]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w34,w0,w1,w2,w3],[w0,w1,w41,w2,w3],[w36,w0,w1,w2,w3],[w35,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 12 [2619932480288]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 19 [2162292837555673203,35521505]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 8464257142150862086
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (17294086455919964160,4,[4,0,1],true) := mkSlice (w := 12) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (93823560602965,3,[2,1,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (1095216660735,4,[2,0,1],false) := mkSlice (w := 0) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (2459565876494606882,3,[4,2,3],true) := mkSlice (w := 1) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (281470681808895,7,[2,0,1,3],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (18374966859414961920,6,[4,2,1,0],true) := mkSlice (w := 8) s16_B s6_B s6_L (by decide +kernel)
def s16_Z : List SliceD := [(217020518514230019,4,[0,3,4],false),(17294086455919964160,4,[4,0,1],true),(93823560602965,3,[2,1,3],false),(4222189076152335,4,[0,1,4],false),(3689348814741910323,6,[0,2,3,4],false),(1095216660735,4,[2,0,1],false),(2459565876494606882,3,[4,2,3],true),(281470681808895,7,[2,0,1,3],false),(18374966859414961920,6,[4,2,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(0,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(2,1,2),(1,1,2)]),(7,[(1,1,2)]),(4,[(2,0,2)]),(4,[(0,0,2)]),(8,[]),(8,[(1,2,3),(0,4,1)]),(7,[(1,1,2),(0,4,0)]),(7,[(1,1,2),(2,4,0)]),(4,[(2,0,1)]),(7,[(2,0,2),(1,0,1)]),(7,[]),(7,[(1,0,1),(2,4,2)]),(7,[(3,2,3)]),(7,[(3,2,3),(1,0,1)]),(7,[(3,0,1),(1,4,2)]),(7,[(3,2,3),(3,0,1)]),(8,[(1,2,3)]),(7,[(2,0,2),(1,4,1)]),(7,[(2,0,2),(1,2,3)]),(4,[(3,1,2),(1,4,3)]),(7,[(2,1,2)]),(8,[(3,2,3)]),(7,[(0,0,1)]),(7,[(1,0,1)]),(7,[(3,0,1)]),(7,[(2,0,1)]),(7,[(1,0,2)]),(7,[(2,0,2)]),(7,[(1,2,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,8,10,12,16,17,21,22,24,26,29,30],[0,3,4,5,6,7,9,11,13,14,19,23,25,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,256,1024,4096,65536,131072,2097152,4194304,16777216,67108864,536870912,1073741824]
def s16_QM : List Nat := [1,8,16,32,64,128,512,2048,8192,16384,524288,8388608,33554432,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 37 37 16383 13 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,3]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[3,1,5,4,12,7,6,18,2,20,9,0,37,8,10,15],[24,26,38,28,46,23,47,11,14,39,40,41,43,44,45,49],[50,34,35,36,16,42,21,48,51,52,31,32,33,19,22,25],[53,54,27,30,55,56,61,13,17,29,57,58,59,60,62,63],[64,65,66,67,68,69,70]]
def s16_d_4 : List (List Nat) := [[w0,w72,w2,w3,w73],[w74,w75,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 2 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w1,w41,w2,w3,w76],[w0,w1,w41,w2,w3,w77],[w43,w0,w1,w41,w3,w77],[w43,w0,w1,w78,w3,w38],[w0,w72,w41,w2,w3,w38],[w0,w1,w79,w2,w3,w38],[w0,w1,w41,w2,w3,w80],[w36,w0,w72,w2,w3,w38],[w36,w0,w1,w2,w3,w80],[w81,w0,w1,w3,w38],[w82,w0,w1,w2,w76],[w0,w1,w2,w3,w76,w83],[w0,w1,w2,w3,w84],[w0,w1,w85,w2,w3,w38],[w74,w0,w72,w2,w3,w38],[w0,w72,w75,w2,w3,w38],[w86,w0,w72,w2,w3,w38],[w87,w0,w72,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 2) (nx := s16_x_4) (decHints s16_P 44 [9869319635775755,795748111824916755,1227151416249811200,196624]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 18 = s16_d_5.length := rfl
def s16_d_6_0 : List (List Nat) := [[w36,w0,w41,w2,w3,w38],[w9,w0,w1,w41,w2,w3,w38],[w24,w0,w1,w41,w2,w3,w38],[w0,w1,w88,w41,w3,w38],[w0,w1,w88,w3,w38],[w43,w0,w1,w41,w2,w3,w38],[w43,w0,w1,w41,w3,w38],[w43,w0,w1,w3,w38],[w0,w1,w78,w41,w2,w3,w38],[w31,w0,w1,w41,w2,w3,w38],[w31,w36,w0,w1,w2,w3,w38],[w89,w0,w1,w2,w38],[w23,w0,w1,w5,w3,w38],[w6,w0,w1,w5,w3,w38],[w59,w0,w1,w2,w3,w38],[w82,w0,w1,w2,w5,w38],[w0,w1,w90,w2,w3,w38],[w0,w1,w2,w3,w76],[w9,w10,w0,w1,w3,w38],[w9,w82,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 18) (nx := s16_x_5) (decHints s16_P 324 [12754371922726573282,23046107370175667,6752544270633140560,8061546368639841760,13741010300221529648,13047485703078826068,9083779140122135380,1226469300661978448,12916852918592773136,1198461907495863135,1387869281735233844,136900200886043441,6776141727932483198,1162492324098363521,2306407196165738497,77089333669467201,3314931011493626576,146368895275500034,1161928777647849490,12688677809242247696,1923239926032990640,12731139635569998702,3530830904221048329,13522921002639687729,5031433945061649]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w0,w1,w91,w2,w3,w38],[w0,w1,w92,w2,w3,w38],[w0,w93,w1,w2,w3,w38],[w94,w0,w1,w2,w3,w38],[w6,w0,w2,w62,w38],[w0,w95,w1,w2,w3,w38],[w96,w0,w1,w2,w3,w38],[w82,w0,w95,w1,w2,w38],[w82,w96,w0,w1,w2,w38],[w0,w97,w1,w2,w3,w38],[w98,w0,w1,w2,w3,w38],[w0,w1,w72,w2,w3,w38],[w0,w72,w2,w3,w38],[w0,w1,w2,w3,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 18) (nx := s16_x_5) (decHints s16_P 412 [3690053258619013323,7436324955031146598,5972709074869237366,3684548333516710707,165880243552482663,526172613448303136,4914025329164550686,22518511524677747,16150509561351014451,2191878697715490834,5994819969139872480,2463487697602433845,2612701540981875796,13215375652360945936,3827556328989340595,76601060979782965,3703000351651370585,12950494972427256867,306249448211758611,4900626413091124823,3594284162375500032,9619737234166190865,6931321375554601749,7381402134314762848,492544709589209095,1225278296320512017,1225260642372812801,1716928946910716208,711883628498511454]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := (s16_d_6_0 ++ s16_d_6_1)
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append s16_l_6_0 s16_l_6_1)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 34 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w0,w1,w41,w2,w3,w38],[w36,w0,w1,w2,w3,w38],[w23,w0,w1,w2,w3,w38],[w0,w1,w2,w5,w3,w38],[w9,w0,w1,w2,w3,w38],[w10,w0,w1,w2,w3,w38],[w24,w0,w1,w2,w3,w38],[w27,w0,w1,w2,w3,w38],[w0,w1,w2,w39,w3,w38],[w6,w0,w1,w2,w3,w38],[w0,w1,w2,w62,w38],[w82,w0,w1,w2,w3,w38],[w82,w0,w1,w2,w38],[w0,w1,w28,w2,w3,w38],[w31,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 34) (nx := s16_x_6) (decHints s16_P 816 [6823089019767861730,12735653845269849435,13835833334125890575,6533130568460879155,13428513674024213255,9223795692464184869,10054485672344192083,6343408182675776117,153838848634596184,13308896320150024429,4963005135368225464,2480982694298628,2198619953296059911,5769976438460534752,13555292681999269893,77130465827381189,13906005971522608146,1449613791234887963,135514791230247188,4702849963751445022,536457689120731409,12817536803716204667,76562295794874506,1225261719036431057,157065240325787856,8070482448200500286,5896651383721547488,15214079012976488416,3761635016416834367,1426390648171476535,3333527055197529137,4836374729388727907,16213841785430156062,16533615159235788849,1393395891414700337,1383419159696827441,89510142611153939,2451051242510487553,1171010532801556000,1080865978327240816,4611719141786583041,2172705378522902592,14395390145337515008,6785747328321070775,2171070831001060320,13631870405666144528,2180024802257806370,162763949818835763,3691042058065157648,16803744071680007719,229191295640559137,3823332072173551873,16326554716050040335,650174342129118209,2189281848834739721,4818902470344310816,280472222381916190,1661565556060324096,1877878934700822289,17731077728133849345,1225185373164003760,229193061880770112,16434480634212140550,1073]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
theorem s16_n_7 : 15 = s16_d_7.length := rfl
def s16_d_8 : List (List Nat) := [[w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 15) (nx := s16_x_7) (decHints s16_P 37 [2066040605177786802,12982103372208745540,15871912633374133291,4670183]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 9 := lowSearch s16_B s16_l_8 (by decide +kernel)

def s17_T : Nat := 6705962170016881936
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[4,8,11,14],[0,3,5,6,9,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [16,256,2048,16384]
def s17_QM : List Nat := [1,8,32,64,512,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 63 4 6 64 266305 16777215 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 15947489619899112784
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[4,6,8,15],[0,2,5,7,9])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [16,64,256,32768]
def s18_QM : List Nat := [1,4,32,128,512]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 4 5 32 33825 1048575 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 8463694183607375108
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18374966859414961920,6,[4,2,1,0],true) := mkSlice (w := 8) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (71777214294589695,5,[0,2,1,4],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (93823560602965,3,[2,1,3],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(18374966859414961920,6,[4,2,1,0],true),(71777214294589695,5,[0,2,1,4],false),(93823560602965,3,[2,1,3],false),(3689348814741910323,4,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,3),(2,4,1)]),(0,[(1,2,3),(0,4,1)]),(0,[]),(1,[]),(0,[(0,1,2),(0,0,1)]),(0,[(3,0,1),(2,1,2)]),(0,[(1,0,2),(2,4,1)]),(0,[(1,0,2),(0,4,1)]),(2,[]),(3,[]),(4,[(3,0,2)]),(4,[]),(0,[(2,1,2)]),(4,[(3,1,2)]),(0,[(1,2,3),(2,4,0)]),(4,[(2,2,3)]),(0,[(0,1,3),(0,1,2)]),(0,[(2,1,2),(2,1,3)]),(0,[(3,0,1)]),(0,[(3,0,3),(1,4,2)]),(0,[(3,0,3),(3,4,1)]),(0,[(2,0,3),(1,4,2)]),(0,[(2,0,3),(3,4,1)]),(0,[(0,0,1)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(2,0,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,8,10,12,16,18,20,21,22,24,29,30],[0,3,4,5,6,9,13,14,15,17,19,23,25,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,256,1024,4096,65536,262144,1048576,2097152,4194304,16777216,536870912,1073741824]
def s19_QM : List Nat := [1,8,16,32,64,512,8192,16384,32768,131072,524288,8388608,33554432,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 37 37 16383 12 14 16384 (ofL [72061992352890881,4503874522055680,17180917824]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[8,3,2,11,9,1,7,12,18,13,37,48,49,41,43,44],[51,38,39,42,47,4,50,10,15,24,34,40,45,53,55,60],[66,74,95,105,106,46,52,56,57,58,59,62,67,68,70,73],[75,76,80,81,83,88,91,96,97,101,23,102,108,5,54,63],[64,69,77,78,82,84,85,87,89,90,92,98,99,100,104,107],[109,110,28,33,0,6,61,65,71,72,19,79,21,86,93,94],[103,26,113,114,115,116,120,121,126,35,130,132,136,14,16,17],[20,22,25,27,29,30,31,32,111,112,117,118,119,122,123,124],[125,127,128,129,131,36,133,134,135,137,138]]
def s19_d_3 : List (List Nat) := [[w0,w92,w88,w38],[w0,w1,w88,w99],[w0,w100,w88,w38],[w0,w1,w88,w101],[w0,w102,w88,w38],[w43,w0,w1,w99],[w0,w92,w103,w38],[w104,w1,w2,w105],[w0,w106,w2,w107],[w0,w106,w2,w99],[w0,w1,w108,w107],[w0,w1,w103,w107],[w0,w109,w2,w107],[w0,w102,w103,w38],[w0,w110,w103,w38],[w0,w1,w103,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 16 = s19_d_3.length := rfl
def s19_d_4_0 : List (List Nat) := [[w0,w92,w41,w2,w38],[w27,w0,w1,w88,w38],[w95,w1,w41,w2,w38],[w82,w0,w1,w88,w38],[w112,w0,w1,w88,w38],[w113,w0,w1,w88,w38],[w114,w0,w1,w88,w38],[w43,w112,w0,w1,w38],[w0,w1,w41,w2,w99],[w0,w1,w115,w3,w38],[w0,w102,w41,w2,w38],[w0,w1,w116,w2,w38],[w36,w95,w1,w2,w38],[w0,w1,w117,w3,w38],[w35,w0,w92,w2,w38],[w118,w0,w1,w2,w38],[w35,w0,w102,w2,w38],[w0,w119,w1,w2,w38],[w82,w0,w4,w2,w38],[w0,w120,w92,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4_0 : LevelN true s19_T 4 s19_d_4_0 := levelStep_fast (nl := 16) (nx := s19_x_3) (decHints s19_P 13 [13054541669088754346,45659832]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_1 : List (List Nat) := [[w6,w0,w92,w2,w38],[w0,w92,w2,w38,w121],[w122,w0,w92,w2,w38],[w0,w1,w2,w38,w123],[w124,w0,w1,w2,w38],[w122,w0,w1,w2,w105],[w125,w0,w1,w2,w38],[w126,w0,w1,w2,w105],[w0,w1,w127,w2,w38],[w27,w93,w1,w2,w38],[w27,w128,w1,w2,w38],[w27,w0,w1,w103,w38],[w129,w0,w1,w2,w38],[w27,w104,w1,w2,w38],[w0,w1,w130,w3,w38],[w0,w131,w1,w2,w38],[w132,w0,w1,w2,w107],[w0,w1,w2,w38,w133],[w0,w1,w103,w3,w134],[w82,w0,w106,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4_1 : LevelN true s19_T 4 s19_d_4_1 := levelStep_fast (nl := 16) (nx := s19_x_3) (decHints s19_P 9 [7964016738636347]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_2 : List (List Nat) := [[w135,w0,w106,w2,w38],[w82,w0,w1,w108,w38],[w136,w0,w1,w2,w38],[w137,w0,w1,w2,w107],[w82,w0,w138,w2,w38],[w139,w0,w138,w2,w38],[w126,w0,w138,w2,w3],[w82,w140,w0,w1,w38],[w140,w0,w1,w3,w121],[w141,w0,w1,w2,w38],[w142,w0,w1,w103,w3],[w0,w120,w143,w3,w121],[w0,w144,w1,w2,w38],[w0,w120,w102,w2,w38],[w126,w6,w0,w3,w121],[w6,w0,w102,w2,w38],[w145,w0,w1,w2,w38],[w146,w0,w1,w2,w38],[w0,w1,w2,w107,w121],[w147,w0,w1,w2,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4_2 : LevelN true s19_T 4 s19_d_4_2 := levelStep_fast (nl := 16) (nx := s19_x_3) (decHints s19_P 9 [12763476984686484396,0]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_3 : List (List Nat) := [[w0,w1,w143,w2,w107],[w126,w0,w1,w2,w107],[w82,w0,w1,w103,w38],[w0,w1,w2,w148,w38],[w82,w0,w109,w2,w38],[w149,w0,w1,w103,w38],[w150,w0,w1,w103,w38],[w114,w0,w1,w103,w38],[w149,w151,w0,w1,w38],[w0,w102,w2,w38,w121],[w152,w0,w1,w3,w38],[w122,w0,w102,w2,w38],[w153,w0,w1,w2,w38],[w154,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4_3 : LevelN true s19_T 4 s19_d_4_3 := levelStep_fast (nl := 16) (nx := s19_x_3) (decHints s19_P 11 [14245090266818743067,12282811]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4 : List (List Nat) := ((s19_d_4_0 ++ s19_d_4_1) ++ (s19_d_4_2 ++ s19_d_4_3))
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := (LevelN_append (LevelN_append s19_l_4_0 s19_l_4_1) (LevelN_append s19_l_4_2 s19_l_4_3))
def s19_x_4 := toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4 : 74 = s19_d_4.length := by decide +kernel
def s19_d_5_0 : List (List Nat) := [[w155,w0,w1,w2,w3,w38],[w155,w0,w1,w3,w38],[w0,w1,w2,w3,w156],[w157,w0,w1,w2,w3],[w27,w0,w1,w41,w2,w38],[w0,w120,w41,w2,w3,w38],[w6,w0,w41,w2,w3,w38],[w82,w0,w1,w41,w2,w38],[w0,w1,w88,w41,w3,w38],[w0,w1,w88,w2,w3,w38],[w0,w1,w88,w3,w38],[w43,w0,w1,w41,w3,w38],[w158,w0,w1,w2,w3,w38],[w112,w0,w1,w41,w2,w38],[w0,w1,w2,w3,w38,w159],[w160,w0,w1,w2,w3,w38],[w114,w0,w1,w41,w2,w38],[w0,w1,w161,w2,w3,w38],[w36,w82,w0,w1,w2,w38],[w0,w162,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5_0 : LevelN true s19_T 5 s19_d_5_0 := levelStep_fast (nl := 74) (nx := s19_x_4) (decHints s19_P 66 [11837676729269502432,1331784604621433618,5820176089665059084,3061133525799646603,4544696226696342300,7620557169277362]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_1 : List (List Nat) := [[w0,w1,w2,w3,w38,w163],[w35,w27,w0,w1,w2,w38],[w6,w35,w0,w2,w3,w38],[w114,w35,w0,w1,w2,w38],[w0,w1,w164,w2,w3,w38],[w23,w0,w120,w1,w3,w38],[w82,w23,w0,w1,w2,w38],[w0,w1,w4,w2,w3,w38],[w0,w1,w2,w3,w38,w165],[w166,w0,w1,w2,w3,w38],[w10,w27,w0,w1,w2,w38],[w6,w10,w0,w1,w3,w38],[w82,w10,w0,w1,w2,w38],[w114,w10,w0,w1,w2,w38],[w0,w1,w92,w2,w38],[w0,w1,w2,w38,w105],[w27,w0,w120,w1,w2,w38],[w6,w27,w0,w1,w2,w38],[w27,w0,w1,w2,w38,w121],[w122,w27,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5_1 : LevelN true s19_T 5 s19_d_5_1 := levelStep_fast (nl := 74) (nx := s19_x_4) (decHints s19_P 66 [3178353155999153072,17294879410016440613,15910110422857169987,937346904588352748,13961705392573779788,3250755935934350796,60063879115]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_2 : List (List Nat) := [[w126,w27,w0,w1,w2,w38],[w0,w1,w167,w2,w3,w38],[w168,w0,w1,w2,w3,w38],[w82,w132,w0,w1,w2,w38],[w82,w0,w1,w2,w38,w134],[w0,w1,w2,w3,w134,w121],[w126,w0,w1,w2,w3,w134],[w0,w1,w106,w2,w3,w38],[w0,w106,w2,w3,w38],[w0,w169,w2,w3,w38],[w0,w1,w108,w2,w3,w38],[w0,w1,w108,w3,w38],[w137,w82,w0,w1,w2,w38],[w0,w1,w138,w2,w3,w38],[w0,w138,w2,w3,w38],[w170,w0,w2,w3,w38],[w140,w0,w1,w2,w3,w38],[w140,w0,w1,w3,w38],[w82,w142,w0,w1,w2,w38],[w142,w0,w1,w2,w3,w121]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5_2 : LevelN true s19_T 5 s19_d_5_2 := levelStep_fast (nl := 74) (nx := s19_x_4) (decHints s19_P 73 [2170473599143571517,2800992140846525517,306773025559092737,7858833028971577150,5221662187851668,16160111773810225455,2517512951809663988,869107817824995537]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_3 : List (List Nat) := [[w126,w142,w0,w1,w2,w3],[w0,w1,w171,w2,w3,w38],[w0,w1,w2,w3,w38,w172],[w0,w120,w2,w3,w38,w121],[w0,w120,w1,w143,w3,w38],[w114,w0,w120,w1,w2,w38],[w0,w93,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w173],[w174,w0,w1,w2,w3,w38],[w6,w82,w0,w1,w2,w38],[w6,w0,w2,w3,w38,w121],[w122,w6,w0,w2,w3,w38],[w126,w6,w0,w1,w3,w38],[w114,w6,w0,w1,w2,w38],[w0,w95,w1,w2,w38],[w0,w1,w2,w38,w107],[w82,w0,w1,w2,w38,w121],[w82,w147,w0,w1,w2,w38],[w82,w0,w1,w143,w2,w38],[w126,w82,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5_3 : LevelN true s19_T 5 s19_d_5_3 := levelStep_fast (nl := 74) (nx := s19_x_4) (decHints s19_P 66 [7688679283302433693,7335817460524494251,2376724190359966535,3672335996238765839,15144716884549336397,1337884728557109757,550777430089677]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_4 : List (List Nat) := [[w175,w0,w1,w2,w3,w38],[w175,w0,w1,w3,w38],[w128,w0,w1,w2,w3,w38],[w0,w1,w143,w2,w3,w121],[w126,w0,w1,w2,w3,w121],[w0,w1,w103,w2,w3,w38],[w0,w1,w103,w3,w38,w121],[w0,w1,w103,w3,w38],[w151,w0,w1,w3,w38,w121],[w114,w0,w1,w2,w38,w121],[w149,w0,w1,w2,w38,w121],[w0,w176,w1,w2,w3,w38],[w0,w1,w177,w2,w3,w38],[w122,w114,w0,w1,w2,w38],[w0,w178,w1,w2,w3,w38],[w126,w147,w0,w1,w2,w3],[w0,w1,w2,w179,w3,w38],[w0,w104,w1,w2,w3,w38],[w0,w1,w109,w2,w3,w38],[w126,w114,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5_4 : LevelN true s19_T 5 s19_d_5_4 := levelStep_fast (nl := 74) (nx := s19_x_4) (decHints s19_P 60 [4238398676348977632,3269630247658312701,2262266482009050973,15794670529929682787,2540576148915649692,10290792297806229793]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_5 : List (List Nat) := [[w0,w180,w1,w2,w38],[w0,w1,w102,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5_5 : LevelN true s19_T 5 s19_d_5_5 := levelStep_fast (nl := 74) (nx := s19_x_4) (decHints s19_P 20 [12883024081574363153,1125038980900938224,545]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5 : List (List Nat) := ((s19_d_5_0 ++ (s19_d_5_1 ++ s19_d_5_2)) ++ (s19_d_5_3 ++ (s19_d_5_4 ++ s19_d_5_5)))
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := (LevelN_append (LevelN_append s19_l_5_0 (LevelN_append s19_l_5_1 s19_l_5_2)) (LevelN_append s19_l_5_3 (LevelN_append s19_l_5_4 s19_l_5_5)))
def s19_x_5 := toC16 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5 : 102 = s19_d_5.length := by decide +kernel
def s19_d_6_0 : List (List Nat) := [[w34,w0,w1,w2,w3,w38],[w0,w1,w41,w2,w3,w38],[w36,w0,w1,w2,w3,w38],[w35,w0,w1,w2,w3,w38],[w23,w0,w1,w2,w3,w38],[w10,w0,w1,w2,w3,w38],[w27,w0,w1,w2,w38],[w132,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w134],[w137,w0,w1,w2,w3,w38],[w142,w0,w1,w2,w3,w38],[w0,w120,w1,w2,w3,w38],[w6,w0,w1,w2,w3,w38],[w82,w0,w1,w2,w38],[w0,w181,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w121],[w122,w0,w1,w2,w3,w38],[w147,w0,w1,w2,w3,w38],[w0,w1,w143,w2,w3,w38],[w126,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0 : LevelN true s19_T 6 s19_d_6_0 := levelStep_fast (nl := 102) (nx := s19_x_5) (decHints s19_P 646 [2312239981604651008,54043723809493026,16952745553303969284,2017696106750345259,2516124278130449324,202293356305390514,153686647034145536,2162791319469350929,4765443701000375988,17033445038690779153,17308261780732268484,16145688484172021937,4681561291532284721,1370250221135790083,2248193440445563170,2247402828554121687,2264779681882579927,2093242454524301598,7880462399377297888,290498797607308032,6773713053294800691,10446339301918103871,15132620677733120,1126168050794569761,13902668330980818955,12967517065738060205,1098891357444771087,2311524404572663823,925432820980060194,957212833429327312,4765443048166228467,18065137891680579601,1117442382906737793,1306382760590782208,14352197697212789232,1221636154310472518,1233211216859976179,14173972748849517090,1120689737742683971,9436293514167666637,3675015226407754031,1225579436372344579,15640823364808098816,18105018192315308812,18171939765329348399,3841351418496896804,2406313288076701691,9580058007026593860,16352587513040347713,18315862883605476461,2312966964356767986,36866965758873634,13039011859574026244,3461913046968167684,1140257205409423873,14794114068120600829,8140309322377801800,18171922208873766301,2273757971558403]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1 : List (List Nat) := [[w114,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1 : LevelN true s19_T 6 s19_d_6_1 := levelStep_fast (nl := 102) (nx := s19_x_5) (decHints s19_P 33 [2471947670409596689,2162801885164088322,3446080968551411727,335392783]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6 : List (List Nat) := (s19_d_6_0 ++ s19_d_6_1)
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := (LevelN_append s19_l_6_0 s19_l_6_1)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 21 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 21) (nx := s19_x_6) (decHints s19_P 38 [3326105355108726458,1959923026071669563,3616657457788203746,12879551378177074]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 4545327280113860372
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,4,8,11,13],[0,3,5,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,16,256,2048,8192]
def s20_QM : List Nat := [1,8,32,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 5 4 16 69905 1048575 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 1243012464019247424
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s21_B s11_B s11_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[6,8,12],[0,2,4,7,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,256,4096]
def s21_QM : List Nat := [1,4,16,128,512,1024,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 3 8 256 65793 16777215 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2016]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 8603132461567997796
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[2,5,8,9,10,12],[0,1,3,4,7,11])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,32,256,512,1024,4096]
def s22_QM : List Nat := [1,2,8,16,128,2048]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 6 6 64 1090785345 68719476735 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 6908260214946861584
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (18374966859414961920,5,[1,0,2,4],false) := mkSlice (w := 8) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (281470681808895,5,[1,0,3,2],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (12297829382473034410,5,[2,1,3,4],false) := mkSlice (w := 1) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (56294136361779,4,[0,3,2],false) := mkSlice (w := 0) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (280375465148160,4,[1,0,2],false) := mkSlice (w := 8) s23_B s11_B s11_L (by decide +kernel)
def s23_Z : List SliceD := [(18374966859414961920,5,[1,0,2,4],false),(14355442858917939,3,[0,2,4],false),(281470681808895,5,[1,0,3,2],false),(3689348814741910323,5,[0,2,3,4],false),(12297829382473034410,5,[2,1,3,4],false),(3674993371882992384,4,[0,2,4],false),(56294136361779,4,[0,3,2],false),(67555025218437360,3,[4,1,0],true),(280375465148160,4,[1,0,2],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(0,0,1)]),(7,[]),(8,[]),(6,[(2,1,2)]),(5,[(1,1,2)]),(6,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[4,9,12,16,17,20,23,24,27,30],[0,1,5,6,7,8,11,13,14,15,21,29,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,512,4096,65536,131072,1048576,8388608,16777216,134217728,1073741824]
def s23_QM : List Nat := [1,2,32,64,128,256,2048,8192,16384,32768,2097152,536870912,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 12 12 8191 10 13 8192 (ofL [4504149450301441,144132782409646112]) (ofL [1152921504606846975,1152921504606846975,1023]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[4,0,3,5,7,2,1,8,11,13,15,12,16,14,20,21],[19,22,23,17,18,24,25,27,28,29,6,26,10,31,32,9],[30,33,34,35,36,37,38,39,40,41,42,43,44,45]]
def s23_d_3 : List (List Nat) := [[w36,w23,w3,w173],[w36,w24,w2,w173],[w23,w182,w1,w38],[w23,w24,w1,w173],[w23,w183,w1,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 5 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w0,w1,w2,w3,w184],[w185,w24,w1,w2,w38],[w24,w1,w161,w2,w38],[w36,w6,w23,w3,w38],[w36,w6,w24,w2,w38],[w36,w0,w2,w3,w173],[w24,w1,w164,w2,w38],[w0,w186,w2,w3,w38],[w6,w23,w24,w1,w38],[w126,w23,w24,w1,w38],[w23,w0,w1,w3,w173],[w9,w0,w1,w3,w173],[w0,w182,w1,w2,w38],[w24,w0,w1,w2,w173],[w183,w0,w1,w2,w38],[w0,w1,w187,w2,w173],[w188,w0,w1,w2,w38],[w189,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 5) (nx := s23_x_3) (decHints s23_P 15 [1876624055433138353,1812779]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 18 = s23_d_4.length := rfl
def s23_d_5_0 : List (List Nat) := [[w185,w0,w1,w2,w3,w38],[w0,w1,w161,w2,w3,w38],[w36,w23,w1,w2,w3,w38],[w36,w24,w1,w2,w38],[w36,w6,w0,w2,w3,w38],[w0,w1,w164,w2,w3,w38],[w0,w1,w2,w3,w38,w190],[w191,w0,w1,w2,w3,w38],[w23,w24,w1,w2,w38],[w137,w23,w1,w2,w3,w38],[w23,w0,w1,w39,w3,w38],[w6,w23,w0,w1,w3,w38],[w23,w0,w1,w3,w38,w192],[w126,w23,w0,w1,w3,w38],[w0,w1,w90,w2,w3,w38],[w0,w1,w2,w3,w38,w76],[w9,w6,w0,w1,w3,w38],[w126,w9,w0,w1,w3,w38],[w24,w0,w1,w2,w38,w193],[w6,w24,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelN true s23_T 5 s23_d_5_0 := levelStep_fast (nl := 18) (nx := s23_x_4) (decHints s23_P 63 [13330674285230230369,12806701339595453282,4917941354704741817,12701200343448728635,13239185883538743652,945]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_1 : List (List Nat) := [[w126,w24,w0,w1,w2,w38],[w0,w1,w108,w2,w3,w38],[w46,w0,w1,w2,w3,w38],[w94,w0,w1,w2,w3,w38],[w6,w0,w1,w187,w2,w38],[w0,w1,w187,w2,w38],[w6,w0,w1,w2,w3,w173],[w0,w1,w2,w3,w173],[w18,w0,w1,w2,w3,w38],[w98,w0,w1,w2,w3,w38],[w194,w0,w1,w2,w3,w38],[w195,w0,w1,w2,w3,w38],[w126,w0,w1,w2,w196,w38],[w0,w1,w2,w196,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelN true s23_T 5 s23_d_5_1 := levelStep_fast (nl := 18) (nx := s23_x_4) (decHints s23_P 32 [15808985652932163084,2070384155539393308,4140835488686216]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5 : List (List Nat) := (s23_d_5_0 ++ s23_d_5_1)
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := (LevelN_append s23_l_5_0 s23_l_5_1)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 34 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w36,w0,w1,w2,w3,w38],[w23,w0,w1,w2,w3,w38],[w9,w0,w1,w2,w3,w38],[w24,w0,w1,w2,w3,w38],[w24,w0,w1,w2,w38],[w26,w0,w1,w2,w38],[w137,w0,w1,w2,w3,w38],[w0,w1,w2,w39,w3,w38],[w6,w0,w1,w2,w3,w38],[w0,w1,w28,w2,w3,w38],[w31,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w192],[w126,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 34) (nx := s23_x_5) (decHints s23_P 375 [9823214149877571618,2341883007552593957,1585303046467102747,18017354885215585,13523038006860055476,14651917541748818436,3603419895841031252,301837335061218851,8175741290725511454,7333907785570255105,14070193030766927367,16213248088988711730,2918901136874511881,21111108977575003,2540101092343021648,5985627515885200418,1383205731410425224,6380695483379325969,2460129972018944805,3609087271422341763,1249596159256769330,6994709447142961505,8147400073389897553,2893651000629152433,411043013739234648,2094481094367256784,6144444598366585559]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 13 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 13) (nx := s23_x_6) (decHints s23_P 42 [12754680140405017346,2387948331895293192,12356565321177704483,94549]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 18407618454937206644
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,4,5,8,9,11],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [4,16,32,256,512,2048]
def s24_QM : List Nat := [1,2,8,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 15 6 4 16 1118481 16777215 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 6125551911681807618
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s25_B s7_B s7_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,8,10,12],[0,2,3,4,5,9,11,13])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,256,1024,4096]
def s25_QM : List Nat := [1,4,8,16,32,512,2048,8192]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 4 8 256 16843009 4294967295 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2784]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 8466508959144940810
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (17294086455919964160,4,[4,0,1],true) := mkSlice (w := 12) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (57421771435671756,3,[2,0,4],false) := mkSlice (w := 2) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (18374966859414961920,6,[4,2,1,0],true) := mkSlice (w := 8) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (2459565876494606882,3,[4,2,3],true) := mkSlice (w := 1) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
def s26_Z : List SliceD := [(868082074056920076,4,[0,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(217020518514230019,4,[0,3,4],false),(17294086455919964160,4,[4,0,1],true),(57421771435671756,3,[2,0,4],false),(18374966859414961920,6,[4,2,1,0],true),(17361641481138401520,5,[0,1,3,4],false),(2459565876494606882,3,[4,2,3],true),(225176545447116,4,[2,0,3],false),(56294136361779,4,[2,0,3],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(3,0,2)]),(5,[(0,1,3),(0,1,2)]),(6,[]),(7,[]),(0,[(1,0,2)]),(5,[]),(5,[(2,0,3)]),(0,[(1,1,2)]),(1,[(2,0,1),(1,4,3)]),(8,[]),(9,[]),(5,[(3,0,3),(1,4,2)]),(1,[(3,1,2),(1,4,3)]),(5,[(1,2,3),(0,4,1)]),(9,[(0,0,1)]),(9,[(3,0,1)]),(1,[(0,0,2)]),(5,[(0,0,3)]),(5,[(1,0,3)]),(5,[(3,0,3)]),(1,[(2,0,1)]),(5,[(0,1,2)]),(5,[(3,0,3),(3,4,2)]),(5,[(2,0,3),(1,4,2)]),(5,[(2,0,3),(3,4,1)]),(5,[(2,0,2)]),(5,[(1,2,3)]),(5,[(3,2,3)]),(5,[(1,0,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,8,10,12,16,17,18,19,20,21,22,24,26,28,29,30],[0,2,4,5,6,7,9,11,13,14,23,25,27,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,256,1024,4096,65536,131072,262144,524288,1048576,2097152,4194304,16777216,67108864,268435456,536870912,1073741824]
def s26_QM : List Nat := [1,4,16,32,64,128,512,2048,8192,16384,8388608,33554432,134217728,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 34 34 16383 17 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,17593259851780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,15,7,1,10,3,8,4,14,9,26,2,25,24,21,23],[22,5,11,17,13,43,46,47,42,44,45,19,61,107,35,38],[41,48,49,52,76,103,6,34,12,36,37,39,40,16,50,51],[53,54,55,62,63,66,67,73,79,80,82,93,101,102,108,138],[153,58,59,60,64,65,69,74,75,81,85,86,87,88,97,98],[100,104,105,109,110,111,112,114,115,116,118,121,123,126,128,139],[140,141,142,147,148,149,159,20,56,57,68,70,71,72,77,78],[83,84,89,91,92,94,95,96,99,106,113,117,119,120,125,127],[131,134,135,136,137,146,150,151,152,154,160,30,164,170,171,90],[27,122,124,129,130,132,133,143,144,145,155,156,157,158,161,162],[163,165,166,167,168,169,172,173,174,175,33,182,18,28,29,31],[32,176,177,178,179,180,181,183,184,185,186,187,188,189,190,191],[192]]
def s26_d_4 : List (List Nat) := [[w23,w0,w197,w3,w38],[w198,w0,w120,w3,w38],[w31,w198,w0,w1,w38],[w199,w0,w1,w2,w76],[w9,w0,w197,w3,w38],[w0,w200,w2,w3,w38],[w201,w0,w2,w3,w38],[w0,w202,w2,w3,w38],[w0,w203,w204,w3,w38],[w205,w0,w204,w3,w38],[w0,w169,w206,w3,w38],[w0,w1,w207,w3,w38],[w94,w0,w120,w3,w84],[w94,w208,w2,w3,w38],[w209,w0,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 15 = s26_d_4.length := rfl
def s26_d_5_0 : List (List Nat) := [[w0,w1,w2,w3,w38,w210],[w89,w98,w0,w1,w2,w38],[w89,w0,w1,w2,w38,w210],[w89,w211,w0,w1,w2,w38],[w89,w132,w0,w1,w2,w38],[w89,w0,w1,w2,w38,w134],[w137,w89,w0,w1,w2,w38],[w142,w89,w0,w1,w2,w38],[w132,w0,w1,w2,w3,w190],[w137,w0,w1,w2,w3,w190],[w81,w0,w1,w3,w38],[w212,w23,w0,w1,w3,w38],[w23,w24,w0,w120,w3,w38],[w31,w27,w23,w0,w1,w38],[w213,w0,w1,w2,w3,w38],[w137,w23,w0,w120,w3,w38],[w0,w1,w2,w214,w3,w38],[w23,w199,w0,w1,w2,w38],[w114,w23,w0,w120,w3,w38],[w23,w0,w1,w3,w38,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 15) (nx := s26_x_4) (decHints s26_P 37 [363392238065070083,921375363894620267,1062642327513894]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w23,w0,w1,w3,w80],[w114,w31,w23,w0,w1,w38],[w0,w1,w2,w3,w215,w38],[w198,w0,w1,w2,w3,w38],[w216,w0,w1,w2,w3,w38],[w0,w1,w2,w217,w3,w38],[w132,w0,w1,w2,w3,w76],[w0,w1,w2,w3,w76,w134],[w137,w0,w1,w2,w3,w76],[w142,w0,w1,w2,w3,w76],[w195,w0,w1,w2,w3,w76],[w9,w0,w1,w3,w38,w165],[w126,w9,w0,w1,w3,w134],[w137,w9,w0,w120,w3,w38],[w9,w199,w0,w1,w2,w38],[w126,w9,w142,w0,w1,w3],[w0,w1,w2,w3,w38,w218],[w0,w1,w2,w3,w219,w38],[w220,w0,w1,w2,w3,w38],[w24,w0,w1,w2,w38,w105]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 15) (nx := s26_x_4) (decHints s26_P 35 [17022551074504820002,8054004705515911427,1572438018116715]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_2 : List (List Nat) := [[w132,w0,w1,w2,w3,w193],[w137,w0,w1,w2,w3,w193],[w0,w120,w2,w3,w38,w193],[w6,w0,w2,w3,w38,w193],[w0,w1,w143,w2,w3,w193],[w126,w0,w1,w2,w3,w193],[w221,w0,w120,w2,w3,w38],[w140,w24,w0,w1,w3,w38],[w114,w24,w0,w120,w2,w38],[w0,w1,w2,w222,w3,w38],[w183,w0,w1,w2,w3,w38],[w24,w104,w1,w2,w3,w38],[w24,w195,w1,w2,w3,w38],[w0,w120,w2,w3,w38,w105],[w6,w0,w2,w3,w38,w105],[w0,w223,w2,w3,w38,w105],[w125,w0,w2,w3,w38,w105],[w31,w0,w1,w2,w38,w105],[w0,w1,w143,w2,w3,w105],[w126,w0,w1,w2,w3,w105]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_2 : LevelN true s26_T 5 s26_d_5_2 := levelStep_fast (nl := 15) (nx := s26_x_4) (decHints s26_P 21 [131523650222106423,644886620]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_3 : List (List Nat) := [[w27,w98,w0,w1,w2,w38],[w0,w1,w2,w224,w3,w38],[w225,w0,w1,w2,w3,w38],[w27,w195,w1,w2,w3,w38],[w226,w0,w1,w2,w3],[w0,w227,w1,w2,w3,w38],[w132,w0,w1,w2,w3,w80],[w137,w0,w106,w2,w3,w134],[w0,w106,w2,w3,w134],[w137,w6,w0,w2,w3,w134],[w0,w120,w2,w228,w3,w38],[w0,w1,w2,w3,w80,w134],[w0,w1,w2,w229,w3,w38],[w230,w0,w1,w2,w3,w134],[w231,w0,w1,w2,w3,w134],[w194,w1,w2,w3,w38,w134],[w195,w1,w2,w3,w38,w134],[w195,w0,w1,w2,w3,w134],[w126,w232,w0,w1,w3,w134],[w233,w0,w1,w2,w38,w134]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_3 : LevelN true s26_T 5 s26_d_5_3 := levelStep_fast (nl := 15) (nx := s26_x_4) (decHints s26_P 25 [4073806040386781237,7388016943836]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_4 : List (List Nat) := [[w234,w1,w2,w3,w38,w134],[w0,w106,w2,w204,w3,w38],[w235,w0,w106,w2,w3,w38],[w137,w0,w203,w2,w3,w38],[w0,w169,w2,w204,w3,w38],[w235,w0,w169,w2,w3,w38],[w221,w0,w169,w2,w3,w38],[w0,w169,w2,w236,w3,w38],[w137,w205,w0,w2,w3,w38],[w137,w195,w1,w2,w3,w38],[w137,w0,w1,w2,w237,w38],[w191,w0,w1,w204,w3,w38],[w137,w194,w1,w2,w3,w38],[w235,w0,w1,w108,w3,w38],[w137,w234,w1,w2,w3,w38],[w137,w0,w1,w206,w3,w38],[w137,w0,w1,w238,w3,w38],[w0,w120,w2,w236,w3,w38],[w137,w226,w0,w1,w2,w3],[w137,w0,w197,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_4 : LevelN true s26_T 5 s26_d_5_4 := levelStep_fast (nl := 15) (nx := s26_x_4) (decHints s26_P 44 [4231428387761750491,3506905582121360136,16967093872246852352,425495408757]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_5 : List (List Nat) := [[w0,w197,w2,w3,w38],[w137,w239,w0,w2,w3,w38],[w239,w0,w2,w3,w38],[w240,w0,w1,w2,w3,w38],[w241,w0,w1,w2,w3,w38],[w137,w0,w1,w2,w3,w80],[w137,w242,w1,w2,w3,w38],[w137,w104,w1,w2,w3,w38],[w137,w180,w1,w2,w3,w38],[w199,w0,w1,w2,w243,w38],[w244,w199,w0,w1,w2,w38],[w245,w0,w1,w2,w3,w38],[w142,w0,w1,w2,w3,w80],[w142,w195,w0,w1,w2,w3],[w234,w0,w120,w2,w3,w38],[w114,w0,w120,w246,w3,w38],[w94,w0,w1,w2,w3,w84],[w0,w1,w2,w3,w84],[w188,w0,w1,w2,w3,w38],[w94,w0,w93,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_5 : LevelN true s26_T 5 s26_d_5_5 := levelStep_fast (nl := 15) (nx := s26_x_4) (decHints s26_P 50 [2522912993107332300,2594926675737931824,9332903196757862583,137398715]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_6 : List (List Nat) := [[w94,w0,w187,w2,w3,w38],[w6,w94,w0,w2,w3,w84],[w6,w0,w2,w3,w84],[w6,w0,w208,w2,w3,w38],[w188,w6,w0,w2,w3,w38],[w6,w0,w180,w2,w3,w38],[w6,w234,w0,w2,w3,w38],[w247,w0,w1,w2,w3,w38],[w248,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w249],[w114,w98,w0,w1,w2,w38],[w250,w0,w1,w2,w3,w38],[w250,w0,w1,w2,w3,w80],[w0,w1,w2,w3,w80,w251],[w241,w0,w1,w2,w3,w80],[w252,w0,w1,w2,w3,w80],[w31,w0,w180,w1,w2,w38],[w253,w0,w1,w2,w3,w38],[w254,w0,w255,w1,w2,w38],[w254,w253,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_6 : LevelN true s26_T 5 s26_d_5_6 := levelStep_fast (nl := 15) (nx := s26_x_4) (decHints s26_P 41 [2331942673919232901,10048335761517865984,4504105832200053,5]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_7 : List (List Nat) := [[w189,w0,w1,w2,w3,w38],[w114,w256,w0,w1,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_7 : LevelN true s26_T 5 s26_d_5_7 := levelStep_fast (nl := 15) (nx := s26_x_4) (decHints s26_P 1 [0]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := (((s26_d_5_0 ++ s26_d_5_1) ++ (s26_d_5_2 ++ s26_d_5_3)) ++ ((s26_d_5_4 ++ s26_d_5_5) ++ (s26_d_5_6 ++ s26_d_5_7)))
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append (LevelN_append (LevelN_append s26_l_5_0 s26_l_5_1) (LevelN_append s26_l_5_2 s26_l_5_3)) (LevelN_append (LevelN_append s26_l_5_4 s26_l_5_5) (LevelN_append s26_l_5_6 s26_l_5_7)))
def s26_x_5 := toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5 : 142 = s26_d_5.length := by decide +kernel
def s26_d_6_0 : List (List Nat) := [[w0,w1,w88,w3,w38],[w43,w0,w1,w3,w38],[w0,w1,w78,w2,w3,w38],[w0,w1,w257,w2,w3,w38],[w89,w0,w1,w2,w3,w38],[w89,w0,w1,w2,w38],[w0,w1,w2,w3,w38,w190],[w23,w0,w1,w5,w3,w38],[w23,w24,w0,w1,w2,w3,w38],[w27,w23,w0,w1,w2,w3,w38],[w23,w132,w0,w1,w2,w3,w38],[w23,w0,w1,w2,w3,w38,w134],[w137,w23,w0,w1,w2,w3,w38],[w142,w23,w0,w1,w2,w3,w38],[w23,w0,w120,w3,w38],[w31,w23,w0,w1,w3,w38],[w23,w0,w1,w3,w38,w192],[w23,w0,w1,w2,w258,w3,w38],[w114,w23,w0,w1,w2,w3,w38],[w132,w0,w1,w2,w5,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_0 : LevelN true s26_T 6 s26_d_6_0 := levelStep_fast (nl := 142) (nx := s26_x_5) (decHints s26_P 306 [9659202500625825968,16144428352525602310,6775250861340119119,217129581440905701,4846867262810753070,4755825952192398182,8989466349464978212,14363482619856246129,15331907881516097027,1302292202537730512,1253945233125856,2472476960703296002,2331656254237458683,2140553091237066356,186455804831534082,1923550169768395296,6664005080165924220,13476175269549794993,900164106790026428,793196647625297084,307372882832773632,2310346748382416053,15199648901289943138,2308062854505067536,8890842188916]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_1 : List (List Nat) := [[w137,w0,w1,w2,w5,w3,w38],[w59,w0,w2,w3,w38],[w212,w0,w1,w2,w3,w38],[w0,w90,w2,w3,w38],[w0,w1,w2,w3,w38,w76],[w0,w1,w2,w3,w76],[w0,w1,w2,w259,w3],[w9,w10,w0,w1,w3,w38],[w9,w132,w0,w1,w2,w3,w38],[w9,w0,w1,w2,w3,w38,w134],[w137,w9,w0,w1,w2,w3,w38],[w9,w142,w0,w1,w2,w3,w38],[w9,w0,w120,w3,w38],[w126,w9,w0,w1,w3,w38],[w0,w260,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w165],[w10,w24,w0,w1,w2,w3,w38],[w10,w132,w0,w1,w2,w3,w38],[w137,w10,w0,w1,w2,w3,w38],[w10,w0,w1,w2,w258,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_1 : LevelN true s26_T 6 s26_d_6_1 := levelStep_fast (nl := 142) (nx := s26_x_5) (decHints s26_P 315 [216176278352891744,2185899933190940062,6072262009846697985,6188039475988462370,6764461479258351646,2378192905065467678,2314322650012031410,11212163318808765728,16329368116643385826,2185902344030068307,1432740968475271649,16934165799689642590,724886026499268608,10101294791571014146,144150556430897601,15097978901681930779,796977908066398233,6219583269442888192,1946031885282362102,16168487695725735963,1129577902623432785,216232589571278171,8448191532599607364,3509148676946043120,8139781356582789168,1104863954447]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_2 : List (List Nat) := [[w114,w10,w0,w1,w2,w3,w38],[w261,w24,w0,w1,w2,w3,w38],[w27,w24,w0,w1,w2,w38],[w24,w0,w1,w2,w3,w38,w193],[w0,w1,w2,w3,w38,w193],[w221,w0,w1,w2,w3,w38],[w262,w24,w0,w1,w2,w3,w38],[w24,w132,w0,w1,w2,w3,w38],[w24,w0,w1,w2,w3,w38,w134],[w137,w24,w0,w1,w2,w3,w38],[w142,w24,w0,w1,w2,w3,w38],[w24,w0,w120,w2,w3,w38],[w6,w24,w0,w2,w3,w38],[w24,w0,w1,w143,w2,w3,w38],[w126,w24,w0,w1,w2,w3,w38],[w114,w24,w0,w1,w2,w38],[w27,w16,w0,w1,w2,w3,w38],[w27,w0,w1,w2,w3,w38,w105],[w0,w1,w2,w3,w38,w105],[w263,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_2 : LevelN true s26_T 6 s26_d_6_2 := levelStep_fast (nl := 142) (nx := s26_x_5) (decHints s26_P 281 [4932851664127730672,8176133757106705475,4583560600394403684,2315093492330674035,2029386933356407,5437938251013227319,1100920613662668781,4879391018140267548,8422000938892513527,13953842832783684522,13426275758162779865,385686102267198883,5869104100700267045,4895448482892437333,143850688486594369,2181825181636448733,8535552918640095573,1447452893453051597,3474315140346614260,70157105145857520,14045467674877984,5437645936700432899,7]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_3 : List (List Nat) := [[w27,w0,w264,w1,w2,w3,w38],[w27,w132,w0,w1,w2,w3,w38],[w137,w27,w0,w1,w2,w3,w38],[w27,w0,w120,w2,w3,w38],[w6,w27,w0,w2,w3,w38],[w31,w27,w0,w1,w2,w38],[w27,w0,w1,w143,w2,w3,w38],[w126,w27,w0,w1,w2,w3,w38],[w137,w0,w1,w2,w3,w38],[w265,w0,w1,w2,w3,w38],[w132,w0,w1,w2,w3,w134],[w132,w0,w1,w28,w2,w3,w38],[w31,w132,w0,w1,w2,w3,w38],[w137,w0,w1,w2,w3,w38,w134],[w137,w0,w1,w2,w3,w134],[w0,w120,w2,w3,w38,w134],[w6,w0,w2,w3,w38,w134],[w0,w1,w2,w3,w134,w121],[w147,w0,w1,w2,w3,w134],[w0,w1,w28,w2,w3,w38,w134]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_3 : LevelN true s26_T 6 s26_d_6_3 := levelStep_fast (nl := 142) (nx := s26_x_5) (decHints s26_P 314 [7181666197864931627,1292997088608673846,8095900200614651414,6269609182671304560,5787248865503027697,1202128149954389,12965957183903887477,17753405168601874182,36891982618063921,6995906919493808912,2450802852877533457,1683081115495305488,9300287230735095313,1521961668218847568,7359152343794942324,1590165033987543449,2333024118089062430,1263367063856948768,684848049180147848,7053025885040243202,3905491763526187025,4042013747040031073,8674214198]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_4 : List (List Nat) := [[w31,w0,w1,w2,w3,w38,w134],[w0,w1,w143,w2,w3,w134],[w0,w1,w2,w3,w38,w134,w192],[w126,w0,w1,w2,w3,w38,w134],[w126,w0,w1,w2,w3,w134],[w0,w1,w266,w2,w3,w38,w134],[w232,w0,w1,w2,w3,w38,w134],[w114,w0,w1,w2,w3,w38,w134],[w0,w1,w2,w228,w3,w38,w134],[w0,w1,w2,w228,w3,w38],[w137,w0,w106,w2,w3,w38],[w0,w106,w2,w3,w38],[w137,w0,w169,w2,w3,w38],[w191,w137,w0,w1,w2,w3,w38],[w137,w0,w1,w2,w204,w3,w38],[w235,w137,w0,w1,w2,w3,w38],[w137,w0,w1,w108,w2,w3,w38],[w221,w137,w0,w1,w2,w3,w38],[w137,w0,w1,w2,w236,w3,w38],[w0,w1,w2,w236,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_4 : LevelN true s26_T 6 s26_d_6_4 := levelStep_fast (nl := 142) (nx := s26_x_5) (decHints s26_P 263 [8367938737821654808,2526256715455664833,153282950765606226,17985441844806324726,1934614632728725665,4560850489681549713,2260826535720724767,7369142865212958251,2306691240011633684,3594282296019281440,1113183879010701808,577852188816183169,9332038426516707166,793056921691115488,6869663227925823263,17466631786771907317,5695657936432076818,9296050851201284355,17443846668177384176,3407000901982924868,2663827474080985475,8364330986199021355,3107518940200652587,7882442229623]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_5 : List (List Nat) := [[w0,w1,w2,w3,w38,w134],[w137,w142,w0,w1,w2,w3],[w137,w0,w120,w2,w3,w38],[w137,w6,w0,w2,w3,w38],[w137,w0,w1,w28,w2,w3,w38],[w137,w31,w0,w1,w2,w3,w38],[w137,w0,w1,w2,w3,w38,w192],[w137,w126,w0,w1,w2,w3,w38],[w137,w114,w0,w1,w2,w3,w38],[w0,w138,w2,w3,w38],[w0,w1,w267,w3,w38],[w140,w0,w1,w3,w38],[w199,w0,w1,w2,w3,w38],[w199,w0,w1,w2,w38],[w142,w0,w1,w28,w2,w3,w38],[w31,w142,w0,w1,w2,w3,w38],[w126,w142,w0,w1,w2,w3],[w6,w0,w2,w3,w38],[w114,w0,w120,w2,w3,w38],[w0,w93,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_5 : LevelN true s26_T 6 s26_d_6_5 := levelStep_fast (nl := 142) (nx := s26_x_5) (decHints s26_P 373 [653074933384877585,4751761558175248898,5626709758357018641,229989584990056728,13653812724519325730,9581536781665374561,12426934413438288008,6125089113236379784,1762045458516627232,17451169417580778543,7131733752696308050,3419066927925195055,18303158173770931715,2441343957983420676,359727088231899454,16239419373893152271,1229520094555825729,8895138684940480836,17806696048851031931,8011733131895109573,144484671326095073,12689541864884662900,3321456862174855200,17776012642148815129,2187025604549837232,17757360544137877633,45865175415329682,6492591628451883681,3928941172294199969,1756795586562175456,1536]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_6 : List (List Nat) := [[w94,w0,w1,w2,w3,w38],[w0,w1,w187,w2,w3,w38],[w6,w0,w93,w2,w3,w38],[w6,w94,w0,w2,w3,w38],[w6,w0,w187,w2,w3,w38],[w114,w6,w0,w2,w3,w38],[w0,w95,w1,w2,w3,w38],[w96,w0,w1,w2,w3,w38],[w0,w268,w1,w2,w3,w38],[w269,w0,w1,w2,w3,w38],[w0,w270,w1,w2,w3,w38],[w0,w97,w1,w2,w3,w38],[w98,w0,w1,w2,w3,w38],[w0,w72,w2,w3,w38],[w0,w1,w2,w3,w38,w80],[w0,w1,w2,w3,w80],[w0,w1,w2,w271,w3],[w114,w31,w0,w1,w2,w38],[w0,w1,w2,w272,w3,w38],[w230,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_6 : LevelN true s26_T 6 s26_d_6_6 := levelStep_fast (nl := 142) (nx := s26_x_5) (decHints s26_P 552 [4932286236399108864,2162036287023566615,1945584728127504411,3987608674989972224,3765862531751817216,5832162088677048576,4073349597014020336,364511778858955520,2503519712969999,502421775856381955,5829048286627004808,8245834694998904832,9583686949377409909,153391732027230336,1536102782302508305,235317712232908288,3316338280314979102,110359374486058051,16154415236661512048,2162605244590474353,3679746797165731889,72076704343920640,3459615498833979152,2747777680689869792,19179907410257186,3459642067023958084,6264788815493203008,17663779916558242831,846521383116821,8211503742875721219,2478122627594777647,288760353699444619,10049654072723643988,17901657825124165330,10049978166625857430,2166761514519060007,351665762697355749,6070980940675805440,6149613979540214111,4932251039492543456,16155275942883889446,2162327128730190961,268505793]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_7 : List (List Nat) := [[w254,w0,w1,w2,w3,w38],[w254,w0,w1,w2,w38],[w194,w0,w1,w2,w3,w38],[w242,w0,w1,w2,w3,w38],[w273,w0,w2,w3,w38],[w0,w104,w1,w2,w3,w38],[w195,w0,w1,w2,w3,w38],[w0,w1,w2,w196,w3,w38],[w126,w114,w0,w1,w2,w3,w38],[w0,w274,w1,w2,w3,w38],[w275,w0,w1,w2,w3,w38],[w0,w276,w2,w3,w38],[w0,w1,w2,w3,w277,w38],[w278,w0,w1,w2,w3,w38],[w114,w0,w180,w1,w2,w3,w38],[w0,w180,w1,w2,w3,w38],[w114,w234,w0,w1,w2,w3,w38],[w234,w0,w1,w2,w3,w38],[w114,w0,w1,w246,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_7 : LevelN true s26_T 6 s26_d_6_7 := levelStep_fast (nl := 142) (nx := s26_x_5) (decHints s26_P 418 [1196474863318631,5872139027706102866,6776914115227095377,3161560017716450577,5986085469618226,3459642070925439521,2742693634532318752,895010557064738,5863125448810405379,7363217100785311765,7225744547512442931,5124536725365854753,2162153272588169588,17379269990497251359,33052897517240450,2473635097931023107,5775657907042735186,5774180971600826850,2319357373456647748,1248941859629450498,216701777496511010,4048197793429193472,1446012153562791984,1245039070388879409,9328562800019183476,8283921223302340207,154846448138453814,13488106353973412118,3459740279244203511,2267303207149568544,3410635543978914556,29002]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6 : List (List Nat) := (((s26_d_6_0 ++ s26_d_6_1) ++ (s26_d_6_2 ++ s26_d_6_3)) ++ ((s26_d_6_4 ++ s26_d_6_5) ++ (s26_d_6_6 ++ s26_d_6_7)))
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := (LevelN_append (LevelN_append (LevelN_append s26_l_6_0 s26_l_6_1) (LevelN_append s26_l_6_2 s26_l_6_3)) (LevelN_append (LevelN_append s26_l_6_4 s26_l_6_5) (LevelN_append s26_l_6_6 s26_l_6_7)))
def s26_x_6 := toC16 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6 : 159 = s26_d_6.length := by decide +kernel
def s26_d_7_0 : List (List Nat) := [[w0,w1,w41,w2,w3,w38],[w36,w0,w1,w2,w3,w38],[w23,w0,w1,w2,w3,w38],[w0,w1,w2,w5,w3,w38],[w9,w0,w1,w2,w3,w38],[w10,w0,w1,w2,w3,w38],[w24,w0,w1,w2,w3,w38],[w27,w0,w1,w2,w3,w38],[w132,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w134],[w137,w0,w1,w2,w3,w38],[w142,w0,w1,w2,w3,w38],[w0,w120,w2,w3,w38],[w0,w1,w2,w39,w3,w38],[w6,w0,w1,w2,w3,w38],[w6,w0,w2,w3,w38],[w82,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w121],[w147,w0,w1,w2,w3,w38],[w0,w1,w28,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7_0 : LevelN true s26_T 7 s26_d_7_0 := levelStep_fast (nl := 159) (nx := s26_x_6) (decHints s26_P 1126 [7241620104430158307,16171916286869313633,292382133067844801,1765831101730848772,70936111740027363,2162628334902575232,16357886490415824743,110362243546231554,289432005775470624,16145404788677334208,18152791108284712386,8935420965647600571,28583268542594304,6729896466453650438,14128861857998550,2332970574152859698,4774468852897554466,136553653105463842,3684508419833737728,1108151462678119394,7599942498590247,10446619206664437794,1954597469125544463,2450609115422720432,216735862304342560,4273818948207406,283758035313101583,359731771758343766,8102885318983742925,14126964258340549552,2224170477834671945,4485654866843891515,17561293426985406364,4283963263403120112,17430146752289119815,5792579512829076595,9507490910611829346,12330400186522102079,14120671537465673302,8511315247696650086,5840980836911080566,3531104893352874468,13925483064095482113,16208806410281766426,1764872426832747355,7413457106083716958,17394228860330375958,1765960677420351841,17373232672582767096,13024197943203606961,2235190727702331892,12763851181747425055,1109118264441635572,3594207793813144752,3684772462692693496,675302858206151759,6892183271400920399,15830583794583270091,4551779487934550262,5697463582857543964,1089334651653161352,1598587588903613108,1238882359046238897,17442724150622930416,1459696131936166357,17783393419388055828,8427045688321504928,3421464213072217057,7782751418239098394,2239168258780474658,146335947946034424,16149410000200139266,3569122380123865266,6260159871719780414,5836805854828970048,280612960952385557,4326595502277091,2162625229643382792,280070776219071831,5867630882142225203,361188568729055256,6125440997154882159,144687573957051423,1103100458206331394,14414460876975872,16437578996588216448,6788106820380624913,216703976201006656,1882242408301131550,568301152276320273,4611756456396382259,3850296225467204403,208034129404026928,1256608775261782835,3675749847426734879,382245085829608195,18392544686931000837,16455593387044187968,1407392095149569,129971011137]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_1 : List (List Nat) := [[w31,w0,w1,w2,w3,w38],[w0,w1,w143,w2,w3,w38],[w0,w1,w2,w3,w38,w192],[w126,w0,w1,w2,w3,w38],[w279,w0,w1,w2,w3,w38],[w0,w1,w2,w258,w3,w38],[w114,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7_1 : LevelN true s26_T 7 s26_d_7_1 := levelStep_fast (nl := 159) (nx := s26_x_6) (decHints s26_P 414 [2320047540380561954,2594605768607041264,12853011526700330782,17502116399001153536,2351710441396125651,288423937491345408,16159864471496557284,6129948714563843828,845600978441503,18261815290029800963,1518027540084687078,1289439214387134494,9164304619207327263,2310364270048576007,146506763357651747,2675513193224212482,9151324884922802724,9152445007111521034,17677225623075954699,13038311244090896656,2472766420611526624,17302885671419168754,5927374698372530407,16221491014810996736,4521260834882049,6146690081464779266,16433926350591562189,2179763179408092689,2166763726145913569,10311270447866831892,9260267864172007282,4701855808761131792,4561037382716522782,15344070896108248647,17502147114068801557,813724780679477]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7 : List (List Nat) := (s26_d_7_0 ++ s26_d_7_1)
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := (LevelN_append s26_l_7_0 s26_l_7_1)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 27 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 27) (nx := s26_x_7) (decHints s26_P 42 [2093414050975435971,13525431095542897732,14072961393066011708,18316090171442087384,309493960544]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 16073592333640195856
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
def s27_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[4,8,9,12,14],[0,5,6,13])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,256,512,4096,16384]
def s27_QM : List Nat := [1,32,64,8192]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 15 5 4 16 69905 1048575 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 8607636129915893620
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,16,32,256,512]
def s28_QM : List Nat := [1,2,8,128]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 15 5 4 16 69905 1048575 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 16091607007031779152
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[4,6,8,9,10,12],[0,2,5,7,13])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide)) (by decide +kernel)
def s29_PM : List Nat := [16,64,256,512,1024,4096]
def s29_QM : List Nat := [1,4,32,128,8192]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 31 6 5 32 34636833 1073741823 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 17867881184717403972
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,19,23),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,4,[0,2,1,4],false),(16557098929935,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,6,8,9,10,12,16,17,18,20,23,31],[0,1,3,4,7,11,15,19,27])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,64,256,512,1024,4096,65536,131072,262144,1048576,8388608,2147483648]
def s30_QM : List Nat := [1,2,8,16,128,2048,32768,524288,134217728]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 5 5 511 12 9 512 (ofL [18049651735527937,550831656968]) (ofL [1152921504606846975,281474976710655]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[5,0,1,2,3,6,4]]
def s30_d_3 : List (List Nat) := [[w34,w2,w62,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w34,w1,w2,w3,w38],[w0,w1,w2,w62,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 2 [0]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 2 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 2) (nx := s30_x_4) (decHints s30_P 12 [77181723218192]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 6292187640553953106
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s31_B s2_B s2_L (by decide +kernel)
def s31_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,16,64,256,512,1024]
def s31_QM : List Nat := [1,4,8,32,2048,8192]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 63 6 6 64 1090785345 68719476735 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1504]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 9187155500364420416
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s32_B s5_B s5_L (by decide +kernel)
def s32_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[6,10,12,17,18,20],[2,3,4,7,9,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [64,1024,4096,131072,262144,1048576]
def s32_QM : List Nat := [4,8,16,128,512,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 63 6 6 64 1090785345 68719476735 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 8464257124970992898
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (4222189076152335,3,[1,0,4],false) := mkSlice (w := 0) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (17294086455919964160,4,[4,0,1],true) := mkSlice (w := 12) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (16557098929935,4,[1,0,3],false) := mkSlice (w := 0) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (2459565876494606882,3,[4,2,3],true) := mkSlice (w := 1) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (18374966859414961920,6,[4,2,1,0],true) := mkSlice (w := 8) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s33_B s7_B s7_L (by decide +kernel)
def s33_Z : List SliceD := [(4222189076152335,3,[1,0,4],false),(17294086455919964160,4,[4,0,1],true),(217020518514230019,4,[0,3,4],false),(16557098929935,4,[1,0,3],false),(17361641481138401520,5,[0,1,3,4],false),(2459565876494606882,3,[4,2,3],true),(3689348814741910323,6,[0,2,3,4],false),(18374966859414961920,6,[4,2,1,0],true),(56294136361779,4,[2,0,3],false)]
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
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(2,[(1,1,2)]),(7,[(3,0,3),(1,4,2)]),(6,[(3,1,2),(1,4,3)]),(3,[(1,0,2)]),(7,[(2,0,3),(1,4,2)]),(8,[]),(6,[(2,0,2)]),(7,[(1,2,3),(0,4,1)]),(8,[(3,0,1)]),(6,[(2,0,1)]),(6,[(0,0,2)]),(7,[(1,2,3)]),(7,[(1,2,3),(2,4,0)]),(7,[(3,2,3)]),(2,[(1,0,2)]),(3,[(3,0,1)]),(7,[(0,0,3)]),(7,[(1,0,3)]),(7,[(2,0,3)]),(7,[(3,0,3)]),(7,[(2,0,3),(3,4,1)]),(7,[(2,2,3)]),(7,[(0,2,3)]),(7,[(3,0,2)]),(6,[(2,2,3)]),(7,[(2,0,2)]),(7,[(1,0,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,8,10,12,16,17,18,20,21,22,24,26,29,30],[0,2,3,4,5,6,9,11,13,14,19,23,25,27,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,256,1024,4096,65536,131072,262144,1048576,2097152,4194304,16777216,67108864,536870912,1073741824]
def s33_QM : List Nat := [1,4,8,16,32,64,512,2048,8192,16384,524288,8388608,33554432,134217728,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 35 35 32767 14 15 32768 (ofL [35185445863425,35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[2,4,3,6,7,0,1,5,13,27,25,18,22,32,35,36],[37,38,10,46,21,23,24,11,14,39,40,41,47,19,51,57],[59,64,81,106,118,42,44,53,55,56,60,65,66,67,91,94],[26,117,122,139,43,45,17,48,49,50,52,58,61,62,63,68],[70,71,72,73,74,75,79,82,83,85,88,90,93,95,96,97],[101,108,110,112,113,114,116,119,120,123,125,126,130,136,140,141],[142,153,159,160,33,175,54,69,76,77,84,86,87,89,92,98],[99,100,102,103,104,105,107,109,111,115,121,124,127,128,129,137],[143,144,145,147,149,151,155,156,157,158,161,162,163,164,165,168],[174,176,185,186,187,34,9,12,15,16,78,80,131,132,133,134],[135,138,146,148,150,152,154,166,167,169,170,171,172,173,177,178],[179,180,181,182,183,184,188,189,190,191,192,8,20,28,29,30],[31,193,194,195,196]]
def s33_d_4 : List (List Nat) := [[w36,w6,w0,w3,w80],[w36,w82,w0,w2,w80],[w0,w72,w2,w38,w105],[w126,w0,w72,w3,w134],[w126,w0,w1,w229,w3],[w31,w0,w1,w3,w84],[w94,w0,w1,w3,w80],[w0,w1,w2,w3,w73],[w0,w72,w2,w3,w73],[w0,w180,w72,w2,w38],[w0,w280,w2,w3,w80],[w31,w153,w0,w2,w38],[w254,w281,w0,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [101]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 13 = s33_d_4.length := rfl
def s33_d_5_0 : List (List Nat) := [[w36,w0,w88,w3,w38],[w36,w0,w78,w2,w3,w38],[w160,w36,w0,w2,w3,w38],[w0,w1,w41,w2,w3,w76],[w137,w43,w0,w1,w3,w38],[w160,w0,w1,w88,w3,w38],[w43,w0,w1,w78,w3,w38],[w160,w43,w0,w1,w3,w38],[w0,w1,w2,w3,w38,w282],[w0,w1,w2,w3,w38,w99],[w0,w1,w2,w3,w99],[w0,w72,w41,w2,w3,w38],[w0,w1,w79,w2,w3,w38],[w0,w1,w41,w2,w3,w80],[w0,w102,w41,w2,w3,w38],[w0,w1,w283,w2,w3,w38],[w36,w0,w90,w2,w3,w38],[w36,w0,w1,w2,w3,w284],[w36,w0,w91,w2,w3,w38],[w0,w1,w2,w3,w38,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_0 : LevelN true s33_T 5 s33_d_5_0 := levelStep_fast (nl := 13) (nx := s33_x_4) (decHints s33_P 19 [1297089560902181344,13141]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_1 : List (List Nat) := [[w0,w1,w2,w3,w38,w286],[w36,w0,w106,w2,w3,w38],[w287,w0,w106,w2,w3,w38],[w36,w0,w1,w2,w3,w76],[w36,w0,w187,w2,w3,w38],[w31,w36,w6,w0,w3,w38],[w36,w82,w95,w2,w3,w38],[w36,w82,w96,w2,w3,w38],[w36,w0,w2,w3,w38,w107],[w149,w36,w0,w2,w3,w38],[w31,w36,w82,w0,w2,w38],[w114,w36,w82,w0,w2,w38],[w86,w0,w1,w2,w3,w38],[w36,w0,w72,w2,w3,w38],[w36,w0,w1,w2,w3,w80],[w288,w0,w1,w2,w3,w38],[w89,w98,w0,w1,w2,w38],[w81,w0,w1,w3,w38],[w23,w0,w1,w3,w80],[w137,w59,w0,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_1 : LevelN true s33_T 5 s33_d_5_1 := levelStep_fast (nl := 13) (nx := s33_x_4) (decHints s33_P 26 [6201532222600345139,6207684935219362578]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_2 : List (List Nat) := [[w289,w0,w1,w2,w3,w38],[w59,w0,w2,w3,w38,w121],[w289,w59,w0,w2,w3,w38],[w0,w1,w290,w2,w3,w38],[w0,w1,w2,w3,w38,w83],[w291,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w76,w134],[w137,w0,w1,w2,w3,w76],[w0,w1,w2,w3,w76,w121],[w292,w0,w1,w2,w3,w38],[w195,w0,w1,w2,w3,w76],[w0,w1,w2,w3,w76,w83],[w292,w0,w1,w2,w3,w76],[w126,w9,w0,w1,w3,w134],[w147,w0,w91,w2,w3,w38],[w0,w1,w2,w3,w38,w293],[w294,w0,w1,w2,w3,w38],[w114,w0,w1,w91,w2,w38],[w24,w0,w1,w2,w38,w105],[w132,w0,w1,w2,w3,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_2 : LevelN true s33_T 5 s33_d_5_2 := levelStep_fast (nl := 13) (nx := s33_x_4) (decHints s33_P 12 [93600779219473]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_3 : List (List Nat) := [[w137,w0,w1,w2,w3,w193],[w0,w1,w2,w3,w193,w121],[w147,w0,w1,w2,w3,w193],[w295,w0,w1,w2,w3,w38],[w0,w1,w296,w2,w3,w38],[w0,w296,w2,w3,w38],[w24,w0,w138,w2,w3,w38],[w0,w297,w1,w2,w3,w38],[w24,w268,w1,w2,w3,w38],[w269,w24,w1,w2,w3,w38],[w0,w92,w2,w3,w38,w121],[w0,w1,w2,w3,w38,w123],[w31,w0,w1,w92,w2,w38],[w82,w0,w1,w2,w38,w105],[w125,w0,w1,w2,w3,w38],[w31,w0,w1,w2,w38,w105],[w298,w0,w1,w2,w3,w38],[w27,w269,w1,w2,w3,w38],[w27,w98,w0,w1,w2,w38],[w27,w0,w1,w72,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_3 : LevelN true s33_T 5 s33_d_5_3 := levelStep_fast (nl := 13) (nx := s33_x_4) (decHints s33_P 9 [435324003379]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_4 : List (List Nat) := [[w27,w0,w72,w2,w38],[w226,w0,w1,w2,w3],[w0,w1,w299,w2,w3,w38],[w82,w300,w0,w2,w3,w38],[w0,w72,w2,w3,w38,w134],[w0,w1,w2,w3,w80,w134],[w0,w1,w2,w229,w3,w38],[w126,w31,w0,w1,w3,w134],[w230,w0,w1,w2,w3,w134],[w231,w0,w1,w2,w3,w134],[w195,w0,w1,w2,w3,w134],[w126,w232,w0,w1,w3,w134],[w234,w1,w2,w3,w38,w134],[w0,w1,w2,w3,w301,w38],[w0,w106,w2,w39,w3,w38],[w137,w234,w1,w2,w3,w38],[w137,w0,w296,w2,w3,w38],[w137,w0,w1,w206,w3,w38],[w0,w1,w2,w3,w302,w38],[w137,w226,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_4 : LevelN true s33_T 5 s33_d_5_4 := levelStep_fast (nl := 13) (nx := s33_x_4) (decHints s33_P 30 [1235506596959050598,17667658097569632491,353717]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_5 : List (List Nat) := [[w136,w0,w1,w2,w3,w38],[w303,w0,w1,w2,w3,w38],[w137,w0,w1,w2,w3,w107],[w240,w0,w1,w2,w3,w38],[w241,w0,w1,w2,w3,w38],[w137,w0,w72,w2,w3,w38],[w137,w0,w1,w2,w3,w80],[w137,w180,w1,w2,w3,w38],[w94,w0,w1,w2,w3,w84],[w0,w1,w2,w3,w84],[w31,w94,w0,w1,w3,w38],[w188,w0,w1,w2,w3,w38],[w6,w0,w1,w3,w80],[w145,w0,w1,w2,w3,w38],[w31,w0,w95,w1,w2,w38],[w0,w1,w2,w3,w38,w304],[w114,w96,w0,w1,w2,w38],[w305,w0,w1,w2,w3,w38],[w31,w0,w1,w2,w38,w107],[w306,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_5 : LevelN true s33_T 5 s33_d_5_5 := levelStep_fast (nl := 13) (nx := s33_x_4) (decHints s33_P 31 [575090904249930835,7185406416025680652,5260574]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_6 : List (List Nat) := [[w82,w0,w1,w2,w38,w80],[w82,w0,w1,w2,w80],[w0,w72,w2,w3,w38,w121],[w0,w1,w2,w3,w80,w121],[w0,w1,w2,w3,w38,w307],[w247,w0,w1,w2,w3,w38],[w248,w0,w1,w2,w3,w38],[w0,w1,w85,w2,w3,w38],[w0,w1,w2,w3,w38,w249],[w126,w98,w0,w1,w3,w38],[w114,w98,w0,w1,w2,w38],[w74,w0,w1,w2,w3,w38],[w308,w0,w1,w2,w3,w38],[w114,w0,w1,w72,w2,w38],[w74,w0,w72,w2,w3,w38],[w0,w72,w75,w2,w3,w38],[w86,w0,w72,w2,w3,w38],[w87,w0,w72,w2,w3,w38],[w0,w72,w2,w3,w38,w307],[w308,w0,w72,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_6 : LevelN true s33_T 5 s33_d_5_6 := levelStep_fast (nl := 13) (nx := s33_x_4) (decHints s33_P 29 [1585321315970808678,1210233891820055603,6]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_7 : List (List Nat) := [[w126,w0,w72,w3,w38],[w114,w0,w72,w2,w38],[w250,w0,w1,w2,w3,w38],[w309,w0,w1,w2,w3,w38],[w250,w0,w1,w2,w3,w80],[w0,w1,w2,w3,w80,w251],[w241,w0,w1,w2,w3,w80],[w252,w0,w1,w2,w3,w80],[w0,w1,w2,w3,w80,w307],[w309,w0,w1,w2,w3,w80],[w31,w195,w0,w1,w3,w38],[w31,w0,w180,w1,w2,w38],[w31,w0,w1,w102,w2,w38],[w253,w0,w1,w2,w3,w38],[w254,w0,w255,w1,w2,w38],[w254,w253,w0,w1,w2,w38],[w310,w0,w2,w3,w38],[w189,w0,w1,w2,w3,w38],[w114,w153,w0,w2,w3,w38],[w153,w0,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_7 : LevelN true s33_T 5 s33_d_5_7 := levelStep_fast (nl := 13) (nx := s33_x_4) (decHints s33_P 43 [6613068102339614225,2412712404410521190,6925410672930738518,9160176]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_8 : List (List Nat) := [[w0,w1,w311,w2,w3,w38],[w312,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_8 : LevelN true s33_T 5 s33_d_5_8 := levelStep_fast (nl := 13) (nx := s33_x_4) (decHints s33_P 7 [53482768]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5 : List (List Nat) := (((s33_d_5_0 ++ s33_d_5_1) ++ (s33_d_5_2 ++ s33_d_5_3)) ++ ((s33_d_5_4 ++ s33_d_5_5) ++ (s33_d_5_6 ++ (s33_d_5_7 ++ s33_d_5_8))))
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := (LevelN_append (LevelN_append (LevelN_append s33_l_5_0 s33_l_5_1) (LevelN_append s33_l_5_2 s33_l_5_3)) (LevelN_append (LevelN_append s33_l_5_4 s33_l_5_5) (LevelN_append s33_l_5_6 (LevelN_append s33_l_5_7 s33_l_5_8))))
def s33_x_5 := toC16 s33_d_5
set_option maxHeartbeats 0 in
theorem s33_n_5 : 162 = s33_d_5.length := by decide +kernel
def s33_d_6_0 : List (List Nat) := [[w36,w0,w41,w2,w3,w38],[w9,w0,w1,w41,w2,w3,w38],[w24,w0,w1,w41,w2,w3,w38],[w137,w0,w1,w41,w2,w3,w38],[w0,w1,w88,w41,w3,w38],[w0,w1,w88,w3,w38],[w43,w0,w1,w41,w2,w3,w38],[w43,w0,w1,w41,w3,w38],[w43,w0,w1,w3,w38],[w0,w1,w78,w41,w2,w3,w38],[w0,w1,w78,w2,w3,w38],[w112,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w159],[w160,w0,w1,w41,w2,w3,w38],[w160,w0,w1,w2,w3,w38],[w31,w0,w1,w41,w2,w3,w38],[w0,w1,w41,w2,w3,w38,w192],[w114,w0,w1,w41,w2,w3,w38],[w313,w36,w0,w1,w2,w3,w38],[w314,w36,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_0 : LevelN true s33_T 6 s33_d_6_0 := levelStep_fast (nl := 162) (nx := s33_x_5) (decHints s33_P 252 [411926192131699939,66191037459073131,6878404104724880903,5971838105978368605,2170822844389643767,898186680867881216,8578760782666659686,434043122106703456,6272481062629920957,13056132506866436875,5963427616496095312,5932648432313333109,9833703756528987580,8666409023300464760,9813962786945873330,9753539455239590147,14779713449835466632,8448139447027187976,112541337367490261,1473043271]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_1 : List (List Nat) := [[w314,w0,w1,w2,w3,w38],[w0,w1,w257,w2,w3,w38],[w0,w1,w2,w3,w38,w315],[w287,w36,w0,w1,w2,w3,w38],[w287,w0,w1,w2,w3,w38],[w9,w36,w0,w1,w2,w3,w38],[w36,w24,w0,w1,w2,w3,w38],[w137,w36,w0,w1,w2,w3,w38],[w36,w6,w0,w2,w3,w38],[w36,w82,w0,w2,w3,w38],[w36,w0,w2,w3,w38,w121],[w31,w36,w0,w1,w2,w3,w38],[w36,w0,w1,w2,w3,w38,w192],[w114,w36,w0,w1,w2,w3,w38],[w89,w0,w1,w2,w3,w38],[w89,w0,w1,w2,w38],[w23,w0,w1,w5,w3,w38],[w31,w23,w0,w1,w3,w38],[w137,w0,w1,w2,w5,w3,w38],[w6,w0,w1,w5,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_1 : LevelN true s33_T 6 s33_d_6_1 := levelStep_fast (nl := 162) (nx := s33_x_5) (decHints s33_P 345 [12894462146167659957,3978741379019527973,6135552120177362293,1953299464343200632,9794346742693826576,8679918967500328072,6269432959057539864,8353090133310128963,8099162179023999346,13817051399353021184,1222521085493528330,8605306809038802807,8225950283257810331,3705477367541035560,4686209762301497713,12338369915772788677,4904934938292319605,7286296432645177393,1105183072504373334,9079787217142046214,1986886231982082,2168202987217944833,4611719107109257472,10446137131488256068,3680303396886155632,34693217]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_2 : List (List Nat) := [[w59,w0,w1,w2,w3,w38],[w59,w0,w2,w3,w38],[w0,w1,w2,w5,w3,w38,w121],[w212,w0,w1,w2,w3,w38],[w0,w1,w90,w2,w3,w38],[w0,w1,w2,w3,w38,w76],[w0,w1,w2,w3,w76],[w0,w1,w2,w259,w3],[w9,w10,w0,w1,w3,w38],[w9,w0,w1,w2,w3,w38,w134],[w137,w9,w0,w1,w2,w3,w38],[w9,w0,w1,w2,w3,w38,w121],[w126,w9,w0,w1,w3,w38],[w0,w260,w1,w2,w3,w38],[w24,w0,w1,w91,w2,w3,w38],[w0,w1,w91,w2,w3,w38],[w27,w24,w0,w1,w2,w38],[w24,w0,w1,w2,w3,w38,w193],[w0,w1,w2,w3,w38,w193],[w221,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_2 : LevelN true s33_T 6 s33_d_6_2 := levelStep_fast (nl := 162) (nx := s33_x_5) (decHints s33_P 375 [8242790394582085635,434036480091892239,2189278286002720047,8841100560429152171,1788759313903352079,4183833003413346831,1302227629184934369,1157707885690226273,17466162434894988817,13904795684351012784,12750572065902428674,1244755904471429875,17430652469101161243,4547261654498442464,16725918084771344816,2171264015976766993,81880828792934886,13845754116761982735,1081162982059209255,1157567701194706732,1231190240116743687,6223996762872287010,4468100795027435523,8589548440272459046,5995699647747765221,4847056216691376626,4982483556497691124,4752176271891494101,6129417051249508851,4563260484250584389,6147419062285841750,10]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_3 : List (List Nat) := [[w262,w24,w0,w1,w2,w3,w38],[w24,w132,w0,w1,w2,w3,w38],[w24,w0,w1,w2,w3,w38,w134],[w137,w24,w0,w1,w2,w3,w38],[w142,w24,w0,w1,w2,w3,w38],[w24,w0,w1,w2,w3,w38,w121],[w147,w24,w0,w1,w2,w3,w38],[w114,w24,w0,w1,w2,w38],[w0,w1,w92,w2,w3,w38],[w27,w0,w1,w2,w3,w38,w105],[w0,w1,w2,w3,w38,w105],[w263,w0,w1,w2,w3,w38],[w27,w0,w264,w1,w2,w3,w38],[w27,w132,w0,w1,w2,w3,w38],[w137,w27,w0,w1,w2,w3,w38],[w82,w27,w0,w1,w2,w38],[w27,w0,w1,w2,w3,w38,w121],[w147,w27,w0,w1,w2,w3,w38],[w31,w27,w0,w1,w2,w38],[w137,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_3 : LevelN true s33_T 6 s33_d_6_3 := levelStep_fast (nl := 162) (nx := s33_x_5) (decHints s33_P 248 [4777550930908628330,11682888573338863061,2256921292766754079,5278082377250187344,8441193905641432053,8238533309449233493,76695605712532535,2284443980932469557,17960991345210238289,6277908200926967649,3987185766291800325,6172844462215070551,6139872197658366613,2262554494546363509,4550985027566925654,17754885199635641645,5072256519653947025,7373925241938359284,4922453099583513957,36119157]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_4 : List (List Nat) := [[w265,w0,w1,w2,w3,w38],[w132,w0,w1,w2,w3,w134],[w137,w0,w1,w2,w3,w38,w134],[w137,w0,w1,w2,w3,w134],[w0,w1,w2,w39,w3,w38,w134],[w82,w0,w1,w2,w3,w38,w134],[w0,w1,w2,w3,w134,w121],[w147,w0,w1,w2,w3,w134],[w300,w0,w1,w2,w3,w38],[w31,w0,w1,w2,w3,w38,w134],[w0,w1,w143,w2,w3,w134],[w126,w0,w1,w2,w3,w134],[w232,w0,w1,w2,w3,w38,w134],[w114,w0,w1,w2,w3,w38,w134],[w0,w1,w2,w228,w3,w38,w134],[w0,w1,w2,w228,w3,w38],[w137,w0,w1,w106,w2,w3,w38],[w0,w1,w106,w2,w3,w38],[w287,w137,w0,w1,w2,w3,w38],[w137,w0,w1,w2,w204,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_4 : LevelN true s33_T 6 s33_d_6_4 := levelStep_fast (nl := 162) (nx := s33_x_5) (decHints s33_P 243 [2458984102607172677,2173113136683110980,12836136517766394359,3951192959937617937,8323645555074421916,8224279296595952098,4972273636441535266,9843895410672304980,9075863142472322079,17573638532586689552,16292882099204395268,2457596439909875985,3387406647313896061,6504416482947985936,1157516522400916516,17043649349919548501,13112288541030167090,3713276460284315784,309873784]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_5 : List (List Nat) := [[w235,w137,w0,w1,w2,w3,w38],[w221,w137,w0,w1,w2,w3,w38],[w137,w0,w1,w2,w236,w3,w38],[w0,w1,w2,w236,w3,w38],[w0,w1,w2,w3,w38,w134],[w137,w142,w0,w1,w2,w3],[w137,w0,w1,w2,w39,w3,w38],[w137,w82,w0,w1,w2,w3,w38],[w137,w31,w0,w1,w2,w3,w38],[w137,w114,w0,w1,w2,w3,w38],[w0,w138,w2,w3,w38],[w0,w1,w267,w3,w38],[w140,w0,w1,w3,w38],[w199,w0,w1,w2,w3,w38],[w199,w0,w1,w2,w38],[w0,w93,w1,w2,w3,w38],[w94,w0,w1,w2,w3,w38],[w0,w1,w187,w2,w3,w38],[w31,w6,w0,w1,w3,w38],[w82,w0,w95,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_5 : LevelN true s33_T 6 s33_d_6_5 := levelStep_fast (nl := 162) (nx := s33_x_5) (decHints s33_P 345 [17876740956168654624,6063016440596918822,2184528417741041465,9450841369512330644,8030557248479568515,4478585911821147940,3411183152692015951,111858751636460626,4991204734618760513,5904749207103689461,16779886543524840951,2189278413412769297,8431580736506434018,6287555448172335759,5927900530646145076,6725938999137228247,13477944628512133,1256838695026165534,1369127432129548595,5703039627214025521,6125018639032012581,17822362217172959266,27039402034554230,1324163851649823811,1751655069105860976,18158553297174613761,1224334039117619286,214069]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_6 : List (List Nat) := [[w0,w95,w1,w2,w3,w38],[w82,w96,w0,w1,w2,w3,w38],[w96,w0,w1,w2,w3,w38],[w82,w0,w1,w2,w3,w38,w107],[w0,w1,w2,w3,w38,w107],[w149,w0,w1,w2,w3,w38],[w31,w82,w0,w1,w2,w38],[w114,w82,w0,w1,w2,w38],[w31,w0,w1,w2,w3,w38,w121],[w0,w268,w1,w2,w3,w38],[w269,w0,w1,w2,w3,w38],[w0,w270,w1,w2,w3,w38],[w0,w97,w1,w2,w3,w38],[w98,w0,w1,w2,w3,w38],[w0,w1,w72,w2,w3,w38],[w0,w72,w2,w3,w38],[w0,w1,w2,w3,w38,w80],[w0,w1,w2,w3,w80],[w0,w1,w2,w271,w3],[w126,w31,w0,w1,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_6 : LevelN true s33_T 6 s33_d_6_6 := levelStep_fast (nl := 162) (nx := s33_x_5) (decHints s33_P 530 [1167636558452483925,17550290732008620801,3843014086224074644,2539383982748926788,17687709130839751023,9443911276621877064,3762906072921601103,3841853079556151540,5776811480797500468,6155342642365354257,5720771120629560112,27096748139136251,3684050074088789551,11886481997286299427,4417781830620702276,2473603750824062543,1168828287372173960,4072136086809494785,9453656446534484240,8439225805020852776,1225914454793082927,8147542045712724512,1459519718421848337,1258317593906906176,17601757585515283955,17753491603239075936,1119992640538875537,4474923707751231236,235379810714542176,6872513745846738995,2166652568068941556,14642042552029803238,13069208609890918881,2766883516673121820,8707489918189641505,3400916891872851489,4620240305563926327,1087544748530143552,8644236550481518104,13569115227830491263,9360272343437121527,16293480181918720286,157171756080111201,6850278515620142849,7070951586236919826,6761989810133]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_7 : List (List Nat) := [[w114,w31,w0,w1,w2,w38],[w0,w1,w2,w272,w3,w38],[w230,w0,w1,w2,w3,w38],[w254,w0,w1,w2,w3,w38],[w254,w0,w1,w2,w38],[w0,w104,w1,w2,w3,w38],[w195,w0,w1,w2,w3,w38],[w0,w1,w2,w196,w3,w38],[w0,w274,w1,w2,w3,w38],[w275,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w277,w38],[w278,w0,w1,w2,w3,w38],[w114,w0,w180,w1,w2,w3,w38],[w0,w180,w1,w2,w3,w38],[w114,w234,w0,w1,w2,w3,w38],[w234,w0,w1,w2,w3,w38],[w114,w0,w1,w102,w2,w3,w38],[w0,w1,w102,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_7 : LevelN true s33_T 6 s33_d_6_7 := levelStep_fast (nl := 162) (nx := s33_x_5) (decHints s33_P 420 [2739760830071832578,7378572255042692160,2585108132407961156,2455944286500302898,1532437807207821313,3323412296266559007,4900761075048730658,16165219037864136704,17710393878737461349,16311477247152611543,3468428153427492353,5771099040733136643,1166435730907538756,153423520143262977,6950725629526365470,2162575546051952501,2766442798434354180,4927467100154502678,7052980627235152390,2689231860707493444,2613571094057288478,6072260841758204482,3124290129805787684,3419768638841169551,8142635089670910837,8585059514009677841,10319247864579514205,4909561448302334200,15151575144156427602,13276144756797797053,10588882131274961154,2399]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6 : List (List Nat) := (((s33_d_6_0 ++ s33_d_6_1) ++ (s33_d_6_2 ++ s33_d_6_3)) ++ ((s33_d_6_4 ++ s33_d_6_5) ++ (s33_d_6_6 ++ s33_d_6_7)))
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := (LevelN_append (LevelN_append (LevelN_append s33_l_6_0 s33_l_6_1) (LevelN_append s33_l_6_2 s33_l_6_3)) (LevelN_append (LevelN_append s33_l_6_4 s33_l_6_5) (LevelN_append s33_l_6_6 s33_l_6_7)))
def s33_x_6 := toC16 s33_d_6
set_option maxHeartbeats 0 in
theorem s33_n_6 : 158 = s33_d_6.length := by decide +kernel
def s33_d_7_0 : List (List Nat) := [[w0,w1,w41,w2,w3,w38],[w36,w0,w1,w2,w3,w38],[w23,w0,w1,w2,w3,w38],[w0,w1,w2,w5,w3,w38],[w9,w0,w1,w2,w3,w38],[w10,w0,w1,w2,w3,w38],[w24,w0,w1,w2,w3,w38],[w27,w0,w1,w2,w3,w38],[w132,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w134],[w137,w0,w1,w2,w3,w38],[w142,w0,w1,w2,w3,w38],[w0,w1,w2,w39,w3,w38],[w6,w0,w1,w2,w3,w38],[w82,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w121],[w147,w0,w1,w2,w3,w38],[w0,w1,w28,w2,w3,w38],[w31,w0,w1,w2,w3,w38],[w0,w1,w143,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7_0 : LevelN true s33_T 7 s33_d_7_0 := levelStep_fast (nl := 158) (nx := s33_x_6) (decHints s33_P 1221 [8480361043522204131,712478258544215852,44220986525987051,14350873543691447740,4327625179389615313,14550814740891776,11189154460314225687,2908200510687865972,1220753057842967347,3527131605929327031,698114227037455075,1262150956246814749,18089500360966913,16149908401194859567,16309334151529893649,1184711691246571521,6985372676296675330,16224234640412574689,11597104465365274866,16222215379825513201,17721964842400694633,1274783887319492113,500428841437880625,1223935713903501692,16212729006198165294,17739546403912978,1230017135000819218,17361447223781679152,1085670838503481344,10232460935966385437,3838269912002920705,1586728035330159167,1293446947269772566,797407273296196821,17590833592834217573,4542757932551716675,2181525979230498998,8698003353107318591,17461649001674793043,5901733388629983123,14120862852482680166,9025063154077754967,2181526010282788895,2315732189182566178,3332421986887409953,18139288870395701282,10223767668762210913,2858169425234176119,2936896586634832671,9787042443170019496,356526411914681459,150591449793229298,1365522120806895951,2494046375158269770,4061181378855105410,15145326362951446274,15692465725005665428,3319013229447834504,17481967849629652031,2679511496965169714,7275897410770510472,2172792765583774242,17303413020371845683,5730533812916576900,6734358216452874793,9377031184018517543,207448169714171618,3548328819693658598,4684043083625063187,136815534959300929,2175584205974105856,9007916250054656,112854986692616992,7125560145700283984,9295473434166499,13093366474529449505,1591459742688986360,3411247903121027840,3332775889139020424,3769011867240859423,17430162427373347918,287719116349780997,17883019677460816880,16395456155816044787,144501161200857899,9836574213593464834,2734285527087329156,81381466117108258,2327864505442509344,2486542452009541378,2314906500695466621,1288135479802077216,216176088737267809,2180270115151479040,1158520630138634305,1233263992074670086,2170576583093589087,1725018424445363251,1085400413982630369,5693942537562365463,17362769526146654501,1539982664068767765,9153108081366987236,17434038228864794627,16145686151985037858,1231030020101899341,7090391015979290640,6]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7_1 : List (List Nat) := [[w0,w1,w2,w3,w38,w192],[w126,w0,w1,w2,w3,w38],[w279,w0,w1,w2,w3,w38],[w0,w1,w2,w258,w3,w38],[w114,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7_1 : LevelN true s33_T 7 s33_d_7_1 := levelStep_fast (nl := 158) (nx := s33_x_6) (decHints s33_P 284 [16293568121422402496,434036810984591889,4473783152939307522,1445959040384781842,3492523920583557136,1263242379308053216,2474276101314133505,1160204738619383855,1612963913271346527,1734759414517825297,9223677787326255889,6925992939812413704,2198291152088604768,4767164828275844706,2464175098029072926,2180129391087854052,17642082044825854562,3879847228748824469,6927428493298368127,1152124488637227361,17446460343502381748,428655768060186404,5054774013897878402,11842]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7 : List (List Nat) := (s33_d_7_0 ++ s33_d_7_1)
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := (LevelN_append s33_l_7_0 s33_l_7_1)
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 25 = s33_d_7.length := rfl
def s33_d_8 : List (List Nat) := [[w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 25) (nx := s33_x_7) (decHints s33_P 40 [935600193933718451,3585863306627099716,5752156572794176461,4615992723276758212,1116]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 8500285921998345474
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (18374966859414961920,6,[4,2,1,0],true) := mkSlice (w := 8) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (17294086455919964160,4,[4,0,1],true) := mkSlice (w := 12) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (4222189076152335,3,[1,0,4],false) := mkSlice (w := 0) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (12297641735351828480,4,[2,1,3],true) := mkSlice (w := 17) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s34_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s34_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s34_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (47851476196393130,3,[4,2,1],true) := mkSlice (w := 1) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (2459565876494606882,3,[4,2,3],true) := mkSlice (w := 1) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (16557098929935,4,[1,0,3],false) := mkSlice (w := 0) s34_B s7_B s7_L (by decide +kernel)
def s34_Z : List SliceD := [(18374966859414961920,6,[4,2,1,0],true),(17294086455919964160,4,[4,0,1],true),(4222189076152335,3,[1,0,4],false),(217020518514230019,4,[0,3,4],false),(12297641735351828480,4,[2,1,3],true),(1085102592571150095,5,[0,1,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(56294136361779,4,[2,0,3],false),(47851476196393130,3,[4,2,1],true),(2459565876494606882,3,[4,2,3],true),(16557098929935,4,[1,0,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(3,0,3)]),(11,[(1,0,2)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(6,[(2,0,1)]),(6,[(0,0,2)]),(0,[(1,0,3)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,8,10,12,16,17,18,21,23,24,26,29,30],[0,2,3,4,5,6,7,9,11,13,14,15,19,25,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,256,1024,4096,65536,131072,262144,2097152,8388608,16777216,67108864,536870912,1073741824]
def s34_QM : List Nat := [1,4,8,16,32,64,128,512,2048,8192,16384,32768,524288,33554432,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 21 21 32767 13 15 32768 (ofL [35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[1,8,4,5,6,0,3,7,11,2,9,12,25,22,21,23],[24,26,27,29,17,36,37,38,41,42,43,10,15,28,30,31],[32,33,34,35,18,39,40,44,45,52,13,14,16,46,47,48],[49,50,51,19,53,54,20,55,56,57,58,59,60,61,62,63]]
def s34_d_5 : List (List Nat) := [[w0,w297,w1,w2,w3,w38],[w269,w24,w1,w2,w3,w38],[w136,w0,w1,w2,w3,w38],[w240,w0,w1,w2,w3,w38],[w137,w0,w72,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 4 [36869]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 5 = s34_d_5.length := rfl
def s34_d_6_0 : List (List Nat) := [[w0,w1,w88,w3,w38],[w43,w0,w1,w3,w38],[w0,w1,w78,w2,w3,w38],[w0,w1,w257,w2,w3,w38],[w9,w36,w0,w1,w2,w3,w38],[w36,w24,w0,w1,w2,w3,w38],[w31,w36,w0,w1,w2,w3,w38],[w89,w0,w1,w2,w3,w38],[w31,w23,w0,w1,w3,w38],[w59,w0,w2,w3,w38],[w0,w1,w2,w3,w76],[w0,w1,w2,w259,w3],[w0,w260,w1,w2,w3,w38],[w24,w0,w1,w91,w2,w3,w38],[w262,w24,w0,w1,w2,w3,w38],[w147,w24,w0,w1,w2,w3,w38],[w0,w1,w2,w39,w3,w38,w134],[w0,w1,w143,w2,w3,w134],[w0,w1,w2,w228,w3,w38],[w0,w1,w2,w236,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6_0 : LevelN true s34_T 6 s34_d_6_0 := levelStep_fast (nl := 5) (nx := s34_x_5) (decHints s34_P 315 [16581750123310490086,16168528347169709621,2458405068162997793,3459740280798987589,2641735376755106082,11029915233174124324,4991972112568104000,671357912987223957,2455362662891405397,16150753252133081905,2473886869415474785,16149386958305878118,2172388815365217833,1576292931703020000,229771915052834846,2455362662891405827,2455115214216181249,2383045858832225201,5899751937760364038,5917782924341682513,13206597159322002722,2675791464843379600,2]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_1 : List (List Nat) := [[w137,w0,w1,w2,w39,w3,w38],[w137,w82,w0,w1,w2,w3,w38],[w137,w31,w0,w1,w2,w3,w38],[w0,w138,w2,w3,w38],[w0,w1,w267,w3,w38],[w140,w0,w1,w3,w38],[w199,w0,w1,w2,w3,w38],[w199,w0,w1,w2,w38],[w94,w0,w1,w2,w3,w38],[w0,w1,w187,w2,w3,w38],[w96,w0,w1,w2,w3,w38],[w31,w0,w1,w2,w3,w38,w121],[w269,w0,w1,w2,w3,w38],[w0,w270,w1,w2,w3,w38],[w98,w0,w1,w2,w3,w38],[w0,w72,w2,w3,w38],[w0,w1,w2,w3,w80],[w0,w1,w2,w271,w3],[w230,w0,w1,w2,w3,w38],[w254,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6_1 : LevelN true s34_T 6 s34_d_6_1 := levelStep_fast (nl := 5) (nx := s34_x_5) (decHints s34_P 362 [2978890027062669383,2513326469397240577,16239428168829493598,2192658998814137857,5919170364652261858,16291016361344450836,2166761514519240209,302829768357581288,7354978066780861504,10388161078936246579,6144598755284090884,6145012171674882868,10912540842820567092,3751851505880212601,13267908041687536384,3751861958229483810,78954917808640768,2455399900808247104,11653904466463628801,16149941428953183712,2169011115644689957,4458596710400004576,1234150507890894403,10597271269168013313,5765508389008722466,1318656212997]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_2 : List (List Nat) := [[w0,w1,w2,w196,w3,w38],[w275,w0,w1,w2,w3,w38],[w278,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6_2 : LevelN true s34_T 6 s34_d_6_2 := levelStep_fast (nl := 5) (nx := s34_x_5) (decHints s34_P 72 [3834259031577453059,4611721225046400565,221010998398563345,2522073040038199568,529005569725013]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6 : List (List Nat) := (s34_d_6_0 ++ (s34_d_6_1 ++ s34_d_6_2))
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := (LevelN_append s34_l_6_0 (LevelN_append s34_l_6_1 s34_l_6_2))
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 43 = s34_d_6.length := rfl
def s34_d_7_0 : List (List Nat) := [[w0,w1,w41,w2,w3,w38],[w36,w0,w1,w2,w3,w38],[w23,w0,w1,w2,w3,w38],[w0,w1,w2,w5,w3,w38],[w9,w0,w1,w2,w3,w38],[w10,w0,w1,w2,w3,w38],[w24,w0,w1,w2,w3,w38],[w27,w0,w1,w2,w3,w38],[w132,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w134],[w137,w0,w1,w2,w3,w38],[w142,w0,w1,w2,w3,w38],[w0,w1,w2,w39,w3,w38],[w6,w0,w1,w2,w3,w38],[w82,w0,w1,w2,w3,w38],[w0,w1,w2,w3,w38,w121],[w147,w0,w1,w2,w3,w38],[w0,w1,w28,w2,w3,w38],[w31,w0,w1,w2,w3,w38],[w0,w1,w143,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7_0 : LevelN true s34_T 7 s34_d_7_0 := levelStep_fast (nl := 43) (nx := s34_x_6) (decHints s34_P 1115 [2386386781682803172,2315891611843838994,1307492106359941890,1252680610503269921,3893088332503990562,1233459725100078967,14009398484680320068,4932255724027912481,2384135364102472770,4482263837037310738,16578650879556334901,7053532156520182321,3617387956247330915,3459647843202107443,4629753206885572654,2748917624018583552,5787653493719314432,4626098279942197248,2585154507285463152,231402282423541836,513601381085744,216225573807463939,3690194326298427952,3684845459961364020,3323658939546068499,144781710729437667,258002024669680981,12793633771037735198,3324752883593931561,2187256461189812233,2820416534640656905,2388356074572031010,2514456794381558062,2442391503852538142,1454121797516415008,1302970830272073747,7931376527979438670,13492241467151622434,2599179715371188609,2531342040913452167,2473228403685204768,2599182971023008338,13557283081817169955,2387489848440263202,9359019957582682897,2382723134837995531,1238846268625719617,1536256532122967488,3320809125240361237,16442099209935040018,12762645188753686577,4624707827563503035,361728343357457230,3684845261600851456,15227606244085941715,16377091835336733494,3333583197431201937,8248184937977695808,4915149043238468978,452363552405221652,4485660127622456672,16437664064838389317,2388281222018262049,7982222838454805521,1535182198382223713,5319051468622546194,5859483513828488769,3157774752547752657,1623132343429382625,4481134625672277526,16375936256858776880,230619395614187091,533461578613555,2165623391922225154,2165899497189795140,5980789871780458449,14275939129232173086,7054047703542749294,41626414795141918,16376041809750307090,1095840625592762467,72077261026820913,0]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_1 : List (List Nat) := [[w0,w1,w2,w3,w38,w192],[w126,w0,w1,w2,w3,w38],[w279,w0,w1,w2,w3,w38],[w0,w1,w2,w258,w3,w38],[w114,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7_1 : LevelN true s34_T 7 s34_d_7_1 := levelStep_fast (nl := 43) (nx := s34_x_6) (decHints s34_P 277 [2454989768659001894,1593714617512493569,3675785501509435414,3620389424662971185,3836561327123608115,3611378815163567925,27552804186955778,157065236321284838,4468696734620651264,3459715686726632709,7017136191235297760,1288050590360809521,1243258621477783582,1445959018612658661,16501242911608872529,6783917879236497425,5990315485825233473,16511638802089975377,5900030350139138577,3182923219230]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7 : List (List Nat) := (s34_d_7_0 ++ s34_d_7_1)
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := (LevelN_append s34_l_7_0 s34_l_7_1)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 25 = s34_d_7.length := rfl
def s34_d_8 : List (List Nat) := [[w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 25) (nx := s34_x_7) (decHints s34_P 40 [8893231968091812788,5099302160593267797,6682133119887496316,15878794804335463109,5]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 9 := lowSearch s34_B s34_l_8 (by decide +kernel)

def stop_T : Nat := 5606784500409241340
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,0,16),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462598732840960,5,[1,0,3,2],true) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (16711935,4,[2,4,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829379609722880,5,[2,3,4,1],false) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966855136706560,5,[0,2,4,1],false) := mkSlice (w := 40) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (67555025218437360,3,[1,5,4],true) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (217020518514230019,4,[5,0,3,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18374686483949813760,6,[1,5,0,2],true) := mkSlice (w := 24) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914691236517205,7,[2,3,5,4,1],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,5,3,0,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (858993459,6,[2,3,0,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (47851476196393130,6,[2,5,4,1],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (12297829382473034410,9,[2,3,5,4,1],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (18374966859414961920,8,[2,0,5,4,1],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (281470681808895,8,[3,5,2,0,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1080880403494997760,4,[5,0,4,1],false) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (2459565876494606882,7,[5,2,3,4],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14355442858917939,4,[5,2,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (280375465148160,5,[2,5,0,1],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (13889313184910721216,4,[5,0,4,3],true) := mkSlice (w := 6) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1229782938247303441,5,[2,3,5,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (65535,5,[3,2,0,1],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374966855153418495,9,[2,0,3,4,1],false) := mkEqSlice (src := 3) (dst := 5) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (93823560602965,4,[3,5,2,1],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17361641481138401520,6,[1,5,0,4,3],true) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (723401728380766730,4,[5,3,4,1],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1431655765,5,[2,3,4,1],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (23925738098196565,6,[2,5,4,1],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (17361641477348724495,5,[2,0,3,4,1],false) := mkEqSlice (src := 2) (dst := 5) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (264913582878960,4,[1,0,5,3],true) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (12297829381041378645,9,[2,3,0,4,1],false) := mkEqSlice (src := 0) (dst := 5) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (12297735558912431445,9,[2,3,5,0,1],false) := mkEqSlice (src := 0) (dst := 4) stop_B s34_B s34_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462598732840960,5,[1,0,3,2],true),(16711935,4,[2,4,1],false),(12297829379609722880,5,[2,3,4,1],false),(18374966855136706560,5,[0,2,4,1],false),(67555025218437360,3,[1,5,4],true),(217020518514230019,4,[5,0,3,4],false),(18374686483949813760,6,[1,5,0,2],true),(6148914691236517205,7,[2,3,5,4,1],false),(3689348814741910323,8,[2,5,3,0,4],false),(858993459,6,[2,3,0,4],false),(47851476196393130,6,[2,5,4,1],false),(12297829382473034410,9,[2,3,5,4,1],false),(18374966859414961920,8,[2,0,5,4,1],false),(281470681808895,8,[3,5,2,0,1],false),(1080880403494997760,4,[5,0,4,1],false),(2459565876494606882,7,[5,2,3,4],false),(14355442858917939,4,[5,2,4],false),(280375465148160,5,[2,5,0,1],false),(13889313184910721216,4,[5,0,4,3],true),(1229782938247303441,5,[2,3,5,4],false),(65535,5,[3,2,0,1],false),(18374966855153418495,9,[2,0,3,4,1],false),(93823560602965,4,[3,5,2,1],false),(17361641481138401520,6,[1,5,0,4,3],true),(723401728380766730,4,[5,3,4,1],false),(1431655765,5,[2,3,4,1],false),(23925738098196565,6,[2,5,4,1],false),(17361641477348724495,5,[2,0,3,4,1],false),(264913582878960,4,[1,0,5,3],true),(12297829381041378645,9,[2,3,0,4,1],false),(12297735558912431445,9,[2,3,5,0,1],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(1,0,2)]),(2,[]),(3,[(3,0,2)]),(4,[]),(5,[(0,1,2)]),(6,[(3,0,3),(1,4,2)]),(1,[]),(7,[]),(8,[(0,2,3)]),(9,[(0,1,2)]),(10,[]),(11,[]),(12,[]),(13,[(0,0,3)]),(14,[]),(9,[(0,1,2),(1,4,0)]),(7,[(2,0,2)]),(10,[(2,0,1),(2,0,3)]),(15,[(1,1,2),(2,4,0)]),(15,[(1,2,3)]),(9,[(0,1,2),(1,4,3)]),(15,[(1,2,3),(1,1,2)]),(10,[(2,0,1),(0,0,2)]),(10,[(2,0,1)]),(16,[(3,0,1)]),(17,[]),(10,[(3,1,2),(1,4,3)]),(11,[(3,2,3),(1,5,4)]),(10,[(2,0,3)]),(6,[(3,1,3),(1,4,2)]),(6,[]),(6,[(3,1,3),(1,4,0)]),(15,[(1,1,2),(3,2,3)]),(12,[(2,0,4),(1,5,1)]),(10,[(1,0,3)]),(15,[(2,2,3),(3,4,1)]),(6,[(3,0,3)]),(3,[]),(15,[(3,0,1),(1,4,2)]),(11,[(0,0,2),(2,5,4)]),(18,[]),(19,[]),(12,[(2,0,1),(1,1,4)]),(12,[(1,1,4),(1,0,4)]),(12,[(1,0,1),(1,5,4)]),(12,[(1,1,4)]),(12,[(3,0,3),(1,1,4)]),(12,[(3,1,2),(1,0,1)]),(8,[(0,2,3),(1,5,0)]),(7,[(0,0,4)]),(11,[(2,0,4)]),(12,[(1,0,1),(2,5,4)]),(6,[(1,2,3),(2,4,0)]),(12,[(1,0,1)]),(10,[(2,2,3)]),(12,[(2,3,4),(1,0,1)]),(12,[(1,1,3),(1,2,4)]),(7,[(2,0,3)]),(10,[(0,0,2)]),(20,[(0,0,2)]),(12,[(1,0,1),(0,5,2)]),(6,[(1,2,3),(0,4,1)]),(12,[(2,0,1),(1,5,4)]),(12,[(2,3,4),(2,0,1)]),(15,[(2,0,2),(1,2,3)]),(12,[(3,1,2),(1,1,3)]),(6,[(2,1,2)]),(13,[(1,2,4),(0,0,3)]),(6,[(1,0,3)]),(12,[(2,0,2),(1,1,3)]),(15,[(3,2,3)]),(12,[(3,1,3),(1,0,4)]),(13,[(0,0,3),(2,2,4)]),(12,[(2,0,4),(3,1,3)]),(13,[(0,0,3),(1,1,4)]),(13,[(0,0,3),(1,1,2)]),(13,[(0,0,3),(3,1,2)]),(21,[(0,1,2),(1,0,4)]),(12,[(1,0,4)]),(21,[(2,0,4),(0,1,2)]),(12,[(2,0,4)]),(12,[(3,1,2),(1,5,0)]),(12,[(1,0,4),(2,5,1)]),(12,[(2,2,4),(1,0,4)]),(11,[(1,0,4)]),(8,[(0,2,3),(2,0,2)]),(8,[(2,2,4),(0,2,3)]),(6,[(3,0,3),(3,4,2)]),(22,[]),(8,[(3,0,2),(0,5,3)]),(12,[(2,2,4),(1,5,0)]),(15,[(0,1,2),(1,4,3)]),(12,[(3,0,2)]),(8,[(0,2,3),(0,0,2)]),(21,[(0,1,2)]),(11,[(1,0,2),(2,5,4)]),(11,[(2,0,2),(1,5,1)]),(11,[(2,0,2),(1,5,4)]),(9,[(3,0,2)]),(13,[]),(9,[]),(20,[(1,1,3)]),(8,[]),(5,[]),(15,[(3,0,1)]),(8,[(2,0,2)]),(8,[(0,0,4)]),(9,[(0,0,1),(1,4,3)]),(23,[]),(13,[(2,2,4),(3,5,3)]),(24,[]),(11,[(0,0,3),(2,5,4)]),(12,[(2,0,4),(3,5,1)]),(7,[(1,2,3)]),(25,[]),(9,[(0,0,1)]),(26,[(2,0,3)]),(13,[(2,2,4),(1,5,1)]),(12,[(2,0,4),(3,5,2)]),(21,[]),(9,[(1,0,3)]),(15,[(1,0,3),(2,4,1)]),(6,[(3,0,1)]),(0,[]),(10,[(2,1,3)]),(23,[(1,3,4)]),(20,[]),(10,[(0,0,1)]),(6,[(0,1,3)]),(21,[(0,0,2),(3,5,3)]),(6,[(2,1,3)]),(10,[(3,0,1)]),(13,[(1,1,2),(2,5,4)]),(7,[(2,0,2),(1,5,4)]),(10,[(2,0,1),(1,4,3)]),(13,[(3,1,2),(1,5,4)]),(27,[]),(11,[(2,0,2)]),(6,[(1,0,2)]),(6,[(1,2,3)]),(11,[(2,0,1)]),(6,[(3,2,3)]),(12,[(2,0,1)]),(12,[(3,1,3)]),(12,[(3,1,2)]),(12,[(2,2,4)]),(13,[(2,1,4),(0,0,3)]),(13,[(0,0,3),(0,0,2)]),(12,[(0,0,2)]),(13,[(0,0,3),(0,1,2)]),(21,[(0,1,2),(0,0,2)]),(11,[(1,0,2)]),(21,[(2,0,2),(0,1,2)]),(13,[(2,1,2),(0,0,3)]),(11,[(1,0,4),(2,0,4)]),(28,[]),(21,[(2,0,4),(1,0,4)]),(11,[(2,2,4),(1,0,4)]),(13,[(1,2,4)]),(21,[(1,0,4)]),(29,[(1,0,4)]),(21,[(2,0,2),(1,0,4)]),(8,[(2,2,4)]),(11,[(1,2,3),(1,0,4)]),(8,[(3,0,3)]),(26,[]),(13,[(2,2,4)]),(21,[(2,0,4)]),(13,[(0,0,2),(2,5,4)]),(13,[(2,2,4),(3,5,0)]),(9,[(3,0,1)]),(15,[(1,1,3)]),(8,[(1,0,4)]),(30,[(2,0,4)]),(11,[(2,0,3),(2,5,4)]),(9,[(2,0,3)]),(15,[(1,0,1)]),(29,[(2,0,4)]),(13,[(3,1,2),(2,5,4)]),(13,[(2,2,4),(0,0,2)]),(8,[(1,0,2)]),(11,[(1,0,3)]),(11,[(1,0,3),(2,0,4)]),(8,[(3,0,4)]),(11,[(2,0,3)]),(10,[(1,0,1)]),(11,[(2,0,4),(1,0,2)]),(11,[(1,2,3),(2,0,4)]),(21,[(2,0,2)]),(6,[(2,0,3)]),(13,[(2,0,4),(3,5,2)]),(6,[(0,0,3)]),(11,[(2,2,4),(1,3,4)]),(11,[(1,3,4),(0,5,0)]),(11,[(1,3,4),(2,5,0)]),(13,[(3,2,4)]),(11,[(0,0,1),(1,2,4)]),(10,[(1,1,3)]),(13,[(1,1,4)]),(11,[(2,2,4),(1,5,0)]),(21,[(2,2,4)]),(11,[(1,0,3),(2,2,4)]),(11,[(2,1,3),(2,2,4)]),(8,[(0,0,2)]),(13,[(0,0,2),(1,5,4)]),(21,[(0,0,2)]),(13,[(0,0,2)]),(13,[(1,1,2)]),(13,[(0,0,2),(1,1,2)]),(13,[(3,1,2)]),(13,[(3,1,2),(0,0,2)]),(11,[(3,0,2),(0,0,1)]),(13,[(2,0,2),(1,5,4)]),(13,[(2,0,2)]),(8,[(3,0,2)]),(11,[(1,0,3),(2,5,4)]),(11,[(1,0,3),(0,0,2)]),(8,[(2,0,4)]),(11,[(0,0,2),(1,5,3)]),(11,[(0,0,2),(1,0,2)]),(11,[(0,0,2),(2,1,3)]),(9,[(2,1,3)]),(11,[(3,0,2),(2,0,2)]),(11,[(3,0,2),(2,1,3)]),(8,[(2,2,4),(1,5,0)]),(6,[(3,1,3)]),(11,[(1,2,3),(2,5,4)]),(11,[(1,2,3),(0,5,0)]),(11,[(1,2,3),(2,5,0)]),(11,[(2,2,3),(1,5,0)]),(11,[(2,2,3),(3,5,0)]),(13,[(2,0,4)]),(11,[(1,3,4)]),(11,[(1,2,4)]),(11,[(2,2,4)]),(11,[(0,0,2)]),(29,[]),(11,[(3,0,2)]),(11,[(1,2,3)]),(11,[(2,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,5,6,7,9,10,11,17,18,19,24,25,27,34,35,39,42,43,46,48,49,51,54,55,56,59,62],[0,1,8,12,13,14,15,20,21,22,23,29,32,33,36,37,40,41,44,45,47,52,53,57,60,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,131072,262144,524288,16777216,33554432,134217728,17179869184,34359738368,549755813888,4398046511104,8796093022208,70368744177664,281474976710656,562949953421312,2251799813685248,18014398509481984,36028797018963968,72057594037927936,576460752303423488,4611686018427387904]
def stop_QM : List Nat := [1,2,256,4096,8192,16384,32768,1048576,2097152,4194304,8388608,536870912,4294967296,8589934592,68719476736,137438953472,1099511627776,2199023255552,17592186044416,35184372088832,140737488355328,4503599627370496,9007199254740992,144115188075855872,1152921504606846976,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 241 241 67108863 29 26 67108864 (ofL [4503599694479361,17592186306560,68719477760,18014398777917444,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,288230380446679104,1125899923619840,4398046576640,256]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,17179869183]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[31,0,38,11,7,15,10,103,8,13,101,109,100,41,4,29],[5,9,3,124,12,35,24,2,37,14,21,1,123,26,81,104],[36,20,69,79,127,42,17,39,98,51,120,92,94,87,88,60],[173,73,117,32,70,99,34,93,129,68,152,115,121,85,138,33],[95,131,16,49,96,110,6,77,149,182,146,80,167,57,71,76],[78,105,185,89,90,91,102,250,84,116,242,256,241,254,258,54],[58,328,243,244,30,40,290,297,86,322,136,154,156,245,247,248],[255,271,46,279,75,296,324,325,326,108,111,147,159,204,216,249],[251,252,253,257,259,260,262,263,265,268,270,67,291,292,298,301],[305,306,319,320,329,163,176,208,19,246,280,281,282,293,302,303],[304,309,311,312,313,315,323,327,335,354,125,128,166,172,184,207],[210,231,261,264,266,269,272,283,284,285,286,287,288,294,299,300],[310,321,330,331,336,339,345,106,349,107,359,118,362,155,158,168],[199,214,215,218,224,267,52,59,61,273,274,275,276,277,278,295],[307,308,314,316,317,318,332,333,334,337,340,341,342,343,344,347],[350,351,352,355,357,361,133,364,140,148,150,160,165,177,186,222],[234,238,240,48,65,289,338,346,348,353,113]]
def stop_d_3 : List (List Nat) := [[w182,w316,w317,w318],[w182,w319,w317,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w320,w321,w322,w3,w38],[w182,w316,w2,w323,w318],[w262,w182,w1,w317,w318],[w182,w319,w2,w323,w318],[w324,w182,w1,w317,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 4 [266078040289583]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 5 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w325,w1,w91,w2,w323,w318],[w24,w1,w326,w2,w323,w318],[w327,w321,w2,w322,w3,w38],[w328,w182,w1,w2,w3,w38],[w329,w321,w2,w322,w3,w38],[w328,w24,w321,w28,w322,w38],[w328,w24,w1,w317,w322,w38],[w328,w24,w1,w2,w330,w38],[w262,w182,w316,w2,w3,w318],[w262,w182,w1,w2,w323,w318],[w30,w262,w182,w1,w2,w318],[w262,w182,w1,w2,w318,w331],[w262,w332,w1,w2,w3,w318],[w333,w329,w2,w39,w3,w38],[w333,w334,w2,w39,w3,w38],[w182,w316,w2,w3,w38,w318],[w182,w319,w2,w3,w38,w318],[w324,w182,w1,w2,w323,w318],[w182,w321,w2,w3,w38,w318],[w182,w1,w2,w335,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 5) (nx := stop_x_4) (decHints stop_P 19 [1420811676643234095,9439297922758865393,3112779076859951]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w182,w1,w2,w38,w318,w336],[w279,w182,w1,w28,w38,w318],[w182,w1,w28,w38,w318,w337],[w182,w1,w2,w38,w318,w338],[w339,w1,w2,w3,w38,w318],[w340,w1,w2,w3,w38,w318],[w182,w341,w2,w3,w38,w318],[w333,w329,w342,w2,w3,w38],[w343,w329,w1,w2,w38,w318],[w279,w329,w1,w28,w38,w318],[w279,w24,w344,w28,w38,w318],[w345,w346,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 5) (nx := stop_x_4) (decHints stop_P 4 [70130447]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 32 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w24,w91,w2,w179,w3,w38,w318],[w24,w1,w2,w347,w3,w38,w318],[w325,w1,w91,w2,w3,w38,w318],[w24,w1,w326,w2,w3,w38,w318],[w348,w1,w91,w2,w3,w38,w318],[w349,w24,w91,w2,w3,w38,w318],[w350,w24,w1,w2,w3,w38,w318],[w329,w1,w91,w2,w3,w38,w318],[w24,w344,w91,w2,w3,w38,w318],[w24,w1,w342,w2,w3,w38,w318],[w351,w1,w91,w2,w3,w38,w318],[w24,w341,w91,w2,w3,w38,w318],[w24,w1,w352,w2,w3,w38,w318],[w353,w261,w1,w2,w3,w38,w318],[w320,w1,w322,w3,w38,w318],[w329,w1,w2,w322,w3,w38,w318],[w328,w327,w1,w2,w322,w3,w38],[w328,w6,w24,w1,w2,w3,w38],[w353,w24,w1,w2,w354,w3,w38],[w328,w353,w24,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 32) (nx := stop_x_5) (decHints stop_P 61 [3942486679227659960,16939922322054414660,12923981023764233096,5024967924723945283,4259216877627851582,15417808483968647924,135391]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w297,w1,w2,w322,w3,w38,w318],[w24,w355,w1,w2,w3,w38,w318],[w328,w147,w24,w1,w2,w3,w38],[w328,w24,w1,w143,w2,w3,w38],[w24,w344,w2,w322,w3,w38,w318],[w328,w24,w1,w2,w356,w3,w38],[w24,w321,w2,w322,w3,w38,w318],[w328,w24,w1,w2,w322,w38,w331],[w328,w329,w1,w2,w322,w3,w38],[w328,w24,w321,w2,w322,w3,w38],[w328,w24,w357,w2,w322,w3,w38],[w358,w328,w24,w1,w2,w322,w38],[w328,w24,w1,w2,w322,w38,w323],[w351,w1,w2,w322,w3,w38,w318],[w24,w341,w2,w322,w3,w38,w318],[w24,w1,w2,w359,w3,w38,w318],[w261,w351,w1,w2,w3,w38,w318],[w261,w24,w341,w2,w3,w38,w318],[w327,w1,w2,w3,w193,w337],[w6,w182,w1,w2,w3,w193,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 32) (nx := stop_x_5) (decHints stop_P 101 [5168221493489528043,14245097582586972081,13891123560708103952,13565474383867201456,14692414076445506363,16463988128489667451,3192684091261662193,3224874180145008305,16938817663410976790,4691361987551104500,3535678735359089601,15973028657]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w182,w1,w2,w3,w193,w318],[w348,w1,w2,w3,w193,w318],[w349,w24,w1,w2,w3,w193,w318],[w329,w1,w2,w3,w193,w318],[w24,w1,w344,w2,w3,w193,w318],[w24,w344,w2,w3,w193,w318],[w6,w262,w182,w1,w2,w3,w318],[w262,w182,w1,w2,w3,w318],[w262,w24,w1,w360,w2,w3,w318],[w349,w262,w24,w1,w2,w3,w318],[w262,w329,w1,w2,w3,w318],[w262,w24,w1,w344,w2,w3,w318],[w262,w24,w344,w2,w3,w318],[w182,w1,w2,w3,w38,w318,w361],[w24,w362,w2,w3,w38,w318],[w182,w2,w39,w3,w38,w318],[w24,w344,w2,w39,w3,w38,w318],[w363,w333,w24,w2,w39,w3,w38],[w364,w333,w24,w2,w39,w3,w38],[w24,w1,w2,w39,w335,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 32) (nx := stop_x_5) (decHints stop_P 163 [1102039659567639347,12903732927552794875,3683860800155979454,10589160648391519025,1012187581411049745,13267068837281448209,3696261173159981059,5713771557009701691,14137137074511347847,221824562725406651,4690411908658938129,16196385011602865483,12949321526505878448,13453729126127170997,14187951512175749941,1243767577829762480,4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w329,w1,w2,w39,w3,w38,w318],[w24,w1,w2,w39,w365,w318],[w334,w1,w2,w39,w3,w38,w318],[w182,w1,w366,w2,w3,w38,w318],[w182,w1,w2,w3,w38,w318,w367],[w114,w6,w182,w1,w2,w38,w318],[w368,w6,w182,w1,w2,w38,w318],[w262,w182,w1,w2,w3,w38,w318],[w369,w182,w1,w2,w3,w38,w318],[w324,w182,w1,w2,w3,w38,w318],[w182,w1,w2,w3,w38,w318,w370],[w371,w182,w1,w2,w3,w38,w318],[w182,w1,w28,w2,w38,w318],[w279,w182,w1,w2,w3,w38,w318],[w182,w1,w2,w3,w38,w318,w337],[w114,w182,w1,w2,w38,w318],[w368,w182,w1,w2,w38,w318],[w372,w182,w1,w2,w3,w38,w318],[w373,w1,w2,w3,w38,w318,w367],[w6,w24,w1,w2,w335,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 32) (nx := stop_x_5) (decHints stop_P 124 [12924111852862058332,6560704912801094458,6647616768617167630,6146214177942123839,13534459285449946035,15280578247350034180,17646709422911845563,6582987177531690928,6579560857272122191,18146328590727560271,13479092657137077127,9211256877726028980,13092901707389577721,13048125062882548,15793661322178139355]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w279,w6,w24,w1,w28,w38,w318],[w6,w24,w1,w28,w38,w318,w337],[w333,w329,w1,w2,w3,w38],[w349,w24,w1,w28,w2,w38,w318],[w24,w1,w28,w143,w38,w318,w337],[w329,w1,w28,w2,w38,w318],[w24,w344,w28,w2,w38,w318],[w363,w279,w24,w1,w28,w38,w318],[w345,w24,w1,w2,w3,w38],[w24,w332,w1,w2,w3,w38,w318],[w262,w329,w1,w2,w3,w38,w318],[w374,w24,w1,w2,w3,w38,w318],[w329,w1,w342,w2,w3,w38,w318],[w374,w329,w1,w2,w3,w38,w318],[w375,w329,w1,w2,w3,w38,w318],[w376,w329,w1,w2,w3,w38,w318],[w147,w329,w1,w2,w3,w38,w318],[w279,w329,w1,w2,w3,w38,w318],[w377,w329,w1,w2,w3,w38],[w378,w24,w1,w2,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 32) (nx := stop_x_5) (decHints stop_P 123 [4877710403351460687,8138619241453473582,13525620247819039761,12975174271126320197,14245102984372155637,6562126260945137856,12890467711422101055,13911676496842649877,1449245666192975100,1482512298025227294,2180046170116857679,2703772471268539]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w147,w24,w344,w2,w3,w38,w318],[w24,w344,w342,w2,w3,w38,w318],[w378,w24,w344,w2,w3,w38,w318],[w262,w24,w344,w2,w3,w38,w318],[w24,w379,w344,w2,w38,w318],[w24,w380,w344,w2,w3,w38,w318],[w381,w24,w344,w2,w3,w38,w318],[w279,w24,w344,w2,w3,w38,w318],[w333,w0,w2,w39,w3,w335,w318],[w333,w0,w2,w39,w3,w365,w318],[w382,w94,w1,w2,w3,w38,w318],[w94,w1,w2,w3,w38,w318,w383],[w384,w1,w2,w3,w38,w318,w367],[w94,w1,w2,w3,w38,w367,w385],[w94,w344,w2,w3,w38,w318],[w384,w1,w366,w2,w3,w38,w318],[w94,w1,w386,w2,w3,w38,w318],[w387,w94,w1,w2,w3,w38,w318],[w94,w1,w2,w3,w38,w318,w388],[w389,w1,w2,w3,w38,w318,w367]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 32) (nx := stop_x_5) (decHints stop_P 51 [12757671951733934288,890318936521707749,14470370927959759628,13913377421946570960,13890609967765851152,24741716720]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w0,w1,w246,w390,w3,w38,w318],[w391,w0,w344,w2,w3,w38],[w0,w1,w2,w392,w3,w38,w318],[w279,w0,w344,w28,w3,w38,w318],[w345,w0,w1,w393,w2,w3,w38],[w345,w27,w1,w2,w3,w38],[w345,w394,w1,w2,w3,w38],[w345,w0,w344,w2,w3,w38],[w345,w395,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 32) (nx := stop_x_5) (decHints stop_P 19 [13988712701791113764,4584865840075]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 129 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w261,w1,w91,w2,w3,w38,w318],[w24,w91,w2,w39,w3,w38,w318],[w24,w1,w2,w396,w3,w38,w318],[w397,w24,w1,w2,w3,w38,w318],[w24,w1,w91,w143,w2,w3,w38,w318],[w279,w24,w1,w91,w2,w3,w38,w318],[w24,w1,w91,w2,w3,w38,w318,w337],[w363,w24,w1,w91,w2,w3,w38,w318],[w372,w24,w1,w91,w2,w3,w38,w318],[w261,w1,w2,w322,w3,w38,w318],[w327,w1,w2,w322,w3,w38,w318],[w6,w24,w1,w2,w322,w3,w38,w318],[w353,w24,w1,w2,w322,w3,w38,w318],[w353,w24,w1,w2,w3,w38,w318],[w147,w24,w1,w2,w322,w3,w38,w318],[w24,w1,w2,w322,w3,w38,w318,w398],[w24,w1,w143,w2,w322,w3,w38,w318],[w363,w24,w1,w2,w322,w3,w38,w318],[w24,w1,w2,w356,w322,w3,w38,w318],[w24,w1,w2,w354,w322,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 129) (nx := stop_x_6) (decHints stop_P 437 [7726834918230801259,12950246153331640427,3329209899371742003,12948427218959070043,16912064072495314614,14103174756228115554,12914832495949033664,13983108103967556659,12950861292923497387,4254789196766573290,10644710287161928507,4257102034048563641,13628138401479652385,11068534703123155802,2182910002488994715,3407910680934431547,18352427609561675441,12460196824578454387,7720287342419719999,4572265451125132895,17558439967061200772,7275658638004632691,248818170181184363,6571766836624625643,3869493164636353603,1099814352970799902,3603711019994924100,3713289253909181236,1240969516167149775,1095293045652868884,3415345644442804104,12948464109585203443,7756598579056391347,12949736466888833039,12686274670978696890,3407888946409247054,3521598560111092914,11478472565644296437,13042059202631562427,6983683099756278831,5120459802036534351,17667404811610628596,17644733958351090498,3401485444020449159,909510608368712516,17644737970602718255,4270612788175500439,12890591807854850532,15705243076731843651,5593255108595135700]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w24,w1,w2,w354,w3,w38],[w328,w24,w1,w2,w322,w3,w38,w318],[w328,w24,w1,w2,w322,w3,w38],[w328,w24,w1,w2,w3,w38],[w372,w24,w1,w2,w322,w3,w38,w318],[w24,w1,w399,w2,w3,w38,w318],[w147,w261,w24,w1,w2,w3,w38,w318],[w261,w24,w1,w2,w3,w38,w318,w398],[w372,w261,w24,w1,w2,w3,w38,w318],[w327,w1,w2,w3,w193,w318],[w24,w1,w2,w39,w3,w193,w318],[w6,w24,w1,w2,w3,w193,w318],[w24,w1,w2,w3,w193,w318,w398],[w24,w1,w2,w3,w193,w318,w337],[w363,w24,w1,w2,w3,w193,w318],[w262,w24,w1,w2,w39,w3,w318],[w6,w262,w24,w1,w2,w3,w318],[w262,w24,w1,w2,w3,w318,w398],[w262,w24,w1,w2,w3,w318,w337],[w363,w262,w24,w1,w2,w3,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 129) (nx := stop_x_6) (decHints stop_P 726 [13106710439221280740,4273156968321317743,4921765607314960607,12983653979297644591,4315842711732389107,4270615587160570495,5637173802547002239,12987049425706925407,17591310539831329723,1349975697740468631,1243339921182301124,13023367528138936699,13554640034518547267,13237261227022704572,12951143911385816903,8871550559896204323,16950400561565372319,12776342725251494319,13020727543219010234,3870961989190729955,1247127724017408915,3521722494026626484,12708090929391516351,2446584955597283086,6824007541690858260,16933608656022241967,4692385972253570788,4591929974658205931,4908837074688921374,6850263050047320547,1433010221592342848,9996496961979814371,13172952763810363563,12948887695583916259,559291032181322682,9995680784294429616,4289761430681730911,15780854093568568491,7852953779460325652,15801843406675340347,1736413719955784779,4764598678500389192,72905446682337201,9817587776277975297,14407321702983041409,3545143526272603060,9169752222291988528,13915982007757209885,5348094133933766,4904731986020811025,13750581756870910365,9289447045833408186,5408325288199895211,12338643874993671227,16089025780285419571,10344406428092643392,12338605461075457200,5167797215735968543,17358199881674345435,11821373649558911793,13240217939971031263,3599577338081481726,13237129130061312484,12975173026372923667,17619350459539960766,4270603540755069745,12971405072837710916,6865659478482681523,2806410500529226817,230040037295618939,3334832034538008577,12772565075780912251,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w24,w1,w2,w39,w3,w38,w318,w361],[w6,w24,w1,w2,w3,w38,w318,w361],[w147,w24,w1,w2,w3,w38,w318,w361],[w24,w1,w143,w2,w3,w38,w318,w361],[w279,w24,w1,w2,w3,w38,w318,w361],[w24,w1,w2,w400,w3,w38,w318],[w320,w24,w1,w2,w3,w38,w318],[w327,w24,w1,w2,w3,w38,w337],[w401,w24,w1,w2,w3,w38,w318],[w6,w24,w2,w39,w3,w38,w318],[w333,w24,w2,w39,w3,w38,w318],[w24,w1,w28,w2,w39,w38,w318],[w363,w24,w1,w2,w39,w3,w38,w318],[w24,w1,w2,w402,w39,w38,w318],[w364,w24,w1,w2,w39,w3,w38,w318],[w114,w24,w1,w2,w39,w38,w318],[w6,w24,w182,w1,w2,w3,w38,w318],[w6,w182,w1,w2,w3,w38,w318],[w24,w182,w1,w2,w3,w38,w318],[w182,w1,w2,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 129) (nx := stop_x_6) (decHints stop_P 578 [17586912888437369612,4689445141006290001,5670572030341398559,12820412471918465041,1247129770637984078,7184055600531025936,4273136785869716331,12686274671060137028,5009203611481674126,13165522197985068050,66209934747059270,4563349873454463211,12992134732796288581,4700422223312475203,9507413564494431156,1244184569886283841,5452570157039432515,13374454335811270763,14128160024106219925,13092176060159867578,6535656405825031669,14533651131990163259,5901323782523695296,17348160789705635131,13105693403599913666,17348814698227746486,923784625452224977,3871606674764311310,12737558236269753259,13093247780952142309,3196213485647909365,5905449764361874432,6572429392171416623,6638576032971756980,886746969510984371,6582915718134185563,4270456655129720095,13000699107382588507,17560574377978295733,13847449209262529568,13051240374104933810,12745979601867191002,1059140656449172179,17561869574101618352,4575927171724382197,6105715426431287546,1104894104140053263,13093442913750601415,5428163217289771989,6104646110787450895,12631272073244646987,7741956807195302134,11068558742855044011,4268076629961534363,1102057810213846347,4680568288719110392,17757582605353327435,8031878630751276976,4682124585688068344,4680572465586100239,17874576880216111887,5408468658566991680,17701105293973238005,13535761419902733168,17802656325247425492,2969218992]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w6,w373,w1,w2,w3,w38,w318],[w6,w24,w1,w2,w3,w38,w318,w367],[w6,w24,w1,w28,w2,w38,w318],[w6,w24,w1,w2,w3,w38,w318,w337],[w114,w6,w24,w1,w2,w38,w318],[w24,w1,w28,w2,w38,w318,w398],[w24,w1,w2,w390,w3,w38,w318],[w24,w403,w1,w2,w3,w38,w318],[w363,w333,w24,w1,w2,w3,w38],[w24,w1,w2,w335,w318],[w24,w1,w28,w2,w38,w318,w337],[w363,w24,w1,w28,w2,w38,w318],[w24,w1,w404,w2,w3,w38,w337],[w348,w24,w1,w2,w3,w38,w318],[w349,w24,w1,w2,w3,w38,w318],[w24,w329,w1,w2,w3,w38,w318],[w329,w1,w2,w3,w38,w318],[w24,w1,w344,w2,w3,w38,w318],[w24,w344,w2,w3,w38,w318],[w363,w377,w24,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 129) (nx := stop_x_6) (decHints stop_P 777 [13020845141588265917,12994960013168727348,6176040071682806244,3837444424471983435,13092867596312595291,4809847450211948853,5425530555337557426,141218766818864731,5363606711578876763,3171308451586256891,17302614523309153516,3797863448803930881,1247127723971892147,6792222994708346036,1450706518076048195,4277112619609953297,2181347518437931867,4785944000946128968,3694142758589381444,13165405999889748921,9548832572351527702,3766253184601208036,1638940891598642067,6072212785584236209,2480151572368335940,16445757448318643051,1563894089101757362,15316475349783567921,1449600602226066928,3403387900031787073,1244036607098729918,4916738908855996737,12923994113438925915,14335210171759673157,4148260624265973339,16552668560678202436,12975174271126320192,4690001475474318069,16433991674115341102,5218321715073979313,16977331701564421252,16445811304789764864,9358826651348201233,3941853300285241231,17776014212461409177,13126638074716026597,4891232637485454259,2181220166330696767,13565992134846306289,7762794119600783681,13382887857139763332,4795139241871847438,8141295645225138980,4917982844063251631,12975313602691031263,4760793305226270457,5273595266804434421,13183181890270598927,17371864336664876020,3395173884965819580,873157486923856713,14770391439894430799,14225797348203685874,1207174781494417616,6598676928040485057,13164328194034021273,3166243564327671221,1207769595542064908,869489564496895871,10200012075229954805,13911835573863903426,1247711010006429888,10168583428708027855,2981174175240151308,5063190865401653492,4885329000653841]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w24,w1,w246,w2,w38,w318],[w6,w94,w2,w39,w3,w38,w318],[w6,w0,w2,w39,w3,w38,w173,w318],[w6,w0,w2,w39,w3,w38,w318,w367],[w114,w6,w0,w2,w39,w3,w38,w318],[w6,w0,w2,w39,w3,w38,w318,w385],[w0,w403,w2,w39,w3,w38,w318],[w0,w344,w2,w39,w3,w38,w318],[w333,w0,w28,w2,w39,w3,w38,w318],[w126,w333,w0,w2,w39,w3,w38,w318],[w363,w333,w0,w2,w39,w3,w38],[w333,w0,w2,w402,w39,w3,w38,w318],[w405,w333,w0,w2,w39,w3,w38,w318],[w364,w333,w0,w2,w39,w3,w38],[w114,w333,w0,w2,w39,w3,w38,w318],[w0,w1,w2,w39,w3,w335,w318],[w0,w1,w2,w39,w3,w365,w318],[w364,w368,w0,w1,w2,w39,w3,w38],[w406,w0,w2,w39,w3,w38,w318],[w6,w94,w1,w2,w3,w38,w173,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 129) (nx := stop_x_6) (decHints stop_P 246 [14250169611779443683,4689406121872831938,4890981631031022304,6371727188229489681,4293637352602680237,7311424869342599707,7060570869764738149,10199892734036498010,17348535462424300587,13915717458187882440,13025002359259679908,13912380963110729202,5482218968651133124,4103371512476910794,4229912543345665567,5827898413245508523,8970058910940583243,4544497250863951875,12337323909013256894,13766743522223721899,559291018298577109,12877635095142647744,558452206537620240,6561481875519208567,33269]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w94,w1,w2,w3,w38,w173,w318],[w174,w94,w1,w2,w3,w38,w318],[w6,w94,w1,w2,w3,w38,w318,w367],[w94,w1,w2,w3,w38,w318,w367],[w407,w94,w1,w2,w3,w38,w318],[w6,w384,w1,w2,w3,w38,w318],[w6,w94,w1,w2,w3,w38,w318,w385],[w94,w1,w2,w3,w38,w192,w318],[w126,w94,w1,w2,w3,w38,w318],[w94,w1,w2,w3,w38,w318,w337],[w363,w94,w1,w2,w3,w38,w318],[w94,w1,w2,w3,w38,w318,w385],[w6,w389,w1,w2,w3,w38,w318],[w6,w0,w2,w408,w3,w38,w318],[w6,w0,w1,w2,w3,w409,w318],[w410,w0,w1,w2,w3,w38,w318,w367],[w0,w1,w187,w2,w3,w38,w318,w367],[w382,w6,w0,w1,w2,w3,w38,w318],[w6,w0,w109,w2,w3,w38,w318],[w6,w0,w1,w2,w3,w38,w318,w383]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 129) (nx := stop_x_6) (decHints stop_P 453 [12961017077397655101,14111683441439528386,4419531746963718645,17579024254372600335,5428327755035996383,6182129116485997525,6668387663927009197,5959883767806082760,5428162817729672901,4432091617879254773,6394877662240961877,15384847445837305013,12924288508904617306,18227392813142291385,4927465018472221515,12741722198372540111,15397216662721507571,14900261087881051987,9364062509590758357,1098127706455495997,5978596014132812506,13066267798893452421,12958363377879825748,6695873841177908562,5408307871641984043,13564140537012769973,6667786766696301957,5428364069693026997,4912116710151375701,4997541298294209724,14559923358259494276,6040911444260013013,16418452147621153579,10287236629139390961,15363102909978749784,12686455852708142931,15362680706108019892,17668946497509994961,3797855924724124641,12901983537050465587,1574853436154511373,12740917598905689073,8133326147389103612,3836218692275500535,8267137561822417212,12715637918607523787,15842451781374031193,1516007164898388853,263303533]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w6,w0,w1,w2,w3,w38,w367,w385],[w6,w0,w344,w2,w3,w38,w318],[w6,w0,w1,w2,w3,w335,w318],[w6,w0,w1,w28,w3,w38,w318,w337],[w387,w6,w0,w1,w2,w3,w38,w318],[w6,w0,w1,w2,w3,w38,w318,w388],[w6,w411,w0,w1,w2,w3,w38,w318],[w6,w0,w1,w386,w2,w3,w38,w318],[w0,w1,w412,w2,w3,w38,w318],[w413,w0,w1,w2,w3,w38,w318],[w82,w0,w344,w2,w3,w38,w318],[w151,w333,w0,w2,w3,w38,w318],[w0,w1,w414,w2,w3,w38,w318],[w114,w0,w1,w2,w390,w3,w38,w318],[w0,w403,w344,w2,w3,w38,w318],[w114,w0,w403,w1,w2,w3,w38,w318],[w0,w1,w2,w415,w3,w38,w318],[w333,w0,w2,w408,w3,w38,w318],[w333,w0,w1,w2,w3,w335,w318],[w416,w0,w1,w2,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 129) (nx := stop_x_6) (decHints stop_P 450 [6155599770415951819,6517144024985754828,17371888825966893863,13215625478273062321,984977514595300532,61699417116095245,13285420215085110747,8924967935669228724,3146992473017884207,10361393996682362039,15326025625707486991,11205151559118163447,10898629981226944952,13382500250858560377,18101017447805466505,13480323834290338199,14013930711724342193,14754561744050465724,12877359867673797116,13984005730394121810,1347335138749624512,16334874205062918593,1347070831296164288,9849620606437470492,3109410007568464027,1953242846257058577,3173558941703143675,2185016324287316672,1525331957939787094,3171308628369889889,4969433810128160043,14178099219878332959,3802378090063828628,4034376931431527321,4742804153407976787,15072161129657710452,16428692595134223152,4674967035804057653,941482192487268564,8690710887545746625,7663129397802785,93752690460443]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w0,w417,w1,w2,w3,w38,w318],[w387,w333,w0,w1,w2,w3,w38],[w418,w0,w1,w2,w3,w38,w318],[w333,w0,w109,w2,w3,w38,w318],[w363,w391,w0,w1,w2,w3,w38],[w363,w333,w394,w1,w2,w3,w38],[w363,w333,w0,w344,w2,w3,w38],[w333,w0,w1,w246,w2,w3,w38,w318],[w0,w1,w404,w2,w3,w335,w318],[w377,w0,w1,w2,w3,w335,w318],[w349,w0,w1,w28,w2,w3,w38,w318],[w0,w344,w28,w2,w3,w38,w318],[w419,w0,w1,w72,w2,w3,w38,w318],[w31,w0,w344,w2,w3,w38,w318],[w0,w1,w420,w2,w3,w38,w318],[w0,w420,w2,w3,w38,w318],[w421,w0,w1,w2,w3,w38,w318],[w0,w1,w404,w2,w3,w38,w388],[w345,w0,w1,w2,w3,w38],[w363,w349,w0,w1,w2,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 129) (nx := stop_x_6) (decHints stop_P 582 [1306544290467121592,122610113712338289,2022416342304453040,18097559140012454428,2449995628115250123,2411848692644515627,7663128363622839,2029734809364858651,5765188664793246492,12760793146287370245,18024010614928673554,2002908362129416729,1894927732914041377,15180732891111009569,5457160796425145290,7071242927013024964,11665064866418046503,13775662119824572694,4902154438509245530,10038757494143991621,15947246646396653900,15372211964420980959,1215479197667414839,16092875427433087025,13128363811607430272,14725574011995766642,14335176970237018335,6402098533675716802,1365429748977309010,16139717944230335009,13071078149110675728,1235412549794368850,13082157388456313026,17370992585581128882,14013930054423096080,18089813264994255121,14659224599638260115,2022428642092196446,8897741837346480402,8897742945776636354,8867906598245306818,1773181860436447611,12682615496269063889,3106941351634600049,5841928053448290850,68169387343171584,17681737600207932363,13310895993909319693,1103589396072589768,13388746356032706032,13160123212129679548,3008603611361073768,13117597841959019147,1171195571131]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w349,w0,w422,w1,w2,w3,w38,w318],[w394,w1,w344,w2,w3,w38,w318],[w394,w344,w2,w3,w38,w318],[w394,w423,w2,w3,w38,w318],[w363,w377,w394,w1,w2,w3,w38],[w363,w377,w0,w344,w2,w3,w38],[w0,w379,w344,w2,w3,w38,w318],[w424,w0,w344,w2,w3,w38,w318],[w363,w345,w0,w1,w2,w3,w38],[w377,w0,w1,w246,w2,w3,w38,w318],[w0,w425,w1,w2,w3,w38,w318],[w426,w0,w1,w2,w3,w38,w318],[w0,w1,w2,w427,w3,w38,w318],[w0,w428,w1,w2,w3,w38,w318],[w0,w1,w2,w429,w3,w38,w318],[w0,w1,w430,w2,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 129) (nx := stop_x_6) (decHints stop_P 477 [17923073888862646841,13236742124681110064,14611120929599752999,17372670452672740188,14827273689650762369,14632700013264446045,2861952191403729170,2861951943332008331,8897724326814986517,6686379577559841553,1928147260389305548,8873723681286728385,2389945485438534267,2932148092724751393,16247599302712566289,5918516264684203297,4952757899826674876,13597816577930157986,1007896753624687292,14031229378724088936,5497807407681165520,2383234313208207537,14757217543252400338,13054575605458567391,13889683077666515746,12836985358313378480,3414256056066842108,3325110500822474658,12835569738143281803,14035952691752086459,32500695106519154,9924165919430483895,7663129773681708,795778330863467291,6655243395888852012,11040300719742830021,11209372747231658419,4446588850050259384,2185010054866957209,15804675341953906765,122610076489143509,13382617334185701808,8418583060829162941,2283800007408170752,4017]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 176 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w24,w1,w91,w2,w3,w38,w318],[w24,w1,w2,w322,w3,w38,w318],[w261,w24,w1,w2,w3,w38,w318],[w24,w1,w2,w3,w193,w318],[w262,w24,w1,w2,w3,w318],[w24,w1,w2,w3,w38,w318,w361],[w327,w24,w1,w2,w3,w38,w318],[w24,w1,w2,w39,w3,w38,w318],[w6,w24,w1,w2,w3,w38,w318],[w24,w1,w2,w3,w38,w318,w398],[w333,w24,w1,w2,w3,w38,w318],[w24,w1,w28,w2,w38,w318],[w24,w1,w404,w2,w3,w38,w318],[w24,w1,w2,w3,w38,w318,w337],[w363,w24,w1,w2,w3,w38,w318],[w377,w24,w1,w2,w3,w38,w318],[w114,w24,w1,w2,w38,w318],[w6,w0,w2,w39,w3,w38,w318],[w333,w0,w2,w39,w3,w38,w318],[w0,w1,w28,w2,w39,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 176) (nx := stop_x_7) (decHints stop_P 1568 [9308710094549556843,17777599350594660408,1057297969190956017,7753909393580279599,12396948225933940409,3765761538117253824,16120650200266522398,3694147086735244160,1005484929186674495,17575439326580592568,6122899022976878785,13166290436877432847,16366915916291338995,3406198516421198065,3693782802970738928,3671476290423339087,4148993079543182132,4255267245740609435,13038549257582605547,16375918600952687695,9571554105977160434,9436615667222940703,4123531113233148731,269852705979990239,9530270175982205701,16731691485353218808,9286330202403322711,4482397628497787598,4270456138081599711,9286191806941180741,16738331599719117631,7203172593015228423,318886909395566444,4026289191426219523,16937669239030973152,17415193199117854782,3599413229500149553,17888089951106499380,9115341759779452149,1654517567953608323,4918248880498368995,9165421401525526891,1302072533598073117,11204481928408544322,5834893870765151503,16938071952178089883,12989617637179910145,11182595398315230278,5671328921653844291,6121210355062095936,5660830143691109096,18424757619500222596,16077345188104043269,4921596497735004560,4481522392522572175,7778269295974559284,17561975019695483662,12745767130909682546,18064413015677335498,13167169880684044038,13899992324431917814,4286366834955658744,14065462418682082230,13744655713606339736,12620128968376351747,3354236081871797028,9563339760028140831,9436528805141675055,2192042416373260107,16964272310772286268,2553336391191605467,6104153528998774309,17786046986207301356,17358761933207980842,15124147955680832434,16412899828685454774,13174084575141058033,5710616287596361437,17960107507568110670,18122803228013892666,6864729840399935158,4544576175747310070,18095781541398517321,1100037280802922822,2212078443046050069,9431808717080357648,12629295874120791147,16952450911724389190,1038997697848411140,7956477316051247076,1089379519480883996,17430061894214897487,11186443279404385382,17426646885239855923,17648463455431105829,400542205855669605,1062626376513691184,13764206004725410800,12704624330571703310,16456072753736009286,3756816158519160753,310383556622063940,5552742965685010496,1102899701180489173,4845660201168109133,18010250040361368390,4724066145336771057,17560580011238887960,4751601206432347222,12029795280094380308,12759858013569513204,8871550186498387779,1807367477303451156,1161562435804706063,12649188757340226027,18063694473774383641,17371584890824434037,5833455718226005840,4558243066322886321,1451020295097763396,13914932034466156719,1101651089870484811,17611031751373680924,13902924376537144710,5319280319322661188,16233665619750359483,12989617637178624065,3694240980345824326,12722639171391344308,5114804611640964031,4879103992446373214,12685202870707445550,17296524520007441161,16149401196469157968,6193252402462604978,4689406115284439520,3455376654882066912,1438256810365238910,13168726270514249637,6254144364814055104,12016342042317856620,5814962370145066860,7929525074838729995,6742134221361336639,12008504012841145338,18061170251407206058,8621761772064791650,13169545022295259639,7841319736615499458,7811145693211521951,13627841866425136842,18062357796043338226,2246119724263601800,3073191198390862523,18262045890504219386,6677548135496152785,6885066198953450667,2112710182084069570,14468200060804682693,12370135470941715128,12327758295408938876,12747651852260208847,13373874726652392650,50142964718158650]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w126,w0,w1,w2,w39,w3,w38,w318],[w363,w0,w1,w2,w39,w3,w38,w318],[w0,w1,w2,w402,w39,w3,w38,w318],[w405,w0,w1,w2,w39,w3,w38,w318],[w0,w1,w2,w3,w38,w318,w431],[w364,w0,w1,w2,w39,w3,w38,w318],[w364,w0,w1,w2,w3,w38,w318],[w114,w0,w1,w2,w39,w3,w38,w318],[w0,w1,w2,w39,w3,w38,w318,w385],[w6,w94,w1,w2,w3,w38,w318],[w94,w1,w2,w3,w38,w318],[w410,w6,w0,w1,w2,w3,w38,w318],[w6,w0,w1,w187,w2,w3,w38,w318],[w6,w0,w1,w2,w3,w38,w173,w318],[w174,w6,w0,w1,w2,w3,w38,w318],[w6,w0,w1,w2,w3,w38,w318,w367],[w0,w1,w2,w3,w38,w318,w367],[w407,w6,w0,w1,w2,w3,w38,w318],[w407,w0,w1,w2,w3,w38,w318],[w6,w0,w1,w28,w2,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 176) (nx := stop_x_7) (decHints stop_P 1488 [17111359403344026748,13315115218113363181,815985495278413770,13045613962635560239,15037720981876210781,13958836709825230798,797590249253044231,18069785042189307052,7456454856623462925,14397685545927253806,14680539292903718615,7306562243802889147,6968412675829048661,13905912619781720843,819849887665098513,12347932692840058362,15620949229330709171,13022923086309216433,8703079539515504832,14607861402154310941,17125971033674398392,2201245501913477455,814038261936436139,14030872676784671564,10136225137254956151,5505581546053872524,1011986638819822347,12735246587978845147,562624223231653824,14654907890154786992,12837431238544111307,9339084786878951708,7096401018275719602,2490756822066170641,1228111268250024827,8868004909767877154,12889750458353187963,14180359823737688081,8187790053668036853,16606754759539620428,8970305878868382193,12667512823963388909,13405915052242526708,13024604419926204064,2381103141669091255,13380801542783809035,15914633054231108377,18164749127355146785,72368892323371387,14757008230762811825,1282156432659238091,12872989100975370956,11678416749704128439,2387102522138131234,12831080483258501921,12877950072669281815,3173542730769607546,12334317231502535691,4230658994679254668,3282152864327840683,11960504240607255135,12682615496216075631,14605429548959996353,14750591562593996280,4569576680612087751,14374498983317077437,13929488952843553399,13958836709588715460,14272296109925662727,13884606172529018820,15487188977291276471,13380457065186650062,17689383863405503218,18084784123586344444,12491313700390523071,17054478373821870783,6893901538199907564,18072733841066808660,13170437201420332192,7806640100714799858,7794442513848953899,3121756689396852011,11598314244444871183,14260712991088506047,15474789900421438710,14616091808264681159,11598969709109172950,13788890498600598991,12511272243996719830,11598950063440122239,14899531222706044077,13722234194719192245,18281435471596523348,17632913189598088075,5425613017183461193,13966184392478642995,11592225700915229155,15259266596416380761,15327213208288435537,14066066931052227415,13788510092474929635,6648989481961578329,8342703067087199307,14107327080326714699,5435083730538220403,12953676081624580597,17347628268763621364,13104068482928835766,2007318846303310333,6677954081412157711,15975910391609646299,7889664274888907637,1070515630262442971,15978127584464167199,14822981097515495862,6755275384614948346,17360730822759726735,11592252200924710429,15804675157881255263,1518273503232449280,3239543154723763697,4319742780234314447,17849933980559125311,2403344444529090459,14611307504122393062,6171914435807625061,4324005143433867447,13138648752802605759,2484715005900713148,1851404000386814411,1596446570854128424,2815338186771867825,2932151987249817871,1354782021559394586,2289995177195452337,12793338000335174681,6153414767577600017,11901621810960854108,15326809186799800735,6682432938906074550,8897799335372087797,11984665007580189013,11176168125124403685,18164744479026874402,72368892323371387,13602397876295700913,14704757607302373980,1596446569511854354,1248195815517792433,12760870040318841483,9028401357765942807,4006299835844249797,14066071603975934423,13097802657229357058,13203494482978584004,15356496776402498738,5421290773528919121,17786039545286875979,12746249082089982737,6373541732180]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w31,w6,w0,w1,w2,w3,w38,w318],[w6,w0,w1,w2,w3,w38,w192,w318],[w126,w6,w0,w1,w2,w3,w38,w318],[w6,w0,w1,w2,w3,w38,w318,w337],[w363,w6,w0,w1,w2,w3,w38,w318],[w114,w6,w0,w1,w2,w3,w38,w318],[w6,w0,w1,w2,w3,w38,w318,w385],[w0,w1,w2,w432,w3,w38,w318],[w0,w433,w1,w2,w3,w38,w318],[w82,w0,w1,w2,w3,w38,w318,w337],[w363,w82,w0,w1,w2,w3,w38,w318],[w333,w0,w2,w3,w38,w121,w318],[w0,w1,w103,w2,w3,w38,w318],[w151,w0,w1,w2,w3,w38,w318],[w434,w0,w1,w2,w3,w38,w318],[w0,w1,w28,w2,w3,w38,w318,w398],[w31,w0,w1,w2,w3,w38,w318,w398],[w363,w0,w1,w2,w3,w38,w398],[w0,w1,w2,w390,w3,w38,w318],[w0,w403,w1,w2,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 176) (nx := stop_x_7) (decHints stop_P 1587 [5430316729421919563,5421290773531636679,13021316050655726555,10616546005454500660,13406637907217755193,1025777661283482684,12749144273217171637,15408996571533741554,12876266331152846261,15842274741765224445,6727545913979133100,17129107952118889911,1292794449410376880,1949408671957908918,14253243794458112119,9060608646976338629,17128512936197152183,2265861840949353968,15804675208605005143,1953242828001499904,15804473998755610901,18242722936764870943,7352983306109922062,2238643005193681707,8001694831521173860,13140567326795173365,7281137499067845472,13174084575376926309,8581456417110472413,16117351513021830741,17678727855697392304,7916162032493935617,13572638782160355509,13519135084347348671,11984396735602564111,12274091713744953845,7052403940135363301,6650458008667751119,5407498742175058780,6926336067207677109,14120989042630937419,3696216779101384076,4344737864976367643,6858353255257458015,14631618790503466170,12744988968617816287,12685996282313931772,7039602439259795901,15824764372046191295,13388551270361520896,7872122607859584445,13047488572883971514,15797503739397455293,9275284643908808118,1134407599710026163,17703895374620569780,2177784487915599680,17488619931434136591,3882299900584733504,12803935196243638131,13429928366038846208,3894447155733793568,1004654470664109918,5756615414498165739,16392310538156626672,361046313029309297,3414487533485366059,2178773950136906429,17491188393046097199,3121756689416793042,868631438279193269,18301831791478026463,7111378093250949135,3031505445523112434,16078624456155738682,8874261917607412081,2534631736494237479,1349675537732375443,12878907839690256323,8636692643528291131,11040054907719770018,14680533852825322179,13527506720359307739,1995392309460540431,11717567782772294331,7812737907480994491,13914822977199434346,11655633712098974737,3128906687427582747,2025612801738546284,14321752943414242321,13915015510461367009,1280864051953868273,8507688652919390492,1302034079081566583,3135996463827128860,16164178505651202971,5963011697066905079,10316429211177431735,10055214559889674942,504878149714305067,16168681679809223431,837109573080550231,13189777468706894008,10417917137660195248,1948658992293195776,12934162972638492171,1006519461382451890,17501185792927304508,13310586057674580023,810085751240203762,1174328978283662110,8180826772665381416,12835665902013455138,10417103038423441936,475471940358080,1236203045603032246,3035744055314770530,12419991804459427296,4022882557782712156,2099190564006311730,4549394420380922098,17780456626007576057,2592736040455610259,2446140409986683681,4120989531644277279,14252417077652226761,12835014808494111429,1302379855087222562,18163898160537598763,2491039402663636917,3108031445482008818,198207395943096914,8223892263853498658,1303561296443807266,14685336153100810017,14704757607302374092,13236825487424166850,2861951982358304295,2453090848230543755,16247785765503466257,836274812551080545,2279373018410627256,1007056722403790330,795842641265692556,10444049167599182006,17344741668345520630,7052841253712043937,11105648765986453003,792828906893449759,12732251702449778864,2262810297886340640,13603217964339437418,14724181210053313209,7060735291904029995,8460799617419693212,6315777157955526138,194135500701119846,11922757927793535749,12008467247994947322,6467931213765956070,6221848089310160294,6989402]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w333,w0,w1,w28,w2,w3,w38,w318],[w31,w333,w0,w1,w2,w3,w38,w318],[w333,w0,w1,w2,w3,w38,w192,w318],[w126,w333,w0,w1,w2,w3,w38,w318],[w363,w333,w0,w1,w2,w3,w38],[w114,w333,w0,w1,w2,w3,w38,w318],[w0,w1,w2,w408,w3,w38,w318],[w0,w1,w2,w3,w335,w318],[w0,w1,w28,w404,w2,w3,w38,w318],[w0,w1,w28,w2,w3,w38,w318,w337],[w363,w0,w1,w28,w2,w3,w38,w318],[w377,w0,w1,w28,w2,w3,w38,w318],[w0,w1,w72,w2,w3,w38,w318],[w31,w0,w1,w404,w2,w3,w38,w318],[w363,w31,w0,w1,w2,w3,w38,w318],[w273,w0,w1,w2,w3,w38,w318],[w0,w1,w404,w2,w3,w38,w192,w318],[w387,w0,w1,w2,w3,w38,w318],[w0,w1,w109,w2,w3,w38,w318],[w0,w1,w2,w3,w38,w318,w388]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 176) (nx := stop_x_7) (decHints stop_P 1485 [18311411763620164477,16282449991248764918,12448203852002611,8024478150091939116,2161568578597352527,18311519479611389863,2459477893988494320,2157733772219322155,2520779961723198647,18101309142800994299,18109866065195379539,2822397397781826246,356278877258052274,8048691867383114747,17532707641367540523,17491983990099909104,17420418906430447505,3111722509235516049,12397844693372702507,13835553594393300753,12804209893573771697,13911338852009402831,12401818661203418609,1281011710867319900,14029096662599145244,16269448332328628449,8048434671115181088,13905725585065189826,18094339331159095745,16080978208086149830,2019004371878133889,17667615990857210914,14198454693091318897,14463804639963889665,12762095009238938049,13961917240535882178,7060732314734536889,4043663408654843058,10027461255790819938,839395952026241990,7545424530898329782,18213327396374629482,14743767018321112832,11684213649322724491,14029316241553406134,18087172064950139065,14966235738243973824,14347390319199636162,13987085638771524273,13913821819035594678,11040699691714420217,13550753841102717363,1355893961745767492,14182330151923728685,13707184318705077809,16422079936912838429,3108875530121232854,14379035705548417821,3133516107109309848,3707433581862988620,5484024283547835212,16282170040865530550,17307436961752997756,17355059925553176664,2157462475524584989,16108121702796746935,15228078800401991297,12718132312219352887,5500334732650460367,18131424176383177486,17678178710800192041,13055584434441133307,5963669265318654575,5919363048042942464,18230852560671298085,13128617248072614863,15140304993473211234,4751873181809647089,14264060266400125903,827390388998054162,10605082267375227103,4304230385157418131,9358282258938311219,1842812485551378984,4303639295911246745,13532115947845845699,5480523730447715259,11357317585857465270,18136430125633223611,11725985965111869376,5918803993030154706,16281031429976734642,3186739989809601803,14627969422801054720,18098835834915836127,17311780940337106219,17730504735872469005,16118998491153254413,1727181250760847916,4603693916229966648,4482137955486075728,2246049310925764895,3707528180270584505,986769702073365363,16079376383278272731,13669889151789771137,15050852042984345789,6680258659060940213,17677243998452889083,1004956306594715131,9153553338354498425,4301548059271048016,6241756330673226649,18136652460673279437,2485348329244572624,2855161158057451307,13529414438649829685,13391969967637515195,1219274897042242491,2669433617124143547,2675713609025043243,3817279313260035003,1971861748080398235,2543170518588269,17477107541375135239,5695658475764700688,6716266416482254339,136752721018293085,13308331577365831470,16132158911986777600,15695290845389453776,15064362130444434909,17920121966719340789,62236605869265168,6340453713216999664,15995657596519714571,15937626504390447371,9366118313825752541,2817144682505280290,8224167213661691378,10447231977367740951,478150573146256,1090453624022130379,2388562387619852465,12831338483510533921,13280073149502512640,3110664197516736946,819527089374355532,16210971715270814464,9358246429040702663,125774421220766384,7261823531758455040,10037501050088895115,1332509054037142411,18113366822839484961,14264836148692737811,15572869654223397138,2454998487218386656,18189490041532846514,12682166572648743056,11777]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w126,w0,w1,w404,w2,w3,w38,w318],[w126,w377,w0,w1,w2,w3,w38,w318],[w0,w1,w2,w3,w435,w318],[w0,w1,w404,w2,w3,w38,w337],[w114,w0,w1,w404,w2,w3,w38,w318],[w349,w0,w1,w2,w3,w38,w318,w337],[w349,w0,w1,w2,w3,w38,w318],[w363,w0,w1,w2,w3,w38,w337],[w363,w394,w1,w2,w3,w38,w318],[w363,w0,w1,w344,w2,w3,w38,w318],[w363,w0,w344,w2,w3,w38,w318],[w0,w1,w344,w2,w3,w38,w318],[w0,w344,w2,w3,w38,w318],[w363,w0,w423,w2,w3,w38,w318],[w363,w377,w0,w1,w2,w3,w38],[w363,w0,w1,w2,w436,w3,w38],[w114,w377,w0,w1,w2,w3,w38,w318],[w0,w1,w102,w2,w3,w38,w318],[w0,w1,w2,w437,w3,w38,w318],[w0,w1,w246,w2,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 176) (nx := stop_x_7) (decHints stop_P 1572 [12752880020818451637,2016234953610959631,2157892440396277077,6148248155289506536,13388591790917466565,5764697360870480328,1251390834154478363,14654990672606590293,18425931607002117647,12746892435648429827,5976478050685006383,27286669199367947,1036097645489272335,5859252433312562987,70879875366824545,11991037101812207839,10055242606291837094,13067980841894190598,16126020922398167228,71139195757382864,7305037978274564898,11579329852553783842,840583834933285410,5815644816848842938,2341628312352613899,13677627921827171826,13678786648883461596,13897267090714327823,15059427874351271858,16084557265358748450,17498940607118462416,4148679045793197388,15691017988083866907,1139676984465496252,18271381932614468829,8873886427781861373,7066469006173139579,795889128906367602,7071226601858556385,656947377267585762,1124651934185130255,13215356468676665993,1957712965613556274,2172812804221350027,17503538370659284598,821381794548884134,7545981983208289803,12837372059262806667,16078596188173745136,2477791832369488017,801114213935292950,17057860926524037041,12837431238609062737,815921266864992540,2932151987249816843,5943479513061990689,13238244321094929169,12902568970082300187,1410153526032736793,2426633471653495330,1303986848081777275,18144083486766670219,13556605065539992624,5499664879339752209,2932151987249817005,5943479521383489825,2475042395992001297,2441367854985739025,2389474053018471618,12889973343144518162,13599670340503636776,12851668397747610299,11610599295027980215,15698340353091837426,1302151685497486265,14826450384542902826,8800659422809563677,1302238624593615394,14204032313774383499,1286941507263290829,12851668402281759452,17443024695263438775,2932148092724721693,13236380736683975186,14757669386511847719,14536714548161662157,15910334356025756813,14829453956811467439,11989420749458121324,7165754368508434938,16332008256600324282,2964296982697470561,3100922454949507769,14029316227971839515,12894639310660745396,2837108183085231656,3420235417732312514,17911342532183063206,2160077107089869810,10055397750769394312,3326105081461518127,13937616248466252427,3299487374433239589,12763526464712417634,6254598704352399896,2067758848837798860,12850640152494288065,1302288722759657399,1308490396169908898,12831080483258509858,2157428257673911831,2160798721162130168,2766800230675358297,13886510511114324782,2502701917725435499,6245566943239518987,12837616278285126603,13099717647765671420,5919320402959689056,13509436254815211701,2172901228801653691,8906389008510822326,8897912672572912251,11907160750433418172,15695303875592174422,13236778300678564793,13386258693505011947,3016206392323271607,3214492679934950331,14654980161334698224,18425931607012144655,15005898429569108832,15551837502450938412,1961760814685506802,14791116388359215872,5606174511478806980,4051466715776888269,3242593808290014107,12887246982559247659,3173645947659743938,10407848455849488428,3182955195003596944,4314496321358460384,16392550360286967918,17493966861610639537,10055163638343321885,10416855632987349035,7116163021161562544,9431590963710660140,10305082449427184051,10511168939581730310,386267626808833485,2162996517375007838,10416855632179138587,11386804290545959344,173768234195125]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w1,w2,w3,w438,w38,w318],[w439,w0,w1,w2,w3,w38,w318],[w406,w0,w1,w2,w3,w38,w318],[w0,w1,w440,w2,w3,w38,w318],[w441,w0,w1,w2,w3,w38,w318],[w0,w1,w2,w442,w3,w38,w318],[w0,w1,w443,w2,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 176) (nx := stop_x_7) (decHints stop_P 510 [7341882483332582627,8625091966430918155,13178420604545967778,14060844656523682272,8870725550406908223,12861041556650962976,3711854187812205095,11707028625826225051,14092770370020385403,11083835904025016255,11890908438997742203,3637636546135450454,13236688181653271870,13280314546110476839,2320029558561212,16080959319984282701,3316619689387363985,7695358057590237031,2773668382316421343,16314255197709772386,16203843733486428257,11226213604385488052,382258397402847388,10511292082925227390,7927826609862965711,40694988222385564,2428114318366998960,15123749217963429147,13381559797393759748,814318231332801920,16148500927676811019,7264783503711326642,13596574750887764191,2164908855605988528,16306828384949032416,16203682536992146641,12733940706931040438,7353083416574066185,6776241190951679499,28722591221809638,13122132524056744080,12240813757240647857,9691635793974962784,10045244136237259189,7396698769500624523,2543436714892805,5947878248375574555,16169709052335496034,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 107 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w24,w1,w2,w3,w38,w318],[w0,w1,w2,w39,w3,w38,w318],[w6,w0,w1,w2,w3,w38,w318],[w82,w0,w1,w2,w3,w38,w318],[w0,w1,w2,w3,w38,w121,w318],[w0,w1,w2,w3,w38,w318,w398],[w333,w0,w1,w2,w3,w38,w318],[w0,w1,w28,w2,w3,w38,w318],[w31,w0,w1,w2,w3,w38,w318],[w0,w1,w2,w3,w38,w192,w318],[w126,w0,w1,w2,w3,w38,w318],[w0,w1,w404,w2,w3,w38,w318],[w0,w1,w2,w3,w38,w318,w337],[w363,w0,w1,w2,w3,w38,w318],[w377,w0,w1,w2,w3,w38,w318],[w114,w0,w1,w2,w3,w38,w318],[w0,w1,w2,w436,w3,w38,w318],[w0,w1,w2,w3,w38,w318,w385],[w444,w0,w1,w2,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 107) (nx := stop_x_8) (decHints stop_P 1569 [8284637563805839211,9385479118600539803,5722742478352649823,13976568185444048532,66180250456117099,16790252012309008363,16937679005910926577,17992460516111359600,1099988882849593376,16659650045682809314,832194671311033594,13038125479657255247,17513259567368916747,11651006333901806356,18017681623282413754,13893478032104983572,17072177286041206696,4579967223705934747,14500530317383905142,17364175581339361171,3094447564113702922,17505142002378077103,18223590455623216196,17397143609911557365,1295602918776446919,11800732006412681020,4157837546787827855,12462360776116763000,14065615962235418487,3740554165196422207,16805620136168055552,3434241964261641713,639756382716433915,14546872454007878119,579188091401223686,8582662932267453083,135585040065292059,13310996672254767131,648519315663559592,1946031915536353536,17430901204614946830,14708577122965744732,7821464311490898982,7818982793482610374,2496114010186835867,3055023343927950383,7511772521514284530,14020545933858724346,7039691484234410287,9987696013420689264,7246197670051211175,435190428852678899,7782491460847169978,1006219231912849423,14586146268224724158,11810450290179897206,14082739538074400631,6195451608662230777,17363330354335775174,4051466714539009642,229285899564868507,2662532508418522672,2662523066737031759,6855879681874624256,481606990994546324,4594793341655298864,7418694125369900698,324081706992072079,8323667208437957759,1961653991426463475,11816389629921931744,13231345013985547747,11457291531934167216,10633965714864568822,8001624337117781806,1082727611221577914,698198809036850670,17712857247694953224,504410862928388118,12817322561213159599,13308341060923752929,40532457228972464,12689766069136646288,576472499039633633,2074808641237147,121607124198416823,16654205871146926107,17922276061397859845,16197187948657549169,13310563581624955313,1016407110254089976,16149375975446591119,9987761757522878897,18027628907917801910,16114720661057261312,12007423506472619232,11994957685110923178,7396782673403225766,7624861775928403562,12251680981070341033,15059209663963077403,4587416015536244655,1136029774522002091,12278760978858965613,2472191568530304982,13446619849835478525,13311148401817546928,8274505023907087864,14263095894278077759,13127758391290858251,14114997204832357280,10055168575896561967,3400483837819617819,11180671728629119014,10336568246355227407,18051538685050980599,14020430201703004122,3396198660613806895,3526922412546392022,18065339093433131614,6339019584895593191,17449037696329801514,17485885228981780390,17449392847187278434,10025728748837347992,12008415794114968198,12235608194564098934,12009518807929985891,17784602712545349482,11501187367781125378,7665327134962642169,15595717477008068045,11964906358576299228,16046270070152735243,11171186204733001068,504416142069598640,16797194809177181952,4133805347309355009,6853970528343524601,16263036980678354170,1954164625432618481,10500682360163155742,12936276698111841086,7125539258392852537,440951678938069610,2013966597531772576,17449875979718748467,1959593720424470168,11538338380213990633,14699201612985982923,14636165792316514527,18058035968581094178,1946031891526777511,3166153685233445390,11685167692321501664,16149375794959891440,12699618308749070274,11171654414708179377,14767303659194708096,1945713987178721280,16149482712659517872,750525037435543987,2169360639013559070,16263026149325060278,924416]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 19 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w3,w38,w318]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 19) (nx := stop_x_9) (decHints stop_P 45 [9160174211701894811,1977712971794183983,4970166662955787767,8428010731478982427,9581692951136039471,41924048444956617]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12839959573300310275
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [13, 1]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 14) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127469__k13

theorem PEqualNP.Outside.V_meta_127469__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12839959573300310275 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12839959573300310275 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127469__k13.upper, PEqualNP.Outside.V_meta_127469__k13.lower⟩
