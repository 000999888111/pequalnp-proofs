import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129087__k13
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
abbrev KwD := Unit
abbrev KwM := Unit
def mkKwM (_ : KwD) : KwM := ()
def kwOK (_ : Nat) (_ : KwD) : Bool := true
def kwFast (_ : List Nat) (_ : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (_nd : (l.map W).Nodup) (_size : l.length = k + 1) (_lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD) (_hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := Bool.noConfusion h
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

abbrev DH := decHints
abbrev LS := @levelStep_fast
abbrev LA := @LevelN_append
def Qa : Nat := 0xaaaaaaaaaaaaaaaa
def Qb : Nat := 0xff00ff00ff00ff00
def Qc : Nat := 0xcccccccccccccccc
def Qd : Nat := 0xffffffff00000000
def Qe : Nat := 0xf0f0f0f0f0f0f0f0
def Qf : Nat := 0xffff0000ffff0000
def Qg : Nat := 0xaa00aa00aa00aa00
def Qh : Nat := 0xffaaffaaffaaffaa
def Qi : Nat := 0xfffffffff0f0f0f0
def Qj : Nat := 0xffffffffaa00aa00
def Qk : Nat := 0xfaf0faf0faf0faf0
def Ql : Nat := 0x44cc44cc44cc44cc
def Qm : Nat := 0xffff0000f0f0
def Qn : Nat := 0xffff0000ffffcccc
def Qo : Nat := 0xcccccccc
def Qp : Nat := 0xaa00aa00aa00aa
def Qq : Nat := 0xfffff0f0fffff0f0
def Qr : Nat := 0xc0c0c0c0c0c0c0c
def Qs : Nat := 0xf0f0f0f00000000
def Qt : Nat := 0xffff00000000
def Qu : Nat := 0xffaaffaa
def Qv : Nat := 0xffffffffffff0000
def Qw : Nat := 0xf0f00000f0f0
def Qx : Nat := 0xfffffffffaf0faf0
def Qy : Nat := 0xcccccccc00000000
def Qz : Nat := 0xf0f0f0f0
def QA : Nat := 0xffffc0c0ffffc0c0
def QB : Nat := 0xc0c0c0c0c0c0c0c0
def QC : Nat := 0xf0a0f0a0f0a0f0a
def QD : Nat := 0xffffffff0f0a0f0a
def QE : Nat := 0xfffff0f0ffff0000
def QF : Nat := 0xffffffffaaaaaaaa
def QG : Nat := 0xaaaaaaaa
def QH : Nat := 0xffff0000f0f00000
def QI : Nat := 0xf0f0f0f000000000
def QJ : Nat := 0xf0f0f0f0fcfcfcfc
def QK : Nat := 0xf0f0f0f0f0f0000
def QL : Nat := 0x40c040c040c040c
def QM : Nat := 0x44cc44cc
def QN : Nat := 0xc0c0c0ccccccccc
def QO : Nat := 0xcccccccc00440044
def QP : Nat := 0xfffff0f0
def QQ : Nat := 0xfafafafafafafafa
def QR : Nat := 0xa0a0a0a0a0a0a0a
def QS : Nat := 0xffffffff0a0a0a0a
def QT : Nat := 0xccccccccc0c0c0c0
def QU : Nat := 0xffff0000faf0
def QV : Nat := 0xffff0000ffff0c0c
def QW : Nat := 0xfcfc0000f0f0
def QX : Nat := 0xffffc0c0ffffcccc
def QY : Nat := 0xffff0000ffff44cc
def QZ : Nat := 0xcc88cc88cc88cc88
def Q0 : Nat := 0xffffffffc0c0c0c0
def Q1 : Nat := 0xc0c0c0c
def Q2 : Nat := 0xfcfcfcfcf0f0f0f0
def Q3 : Nat := 0xc0c0c0c0cccccccc
def Q4 : Nat := 0xfffffffffffff0f0
def Q5 : Nat := 0xffffffff0000f0f0
def Q6 : Nat := 0xffff0000fffff0f0
def Q7 : Nat := 0xffff0f0fffff0000
def Q8 : Nat := 0xf0f0fffff0f0f0f0
def Q9 : Nat := 0xcc00cc00cc00cc
def Ka : Nat := 0xccccccccc0c4c0c4
def Kb : Nat := 0xf0f0f0f0fffafffa
def Kc : Nat := 0xf0a0f0a
def Kd : Nat := 0xfffffaf0fffffaf0
def Ke : Nat := 0xfffff0f000000000
def Kf : Nat := 0xcccccccc00cc00cc
def Kg : Nat := 0xfafafafa
def Kh : Nat := 0xc0c4c0c4c0c4c0c4
def Ki : Nat := 0xcc88cc88
def Kj : Nat := 0x55ff000055ff44cc
def Kk : Nat := 0x40c040c
def Kl : Nat := 0xc8c0c8c0c8c0c8c0
def Km : Nat := 0xfaf0faf0
def Kn : Nat := 0xaa00ffffaa00faf0
def Ko : Nat := 0x8888888888888888
def Kp : Nat := 0xf0f0f0f0a0a0a0a
def Kq : Nat := 0xffff0000ffff040c
def Kr : Nat := 0xf0f0f0f0f4fcf4fc
def Ks : Nat := 0xccccccccc8c0c8c0
def Kt : Nat := 0xffff0000faf00000
def Ku : Nat := 0xfaf00000faf0
def Kv : Nat := 0x50f050f0
def Kw : Nat := 0xffffffffffffaa00
def Kx : Nat := 0xaa00faf0aa00faf0
def Ky : Nat := 0xccccccccc0ccc0cc
def Kz : Nat := 0xf0f0f0f0fafafafa
def KA : Nat := 0xf000f000f000f000
def KB : Nat := 0xfff0fff0fff0fff0
def KC : Nat := 0xf000f000f000f0
def KD : Nat := 0x3300330033003300
def KE : Nat := 0x44cccc00440044
def KF : Nat := 0x44cccc0044c0c4
def KG : Nat := 0xffff40c0ffff40c0
def KH : Nat := 0xffffc8c0ffffc8c0
def KI : Nat := 0xc0c0c0c0ffeaffea
def KJ : Nat := 0xc0c0c0c00040004
def KK : Nat := 0xcfcecfce0f0a0f0a
def KL : Nat := 0xffaa0000ffaacc88
def KM : Nat := 0xc0c4c0c4
def KN : Nat := 0xffffffffc0c4c0c4
def KO : Nat := 0xcccccccc0c080c08
def KP : Nat := 0xf0affff0f0a0f0a
def KQ : Nat := 0xf0f0ffaafffa
def KR : Nat := 0xffaa0000ffaa0f0a
def KS : Nat := 0xfcfcfcfcf0f4f0f4
def KT : Nat := 0xc0c0c0c0ccc8ccc8
def KU : Nat := 0x40c040c044cc44cc
def KV : Nat := 0x40c040c040c040c0
def KW : Nat := 0xffffffffc8c0c8c0
def KX : Nat := 0xfefcfefcfaf0faf0
def KY : Nat := 0xfaf0fffffaf0faf0
def KZ : Nat := 0xfffffffffffffaf0
def K0 : Nat := 0xfffffaf0ffff0000
def K1 : Nat := 0xffffffffeac0eac0
def K2 : Nat := 0xfcfcfcfcf8f0f8f0
def K3 : Nat := 0xffffffffaa00faf0
def K4 : Nat := 0xc0c0c0c0c4ccc4cc
def K5 : Nat := 0xffff0000aa00
def K6 : Nat := 0xfffff0f0ffffa000
def K7 : Nat := 0xeac0eac0eac0eac0
def K8 : Nat := 0xaa00aa00faf0faf0
def K9 : Nat := 0xaa00ffffaa00aa00
def Ja : Nat := 0xc0ccccccccc
def Jb : Nat := 0xf0f0f0ff0f0f0f0
def Jc : Nat := 0xc0c0c0c000c000c
def Jd : Nat := 0xc0ccc0cc
def Je : Nat := 0xc0ccc0ccc0ccc0cc
def Jf : Nat := 0x50f050f00000000
def Jg : Nat := 0xcccccccc88008800
def Jh : Nat := 0xf0f0f0f0a000a00
def Ji : Nat := 0x3f3f3f3f00000000
def Jj : Nat := 0xc0c0c0c00000000
def Jk : Nat := 0xf0f00000000
def Jl : Nat := 0xffff0f0f00000000
def Jm : Nat := 0xcccccccc88888888
def Jn : Nat := 0x88888888
def Jo : Nat := 0xcc00cc
def Jp : Nat := 0xfffffffffafafafa
def Jq : Nat := 0xa0a0a0a
def Jr : Nat := 0xffffaa00ffffaa00
def Js : Nat := 0x55ff55ff00000000
def Jt : Nat := 0xaaaaaaaa00000000

def c1_T := 0x6666666666666666
def c1_R := [0,1]
def c1_E := [(0,0,1),(1,0,2)]
theorem c1_B : baseOK c1_T c1_R c1_E = true := by decide +kernel
def c1_Z : List SliceD := []
theorem c1_Z_ok : ∀ s ∈ c1_Z, SliceProp true c1_R c1_T s := by
  intro s hs; unfold c1_Z at hs
  exact absurd hs (by simp)
def c1_C : List (Nat × List (Nat × Nat × Nat)) := []
def c1_t : Tabs := (c1_C.map (mkCut true c1_Z),[],[[]],[1,2],[0,3])
theorem c1_tp : TabsP true c1_R c1_T c1_t := mkTabsP (cutsGood c1_Z_ok (by decide +kernel)) (by decide +kernel)
def c1_PM := [2,4]
def c1_QM := [1,8]
def c1_C16 := toC16 c1_t.cuts
def c1_K16 := toC16 (c1_t.kws.map mkKwM)
theorem c1_cfg : DagCfg true c1_R c1_T c1_E c1_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) c1_PM c1_QM c1_C16 c1_K16 := mkDagCfg c1_B c1_tp (by decide +kernel)
def c1_P : List (List Nat) := []
def c1_d_2 := [[Qa,Qc]]
theorem c1_l_2 : LevelN true c1_T 2 c1_d_2 := LS (nl := 0) (nx := []) (DH c1_P 0 []) c1_cfg (LevelN_nil true c1_T 1) rfl rfl (by decide +kernel)
def c1_x_2 := toC16 c1_d_2
theorem c1_n_2 : 1 = c1_d_2.length := by decide +kernel
theorem c1_L : LowN true c1_R c1_T 3 := lowSearch c1_B c1_l_2 (by decide +kernel)

def c2_T := 0x9898989898989898
def c2_R := [0,1,2]
def c2_E := [(0,2,3),(1,1,3),(2,0,4)]
theorem c2_B : baseOK c2_T c2_R c2_E = true := by decide +kernel
theorem c2_s_0 : SliceProp true c2_R c2_T (240,3,[0,1],true) := mkSlice (w := 4) c2_B c1_B c1_L (by decide +kernel)
def c2_Z : List SliceD := [(240,3,[0,1],true)]
theorem c2_Z_ok : ∀ s ∈ c2_Z, SliceProp true c2_R c2_T s := by
  intro s hs; unfold c2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c2_s_0
  exact absurd hs (by simp)
def c2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c2_t : Tabs := (c2_C.map (mkCut true c2_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem c2_tp : TabsP true c2_R c2_T c2_t := mkTabsP (cutsGood c2_Z_ok (by decide +kernel)) (by decide +kernel)
def c2_PM := [8,16,128]
def c2_QM := [1,2,4,32,64]
def c2_C16 := toC16 c2_t.cuts
def c2_K16 := toC16 (c2_t.kws.map mkKwM)
theorem c2_cfg : DagCfg true c2_R c2_T c2_E c2_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) c2_PM c2_QM c2_C16 c2_K16 := mkDagCfg c2_B c2_tp (by decide +kernel)
def c2_P : List (List Nat) := [[0]]
def c2_d_3 := [[Qa,Qc,Qe]]
theorem c2_l_3 : LevelN true c2_T 3 c2_d_3 := LS (nl := 0) (nx := []) (DH c2_P 2 [480]) c2_cfg (LevelN_nil true c2_T 2) rfl rfl (by decide +kernel)
def c2_x_3 := toC16 c2_d_3
theorem c2_n_3 : 1 = c2_d_3.length := by decide +kernel
theorem c2_L : LowN true c2_R c2_T 4 := lowSearch c2_B c2_l_3 (by decide +kernel)

def c3_T := 0xbebebebebebebebe
def c3_R := [0,1,2]
def c3_E := [(0,0,1),(1,0,2),(2,0,4)]
theorem c3_B : baseOK c3_T c3_R c3_E = true := by decide +kernel
theorem c3_s_0 : SliceProp true c3_R c3_T (85,3,[1,2],false) := mkSlice (w := 0) c3_B c1_B c1_L (by decide +kernel)
def c3_Z : List SliceD := [(85,3,[1,2],false)]
theorem c3_Z_ok : ∀ s ∈ c3_Z, SliceProp true c3_R c3_T s := by
  intro s hs; unfold c3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c3_s_0
  exact absurd hs (by simp)
def c3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c3_t : Tabs := (c3_C.map (mkCut true c3_Z),[],[[]],[1,2,3,4,5,7],[0,6])
theorem c3_tp : TabsP true c3_R c3_T c3_t := mkTabsP (cutsGood c3_Z_ok (by decide +kernel)) (by decide +kernel)
def c3_PM := [2,4,8,16,32,128]
def c3_QM := [1,64]
def c3_C16 := toC16 c3_t.cuts
def c3_K16 := toC16 (c3_t.kws.map mkKwM)
theorem c3_cfg : DagCfg true c3_R c3_T c3_E c3_t 1 1 3 6 2 4 (ofL [1365]) (ofL [4095]) c3_PM c3_QM c3_C16 c3_K16 := mkDagCfg c3_B c3_tp (by decide +kernel)
def c3_P : List (List Nat) := [[0]]
def c3_d_3 := [[Qa,Qc,Qe]]
theorem c3_l_3 : LevelN true c3_T 3 c3_d_3 := LS (nl := 0) (nx := []) (DH c3_P 2 [480]) c3_cfg (LevelN_nil true c3_T 2) rfl rfl (by decide +kernel)
def c3_x_3 := toC16 c3_d_3
theorem c3_n_3 : 1 = c3_d_3.length := by decide +kernel
theorem c3_L : LowN true c3_R c3_T 4 := lowSearch c3_B c3_l_3 (by decide +kernel)

def c4_T := 0x998099809980998
def c4_R := [0,1,2,3]
def c4_E := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem c4_B : baseOK c4_T c4_R c4_E = true := by decide +kernel
theorem c4_s_0 : SliceProp true c4_R c4_T (255,4,[0,1,2],false) := mkSlice (w := 0) c4_B c2_B c2_L (by decide +kernel)
theorem c4_s_1 : SliceProp true c4_R c4_T (65280,4,[2,0,1],true) := mkSlice (w := 8) c4_B c3_B c3_L (by decide +kernel)
theorem c4_s_2 : SliceProp true c4_R c4_T (3855,4,[0,1,3],false) := mkSlice (w := 0) c4_B c2_B c2_L (by decide +kernel)
theorem c4_s_3 : SliceProp true c4_R c4_T (61680,4,[3,0,1],true) := mkSlice (w := 4) c4_B c3_B c3_L (by decide +kernel)
theorem c4_s_4 : SliceProp true c4_R c4_T (4369,3,[2,3],false) := mkSlice (w := 0) c4_B c1_B c1_L (by decide +kernel)
def c4_Z : List SliceD := [(255,4,[0,1,2],false),(65280,4,[2,0,1],true),(3855,4,[0,1,3],false),(61680,4,[3,0,1],true),(4369,3,[2,3],false)]
theorem c4_Z_ok : ∀ s ∈ c4_Z, SliceProp true c4_R c4_T s := by
  intro s hs; unfold c4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c4_s_0
  rcases List.mem_cons.mp hs with rfl | hs; · exact c4_s_1
  rcases List.mem_cons.mp hs with rfl | hs; · exact c4_s_2
  rcases List.mem_cons.mp hs with rfl | hs; · exact c4_s_3
  rcases List.mem_cons.mp hs with rfl | hs; · exact c4_s_4
  exact absurd hs (by simp)
def c4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[]),(3,[]),(2,[])]
def c4_t : Tabs := (c4_C.map (mkCut true c4_Z),[],[[]],[3,4,7,8,11],[0,1,2,5,6,9,10,12,13,14,15])
theorem c4_tp : TabsP true c4_R c4_T c4_t := mkTabsP (cutsGood c4_Z_ok (by decide +kernel)) (by decide +kernel)
def c4_PM := [8,16,128,256,2048]
def c4_QM := [1,2,4,32,64,512,1024,4096,8192,16384,32768]
def c4_C16 := toC16 c4_t.cuts
def c4_K16 := toC16 (c4_t.kws.map mkKwM)
theorem c4_cfg : DagCfg true c4_R c4_T c4_E c4_t 5 5 2047 5 11 2048 (ofL [0x100200400801]) (ofL [0x7fffffffffffff]) c4_PM c4_QM c4_C16 c4_K16 := mkDagCfg c4_B c4_tp (by decide +kernel)
def c4_P : List (List Nat) := [[2,0,1,3,4]]
def c4_d_6 := [[Qa,Qc,Qe,Qb]]
theorem c4_l_6 : LevelN true c4_T 6 c4_d_6 := LS (nl := 0) (nx := []) (DH c4_P 21 [0x21433012214332e0,0x122112]) c4_cfg (LevelN_nil true c4_T 5) rfl rfl (by decide +kernel)
def c4_x_6 := toC16 c4_d_6
theorem c4_n_6 : 1 = c4_d_6.length := by decide +kernel
theorem c4_L : LowN true c4_R c4_T 7 := lowSearch c4_B c4_l_6 (by decide +kernel)

def c5_T := 0x3e3e3e3e3e3e3e3e
def c5_R := [0,1,2]
def c5_E := [(0,0,1),(1,0,2),(2,0,4)]
theorem c5_B : baseOK c5_T c5_R c5_E = true := by decide +kernel
theorem c5_s_0 : SliceProp true c5_R c5_T (85,3,[1,2],false) := mkSlice (w := 0) c5_B c1_B c1_L (by decide +kernel)
def c5_Z : List SliceD := [(85,3,[1,2],false)]
theorem c5_Z_ok : ∀ s ∈ c5_Z, SliceProp true c5_R c5_T s := by
  intro s hs; unfold c5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c5_s_0
  exact absurd hs (by simp)
def c5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c5_t : Tabs := (c5_C.map (mkCut true c5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem c5_tp : TabsP true c5_R c5_T c5_t := mkTabsP (cutsGood c5_Z_ok (by decide +kernel)) (by decide +kernel)
def c5_PM := [2,4,8,16,32]
def c5_QM := [1,64,128]
def c5_C16 := toC16 c5_t.cuts
def c5_K16 := toC16 (c5_t.kws.map mkKwM)
theorem c5_cfg : DagCfg true c5_R c5_T c5_E c5_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) c5_PM c5_QM c5_C16 c5_K16 := mkDagCfg c5_B c5_tp (by decide +kernel)
def c5_P : List (List Nat) := [[0]]
def c5_d_3 := [[Qa,Qc,Qe]]
theorem c5_l_3 : LevelN true c5_T 3 c5_d_3 := LS (nl := 0) (nx := []) (DH c5_P 2 [480]) c5_cfg (LevelN_nil true c5_T 2) rfl rfl (by decide +kernel)
def c5_x_3 := toC16 c5_d_3
theorem c5_n_3 : 1 = c5_d_3.length := by decide +kernel
theorem c5_L : LowN true c5_R c5_T 4 := lowSearch c5_B c5_l_3 (by decide +kernel)

def c6_T := 0xbb80bb80bb80bb8
def c6_R := [0,1,2,3]
def c6_E := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem c6_B : baseOK c6_T c6_R c6_E = true := by decide +kernel
theorem c6_s_0 : SliceProp true c6_R c6_T (43690,4,[1,2,3],false) := mkSlice (w := 1) c6_B c5_B c5_L (by decide +kernel)
theorem c6_s_1 : SliceProp true c6_R c6_T (4369,3,[2,3],false) := mkSlice (w := 0) c6_B c1_B c1_L (by decide +kernel)
def c6_Z : List SliceD := [(43690,4,[1,2,3],false),(4369,3,[2,3],false)]
theorem c6_Z_ok : ∀ s ∈ c6_Z, SliceProp true c6_R c6_T s := by
  intro s hs; unfold c6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c6_s_0
  rcases List.mem_cons.mp hs with rfl | hs; · exact c6_s_1
  exact absurd hs (by simp)
def c6_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def c6_t : Tabs := (c6_C.map (mkCut true c6_Z),[],[[]],[3,4,5,7,8,9,11],[0,1,2,6,10,12,13,14,15])
theorem c6_tp : TabsP true c6_R c6_T c6_t := mkTabsP (cutsGood c6_Z_ok (by decide +kernel)) (by decide +kernel)
def c6_PM := [8,16,32,128,256,512,2048]
def c6_QM := [1,2,4,64,1024,4096,8192,16384,32768]
def c6_C16 := toC16 c6_t.cuts
def c6_K16 := toC16 (c6_t.kws.map mkKwM)
theorem c6_cfg : DagCfg true c6_R c6_T c6_E c6_t 2 2 511 7 9 512 (ofL [0x40201008040201]) (ofL [0xfffffffffffffff,7]) c6_PM c6_QM c6_C16 c6_K16 := mkDagCfg c6_B c6_tp (by decide +kernel)
def c6_P : List (List Nat) := [[0,3,1,2,4,5]]
def c6_d_3 := [[Qa,Qe,0xfcccfcccfcccfccc,Qb],[Qa,Qc,KA,KB]]
theorem c6_l_3 : LevelN true c6_T 3 c6_d_3 := LS (nl := 0) (nx := []) (DH c6_P 0 []) c6_cfg (LevelN_nil true c6_T 2) rfl rfl (by decide +kernel)
def c6_x_3 := toC16 c6_d_3
theorem c6_n_3 : 2 = c6_d_3.length := by decide +kernel
def c6_d_4 := [[Qa,Qc,KA,Qe,Qb],[Qa,Qc,Qe,Qb,KB],[KC,Qa,Qc,Qe,Qb],[0xf000f000f000f00,Qa,Qc,Qe,Qb]]
theorem c6_l_4 : LevelN true c6_T 4 c6_d_4 := LS (nl := 2) (nx := c6_x_3) (DH c6_P 6 [0x110302]) c6_cfg c6_l_3 c6_n_3 rfl (by decide +kernel)
def c6_x_4 := toC16 c6_d_4
theorem c6_n_4 : 4 = c6_d_4.length := by decide +kernel
def c6_d_5 := [[Qa,Qc,Qe,Qb]]
theorem c6_l_5 : LevelN true c6_T 5 c6_d_5 := LS (nl := 4) (nx := c6_x_4) (DH c6_P 7 [0x541303fe02]) c6_cfg c6_l_4 c6_n_4 rfl (by decide +kernel)
def c6_x_5 := toC16 c6_d_5
theorem c6_n_5 : 1 = c6_d_5.length := by decide +kernel
theorem c6_L : LowN true c6_R c6_T 6 := lowSearch c6_B c6_l_5 (by decide +kernel)

def c7_T := 0x2c802c802c802c8
def c7_R := [0,1,2,3]
def c7_E := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem c7_B : baseOK c7_T c7_R c7_E = true := by decide +kernel
theorem c7_s_0 : SliceProp true c7_R c7_T (2570,3,[1,3],false) := mkSlice (w := 1) c7_B c1_B c1_L (by decide +kernel)
def c7_Z : List SliceD := [(2570,3,[1,3],false)]
theorem c7_Z_ok : ∀ s ∈ c7_Z, SliceProp true c7_R c7_T s := by
  intro s hs; unfold c7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c7_s_0
  exact absurd hs (by simp)
def c7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c7_t : Tabs := (c7_C.map (mkCut true c7_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
theorem c7_tp : TabsP true c7_R c7_T c7_t := mkTabsP (cutsGood c7_Z_ok (by decide +kernel)) (by decide +kernel)
def c7_PM := [8,64,128,512]
def c7_QM := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def c7_C16 := toC16 c7_t.cuts
def c7_K16 := toC16 (c7_t.kws.map mkKwM)
theorem c7_cfg : DagCfg true c7_R c7_T c7_E c7_t 1 1 4095 4 12 4096 (ofL [0x1001001001]) (ofL [0xffffffffffff]) c7_PM c7_QM c7_C16 c7_K16 := mkDagCfg c7_B c7_tp (by decide +kernel)
def c7_P : List (List Nat) := [[0,1,2,3,4,5]]
def c7_d_3 := [[0x22aa22aa22aa22aa,Qc,Qe,Qb],[Qa,Qc,0xfcf0fcf0fcf0fcf0,Qb],[0xaa88aa88aa88aa88,Qc,Qe,Qb],[0xf0c0f0c0f0c0f0c,Qa,Qc,Qb],[Q9,KD,Qa,Qe]]
theorem c7_l_3 : LevelN true c7_T 3 c7_d_3 := LS (nl := 0) (nx := []) (DH c7_P 0 []) c7_cfg (LevelN_nil true c7_T 2) rfl rfl (by decide +kernel)
def c7_x_3 := toC16 c7_d_3
theorem c7_n_3 : 5 = c7_d_3.length := by decide +kernel
def c7_d_4 := [[Qa,0xcc00cc00cc00cc00,Qc,Qe,Qb],[Qa,Qc,Qe,Qb,0xffccffccffccffcc],[Q9,Qa,Qc,Qe,Qb],[KD,Qa,Qc,Qe,Qb]]
theorem c7_l_4 : LevelN true c7_T 4 c7_d_4 := LS (nl := 5) (nx := c7_x_3) (DH c7_P 10 [0x5540030210]) c7_cfg c7_l_3 c7_n_3 rfl (by decide +kernel)
def c7_x_4 := toC16 c7_d_4
theorem c7_n_4 : 4 = c7_d_4.length := by decide +kernel
def c7_d_5 := [[Qa,Qc,Qe,Qb]]
theorem c7_l_5 : LevelN true c7_T 5 c7_d_5 := LS (nl := 4) (nx := c7_x_4) (DH c7_P 8 [0x1e0432100fe0]) c7_cfg c7_l_4 c7_n_4 rfl (by decide +kernel)
def c7_x_5 := toC16 c7_d_5
theorem c7_n_5 : 1 = c7_d_5.length := by decide +kernel
theorem c7_L : LowN true c7_R c7_T 6 := lowSearch c7_B c7_l_5 (by decide +kernel)

def c8_T := 0x8898889888988898
def c8_R := [0,1,2,3]
def c8_E := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem c8_B : baseOK c8_T c8_R c8_E = true := by decide +kernel
theorem c8_s_0 : SliceProp true c8_R c8_T (255,4,[0,1,2],false) := mkSlice (w := 0) c8_B c2_B c2_L (by decide +kernel)
def c8_Z : List SliceD := [(255,4,[0,1,2],false)]
theorem c8_Z_ok : ∀ s ∈ c8_Z, SliceProp true c8_R c8_T s := by
  intro s hs; unfold c8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c8_s_0
  exact absurd hs (by simp)
def c8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c8_t : Tabs := (c8_C.map (mkCut true c8_Z),[],[[]],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
theorem c8_tp : TabsP true c8_R c8_T c8_t := mkTabsP (cutsGood c8_Z_ok (by decide +kernel)) (by decide +kernel)
def c8_PM := [8,16,128,2048,32768]
def c8_QM := [1,2,4,32,64,256,512,1024,4096,8192,16384]
def c8_C16 := toC16 c8_t.cuts
def c8_K16 := toC16 (c8_t.kws.map mkKwM)
theorem c8_cfg : DagCfg true c8_R c8_T c8_E c8_t 1 1 2047 5 11 2048 (ofL [0x100200400801]) (ofL [0x7fffffffffffff]) c8_PM c8_QM c8_C16 c8_K16 := mkDagCfg c8_B c8_tp (by decide +kernel)
def c8_P : List (List Nat) := [[0]]
def c8_d_4 := [[Qa,Qc,Qe,Qb]]
theorem c8_l_4 : LevelN true c8_T 4 c8_d_4 := LS (nl := 0) (nx := []) (DH c8_P 2 [2784]) c8_cfg (LevelN_nil true c8_T 3) rfl rfl (by decide +kernel)
def c8_x_4 := toC16 c8_d_4
theorem c8_n_4 : 1 = c8_d_4.length := by decide +kernel
theorem c8_L : LowN true c8_R c8_T 5 := lowSearch c8_B c8_l_4 (by decide +kernel)

def c9_T := 0xeac2eac2eac2eac2
def c9_R := [0,1,2,3]
def c9_E := [(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
theorem c9_B : baseOK c9_T c9_R c9_E = true := by decide +kernel
theorem c9_s_0 : SliceProp true c9_R c9_T (255,4,[1,2,0],false) := mkSlice (w := 0) c9_B c2_B c2_L (by decide +kernel)
def c9_Z : List SliceD := [(255,4,[1,2,0],false)]
theorem c9_Z_ok : ∀ s ∈ c9_Z, SliceProp true c9_R c9_T s := by
  intro s hs; unfold c9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c9_s_0
  exact absurd hs (by simp)
def c9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c9_t : Tabs := (c9_C.map (mkCut true c9_Z),[],[[]],[1,6,7,9,11,13,14,15],[0,2,3,4,5,8,10,12])
theorem c9_tp : TabsP true c9_R c9_T c9_t := mkTabsP (cutsGood c9_Z_ok (by decide +kernel)) (by decide +kernel)
def c9_PM := [2,64,128,512,2048,8192,16384,32768]
def c9_QM := [1,4,8,16,32,256,1024,4096]
def c9_C16 := toC16 c9_t.cuts
def c9_K16 := toC16 (c9_t.kws.map mkKwM)
theorem c9_cfg : DagCfg true c9_R c9_T c9_E c9_t 1 1 255 8 8 256 (ofL [0x101010101010101]) (ofL [0xfffffffffffffff,15]) c9_PM c9_QM c9_C16 c9_K16 := mkDagCfg c9_B c9_tp (by decide +kernel)
def c9_P : List (List Nat) := [[0]]
def c9_d_4 := [[Qa,Qc,Qe,Qb]]
theorem c9_l_4 : LevelN true c9_T 4 c9_d_4 := LS (nl := 0) (nx := []) (DH c9_P 2 [0]) c9_cfg (LevelN_nil true c9_T 3) rfl rfl (by decide +kernel)
def c9_x_4 := toC16 c9_d_4
theorem c9_n_4 : 1 = c9_d_4.length := by decide +kernel
theorem c9_L : LowN true c9_R c9_T 5 := lowSearch c9_B c9_l_4 (by decide +kernel)

def c10_T := 0xaeeaaeeaaeeaaeea
def c10_R := [0,1,2,3]
def c10_E := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem c10_B : baseOK c10_T c10_R c10_E = true := by decide +kernel
theorem c10_s_0 : SliceProp true c10_R c10_T (52428,4,[0,2,3],false) := mkSlice (w := 2) c10_B c3_B c3_L (by decide +kernel)
def c10_Z : List SliceD := [(52428,4,[0,2,3],false)]
theorem c10_Z_ok : ∀ s ∈ c10_Z, SliceProp true c10_R c10_T s := by
  intro s hs; unfold c10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c10_s_0
  exact absurd hs (by simp)
def c10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c10_t : Tabs := (c10_C.map (mkCut true c10_Z),[],[[]],[1,3,5,6,7,9,10,11,13,15],[0,2,4,8,12,14])
set_option maxHeartbeats 0 in
theorem c10_tp : TabsP true c10_R c10_T c10_t := mkTabsP (cutsGood c10_Z_ok (by decide +kernel)) (by decide +kernel)
def c10_PM := [2,8,32,64,128,512,1024,2048,8192,32768]
def c10_QM := [1,4,16,256,4096,16384]
def c10_C16 := toC16 c10_t.cuts
def c10_K16 := toC16 (c10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
theorem c10_cfg : DagCfg true c10_R c10_T c10_E c10_t 1 1 63 10 6 64 (ofL [0x41041041041041]) (ofL [0xfffffffffffffff]) c10_PM c10_QM c10_C16 c10_K16 := mkDagCfg c10_B c10_tp (by decide +kernel)
def c10_P : List (List Nat) := [[0]]
def c10_d_4 := [[Qa,Qc,Qe,Qb]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem c10_l_4 : LevelN true c10_T 4 c10_d_4 := LS (nl := 0) (nx := []) (DH c10_P 2 [2016]) c10_cfg (LevelN_nil true c10_T 3) rfl rfl (by decide +kernel)
def c10_x_4 := toC16 c10_d_4
theorem c10_n_4 : 1 = c10_d_4.length := by decide +kernel
theorem c10_L : LowN true c10_R c10_T 5 := lowSearch c10_B c10_l_4 (by decide +kernel)

def c11_T := 0x2828282828282828
def c11_R := [0,1,2]
def c11_E := [(0,2,3),(1,1,3),(2,1,5)]
theorem c11_B : baseOK c11_T c11_R c11_E = true := by decide +kernel
theorem c11_s_0 : SliceProp true c11_R c11_T (170,3,[1,2],false) := mkSlice (w := 1) c11_B c1_B c1_L (by decide +kernel)
def c11_Z : List SliceD := [(170,3,[1,2],false)]
theorem c11_Z_ok : ∀ s ∈ c11_Z, SliceProp true c11_R c11_T s := by
  intro s hs; unfold c11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c11_s_0
  exact absurd hs (by simp)
def c11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c11_t : Tabs := (c11_C.map (mkCut true c11_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem c11_tp : TabsP true c11_R c11_T c11_t := mkTabsP (cutsGood c11_Z_ok (by decide +kernel)) (by decide +kernel)
def c11_PM := [8,32]
def c11_QM := [1,2,4,16,64,128]
def c11_C16 := toC16 c11_t.cuts
def c11_K16 := toC16 (c11_t.kws.map mkKwM)
theorem c11_cfg : DagCfg true c11_R c11_T c11_E c11_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) c11_PM c11_QM c11_C16 c11_K16 := mkDagCfg c11_B c11_tp (by decide +kernel)
def c11_P : List (List Nat) := [[0]]
def c11_d_3 := [[Qa,Qc,Qe]]
theorem c11_l_3 : LevelN true c11_T 3 c11_d_3 := LS (nl := 0) (nx := []) (DH c11_P 2 [480]) c11_cfg (LevelN_nil true c11_T 2) rfl rfl (by decide +kernel)
def c11_x_3 := toC16 c11_d_3
theorem c11_n_3 : 1 = c11_d_3.length := by decide +kernel
theorem c11_L : LowN true c11_R c11_T 4 := lowSearch c11_B c11_l_3 (by decide +kernel)

def c12_T := 0xaa20aa20aa20aa2
def c12_R := [0,1,2,3]
def c12_E := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
theorem c12_B : baseOK c12_T c12_R c12_E = true := by decide +kernel
theorem c12_s_0 : SliceProp true c12_R c12_T (52428,4,[0,2,3],false) := mkSlice (w := 2) c12_B c11_B c11_L (by decide +kernel)
def c12_Z : List SliceD := [(52428,4,[0,2,3],false)]
theorem c12_Z_ok : ∀ s ∈ c12_Z, SliceProp true c12_R c12_T s := by
  intro s hs; unfold c12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c12_s_0
  exact absurd hs (by simp)
def c12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c12_t : Tabs := (c12_C.map (mkCut true c12_Z),[],[[]],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
theorem c12_tp : TabsP true c12_R c12_T c12_t := mkTabsP (cutsGood c12_Z_ok (by decide +kernel)) (by decide +kernel)
def c12_PM := [2,32,128,512,2048]
def c12_QM := [1,4,8,16,64,256,1024,4096,8192,16384,32768]
def c12_C16 := toC16 c12_t.cuts
def c12_K16 := toC16 (c12_t.kws.map mkKwM)
theorem c12_cfg : DagCfg true c12_R c12_T c12_E c12_t 1 1 2047 5 11 2048 (ofL [0x100200400801]) (ofL [0x7fffffffffffff]) c12_PM c12_QM c12_C16 c12_K16 := mkDagCfg c12_B c12_tp (by decide +kernel)
def c12_P : List (List Nat) := [[0]]
def c12_d_4 := [[Qa,Qc,Qe,Qb]]
theorem c12_l_4 : LevelN true c12_T 4 c12_d_4 := LS (nl := 0) (nx := []) (DH c12_P 2 [2016]) c12_cfg (LevelN_nil true c12_T 3) rfl rfl (by decide +kernel)
def c12_x_4 := toC16 c12_d_4
theorem c12_n_4 : 1 = c12_d_4.length := by decide +kernel
theorem c12_L : LowN true c12_R c12_T 5 := lowSearch c12_B c12_l_4 (by decide +kernel)

def c13_T := 0xabeeabeeabeeabee
def c13_R := [0,1,2,3]
def c13_E := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem c13_B : baseOK c13_T c13_R c13_E = true := by decide +kernel
theorem c13_s_0 : SliceProp true c13_R c13_T (3855,4,[0,1,3],false) := mkSlice (w := 0) c13_B c3_B c3_L (by decide +kernel)
def c13_Z : List SliceD := [(3855,4,[0,1,3],false)]
theorem c13_Z_ok : ∀ s ∈ c13_Z, SliceProp true c13_R c13_T s := by
  intro s hs; unfold c13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c13_s_0
  exact absurd hs (by simp)
def c13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c13_t : Tabs := (c13_C.map (mkCut true c13_Z),[],[[]],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxHeartbeats 0 in
theorem c13_tp : TabsP true c13_R c13_T c13_t := mkTabsP (cutsGood c13_Z_ok (by decide +kernel)) (by decide +kernel)
def c13_PM := [2,4,8,32,64,128,256,512,2048,8192,32768]
def c13_QM := [1,16,1024,4096,16384]
def c13_C16 := toC16 c13_t.cuts
def c13_K16 := toC16 (c13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
theorem c13_cfg : DagCfg true c13_R c13_T c13_E c13_t 1 1 31 11 5 32 (ofL [0x4210842108421]) (ofL [0x7fffffffffffff]) c13_PM c13_QM c13_C16 c13_K16 := mkDagCfg c13_B c13_tp (by decide +kernel)
def c13_P : List (List Nat) := [[0]]
def c13_d_4 := [[Qa,Qc,Qe,Qb]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem c13_l_4 : LevelN true c13_T 4 c13_d_4 := LS (nl := 0) (nx := []) (DH c13_P 2 [2016]) c13_cfg (LevelN_nil true c13_T 3) rfl rfl (by decide +kernel)
def c13_x_4 := toC16 c13_d_4
theorem c13_n_4 : 1 = c13_d_4.length := by decide +kernel
theorem c13_L : LowN true c13_R c13_T 5 := lowSearch c13_B c13_l_4 (by decide +kernel)

def c14_T := 0x2ea02ea02ea02ea
def c14_R := [0,1,2,3]
def c14_E := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem c14_B : baseOK c14_T c14_R c14_E = true := by decide +kernel
def c14_Z : List SliceD := []
theorem c14_Z_ok : ∀ s ∈ c14_Z, SliceProp true c14_R c14_T s := by
  intro s hs; unfold c14_Z at hs
  exact absurd hs (by simp)
def c14_C : List (Nat × List (Nat × Nat × Nat)) := []
def c14_t : Tabs := (c14_C.map (mkCut true c14_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
theorem c14_tp : TabsP true c14_R c14_T c14_t := mkTabsP (cutsGood c14_Z_ok (by decide +kernel)) (by decide +kernel)
def c14_PM := [2,8,32,64,128,512]
def c14_QM := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def c14_C16 := toC16 c14_t.cuts
def c14_K16 := toC16 (c14_t.kws.map mkKwM)
theorem c14_cfg : DagCfg true c14_R c14_T c14_E c14_t 0 0 1023 6 10 1024 (ofL [0x4010040100401]) (ofL [0xfffffffffffffff]) c14_PM c14_QM c14_C16 c14_K16 := mkDagCfg c14_B c14_tp (by decide +kernel)
def c14_P : List (List Nat) := []
def c14_d_4 := [[Qa,Qc,Qe,Qb]]
theorem c14_l_4 : LevelN true c14_T 4 c14_d_4 := LS (nl := 0) (nx := []) (DH c14_P 0 []) c14_cfg (LevelN_nil true c14_T 3) rfl rfl (by decide +kernel)
def c14_x_4 := toC16 c14_d_4
theorem c14_n_4 : 1 = c14_d_4.length := by decide +kernel
theorem c14_L : LowN true c14_R c14_T 5 := lowSearch c14_B c14_l_4 (by decide +kernel)

def c15_T := 0xaad8aad8aad8aad8
def c15_R := [0,1,2,3]
def c15_E := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem c15_B : baseOK c15_T c15_R c15_E = true := by decide +kernel
theorem c15_s_0 : SliceProp true c15_R c15_T (13107,4,[0,3,2],false) := mkSlice (w := 0) c15_B c2_B c2_L (by decide +kernel)
def c15_Z : List SliceD := [(13107,4,[0,3,2],false)]
theorem c15_Z_ok : ∀ s ∈ c15_Z, SliceProp true c15_R c15_T s := by
  intro s hs; unfold c15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c15_s_0
  exact absurd hs (by simp)
def c15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c15_t : Tabs := (c15_C.map (mkCut true c15_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
theorem c15_tp : TabsP true c15_R c15_T c15_t := mkTabsP (cutsGood c15_Z_ok (by decide +kernel)) (by decide +kernel)
def c15_PM := [8,16,64,128,512,2048,8192,32768]
def c15_QM := [1,2,4,32,256,1024,4096,16384]
def c15_C16 := toC16 c15_t.cuts
def c15_K16 := toC16 (c15_t.kws.map mkKwM)
theorem c15_cfg : DagCfg true c15_R c15_T c15_E c15_t 1 1 255 8 8 256 (ofL [0x101010101010101]) (ofL [0xfffffffffffffff,15]) c15_PM c15_QM c15_C16 c15_K16 := mkDagCfg c15_B c15_tp (by decide +kernel)
def c15_P : List (List Nat) := [[0]]
def c15_d_4 := [[Qa,Qc,Qe,Qb]]
theorem c15_l_4 : LevelN true c15_T 4 c15_d_4 := LS (nl := 0) (nx := []) (DH c15_P 2 [1504]) c15_cfg (LevelN_nil true c15_T 3) rfl rfl (by decide +kernel)
def c15_x_4 := toC16 c15_d_4
theorem c15_n_4 : 1 = c15_d_4.length := by decide +kernel
theorem c15_L : LowN true c15_R c15_T 5 := lowSearch c15_B c15_l_4 (by decide +kernel)

def c16_T := 0x606060606060606
def c16_R := [0,1,2]
def c16_E := [(0,0,1),(1,0,2),(2,1,5)]
theorem c16_B : baseOK c16_T c16_R c16_E = true := by decide +kernel
theorem c16_s_0 : SliceProp true c16_R c16_T (15,3,[0,1],false) := mkSlice (w := 0) c16_B c1_B c1_L (by decide +kernel)
def c16_Z : List SliceD := [(15,3,[0,1],false)]
theorem c16_Z_ok : ∀ s ∈ c16_Z, SliceProp true c16_R c16_T s := by
  intro s hs; unfold c16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c16_s_0
  exact absurd hs (by simp)
def c16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c16_t : Tabs := (c16_C.map (mkCut true c16_Z),[],[[]],[1,2],[0,3,4,5,6,7])
theorem c16_tp : TabsP true c16_R c16_T c16_t := mkTabsP (cutsGood c16_Z_ok (by decide +kernel)) (by decide +kernel)
def c16_PM := [2,4]
def c16_QM := [1,8,16,32,64,128]
def c16_C16 := toC16 c16_t.cuts
def c16_K16 := toC16 (c16_t.kws.map mkKwM)
theorem c16_cfg : DagCfg true c16_R c16_T c16_E c16_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) c16_PM c16_QM c16_C16 c16_K16 := mkDagCfg c16_B c16_tp (by decide +kernel)
def c16_P : List (List Nat) := [[0]]
def c16_d_3 := [[Qa,Qc,Qe]]
theorem c16_l_3 : LevelN true c16_T 3 c16_d_3 := LS (nl := 0) (nx := []) (DH c16_P 2 [480]) c16_cfg (LevelN_nil true c16_T 2) rfl rfl (by decide +kernel)
def c16_x_3 := toC16 c16_d_3
theorem c16_n_3 : 1 = c16_d_3.length := by decide +kernel
theorem c16_L : LowN true c16_R c16_T 4 := lowSearch c16_B c16_l_3 (by decide +kernel)

def c17_T := 0xa8eca8eca8eca8ec
def c17_R := [0,1,2,3]
def c17_E := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem c17_B : baseOK c17_T c17_R c17_E = true := by decide +kernel
def c17_Z : List SliceD := []
theorem c17_Z_ok : ∀ s ∈ c17_Z, SliceProp true c17_R c17_T s := by
  intro s hs; unfold c17_Z at hs
  exact absurd hs (by simp)
def c17_C : List (Nat × List (Nat × Nat × Nat)) := []
def c17_t : Tabs := (c17_C.map (mkCut true c17_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
theorem c17_tp : TabsP true c17_R c17_T c17_t := mkTabsP (cutsGood c17_Z_ok (by decide +kernel)) (by decide +kernel)
def c17_PM := [4,8,32,64,128,2048,8192,32768]
def c17_QM := [1,2,16,256,512,1024,4096,16384]
def c17_C16 := toC16 c17_t.cuts
def c17_K16 := toC16 (c17_t.kws.map mkKwM)
theorem c17_cfg : DagCfg true c17_R c17_T c17_E c17_t 0 0 255 8 8 256 (ofL [0x101010101010101]) (ofL [0xfffffffffffffff,15]) c17_PM c17_QM c17_C16 c17_K16 := mkDagCfg c17_B c17_tp (by decide +kernel)
def c17_P : List (List Nat) := []
def c17_d_3 := [[Qa,Qc,Qe,Qb]]
theorem c17_l_3 : LevelN true c17_T 3 c17_d_3 := LS (nl := 0) (nx := []) (DH c17_P 0 []) c17_cfg (LevelN_nil true c17_T 2) rfl rfl (by decide +kernel)
def c17_x_3 := toC16 c17_d_3
theorem c17_n_3 : 1 = c17_d_3.length := by decide +kernel
theorem c17_L : LowN true c17_R c17_T 4 := lowSearch c17_B c17_l_3 (by decide +kernel)

def c18_T := 0x28a028a028a028a
def c18_R := [0,1,2,3]
def c18_E := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem c18_B : baseOK c18_T c18_R c18_E = true := by decide +kernel
def c18_Z : List SliceD := []
theorem c18_Z_ok : ∀ s ∈ c18_Z, SliceProp true c18_R c18_T s := by
  intro s hs; unfold c18_Z at hs
  exact absurd hs (by simp)
def c18_C : List (Nat × List (Nat × Nat × Nat)) := []
def c18_t : Tabs := (c18_C.map (mkCut true c18_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
theorem c18_tp : TabsP true c18_R c18_T c18_t := mkTabsP (cutsGood c18_Z_ok (by decide +kernel)) (by decide +kernel)
def c18_PM := [2,8,128,512]
def c18_QM := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def c18_C16 := toC16 c18_t.cuts
def c18_K16 := toC16 (c18_t.kws.map mkKwM)
theorem c18_cfg : DagCfg true c18_R c18_T c18_E c18_t 0 0 4095 4 12 4096 (ofL [0x1001001001]) (ofL [0xffffffffffff]) c18_PM c18_QM c18_C16 c18_K16 := mkDagCfg c18_B c18_tp (by decide +kernel)
def c18_P : List (List Nat) := []
def c18_d_3 := [[Qa,Qc,Qe,Qb]]
theorem c18_l_3 : LevelN true c18_T 3 c18_d_3 := LS (nl := 0) (nx := []) (DH c18_P 0 []) c18_cfg (LevelN_nil true c18_T 2) rfl rfl (by decide +kernel)
def c18_x_3 := toC16 c18_d_3
theorem c18_n_3 : 1 = c18_d_3.length := by decide +kernel
theorem c18_L : LowN true c18_R c18_T 4 := lowSearch c18_B c18_l_3 (by decide +kernel)

def c19_T := 0xacacacacacacacac
def c19_R := [0,1,2]
def c19_E := [(0,4,5),(1,0,2),(2,1,5)]
theorem c19_B : baseOK c19_T c19_R c19_E = true := by decide +kernel
def c19_Z : List SliceD := []
theorem c19_Z_ok : ∀ s ∈ c19_Z, SliceProp true c19_R c19_T s := by
  intro s hs; unfold c19_Z at hs
  exact absurd hs (by simp)
def c19_C : List (Nat × List (Nat × Nat × Nat)) := []
def c19_t : Tabs := (c19_C.map (mkCut true c19_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem c19_tp : TabsP true c19_R c19_T c19_t := mkTabsP (cutsGood c19_Z_ok (by decide +kernel)) (by decide +kernel)
def c19_PM := [4,8,32,128]
def c19_QM := [1,2,16,64]
def c19_C16 := toC16 c19_t.cuts
def c19_K16 := toC16 (c19_t.kws.map mkKwM)
theorem c19_cfg : DagCfg true c19_R c19_T c19_E c19_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) c19_PM c19_QM c19_C16 c19_K16 := mkDagCfg c19_B c19_tp (by decide +kernel)
def c19_P : List (List Nat) := []
def c19_d_2 := [[Qa,Qc,Qe]]
theorem c19_l_2 : LevelN true c19_T 2 c19_d_2 := LS (nl := 0) (nx := []) (DH c19_P 0 []) c19_cfg (LevelN_nil true c19_T 1) rfl rfl (by decide +kernel)
def c19_x_2 := toC16 c19_d_2
theorem c19_n_2 : 1 = c19_d_2.length := by decide +kernel
theorem c19_L : LowN true c19_R c19_T 3 := lowSearch c19_B c19_l_2 (by decide +kernel)

def c0_T := 0xaa00ae0cfaf4eac4
def c0_R := [0,1,2,3,4,5]
def c0_E := [(0,2,3),(1,0,2),(2,3,7),(3,1,9),(4,4,20),(5,3,35)]
theorem c0_B : baseOK c0_T c0_R c0_E = true := by decide +kernel
theorem c0_s_0 : SliceProp true c0_R c0_T (0xcccc0000cccc,7,[2,5,0,3],true) := mkSlice (w := 2) c0_B c4_B c4_L (by decide +kernel)
theorem c0_s_1 : SliceProp true c0_R c0_T (0xc0c0c0c0c0c0c0c,6,[4,5,0,3],true) := mkSlice (w := 2) c0_B c6_B c6_L (by decide +kernel)
theorem c0_s_2 : SliceProp true c0_R c0_T (0x5500550055005500,6,[1,2,4,5],false) := mkSlice (w := 8) c0_B c7_B c7_L (by decide +kernel)
theorem c0_s_3 : SliceProp true c0_R c0_T (0xaa00aa00aa00aa,6,[1,2,4,5],false) := mkSlice (w := 1) c0_B c7_B c7_L (by decide +kernel)
theorem c0_s_4 : SliceProp true c0_R c0_T (0xf0f00000f0f0000,5,[0,3,1,5],false) := mkSlice (w := 16) c0_B c8_B c8_L (by decide +kernel)
theorem c0_s_5 : SliceProp true c0_R c0_T (65535,5,[1,0,3,2],false) := mkSlice (w := 0) c0_B c9_B c9_L (by decide +kernel)
theorem c0_s_6 : SliceProp true c0_R c0_T (0xaaaa0000aaaa,5,[3,1,2,5],false) := mkSlice (w := 1) c0_B c10_B c10_L (by decide +kernel)
theorem c0_s_7 : SliceProp true c0_R c0_T (0x555500005555,5,[1,3,2,5],false) := mkSlice (w := 0) c0_B c12_B c12_L (by decide +kernel)
theorem c0_s_8 : SliceProp true c0_R c0_T (0x8888888888888888,5,[3,2,4,5],false) := mkSlice (w := 3) c0_B c13_B c13_L (by decide +kernel)
theorem c0_s_9 : SliceProp true c0_R c0_T (0xf0f00000f0f,5,[1,0,3,5],false) := mkSlice (w := 0) c0_B c9_B c9_L (by decide +kernel)
theorem c0_s_10 : SliceProp true c0_R c0_T (0xcc00cc00cc00cc00,5,[0,2,4,5],false) := mkSlice (w := 10) c0_B c13_B c13_L (by decide +kernel)
theorem c0_s_11 : SliceProp true c0_R c0_T (0x55005500550055,5,[1,2,4,5],false) := mkSlice (w := 0) c0_B c14_B c14_L (by decide +kernel)
theorem c0_s_12 : SliceProp true c0_R c0_T (0x4444444444444444,5,[5,4,3,2],true) := mkSlice (w := 2) c0_B c15_B c15_L (by decide +kernel)
theorem c0_s_13 : SliceProp true c0_R c0_T (0xf0f0000,4,[0,3,1],false) := mkSlice (w := 16) c0_B c2_B c2_L (by decide +kernel)
theorem c0_s_14 : SliceProp true c0_R c0_T (0xcc000000cc,4,[2,5,0],true) := mkSlice (w := 2) c0_B c2_B c2_L (by decide +kernel)
theorem c0_s_15 : SliceProp true c0_R c0_T (52428,4,[0,3,2],true) := mkSlice (w := 2) c0_B c16_B c16_L (by decide +kernel)
theorem c0_s_16 : SliceProp true c0_R c0_T (3855,4,[0,3,1],false) := mkSlice (w := 0) c0_B c2_B c2_L (by decide +kernel)
theorem c0_s_17 : SliceProp true c0_R c0_T (0x888800008888,4,[3,2,5],false) := mkSlice (w := 3) c0_B c3_B c3_L (by decide +kernel)
theorem c0_s_18 : SliceProp true c0_R c0_T (0x444400004444,4,[2,5,3],true) := mkSlice (w := 2) c0_B c2_B c2_L (by decide +kernel)
theorem c0_s_19 : SliceProp true c0_R c0_T (0xc0c0000,3,[0,3],true) := mkSlice (w := 18) c0_B c1_B c1_L (by decide +kernel)
theorem c0_s_20 : SliceProp true c0_R c0_T (0x440000004400,3,[2,5],false) := mkSlice (w := 10) c0_B c1_B c1_L (by decide +kernel)
theorem c0_s_21 : SliceProp true c0_R c0_T (0x8800000088,3,[2,5],false) := mkSlice (w := 3) c0_B c1_B c1_L (by decide +kernel)
theorem c0_s_22 : SliceProp true c0_R c0_T (0xff00ff,4,[2,1,4,0],false) := mkSlice (w := 0) c0_B c17_B c17_L (by decide +kernel)
theorem c0_s_23 : SliceProp true c0_R c0_T (0xf000f000f000f,4,[1,5,0,4],false) := mkSlice (w := 0) c0_B c18_B c18_L (by decide +kernel)
theorem c0_s_24 : SliceProp true c0_R c0_T (0x505050505050505,4,[1,5,3,4],false) := mkSlice (w := 0) c0_B c18_B c18_L (by decide +kernel)
theorem c0_s_25 : SliceProp true c0_R c0_T (0x55555555,4,[2,1,4,3],false) := mkSlice (w := 0) c0_B c17_B c17_L (by decide +kernel)
theorem c0_s_26 : SliceProp true c0_R c0_T (0xc000c000c000c,3,[4,0,5],true) := mkSlice (w := 2) c0_B c19_B c19_L (by decide +kernel)
theorem c0_s_27 : SliceProp true c0_R c0_T (0x404040404040404,3,[4,3,5],true) := mkSlice (w := 2) c0_B c19_B c19_L (by decide +kernel)
def c0_Z : List SliceD := [(0xcccc0000cccc,7,[2,5,0,3],true),(0xc0c0c0c0c0c0c0c,6,[4,5,0,3],true),(0x5500550055005500,6,[1,2,4,5],false),(0xaa00aa00aa00aa,6,[1,2,4,5],false),(0xf0f00000f0f0000,5,[0,3,1,5],false),(65535,5,[1,0,3,2],false),(0xaaaa0000aaaa,5,[3,1,2,5],false),(0x555500005555,5,[1,3,2,5],false),(0x8888888888888888,5,[3,2,4,5],false),(0xf0f00000f0f,5,[1,0,3,5],false),(0xcc00cc00cc00cc00,5,[0,2,4,5],false),(0x55005500550055,5,[1,2,4,5],false),(0x4444444444444444,5,[5,4,3,2],true),(0xf0f0000,4,[0,3,1],false),(0xcc000000cc,4,[2,5,0],true),(52428,4,[0,3,2],true),(3855,4,[0,3,1],false),(0x888800008888,4,[3,2,5],false),(0x444400004444,4,[2,5,3],true),(0xc0c0000,3,[0,3],true),(0x440000004400,3,[2,5],false),(0x8800000088,3,[2,5],false),(0xff00ff,4,[2,1,4,0],false),(0xf000f000f000f,4,[1,5,0,4],false),(0x505050505050505,4,[1,5,3,4],false),(0x55555555,4,[2,1,4,3],false),(0xc000c000c000c,3,[4,0,5],true),(0x404040404040404,3,[4,3,5],true)]
theorem c0_Z_ok : ∀ s ∈ c0_Z, SliceProp true c0_R c0_T s := by
  intro s hs; unfold c0_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_0
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_1
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_2
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_3
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_4
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_5
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_6
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_7
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_8
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_9
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_10
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_11
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_12
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_13
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_14
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_15
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_16
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_17
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_18
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_19
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_20
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_21
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_22
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_23
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_24
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_25
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_26
  rcases List.mem_cons.mp hs with rfl | hs; · exact c0_s_27
  exact absurd hs (by simp)
def c0_C : List (Nat × List (Nat × Nat × Nat)) := [(19,[]),(2,[]),(1,[]),(13,[]),(5,[]),(14,[]),(3,[]),(4,[]),(22,[]),(21,[]),(0,[]),(23,[]),(8,[]),(25,[]),(26,[]),(11,[]),(2,[(1,1,3)]),(20,[]),(2,[(1,1,3),(3,2,4)]),(7,[]),(17,[]),(6,[]),(1,[(1,2,3)]),(24,[]),(12,[]),(2,[(3,1,3)]),(27,[]),(16,[]),(3,[(1,1,3)]),(3,[(1,1,3),(3,2,4)]),(18,[]),(10,[]),(9,[]),(3,[(2,1,3)]),(3,[(3,1,3)]),(2,[(2,1,3)]),(2,[(0,1,3)]),(2,[(1,1,3),(0,0,4)]),(2,[(0,1,3),(2,0,4)]),(2,[(0,1,3),(1,2,4)]),(15,[]),(3,[(1,1,3),(0,0,4)]),(2,[(2,1,3),(3,1,3)])]
def c0_t : Tabs := (c0_C.map (mkCut true c0_Z),[],[[],[0,1,2,1,0]],[2,6,7,9,11,13,14,15,18,20,21,22,23,25,27,28,29,30,31,34,35,41,42,43,45,47,57,59,61,63],[0,1,3,4,5,8,10,12,16,17,19,24,26,32,33,36,37,38,39,40,44,46,48,49,50,51,52,53,54,55,56,58,60,62])
set_option maxHeartbeats 0 in
theorem c0_tp : TabsP true c0_R c0_T c0_t := mkTabsP (cutsGood c0_Z_ok (by decide +kernel)) (by decide +kernel)
def c0_PM := [4,64,128,512,2048,8192,16384,32768,262144,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x400000000,0x800000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x800000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def c0_QM := [1,2,8,16,32,256,1024,4096,65536,131072,524288,0x1000000,0x4000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def c0_C16 := toC16 c0_t.cuts
def c0_K16 := toC16 (c0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
theorem c0_cfg : DagCfg true c0_R c0_T c0_E c0_t 43 43 0x3ffffffff 30 34 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) c0_PM c0_QM c0_C16 c0_K16 := mkDagCfg c0_B c0_tp (by decide +kernel)
def c0_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,24,25,26,28,27,29,30,31],[32,33,45,38,37,34,36,35,46,50,53,39,43,44,47,74],[110,40,52,75,77,97,98,100,104,107,49,51,54,55,66,76],[79,80,81,95,99,113,192,57,63,73,78,86,102,105,169,265],[48,56,60,62,67,68,83,84,87,88,90,91,92,94,96,103],[106,108,111,114,118,123,125,126,167,168,170,171,180,182,186,187],[251,264,359,58,59,61,65,69,71,72,82,89,93,101,109,115],[117,120,124,147,165,172,174,175,181,189,203,218,221,228,231,237],[239,247,249,253,258,262,263,269,284,290,64,85,112,116,119,121],[122,127,131,133,137,145,146,166,173,179,185,188,190,191,196,197],[199,205,207,209,217,222,224,238,241,242,243,244,246,250,252,256],[257,259,260,261,266,267,268,270,273,274,292,300,317,325,330,339],[346,348,351,361,363,70,128,129,130,132,134,135,136,138,139,149],[150,151,153,154,162,164,176,184,193,195,200,201,204,206,208,213],[214,215,216,219,220,223,225,235,236,240,245,255,271,272,277,278],[281,282,283,287,288,289,291,299,303,304,312]]
def c0_d_4 := [[Qg,QO,Qe,QA,Qd],[Qg,Qc,QJ,Qf,QD],[Qg,QO,Qe,Qn,Qd],[Qg,Qc,Qe,Qn,QD],[KE,Qg,Qe,Qn,Qd],[0xaa00aa00eac4eac4,Qc,Qe,Qf,Qd],[Qm,Qg,Qc,Qe,QD],[QK,Qg,Qc,Qf,QD],[Qg,Ka,Qe,QH,Qd],[Qm,Qg,Ka,Qe,Qd],[Qm,KF,Qg,Qe,Qd]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem c0_l_4 : LevelN true c0_T 4 c0_d_4 := LS (nl := 0) (nx := []) (DH c0_P 0 []) c0_cfg (LevelN_nil true c0_T 3) rfl rfl (by decide +kernel)
def c0_x_4 := toC16 c0_d_4
theorem c0_n_4 : 11 = c0_d_4.length := by decide +kernel
def c0_d_5 := [[QL,Qa,Qe,Qb,Qn,Qd],[Ql,Qa,Qb,QA,Qd,Qi],[Ql,Qa,Qe,Qb,QV,Qd],[QW,Ql,Qa,Qe,Qb,Qd],[Ql,Qa,Qe,Qb,QX,Qd],[Ql,Qa,Qb,KG,Qd,Qi],[Ql,Qa,Qe,Qb,Kq,Qd],[QL,Qa,Qe,Qb,QY,Qd],[0xf4fc0000f0f0,Ql,Qa,Qe,Qb,Qd],[Ql,Qa,Qe,Qb,0xffff40c0ffff44cc,Qd],[Qa,Qc,Qb,QA,Qd,Qx],[Qa,Qc,Qk,Qb,QV,Qd],[Qr,Qa,Qk,Qb,Qn,Qd],[QW,Qa,Qc,Qk,Qb,Qd],[Qa,Qc,Qk,Qb,QX,Qd],[Qa,Qc,Qb,KH,Qd,Qx],[Qa,Qc,Qk,Qb,Kq,Qd],[QL,Qa,Qk,Qb,Qn,Qd],[0xfefc0000faf0,Qa,Qc,Qk,Qb,Qd],[Qa,Qc,Qk,Qb,0xffffc8c0ffffcccc,Qd],[Qa,Qc,Qb,QA,Qj,Qi],[Qa,Qc,Qe,Qb,QV,Qj],[Qr,Qa,Qe,Qb,Qn,Qj],[QW,Qa,Qc,Qe,Qb,Qj],[Qa,Qc,Qe,Qb,QX,Qj],[Qa,Qc,Qb,QA,Qj,Qx],[Qa,Qc,Qe,Qb,Kq,Qj],[Qr,Qa,Qe,Qb,QY,Qj],[0xfcfc0000f8f0,Qa,Qc,Qe,Qb,Qj],[Qa,Qc,Qe,Qb,0xffffc0c0ffffc4cc,Qj],[Qg,Qc,Qh,QA,Qd,Qi],[Qu,Qg,Qc,Qe,QA,Qd],[Qg,KI,Qc,Qe,Qf,Qd],[Qg,QB,QO,Qe,Qf,Qd],[Qg,Qc,Qe,Qh,QV,Qd],[Qr,Qg,Qe,Qh,Qn,Qd],[KJ,Qg,Qc,Qe,Qf,Qd],[Qm,Qg,QZ,Qc,Qe,Qd],[QW,Qg,Qc,Qe,Qh,Qd],[Qg,Qc,KK,Qe,Qf,Qd],[Qg,Kh,Qy,Qe,Qf,Qd],[Qg,Qy,Qc,Qe,Qf,QD],[QC,Qg,Qc,QJ,Qf,Qd],[Qo,Qg,QO,Qe,Qf,Qd],[Ki,Qg,Qc,Qe,Qn,Qd],[QC,Qg,Qc,Qe,Qn,Qd],[Qg,Qc,Qe,KL,Qn,Qd],[Qu,Qg,Qc,Qe,Qn,Qd],[KM,Qg,Qc,Qe,Qf,Qd],[Qo,Qg,Qc,Qe,Qf,QD],[Qg,Qc,Qe,Qf,Qd,KN],[Qg,KO,Qc,Qe,Qf,Qd],[Qg,Qc,Qe,Qf,QD,Qi],[Qs,Qg,Qc,Qe,Qf,QD],[Qg,Qc,Qe,Qf,QD,Qv],[Qt,Qg,Qc,Qe,Qf,QD],[Qm,QC,Qg,Qc,Qe,Qd],[QC,QK,Qg,Qc,Qf,Qd],[KP,Qg,Qc,Qe,Qf,Qd],[Qu,QP,Qg,Qc,Qe,Qf],[KQ,Qg,Qc,Qe,Qf,Qd],[Qg,Qc,Kb,Qf,Qd,Qi],[Qu,Qm,Qg,Qc,Qe,Qd],[Qg,Ka,Qe,Qf,Qd,Qi],[Kc,Qg,Qc,Qe,QH,Qd],[Kc,Qm,Qg,Qc,Qe,Qd],[Qm,Qg,Qc,Qe,KR,Qd],[Qz,Qg,Qc,Kb,Qf,Qd],[Qg,Qc,Qe,Qh,QX,Qd],[Qg,Qc,Qe,KS,Qf,Qd],[Qg,KT,Qc,Qe,Qf,Qd],[0x55ff000055ff040c,Qa,Qc,Qe,Qb,Qd],[Qr,Kj,Qa,Qe,Qb,Qd],[0xaa00fefcaa00faf0,Qa,Qc,Qe,Qb,Qd],[0x55ff40c055ff44cc,Qa,Qc,Qe,Qb,Qd],[Qa,QO,Qe,Qb,QA,Qd],[Qa,Qc,QJ,Qb,Qf,QD],[Qa,QO,Qe,Qb,Qn,Qd],[Qa,Qc,Qe,Qb,Qn,QD],[KE,Qa,Qe,Qb,Qn,Qd],[Qm,Qa,Qc,Qe,Qb,QD],[QK,Qa,Qc,Qb,Qf,QD],[Qa,Ka,Qe,Qb,QH,Qd],[Qm,Qa,Ka,Qe,Qb,Qd],[Qm,KF,Qa,Qe,Qb,Qd]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem c0_l_5 : LevelN true c0_T 5 c0_d_5 := LS (nl := 11) (nx := c0_x_4) (DH c0_P 42 [0x7c2d14b1d4b1d4e5,0x2d151f7c3ddcab7c,0xd00fecfdecfd4bdc,0x4bfcfd7dab7b00f7,0xfecfd3ddc7c2d1d,0xfc7d0]) c0_cfg c0_l_4 c0_n_4 rfl (by decide +kernel)
def c0_x_5 := toC16 c0_d_5
set_option maxRecDepth 32768 in
theorem c0_n_5 : 85 = c0_d_5.length := by decide +kernel
def d0_6_0 := [[Qa,Qc,Qe,Qb,Qn,QS],[Qm,Qa,Qc,Qe,Qb,QS],[Kk,Qa,Qc,Qe,Qb,Qf,Qd],[Qo,QL,Qa,Qe,Qb,Qf,Qd],[QL,Qa,Qc,Qb,Qf,Qd,Qi],[Qa,Qc,Qe,Kr,Qb,Qf,Qd],[QM,Qa,Qc,Qe,Qb,QY,Qd],[QM,Qr,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Qb,QA,Qd],[Ql,Qa,Qe,Qb,Qf,Qd,Q0],[Ql,Qa,QB,Qb,Qf,Qd,Qi],[Q1,Ql,Qa,Qe,Qb,Qf,Qd],[Qr,Ql,Qa,Qb,Qf,Qd,Qi],[Ql,Qa,Qe,Q2,Qb,Qf,Qd],[Ql,Qa,Qe,QJ,Qb,Qf,Qd],[Qo,Ql,Qa,Qe,Qb,Qn,Qd],[Ql,Qa,Qe,Qb,Qn,Qd],[Ql,Qa,QT,Qe,Qb,Qf,Qd],[Qm,Ql,Qa,Qc,Qe,Qb,Qd],[KU,Qa,Qc,Qe,Qb,Qf,Qd],[Ql,Qa,Q3,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Qb,KG,Qd],[Ql,Qa,Qe,Qb,Qf,Qd,0xffffffff40c040c0],[KV,Ql,Qa,Qb,Qf,Qd,Qi],[Kk,Ql,Qa,Qe,Qb,Qf,Qd],[QM,QL,Qa,Qe,Qb,Qf,Qd],[QL,Ql,Qa,Qb,Qf,Qd,Qi],[Ql,Qa,Qe,0xf4fcf4fcf0f0f0f0,Qb,Qf,Qd],[Ql,Qa,Qe,Kr,Qb,Qf,Qd],[QM,Ql,Qa,Qe,Qb,QY,Qd],[Ql,Qa,Qe,Qb,QY,Qd],[Ql,Qa,Qb,Qf,Qq,Qd,Qi],[Qz,Ql,Qa,Qb,Qf,Qq,Qd],[Ql,Qa,Qe,Qb,Qq,Qd,Qv],[Ql,Qa,Qe,Qb,Qf,Qd,Q4],[QP,Ql,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Qb,Qf,Qd,Q5],[Qw,Ql,Qa,Qb,Qf,Qd,Qi],[Qw,Qt,Ql,Qa,Qe,Qb,Qd],[0x40c040c44cc44cc,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Qb,Qf,QE,Qd],[Ql,Qa,Qe,Qb,QE,Qd],[0x44cc44cc40c040c0,Ql,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Qb,QH,Qd,Qi],[Qm,Ql,Qa,Qe,Qb,Qf,Qd],[Qm,Ql,Qa,Qe,Qb,Qd,Qi],[Qm,Ql,Qa,Qe,Qb,Qd],[Ql,Qa,Qe,Qb,Qf,Q6,Qd],[KU,Ql,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Qb,Qf,Q7,Qd],[QK,Ql,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Q8,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,QA,Qd],[Qa,Qc,Qk,Qb,Qf,Qd,Q0],[Qa,QB,Qc,Qb,Qf,Qd,Qx],[Q1,Qa,Qc,Qk,Qb,Qf,Qd],[Qo,Qr,Qa,Qk,Qb,Qf,Qd],[Qr,Qa,Qc,Qb,Qf,Qd,Qx],[Qa,Qc,Qe,Qb,Qf,Qd,KW],[Qa,Kl,Qc,Qb,Qf,Qd,Qi],[Qa,Qc,Qk,Q2,Qb,Qf,Qd],[Qa,Qc,Qe,KX,Qb,Qf,Qd],[Qa,Qc,QJ,Qk,Qb,Qf,Qd],[Qa,Qc,Qe,Qk,Qb,Qn,Qd],[Qa,Qc,Qb,Qf,Qq,Qd,Qx],[Km,Qa,Qc,Qb,Qf,Qq,Qd],[Qa,Qc,Qk,Qb,Qq,Qd,Qv],[Qa,Qc,Qk,Qb,Qf,Qd,Q4],[QP,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Qf,Qd,Q5],[Qw,Qa,Qc,Qb,Qf,Qd,Qx],[Qw,Qt,Qa,Qc,Qk,Qb,Qd],[QN,Qa,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Qf,QE,Qd],[Qa,Qc,Qk,Qb,QE,Qd],[Qm,Qa,Qc,Qe,Qk,Qb,Qd],[Qa,QT,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,QH,Qd,Qi],[Qm,Qa,Qc,Qk,Qb,Qf,Qd],[Qm,Qa,Qc,Qk,Qb,Qd,Qi],[Qm,Qa,Qc,Qk,Qb,Qd],[Qa,Qc,Qk,Qb,Qf,Q6,Qd],[Qa,Q3,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Qf,Q7,Qd],[QU,Qa,Qc,Qe,Qk,Qb,Qd],[Qa,Ks,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Kt,Qd,Qx],[QU,Qa,Qc,Qe,Qb,Qd,Qx],[QK,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Q8,Qk,Qb,Qf,Qd],[Qa,Qc,Qe,KY,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,KH,Qd],[Qa,Qc,Qk,Qb,Qf,Qd,KW],[Qa,Kl,Qc,Qb,Qf,Qd,Qx],[Kk,Qa,Qc,Qk,Qb,Qf,Qd],[Qo,QL,Qa,Qk,Qb,Qf,Qd],[QL,Qa,Qc,Qb,Qf,Qd,Qx],[Qa,Qc,Qk,KX,Qb,Qf,Qd],[Qa,Qc,Qk,0xfaf0faf0fefcfefc,Qb,Qf,Qd],[Qo,Qa,Qc,Qk,Qb,Qn,Qd],[Qa,Qc,Qk,Qb,Qn,Qd],[Qa,Qc,Qb,Qf,Kd,Qd,Qx],[Km,Qa,Qc,Qb,Qf,Kd,Qd],[Qa,Qc,Qk,Qb,Kd,Qd,Qv],[Qa,Qc,Qk,Qb,Qf,Qd,KZ],[0xfffffaf0,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Qf,Qd,0xffffffff0000faf0],[Ku,Qa,Qc,Qb,Qf,Qd,Qx],[Ku,Qt,Qa,Qc,Qk,Qb,Qd],[0x40c040ccccccccc,Qa,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Qf,K0,Qd],[Qa,Qc,Qk,Qb,K0,Qd],[Qa,Ks,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Kt,Qd,Qx],[QU,Qa,Qc,Qk,Qb,Qf,Qd],[QU,Qa,Qc,Qk,Qb,Qd,Qx],[QU,Qa,Qc,Qk,Qb,Qd],[Qa,Qc,Qk,Qb,Qf,0xffff0000fffffaf0,Qd],[Qa,0xc8c0c8c0cccccccc,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Qf,0xffff050fffff0000,Qd],[0x50f050f050f0000,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,KY,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,QA,Qd,Qj],[Qa,Qc,Qe,Qb,Qf,Qj,Q0],[Qa,Qc,Qe,Qb,Qf,Qd,K1],[Qa,QB,Qc,Qb,Qf,Qj,Qi],[Q1,Qa,Qc,Qe,Qb,Qf,Qj],[Qo,Qr,Qa,Qe,Qb,Qf,Qj],[Qr,Qa,Qc,Qb,Qf,Qj,Qi],[Qa,Qc,Qe,Q2,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qn,Qd,Qj],[Qa,Qc,Qe,QJ,Qb,Qf,Qj],[Qo,Qa,Qc,Qe,Qb,Qn,Qj],[Qa,Qc,Qe,Qb,Qn,Qj],[Qa,Qc,Qe,K2,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,QY,Qd,Qj],[Qa,Qc,Qb,Qf,Qq,Qj,Qi],[Qz,Qa,Qc,Qb,Qf,Qq,Qj],[Qa,Qc,Qe,Qb,Qq,Qj,Qv],[Qa,Qc,Qe,Qb,Qf,Qj,Q4]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem l0_6_0 : LevelN true c0_T 6 d0_6_0 := LS (nl := 85) (nx := c0_x_5) (DH c0_P 203 [0x4477b7b0e36b6b3c,0x51e3b720e53b3b1d,0x8dc1e57c552d0b2d,0x53d447160e51d1e5,0xd551f0b51f50b0b5,0x5800f553b3bec85f,0x7b57b7b0e855ec0e,0x57b57d57b61161e8,0x10f1afc0bfca0b0b,0x1f0e57a3b3b20f85,0x1da20f5516627486,0x7b41e87b47b7b1e8,0xb57b7b11475c0f45,0x93f583f0b83f50b0,0x18a3f553b3b71f85,0x7b0e85571f0e5166,0xb581f57b1e87b57b,0x5f5d0f22fc0bd0f7,0x5230f5582b3f855f,0xb7b0e8270e5b3f1e,7]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def d0_6_1 := [[QP,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,Q5,Qj],[Qa,Qc,Qe,Qb,Qf,Qd,K3],[Qw,Qa,Qc,Qb,Qf,Qj,Qi],[Qw,Qt,Qa,Qc,Qe,Qb,Qj],[QN,Qa,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,QE,Qj],[Qa,Qc,Qe,Qb,QE,Qj],[Qm,Qa,Qc,Qe,Qb,Qd,Qj],[Qa,QT,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,QH,Qj,Qi],[Qm,Qa,Qc,Qe,Qb,Qf,Qj],[Qm,Qa,Qc,Qe,Qb,Qj,Qi],[Qm,Qa,Qc,Qe,Qb,Qj],[Qa,Qc,Qe,Qb,Qf,Q6,Qj],[Qa,Q3,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,Q7,Qj],[QU,Qa,Qc,Qe,Qb,Qd,Qj],[Qa,K4,Qc,Qe,Qb,Qf,Qd],[QK,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Q8,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,QA,Qj],[Qa,Qc,Qe,Qb,Qf,Qj,K1],[Qa,QB,Qc,Qb,Qf,Qj,Qx],[Kk,Qa,Qc,Qe,Qb,Qf,Qj],[QM,Qr,Qa,Qe,Qb,Qf,Qj],[Qr,Qa,Qc,Qb,Qf,Qj,Qx],[Qa,Qc,Qe,K2,Qb,Qf,Qj],[Qa,Qc,Qe,Kr,Qb,Qf,Qj],[QM,Qa,Qc,Qe,Qb,QY,Qj],[Qa,Qc,Qe,Qb,QY,Qj],[Qa,Qc,Qb,Qf,Qq,Qj,Qx],[Kv,Qa,Qc,Qb,Qf,Qq,Qj],[Qa,Qc,Qe,Qb,Qq,Qj,Kw],[Qa,Qc,Qe,Qb,Qf,Qj,KZ],[0x55ff50f0,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,Qj,K3],[Qw,Qa,Qc,Qb,Qf,Qj,Qx],[Qw,K5,Qa,Qc,Qe,Qb,Qj],[0xc0c0c0c4ccc4ccc,Qa,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,K6,Qj],[Qa,Qc,Qe,Qb,K6,Qj],[Qa,Ks,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Kt,Qj,Qx],[QU,Qa,Qc,Qe,Qb,Qf,Qj],[QU,Qa,Qc,Qe,Qb,Qj,Qx],[QU,Qa,Qc,Qe,Qb,Qj],[Qa,Qc,Qe,Qb,Qf,0xffff0000ffff50f0,Qj],[Qa,K4,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,0xffff0f0fffff0a00,Qj],[0xf0f0f0f0f0f0a00,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,0xf0f0fffff0f0faf0,Qb,Qf,Qj],[Qg,Qc,Qe,Qh,QA,Qd],[Qg,Qc,Qe,Qh,Qf,Qd,Q0],[Qg,QB,Qc,Qh,Qf,Qd,Qi],[Qu,Qg,QB,Qc,Qe,Qf,Qd],[Q1,Qg,Qc,Qe,Qh,Qf,Qd],[Qo,Qr,Qg,Qe,Qh,Qf,Qd],[Qr,Qg,Qc,Qh,Qf,Qd,Qi],[Qu,Qr,Qg,Qc,Qe,Qf,Qd],[Qg,QZ,Qc,Qe,Qf,Qd,Qi],[Qs,Qg,QZ,Qc,Qe,Qf,Qd],[Qg,Qc,Qe,Q2,Qh,Qf,Qd],[QC,Qg,Qy,Qc,Qe,Qf,Qd],[Qg,Qc,Qe,QJ,Qh,Qf,Qd],[Ki,Qo,Qg,Qc,Qe,Qf,Qd],[Qo,Qg,Qc,Qe,Qh,Qn,Qd],[Qg,Qc,Qe,Qh,Qn,Qd],[Qo,QC,Qg,Qc,Qe,Qf,Qd],[Qo,Qu,Qg,Qc,Qe,Qf,Qd],[Qg,Kh,Qc,Qe,Qf,Qd],[Qg,Qc,Qe,Qf,Qd,QD],[QC,Qg,Qc,Qe,Qf,Qq,Qd],[QC,Qg,Qc,Qe,Qf,Qd,Qi],[QC,Qs,Qg,Qc,Qe,Qf,Qd],[QC,Qg,Qc,Qe,Qf,Qd,Qv],[Qt,QC,Qg,Qc,Qe,Qf,Qd],[Qg,Qc,Qh,Qf,Qq,Qd,Qi],[Qz,Qg,Qc,Qh,Qf,Qq,Qd],[Qu,Qg,Qc,Qe,Qf,Qq,Qd],[Qg,Qc,Qe,Qh,Qq,Qd,Qv],[Qg,Qc,Qe,Qh,Qf,Qd,Q4],[QP,Qg,Qc,Qe,Qh,Qf,Qd],[Qg,Qc,Qe,Qh,Qf,Qd,Q5],[Qw,Qg,Qc,Qh,Qf,Qd,Qi],[Qu,Qw,Qg,Qc,Qe,Qf,Qd],[Qw,Qt,Qg,Qc,Qe,Qh,Qd],[QN,Qg,Qe,Qh,Qf,Qd],[Qg,Qc,Qe,Qh,Qf,QE,Qd],[Qg,Qc,Qe,Qh,QE,Qd],[Qg,QT,Qc,Qe,Qh,Qf,Qd],[Qu,Qg,Qc,Qe,Qf,Qd,Qi],[Kc,Qg,Qc,Qe,Qf,Qd,Qi],[Qg,Qc,Qe,Qh,QH,Qd,Qi],[Qm,Qg,Qc,Qe,Qh,Qf,Qd],[Qm,Qg,Qc,Qe,Qh,Qd,Qi],[Qm,Qg,Qc,Qe,Qh,Qd],[Qg,Qc,Qe,Qh,Qf,Q6,Qd],[Qz,Qu,Qg,Qc,Qe,Qf,Qd],[Qg,Q3,Qc,Qe,Qh,Qf,Qd],[Qg,Qc,Qe,Qh,Qf,Q7,Qd],[Qg,QO,Qc,Qe,Qf,Qd],[Qg,Qc,Qe,Kb,Qf,Qd],[Qu,Qg,Qc,Qe,Qf,Qd,Qv],[QK,Qg,Qc,Qe,Qh,Qf,Qd],[Qg,Qc,Qe,Q8,Qh,Qf,Qd],[Qa,Qc,K7,Qb,Qf,Qd,Qi],[Qg,Qa,Qc,Qb,QA,Qd,Qi],[Qg,Qa,Qc,Qe,Qb,QV,Qd],[Qr,Qg,Qa,Qe,Qb,Qn,Qd],[QW,Qg,Qa,Qc,Qe,Qb,Qd],[QM,Qa,Qc,Qe,Qb,Qn,Qd],[0x50f050f054fc54fc,Qa,Qc,Qe,Qb,Qf,Qd],[Qo,Kj,Qa,Qc,Qe,Qb,Qd],[Kj,Qa,Qc,Qe,Qb,Qn,Qd],[Kj,Qa,Qc,Qe,Qb,Qd],[K8,Qa,Qc,Qb,Qf,Qq,Qd],[Kx,Qa,Qc,Qb,Qf,Qd,Qi],[Qt,Kx,Qa,Qc,Qe,Qb,Qd],[Qw,K9,Qa,Qc,Qe,Qb,Qd],[Qa,Qc,Qe,Qb,QH,Qd,Qx],[Qm,Qa,Qc,Qe,Qb,Qd,Qx],[Qa,Qc,0xeecceecceac0eac0,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,0xffffaa00faf0aa00,Qd,Qi],[Kn,Qa,Qc,Qe,Qb,Qf,Qd],[Kn,Qa,Qc,Qe,Qb,Qd,Qi],[Qm,Kn,Qa,Qc,Qe,Qb,Qd],[Kn,Qa,Qc,Qe,Qb,Qd],[Qg,Qa,Qc,Qe,Qb,QX,Qd],[Qa,Qc,Qb,Qh,QA,Qd,Qi],[Qu,Qa,Qc,Qe,Qb,QA,Qd],[Qa,KI,Qc,Qe,Qb,Qf,Qd],[Qa,QB,QO,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qh,QV,Qd],[Qr,Qa,Qe,Qb,Qh,Qn,Qd],[KJ,Qa,Qc,Qe,Qb,Qf,Qd],[Qm,Qa,QZ,Qc,Qe,Qb,Qd],[QW,Qa,Qc,Qe,Qb,Qh,Qd],[Qa,Qc,KK,Qe,Qb,Qf,Qd],[Qa,Kh,Qy,Qe,Qb,Qf,Qd]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem l0_6_1 : LevelN true c0_T 6 d0_6_1 := LS (nl := 85) (nx := c0_x_5) (DH c0_P 358 [0xf7577b1e87b51e7b,0xa1f50b0b57b47591,0x3ba9f85c3f5a1f0b,0x55a9f0e58d3f553b,0x57b1e87b57b7b0e8,0xb2e59b2e57b5e3f,0x4d9b0be0f50e0b55,0x4d40f4b8d5e0f4b1,0x3b3bf0f859d14bab,0x1b60f54b1b50f4b5,0xf4bf3f870f54b14b,0x1f1514b06fc1fb1,0xe50e9bd1f9bd1f1b,0xe1f9b55f0f2e59b1,0x2f4b55f1f9b9b04f,0x1b12fabe1f0b06f0,0x4b7e3b01fabf1f1b,0x3b3b1b02f14f114b,0x2fc1f7e4b1bb1f9b,0xd1132f80f02f22f1,0xb4b180fab4b4bbda,0xcd0bad32f4b190fa,0x7b811f0e8bd4b24f,0x7b4b42f57b4b111f,0xd6e80b3e8c2e3b88,0xd9c4b11e81e3b2e0,0xfdd52f21fab4b1d,0xb7b7bedab62fed18,0x7b34f0e7b62f7b54,0x1f7b90f7b7b60f5e,0xe4b572f14b5d4b12,0x1b1b40f1150f16f9,0xfa0f7e4b01f9b9b,0x4b1cd115ddd4b4b5,0xfc3d0f5c72d2577b,0x82f7710f7c05e0f3,0x4f7720f1d09d3f5f,0xfdc0726ff0f3b3f4,0x44f9e570f430f761,0x920df920df50e7b5,0x77c0f3d04410e79c,0xf55e0f72f491f54f,0x9d92f4b40f8d4d92,0xff3f70f60f50ff0f,19377]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def d0_6_2 := [[Qa,Qy,Qc,Qe,Qb,Qf,QD],[QC,Qa,Qc,QJ,Qb,Qf,Qd],[Qo,Qa,QO,Qe,Qb,Qf,Qd],[Ki,Qa,Qc,Qe,Qb,Qn,Qd],[QC,Qa,Qc,Qe,Qb,Qn,Qd],[Qa,Qc,Qe,Qb,KL,Qn,Qd],[Qu,Qa,Qc,Qe,Qb,Qn,Qd],[KM,Qa,Qc,Qe,Qb,Qf,Qd],[Qo,Qa,Qc,Qe,Qb,Qf,QD],[Qa,Qc,Qe,Qb,Qf,Qd,KN],[Qa,KO,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,QD,Qi],[Qs,Qa,Qc,Qe,Qb,Qf,QD],[Qa,Qc,Qe,Qb,Qf,QD,Qv],[Qt,Qa,Qc,Qe,Qb,Qf,QD],[Qm,QC,Qa,Qc,Qe,Qb,Qd],[QC,QK,Qa,Qc,Qb,Qf,Qd],[KP,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qb,Qh,Qf,Ke,Qi],[Qu,Qa,Qc,Qe,Qb,Qf,Ke],[Qu,QP,Qa,Qc,Qe,Qb,Qf],[Ja,Qa,Qe,Qb,Qh,Qf,Qd],[KQ,Qa,Qc,Qe,Qb,Qf,Qd],[QN,Qa,Qb,Qh,Qf,Qd,Qi],[Qu,QN,Qa,Qe,Qb,Qf,Qd],[Qa,Qc,Qb,Qh,QE,Qd,Qi],[Qu,Qa,Qc,Qe,Qb,QE,Qd],[Jb,Qa,Qc,Qb,Qh,Qf,Qd],[Qa,Qc,Kb,Qb,Qf,Qd,Qi],[Qu,Qm,Qa,Qc,Qe,Qb,Qd],[Qa,Ka,Qe,Qb,Qf,Qd,Qi],[Kc,Qa,Qc,Qe,Qb,QH,Qd],[Kc,Qm,Qa,Qc,Qe,Qb,Qd],[Qm,Qa,Qc,Qe,Qb,KR,Qd],[Qz,Qa,Qc,Kb,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qh,QX,Qd],[Qa,Qc,Qe,KS,Qb,Qf,Qd],[Qa,KT,Qc,Qe,Qb,Qf,Qd],[Qp,Qa,Qc,Qb,QA,Qd,Qi],[Qp,Qa,Qc,Qe,Qb,QV,Qd],[Qp,Qr,Qa,Qe,Qb,Qn,Qd],[QW,Qp,Qa,Qc,Qe,Qb,Qd],[Qp,Qa,Qc,Qe,Qb,QX,Qd],[Qa,Kf,Qe,Qb,QA,Qd],[Qa,Kf,Qe,Qb,Qn,Qd],[0xcccccc00cc00cc,Qa,Qe,Qb,Qn,Qd],[Jc,Qa,Ky,Qb,Qf,Qd,Qi],[Qm,Qa,Ky,Qe,Qb,Qd],[Qm,0xcccccc00ccc0cc,Qa,Qe,Qb,Qd]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem l0_6_2 : LevelN true c0_T 6 d0_6_2 := LS (nl := 85) (nx := c0_x_5) (DH c0_P 99 [0x1f64f106f36f1c1f,0xe1f446fd1fab64f0,0x11f1f64fa56f404f,0x12f246f36f02f472,0xf1a2f80f22f4b14f,0xf4a2fbd474fad32,0x11f18824fcd74f19,0x52f21f1dd2e842f8,0xabed7bb2fac2fb2f,0x6f034f62fa2fc2f0,0xf2744b16f72f5d6,0x2e09952e0995547a,0x1e2c2e95]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6 := ((d0_6_0 ++ d0_6_1) ++ d0_6_2)
theorem c0_l_6 : LevelN true c0_T 6 c0_d_6 := (LA (LA l0_6_0 l0_6_1) l0_6_2)
def c0_x_6 := toC16 c0_d_6
set_option maxRecDepth 32768 in
theorem c0_n_6 : 329 = c0_d_6.length := by decide +kernel
def d0_7_0 := [[0xf8f8f8f8,Qa,Qc,Qe,Qb,Qf,Qd],[0xf0f0f0f08080808,Qa,Qc,Qe,Qb,Qf,Qd],[Qm,Ko,Qa,Qc,Qe,Qb,Qd],[0xf0fcf0fc,Qa,Qc,Qe,Qb,Qf,Qd],[0xf0f0f0f000c000c,Qa,Qc,Qe,Qb,Qf,Qd],[Q9,Qa,QT,Qe,Qb,Qf,Qd],[Qm,Q9,Qa,Qc,Qe,Qb,Qd],[0xc8c8c8c8,Qa,Qc,Qe,Qb,Qf,Qd],[0x32323232fafafafa,Qa,Qc,Qe,Qb,Qf,Qd],[Kg,Qa,Qy,Qc,Qe,Qb,Qf],[Qa,Qc,Qe,QQ,Qb,Qn,Qd],[Qo,Kg,Qa,Qc,Qe,Qb,Qf],[Kg,Qa,Qc,Qe,Qb,Qf,Qi],[Qm,Qa,Qc,Qe,QQ,Qb,Qd],[Kg,Qs,Qa,Qc,Qe,Qb,Qf],[Qa,0xcccccccc000c000c,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,0xfafa0000fafafafa,Qb,Qf,Qd],[Jd,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Je,Qy,Qe,Qb,Qf,Qd],[Qa,Qy,Qc,Qe,Qb,Qf,QS],[Qo,Qa,Qc,Qe,Qb,Qf,QS],[Qa,0xcccccccc08080808,Qc,Qe,Qb,Qf,Qd],[Jd,Qa,Qc,Qe,Qb,Qf,Qd,0xffffffff0f000f00],[Qa,Qc,Qe,Qb,Qf,QS,Qi],[Qs,Qa,Qc,Qe,Qb,Qf,QS],[Qa,Qc,Qe,Qb,Qf,QS,Qv],[Qt,Qa,Qc,Qe,Qb,Qf,QS],[Qa,Qc,0xcececece0a0a0a0a,Qe,Qb,Qf,Qd],[QR,Qa,Qc,Qe,Qb,Qn,Qd],[Qm,QR,Qa,Qc,Qe,Qb,Qd],[0xa0affff0a0a0a0a,Qa,Qc,Qe,Qb,Qf,Qd],[QL,Qa,Qc,Qe,Qb,Qf,Qd],[QM,Qa,Qc,Qe,Qb,Qf,Qd],[Ql,Qa,QB,Qe,Qb,Qf,Qd],[Qr,Ql,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,Qy,Qe,Qb,Qf,Qd],[Qo,Ql,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[Qs,Ql,Qa,Qc,Qe,Qb,Qf,Qd],[KV,Ql,Qa,Qe,Qb,Qf,Qd],[QL,Ql,Qa,Qe,Qb,Qf,Qd],[0x44cc44cc00000000,Ql,Qa,Qe,Qb,Qf,Qd],[QM,Ql,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Qb,Qf,Qq,Qd],[Qw,Ql,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,QI,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Qb,Qf,Qd,Qi],[Qz,Ql,Qa,Qe,Qb,Qf,Qd],[Qs,Ql,Qa,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Qb,Qf,Qd,Qv],[Qt,Ql,Qa,Qe,Qb,Qf,Qd],[Qa,QB,Qc,Qk,Qb,Qf,Qd],[Qr,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Kl,Qc,Qe,Qb,Qf,Qd],[Qa,Qy,Qc,Qe,Qk,Qb,Qf,Qd],[Qo,Qa,Qc,Qe,Qk,Qb,Qf,Qd],[Qa,Qc,Qe,Qk,Qb,Qf,Qq,Qd],[Qa,Qc,Qk,Qb,Qf,Qq,Qd],[Qw,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,QI,Qk,Qb,Qf,Qd],[Qa,Qc,Qe,Qk,Qb,Qf,Qd,Qi],[Qa,Qc,Qk,Qb,Qf,Qd,Qi],[Qz,Qa,Qc,Qk,Qb,Qf,Qd],[Qs,Qa,Qc,Qe,Qk,Qb,Qf,Qd],[Qs,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Qe,Qk,Qb,Qf,Kd,Qd],[Qa,Qc,Qe,Qk,Qb,Qf,Qd,Qx],[Qa,Qc,Qe,Qb,Qf,Qd,Qx],[Km,Qa,Qc,Qe,Qb,Qf,Qd],[Jf,Qa,Qc,Qe,Qk,Qb,Qf,Qd],[Qa,Qc,Qe,Qk,Qb,Qf,Qd,Qv],[Qt,Qa,Qc,Qe,Qk,Qb,Qf,Qd],[Qa,Kl,Qc,Qk,Qb,Qf,Qd],[QL,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Qy,Qc,Qk,Qb,Qf,Qd],[Qo,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Qf,Kd,Qd],[Ku,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,0xfaf0faf000000000,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Qf,Qd,Qx],[Km,Qa,Qc,Qk,Qb,Qf,Qd],[Jf,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Qf,Qd,Qv],[Qt,Qa,Qc,Qk,Qb,Qf,Qd],[Qa,QB,Qc,Qe,Qb,Qf,Qd,Qj],[Qr,Qa,Qc,Qe,Qb,Qf,Qd,Qj],[Qa,Qy,Qc,Qe,Qb,Qf,Qj],[Qo,Qa,Qc,Qe,Qb,Qf,Qd,Qj],[Qo,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Jg,Qc,Qe,Qb,Qf,Qd],[QM,Qa,Qc,Qe,Qb,Qf,Qd,Qj],[Qa,Qc,Qe,Qb,Qf,Qq,Qd,Qj],[Qw,Qa,Qc,Qe,Qb,Qf,Qd,Qj],[Qa,Qc,QI,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,Qd,Qj,Qi],[Qa,Qc,Qe,Qb,Qf,Qj,Qi],[Qz,Qa,Qc,Qe,Qb,Qf,Qd,Qj],[Qz,Qa,Qc,Qe,Qb,Qf,Qj],[Qs,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,Qd,Qj,Qx],[Kv,Qa,Qc,Qe,Qb,Qf,Qd,Qj],[Jh,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,Qj,Qv],[Qa,Qc,Qe,Qb,Qf,Qj,Qv],[Qt,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,Qd,Qj,Kw],[Qa,QB,Qc,Qe,Qb,Qf,Qj],[Qr,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Jg,Qc,Qe,Qb,Qf,Qj],[QM,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,Qq,Qj],[Qw,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,0xf0f0f0f0a000a000,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,Qj,Qx],[Kv,Qa,Qc,Qe,Qb,Qf,Qj],[Jh,Qa,Qc,Qe,Qb,Qf,Qj],[Qa,Qc,Qe,Qb,Qf,Qj,Kw],[K5,Qa,Qc,Qe,Qb,Qf,Qj],[Qg,QB,Qc,Qe,Qh,Qf,Qd],[Qr,Qg,Qc,Qe,Qh,Qf,Qd],[Qg,QZ,Qc,Qe,Qf,Qd],[Qg,Qy,Qc,Qe,Qh,Qf,Qd],[Qo,Qg,Qc,Qe,Qh,Qf,Qd],[QC,Qg,Qc,Qe,Qf,Qd],[Qg,Qc,Qe,Qh,Qf,Qq,Qd],[Qw,Qg,Qc,Qe,Qh,Qf,Qd],[Qg,Qc,QI,Qe,Qh,Qf,Qd],[Qg,Qc,Qe,Qh,Qf,Qd,Qi],[Qz,Qg,Qc,Qe,Qh,Qf,Qd],[Qs,Qg,Qc,Qe,Qh,Qf,Qd],[Qu,Qg,Qc,Qe,Qf,Qd],[Qg,Qc,Qe,Qh,Qf,Qd,Qv],[Qt,Qg,Qc,Qe,Qh,Qf,Qd],[Qa,Qc,K7,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Qb,QA,Qd],[Qg,Qa,Qc,Qe,Qb,Qf,Qd,Q0],[Qg,Qa,QB,Qc,Qb,Qf,Qd,Qi],[Q1,Qg,Qa,Qc,Qe,Qb,Qf,Qd],[Qo,Qr,Qg,Qa,Qe,Qb,Qf,Qd],[Qr,Qg,Qa,Qc,Qb,Qf,Qd,Qi]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem l0_7_0 : LevelN true c0_T 7 d0_7_0 := LS (nl := 329) (nx := c0_x_6) (DH c0_P 2932 [0xb477461165e01221,0x1161b1b7e05e91b1,0x7b5e099211447746,0x661e7b3e02e7b2e0,0xe50e06e90e5de01,0x9521127e51e01661,0xc665e0600e9c000e,0xb9e02e7b7e0601e9,0x461162e0cb6e02e7,0x116ae00e92e9b1e0,0x44223e9266447746,0x70e91e9b2e039966,0x22e341e73e99b2e0,0x941efb7e060020e6,0x30ccb223ecb1e00e,0x2c2c0e77bce03366,0xb0e341e2c0e7b2e0,0xeaccb0e03660e3c,0x7fe00e0b4c3b6161,0xe76611612123e90,0x221128816614664,0x1e98662e0993e58e,0x6bdb16e062e05500,0xe2b0edb0e3110e03,0x1031d0015e014420,0x22b0e06b6bdb1122,0x1162e02b6bdb6e02,0x80e52e0211447746,0x10e2b5e0332e5b0e,0xe0311212212d1e31,0x22b2eb1e2b0e3110,0x8b8b412e34e6b8b3,0x110e0311414410e3,0x8b1e31e6b8b8b0e3,0x626622e6bdb4148b,0x1e07721144774611,0x33c40e71e6b59b9b,0x6b6b3c79b9b2e31d,0x2d33e7b77b1e06e7,0x1440e7b77b7b2e3,0x8b41140e7161165e,0x7c3b47e50b0b2e6b,0x613b3d55dc3e50b4,0x4611627c51f28816,0xe5855ec3e50e7fd,0xe0b550b0b4e53b3b,0xb0e5114e0b160b60,0x5580b7d81e500f50,0x7e51661522e50bfc,0xf55ec3e52810f3b8,0xe85588518183b20,0x80b0b861f0e81686,0x3e583b82e50e8118,0xb10fc0f0b166184,0x4e593f583f56110b,0xd2553b3b0e50e3dc,0xf571f20ffc37c533,0x55881f554a3f5510,0x110b0e60b150bd0f,0xf50b1e5110b0b0e5,0xb5580bb3f81e5f5,0xe516610e0b30f50e,0xa1f3e50b891f3b87,0x180e681583bc3f55,0x8811880b0b8a9f81,0x6188583b0e84e586,0x110b0b91fd3f0b16,0x5a1f4e5e0f5e3f56,0x61615e53b3b0e585,0x516168d4d0e50b55,0x1e58f0f9d8540f0b,0xb50f850b3e51661,0xf50b60f50b0b0e58,0xb88f3f3b3b585870,0x1fb1f4e0b86163b3,0xf30f0e80b885588c,0x4d6161591f506fc3,0xf51611e80b80b60f,0xb04fe1fd1f59d501,0x10e81663b3b550e0,0xb0b5b0b50bf1f561,0x2f55881e0b8d0e3,0x812f861165b81661,0xf61613e580b1e85,0x5161614f0b9d0b54,0x22f816613e50e80e,0x870f3e586110b0b8,0xf50b5e50b6161558,0xb5280b32f81e580,0x20e0b16610bada0e,0x1e5220b8bd3b8ae5,0xb2123b3bcdaa90f,0xb24f40e50e70bae5,0xb0b11f50e0b5540,0x3b80b4dd0b0b842f,0xf07c00b0bbd21f1e,0x553e3bdc290f5552,0x140b5e5616147717,0xb5161662fed1e544,0x1661872f5d8534f0,0xe580b16f850b7e5,0x6182f50ba0f40b0b,0xb8844f3b3b585861,0xb88558854f26f6e3,0x5b0b0b480b0b0e80,0x3d11f616192f545b,0x140b40b775bd536f,0x64f51610e85b5b44,0xe0ba2f56f46f55d5,0xb74f5e3b550b1660,0xb4770e3b0b5b0b50,0xb861140e5b1640b0,0xb2f558180e6810e0,0xe81188611885b81,0x550b580b1e858c2f,0x66f540b0b80b0b47,0xd27c2b9fcdad6161,0x41611e80b80ba0fe,0x20e0b7d9f7474c9f,0x10e8111e3b220b12,0xe3b0b5b0b477461,0x860e5b1681e0b62f,0x6f0b5d0b534f0e0b,0xb0b8e9f84774477,0x61617482f50b486f,0xf81e5f9f50b5e50b,0xb1af50e0b5580b0a,0xf3b87e50b0b16610,0x3af552af3e50b896,0xb8c80df85861613b,0x83b0e84e586110b0,0x6fd80df0b8816615,0xf5e80df56110b0b9,0xe58552af4e5f80d,0x50b5e56161553b3b,0xb51616a6f090df0e,0x18490df84f85b6f0,0x80b4af850b7e5166,0xaf50b5af50b0b0e5,0xdf3b3b585861616,0x888af7af6e3b8889,0x1af61610e80b8855,0xdf596f5b90df3af,0x1611e80b80b5af09,0xd90df584f5c90df5,0x660e0bf90dfe90df,0xb0a0df5e3b550b1,0xba6f0e3b0b5b0b5,0xdf5581180e60e81e,0xf8688118865b81a0,0xe5616180b1e8589a,0xa0df0b84f0b5b6f3,0x661550e80e516163,0x110b0b8aaf80e581,0x594f55886af3e586,0xe2f82d2f880bc6f8,0x7c28831f3b82ad0b,0x2cd3b03fec2f2f52,0x10b0b8a4f8586161,0x5d6f4420e84e5861,0xb4f0b8816611e83e,0xf5c4f56110b0b31f,0x22822855f2f9e5ba,0x281b0df258414144,0x5881188447746116,0xe52b0df583b0e85,0x5d4f2ed13fe6f1e8,0x5c7887b0df23f847,0x3f82f6f880bcaf87,0x1617443f52a0f0b3,0x3b8807f3b3b58586,0xb88558817fe4f6e,0x125b5b10b27f54e8,0x31f5b0f03fe2f616,0x1611e828233fe6f5,0xaf2c0df523f5daf5,0x60b0b5b5b22137fe,0x60b11e8120e5b611,0xb113e3b550b10b0e,0xb5b0b550b47f0e0,0xe0b13f0e3b0b110b,0xb86c0df558166881,0x821e85857f861165,0x5b61160b0bfaf52e,0xb80bf2281442e85b,0xe811884477461165,0x3e561612e52e80b1,0xac0df0b23f0b5d4f,0x11e5441e84841616,0xb0b8f4f80e58166,0x2e848443f3e58611,0xbf50b5e50b616155,0xe0b5580b67f81e51,0x50b0b16610b2bf50,0xbf3e50b877f3b87e,0xf85861613b87f553,0x4e586110b0b82d0d,0xf0b881661583b0e8,0xf56110b0b77f3d0d,0x553bf4e54bf54d0d,0xe56161553b3b0e58,0x16166bf5bf0e50b5,0x1805f97f857bf0b5,0x80b8bf850b7e5166,0x5f50b9bf50b0b0e5,0xa7f3b3b585861611,0x5588b7fabf6e3b88,0x7f2bf61610e80b88,0xb9bf5bf577f5bbf8,0x2e0df51611e80b80,0xdf25f3e0df597f5,0x50b110b0e61e0b5e,0xdf560b0b113e3b5,0xf0e3b0b5b0b50b6e,0x5f558166881e0b6b,0x588e0df861165b83,0x7bf3e5616180b1e8,0x6169e0df0b97f0b5,0xe581661550e80e51,0x86110b0b8ae0df80,0x1e51b8e58815f3e5,0x54b1b0b2e1b0e50b,0x80bdbf81e5cbf50b,0xf50b0b1b550b0b55,0xb0b0e51c7f1b0b45,0xe51e1b14b1b3b550,0x1e51b2e5855f3b81,0xf53b3b1bebf5e50b,0x1b0ffe1e7f1b3bd7,0xe54b4b1b1b5e4b1e,0x1bae508f3bf7f3bd,0xe1880b8fbf852e8,0x18f1b886e584b1b8,0x65f0b882e50e83b8,0xb14b1b8f0df0b55f,0x1b8e528f575f51e1,0xf1b0e581e5ebf2e5,0x3e15538f1b3b3b53,0x2e4bab0e185f2e4b,0xb1b0b09fe4bef0df,0x1b18f9b9b1bab3b3,0xbab0b0cfab1b53f,0xfab95fab58f0b48f,0x50cfabde5ab2e568,0x2eab88f78f0e50b5,0x1f63f85b5f0b5a5f,0x4bab0b2eab6e5884,0x5ab2e580b98f850b,0xab0ba8f51e0bab5e,0x582ebc6e8c5f5b8f,0xe15e3b8c8f3b3b58,0x882cf1cf884b4b80,0xfbe5b2e80e0b8855,0x5f5d8f5bf7fd7f45,0x80ba8f78f48f5b55,0xe5b14be8f5b0e80b,0x5411df514b311df0,0xb711df4cf3cf563f,0x4b0b0e12e3b554e0,0xb5b0b50b811df54b,0x88f4e3b0b2e6c2e0,0x551e815cf6c81e0b,0x4b4b80e1885b86cf,0x8f2eeb4e8587cf8,0xe11e80b8858febeb,0x11df4b4bd5f2e4b2,0xf1bc7f07fe16e4bd,0xf1b89b9b1bab1be7,0x8f8abb8fa5fab838,0xe58abe11df885cfe,0xb5b5f95fabde5ab2,0xe11dfab8cf0b63f0,0xb89cf87e50e84eab,0xb5e584bab80e1880,0xc5f568fab1e51e8a,0xb0b2e521211e51e8,0x50e70bae50e0b550,0xbacf5540bd2f40e,0xb5200f55221e90b,0x5c50e71e5225580f,0x5533551bf94f535c,0xc3c955cbf59b0b0b,0xbe5f50e0b50b0b3,0xc6f6d7232f7d256b,0xcf6116dbf31d2f33,0xf3ad3e2f6d7fc22a,0xf166117c055e5f45,0x31f6d32bd10f25bc,0xfdc2f8fec0855f3,0x3d23bebf3f2fa329,0xf3cd303f6d320f28,1495]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def d0_7_1 := [[Qa,Qc,0xeecceeccaa00aa00,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Q2,Qb,Qf,Qd],[QM,Qo,Qa,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,QJ,Qb,Qf,Qd],[Qo,Qg,Qa,Qc,Qe,Qb,Qn,Qd],[Qg,Qa,Qc,Qe,Qb,Qn,Qd],[Qg,Qa,Qc,Qb,Qf,Qq,Qd,Qi],[Qz,Qg,Qa,Qc,Qb,Qf,Qq,Qd],[Qg,Qa,Qc,Qe,Qb,Qq,Qd,Qv],[Qg,Qa,Qc,Qe,Qb,Qf,Qd,Q4],[QP,Qg,Qa,Qc,Qe,Qb,Qf,Qd],[Kx,Qa,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Qb,Qf,Qd,Q5],[Qw,Qg,Qa,Qc,Qb,Qf,Qd,Qi],[Qw,Qt,Qg,Qa,Qc,Qe,Qb,Qd],[Qa,Qc,Qe,0xfaf0faf0aa00aa00,Qb,Qf,Qd],[QN,Qg,Qa,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Qb,Qf,QE,Qd],[Qg,Qa,Qc,Qe,Qb,QE,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,Qi,Qx],[Qg,Qa,QT,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Qb,QH,Qd,Qi],[Qm,Qg,Qa,Qc,Qe,Qb,Qf,Qd],[Qm,Qg,Qa,Qc,Qe,Qb,Qd,Qi],[Qm,Qg,Qa,Qc,Qe,Qb,Qd],[K8,Qa,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Qb,Qf,Q6,Qd],[Qa,0xaf0faf0faa00aa00,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Q3,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Qb,Qf,Q7,Qd],[QK,Qg,Qa,Qc,Qe,Qb,Qf,Qd],[K9,Qa,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Q8,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qh,QA,Qd],[Qa,Qc,Qe,Qb,Qh,Qf,Qd,Q0],[Ji,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Qa,QB,Qc,Qb,Qh,Qf,Qd,Qi],[Qu,Qa,QB,Qc,Qe,Qb,Qf,Qd],[Jj,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Q1,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Qo,Qr,Qa,Qe,Qb,Qh,Qf,Qd],[Qr,Qa,Qc,Qb,Qh,Qf,Qd,Qi],[Qu,Qr,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,QZ,Qc,Qe,Qb,Qf,Qd,Qi],[Qs,Qa,QZ,Qc,Qe,Qb,Qf,Qd],[Qo,Qa,Qy,Qe,Qb,Qh,Qf,Qd],[Qa,Qc,Qe,Q2,Qb,Qh,Qf,Qd],[0x33223322ffaaffaa,Qa,Qy,Qc,Qe,Qb,Qf,Qd],[QC,Qa,Qy,Qc,Qe,Qb,Qf,Qd],[Qu,Qa,Qy,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,QJ,Qb,Qh,Qf,Qd],[Ki,Qo,Qa,Qc,Qe,Qb,Qf,Qd],[Qo,Qa,Qc,Qe,Qb,Qh,Qn,Qd],[Qa,Qc,Qe,Qb,Qh,Qn,Qd],[Qo,QC,Qa,Qc,Qe,Qb,Qf,Qd],[Qo,Qu,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Kh,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,QD],[QC,Qa,Qc,Qe,Qb,Qf,Qq,Qd],[QC,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[QC,Qs,Qa,Qc,Qe,Qb,Qf,Qd],[QC,Qa,Qc,Qe,Qb,Qf,Qd,Qv],[Qt,QC,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qb,Qh,Qf,Qq,Qd,Qi],[Qz,Qa,Qc,Qb,Qh,Qf,Qq,Qd],[Qu,Qa,Qc,Qe,Qb,Qf,Qq,Qd],[Qa,Qc,Qe,Qb,Qh,Qq,Qd,Qv],[Qa,Qc,Qe,Qb,Qh,Qf,Ke,Qd],[Qa,Qc,Qe,Qb,Qh,Qf,Qd,Q4],[QP,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Jk,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Qa,Qc,Qe,Qb,Qh,Qf,Qd,Q5],[Qa,Qc,Qe,Qb,Qh,Qf,Jl,Qd],[Qw,Qa,Qc,Qb,Qh,Qf,Qd,Qi],[Qu,Qw,Qa,Qc,Qe,Qb,Qf,Qd],[Qw,Qt,Qa,Qc,Qe,Qb,Qh,Qd],[QN,Qa,Qe,Qb,Qh,Qf,Qd],[Qa,Qc,Qe,Qb,Qh,Qf,QE,Qd],[Qa,Qc,Qe,Qb,Qh,QE,Qd],[Qa,Qc,QI,Qb,Qh,Qf,Qd,Qi],[Qu,Qa,Qc,QI,Qe,Qb,Qf,Qd],[Qa,QT,Qc,Qe,Qb,Qh,Qf,Qd],[Qs,Qa,Qc,Qb,Qh,Qf,Qd,Qi],[Qu,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[Kc,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[Qa,Qc,Qe,Qb,Qh,QH,Qd,Qi],[Qm,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Qm,Qa,Qc,Qe,Qb,Qh,Qd,Qi],[Qm,Qa,Qc,Qe,Qb,Qh,Qd],[Qa,Qc,Qe,Qb,Qh,Qf,Q6,Qd],[Qz,Qs,Qa,Qc,Qb,Qh,Qf,Qd],[Qz,Qu,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Q3,Qc,Qe,Qb,Qh,Qf,Qd],[Qs,Qa,Qc,0xf0a0f0a0ffaaffaa,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qh,Qf,Q7,Qd],[Qu,Qs,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,QO,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Kb,Qb,Qf,Qd],[Qu,Qa,Qc,Qe,Qb,Qf,Qd,Qv],[Qu,Qt,Qa,Qc,Qe,Qb,Qf,Qd],[QK,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Qt,Qa,Qc,Qe,Qb,Qh,Qd,Qv],[Qa,Qc,Qe,Q8,Qb,Qh,Qf,Qd],[Qt,Qa,Qc,Qe,Qb,0xffaa0000ffaaffaa,Qf,Qd],[Qp,Qa,Qc,Qe,Qb,QA,Qd],[Qp,Qa,Qc,Qe,Qb,Qf,Qd,Q0],[Qp,Qa,QB,Qc,Qb,Qf,Qd,Qi],[Q1,Qp,Qa,Qc,Qe,Qb,Qf,Qd],[Qo,Qp,Qr,Qa,Qe,Qb,Qf,Qd],[Qp,Qr,Qa,Qc,Qb,Qf,Qd,Qi],[Qp,Qa,Qc,Qe,Q2,Qb,Qf,Qd],[Qp,Qa,Qc,Qe,QJ,Qb,Qf,Qd],[Qo,Qp,Qa,Qc,Qe,Qb,Qn,Qd],[Qp,Qa,Qc,Qe,Qb,Qn,Qd],[Qp,Qa,Qc,Qb,Qf,Qq,Qd,Qi],[Qz,Qp,Qa,Qc,Qb,Qf,Qq,Qd],[Qp,Qa,Qc,Qe,Qb,Qq,Qd,Qv],[Qp,Qa,Qc,Qe,Qb,Qf,Qd,Q4],[QP,Qp,Qa,Qc,Qe,Qb,Qf,Qd],[Qp,Qa,Qc,Qe,Qb,Qf,Qd,Q5],[Qw,Qp,Qa,Qc,Qb,Qf,Qd,Qi],[Qw,Qt,Qp,Qa,Qc,Qe,Qb,Qd],[Qp,QN,Qa,Qe,Qb,Qf,Qd],[Qp,Qa,Qc,Qe,Qb,Qf,QE,Qd],[Qp,Qa,Qc,Qe,Qb,QE,Qd],[Qp,Qa,QT,Qc,Qe,Qb,Qf,Qd],[Qp,Qa,Qc,Qe,Qb,QH,Qd,Qi],[Qm,Qp,Qa,Qc,Qe,Qb,Qf,Qd],[Qm,Qp,Qa,Qc,Qe,Qb,Qd,Qi],[Qm,Qp,Qa,Qc,Qe,Qb,Qd],[Qp,Qa,Qc,Qe,Qb,Qf,Q6,Qd],[Qp,Qa,Q3,Qc,Qe,Qb,Qf,Qd],[Qp,Qa,Qc,Qe,Qb,Qf,Q7,Qd],[Qp,QK,Qa,Qc,Qe,Qb,Qf,Qd],[Qp,Qa,Qc,Qe,Q8,Qb,Qf,Qd],[0xff00ffff00ff00,Qa,Qc,Qe,Qf,Qd],[Qa,Qc,Qe,Qb,QA,Qd,QF],[0x3f3f3f3f2a2a2a2a,Qa,Qc,Qe,Qb,Qf,Qd],[0xc0c0c0c08080808,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qn,Qd,QF]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem l0_7_1 : LevelN true c0_T 7 d0_7_1 := LS (nl := 329) (nx := c0_x_6) (DH c0_P 1651 [0xe50e851818414155,0x4774611628dd0e80,0x61f2583b0e811884,0x64a4f4331dd1242f,0x30e8521df561fbf1,0x1fc0f255621df854,0xb4f6d3721df00122,0x621df0551665f613,0xdf83fa6b6b993c0,0x75f3c4f821df33e8,0x52f5793f55aa1e95,0x50e71e57755f80df,0xfd6f54a21df921df,0x8f53c3c9553455ba,0x55f8f3c3c993c552,0x474d20e56b6b556b,0xf8878f3ed4e6f5c7,0xf413f5c7478d22cc,0xd4f5c7734f40fa88,0xf4775d9d08b5f474,0x37b7b63f1c771423,0xdf47772ff0f015c,0x70bde5122141f47b,0xb0e540bf6f40e57,0xf2d21df50b09f50b,0xf6f14caf47216f50,0x2209f7b611698f31,0xa8f3a0f433f4760f,0xa4e21df7d21df7b5,0x21c5f443f782f70f,0xb82f3f3b3b282821,0x80e76e80b88211e3,0xb3b2820e811880e4,0xf0b0e2b2e3b2f3f3,0xe480e71e8228844,0x82b0b0b40e807f88,0x1f21e80b0b1e8c8f,0xe4f47744774226fb,0xf3b80e20e2b81cf4,0x1e8228854f0b82c1,0x40e817f880e480e7,0xe3b2e82cf82b1e3b,0x1e0b74ecfdcf3e80,0x3236f71f231131df,0xd8f920df163b0f6d,0x31df364f01f09c61,0x11df35dcf34daf42,0x31df7b7b56b8bab4,0x4746fd1f06116173,0x31df3cf42c0df477,0x33eaf756fe1f0574,0xc7b7b2c4cf37becf,0x7631df7b531df2c2,0x2e2c7b7b2c7b77b,0x92f7b704fa3f7b0e,0x27f1e7b777b7ba2f,0xb2c2c7b347b7b37f,0x7b2c7b7b711df0e7,0x12212c7b2c7b7b2c,0x6110e8111e3b220b,0xc110b0b5b0b44774,0x1e0bccf0e3bcbcb6,0x147274ff1f20bcc8,0x141811df447f5c77,0x5b8181f222b2bac4,0x1884477461161188,0x1f00880b0e8eb881,0x6c0df432b2fd0f28,0xf05731df166cf614,0x457f4774477c2f12,0x7776f14f014717cf,0x2814418cf4ac0df4,0x778661162886f252,0x1df0e58811884118,0xf77e9f22f05588e2,0x19cf164f4f477186,0xebb2e9bcbf59b7b6,0x39b775c99bbfcf57,0x14b13dbf3931df9b,0xf25fcf45f84b1145,0xc7fb31df224ba31d,0x14b84b114ab931df,0x19fbb55f5c31df01,0xf224b5d7fbbbbebf,0x34b1b3f7fe7fe31d,0x8f4b1b1b4f31df5,0x41df54b113fbf81,0x1df244b141df8815,0x5f81b18f4341df24,0x9f150114b441df26,0xf0df9b641df1b432,0x9b75f509b0641df8,0x71e9b19f2e9b28f5,0x841df99741df9b9b,0x9b54941df9b49b77,0xdfbb441df039f04b,0x1b53f4b41dfab741,0x38f29f2ab941df1e,0xb1b1b85f3b1b6161,0x44774211221124b4,0xbbbbb1b439fc41df,0xf0df4b4b1b241df9,0xfb41df341df3e4be,0xdfe41df239f2d41d,0x51df12121212f41,0x4474b4b7474151df,0x144e41dfab0cf171,0xb14251dfab48f14b,0x51df58f4f41df14,0xdf449fbb95f47744,0x8f4151df474b4451,0x74b88f5551df78f6,0x751df651dfa5f5c7,0x1df5851df58bbb5f,0xfbb651df414b1455,0x1f3114b7b1714b63,0x98f84b114751df44,0x8f14b14587b14b13,0xb8f4724b951df25a,0xbc8f82b1ebbc5f7b,0x2bbb59f0ebb20e82,0xf4b51df8c447742b,0x2cf82b171447741c,0x2bbb69f5ebb0e82b,0x84d51df0d447742b,0x1b8ebe51df69f59f,0x3d8fabd51dfb51df,0x12279f89c9c24b11,0xdf2061dfabe8f14b,0xdf1e41df4779f161,0x1df361df261df311,0x1177b3261dfab341,0x7b34cf547743cf4b,0x461df7b7b33361df,0x1df1e7b711df7b7b,0x251df7b7b007b0f3,0x1df4061df7b47b7b,0xdf8e51df1714b81,0x61df4b112a20dfa2,0x1df0114b6cf5cf25,0x88bc17147cf81566,0x4b1b1bd5f4b1b616,0x41142e31df73f24b,0xb1bb31df21144774,0x4b4b616129f9b9b1,0xf2861df4b4bd11df,0x61df79f4b4b2e31d,0x4472114477441145,0xf71148abe11df171,0x4b1179cf8149f78c,0xb23c921e95587b7b,0x9b533c939773c9b9,0x89f50ecb99cb959b,0x1589f61616196bcb,0x99f2b5a61df16166,0x61df56161615fbfb,0xb90903c51661615c,0x9773c9b9b73c96e6,0x999f959b9b543c94,0x1e2b0e96b6b996b9,0x6161611667b7b616,0x4bb5efb222b7b57b,0xbcb82efb0e2b4477,0x2b8841644772e2bc,0xe2b44774bb3efb22,0xdf26162e2b1efb83,0xb56b38b939c61920,0x2c354774611667b7,0x7b7b2c2c72c7b37b,0x77b2c72c007b0e2c,0xb2c1e7b47b2c0e7b,0x16161612c7b2c7b7,0x16441615d61df166,0x6fe01e17b6161614,0x3e99e032e9b30e92,0x447746116ae9b2e3,0xb02b14411e399211,0x92114477461161b1,0xe032e9b40e90e00e,0x9b2e35e97]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def d0_7_2 := [[Qo,Qa,Jm,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,0xffff0f0faaaa0a0a,Qd],[QN,Qa,Qe,Qb,Qf,Qd,QF],[Qa,Qc,Qe,Qb,QE,Qd,QF],[0xf0f0f0faaaaaaaa,Qa,Qc,Qe,Qb,Qf,Qd],[Kp,Qa,Qc,Qb,Qf,Qd,Qi],[Qm,Qa,Qc,Qe,Qb,Qd,QF],[Qz,Qs,Qa,Qc,Qb,Qf,QF],[Qz,Kp,Qa,Qc,Qb,Qf,Qd],[Qa,Qc,0xf0f0f0f0aaaaaaaa,Qe,Qb,Qf,Qd],[Kp,Qa,0xc0c0c0c0c4c4c4c4,Qc,Qe,Qb,Qf,Qd],[Qa,0xc0c0c0c0c0ccc0cc,Qc,Qe,Qb,Qf,Qd],[Jc,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,QB,Kf,Qe,Qb,Qf,Qd],[Qo,Qa,Kf,Qe,Qb,Qf,Qd],[Qa,0xc0c0c0c0c8c8c8c8,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Kz,Qb,Qf,Qd,Qi],[Qz,Qa,Qc,Kz,Qb,Qf,Qd],[QG,0xaa00aa00ff00ff00,Qc,Qe,Qf,Qd],[Qa,0xc0c0c0c0eaeaeaea,Qc,Qe,Qb,Qf,Qd],[QG,Qa,Qc,Qe,Qb,QA,Qd],[QG,Qa,Qc,Qe,Qb,Qn,Qd],[0xf0f0aaaafafa,Qa,Qc,Qe,Qb,Qf,Qd],[QG,QN,Qa,Qe,Qb,Qf,Qd],[QG,Qa,Qc,Qe,Qb,QE,Qd],[QG,Qm,Qa,Qc,Qe,Qb,Qd],[Qa,Qc,Qb,QA,Qd,Qi],[Qa,Qc,Qe,Qb,QV,Qd],[Qr,Qa,Qe,Qb,Qn,Qd],[QW,Qa,Qc,Qe,Qb,Qd],[Jn,Qa,Qc,Qe,Qb,Qn,Qd],[Jo,Qa,Qc,Qe,Qb,Qn,Qd],[0xaaaa0000aaaa8888,Qa,Qc,Qe,Qb,Qn,Qd],[0xff000000ff00cc,Qa,Qc,Qe,Qb,Qn,Qd],[Qa,Qc,Qb,Qf,Ke,Qi],[Ja,Qa,Qe,Qb,Qf,Qd],[Qm,Qa,Qc,Qe,Qb,Qd],[QN,Qa,Qb,Qf,Qd,Qi],[Qa,Qc,Qb,QE,Qd,Qi],[Jb,Qa,Qc,Qb,Qf,Qd],[Qm,Qa,Qc,Qe,Qb,Qd,Jp],[Qa,Ky,Qe,Qb,Qf,Qd,Qi],[Jq,Qm,Qa,Qc,Qe,Qb,Qd],[Qm,Qa,0xaaaaffffaaaafafa,Qc,Qe,Qb,Qd],[Qm,0xaaaa0000aaaa0a0a,Qa,Qc,Qe,Qb,Qd],[Qa,Qc,Qe,Qb,QX,Qd]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem l0_7_2 : LevelN true c0_T 7 d0_7_2 := LS (nl := 329) (nx := c0_x_6) (DH c0_P 684 [0xe91e0261e00e9b,0x1633be91e00e1b1e,0x4881e02117747416,0x88c88c8c0e34e2b4,0x2b4482b2b1e42b2b,0x2b80d80d0d5e022e,0x162e0223e2b1e42b,0xe2b2e0441e85e461,0xe2c6e36630c2b223,0x2c7b7b7e00e47b40,0x82b2b1e04e37b31e,0xb3a20dfa20df000e,0x6c036c2b3e0330e2,0x61165e01e821216c,0xb6161ab32b2b27e4,0xe0421122112886b6,0xb0b16618e020e6b1,0x5665e09521127e50,0xe0e61df0061e02e9,0x60020e6264e0551,0x1e09951e0f61df2e,0x62e0cb6bdb5e00e5,0xb4e020e3c1e04611,0x1212212cb3e032e5,0xcccb33112b312e31,0x400fe12cbcb4e00e,0x36b6bdb0afe3de6,0xe32664477461165e,0xe327b2df3c3c2e01,0xb3c9b9b3771e6b50,0x2df3c3c2e06e31e6,0x9b3771e6b50e378b,0x65e05e341e6b3c9b,0x36b8b26621771611,0xe2b0e41e8c87e03,0x1e0d82e0225e2b88,0xe372e2b880e2b0e4,0xe242e7b32e7b5e02,0x32b2df89ffcfe5f1,0x4e37a03fe3de29e,0xfa61dfc31dfbcf5e,0xf29fe05e31e73b2d,0x1e74b2df99f19ff8,0x1df521df5e024fe3,0x4e345b2dfc61df04,0x78b2df3c3c06fe0,0x3c9b9bab01e6b50e,0xb3c9b9b3c0e06b6b,0xde00e6b2e52e00e6,0xe6b51e79b2df3c3c,0x9b776b6b3c0e3471,0xe57e03c9b9b3c1e7,0x81e02e7572e6b331,0xe01e35e482b551df,0x35e482b851df837f,0xe04e32e7b5e020fe,0xfe35e482b59f816f,0x35e482b69f81e20d,0x1e217fe35e4de21e,0x49e25e482be51df8,0x2c4e01e2c8b2c39e,0x171df03e0c2c32e,0x1e05000e0c7e09c5,0xe033ab37b00271df,0x2e7b37bbb2df07b2,0x772e7b0e77b7b2d3,0xb1e341e2c5e02c2c,0xb2df07b2e01e70e7,0x7b7b0e32e7b0e74c,0x1df661df731df5e0,0xe06e341e76b2dfd6,399]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7 := ((d0_7_0 ++ d0_7_1) ++ d0_7_2)
theorem c0_l_7 : LevelN true c0_T 7 c0_d_7 := (LA (LA l0_7_0 l0_7_1) l0_7_2)
def c0_x_7 := toC16 c0_d_7
set_option maxRecDepth 32768 in
theorem c0_n_7 : 326 = c0_d_7.length := by decide +kernel
def d0_8_0 := [[Qa,Qc,Qe,0xf8f8f8f8f8f8f8f8,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,0xffffffff88888888],[0x33ff33ff00000000,Qa,Qc,Qe,Qb,Qf,Qd],[Ko,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[Qs,Ko,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,0xf0fcf0fcf0fcf0fc,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,0xffffffff00cc00cc],[Qa,0xbbbbbbbb00000000,Qc,Qe,Qb,Qf,Qd],[Q9,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[Q9,Qs,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,0xffffa0a0ffffa0a0,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,0xffffffffa0a0a0a0],[0xfff0fff00000000,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,0xc8c8c8c8c8c8c8c8,Qc,Qe,Qb,Qf,Qd],[Qa,Qy,Qc,Qe,QQ,Qb,Qf,Qd],[Qo,Qa,Qc,Qe,QQ,Qb,Qf,Qd],[Qa,Qc,Qe,QQ,Qb,Qf,Qq,Qd],[Qa,Qc,Qe,QQ,Qb,Qf,Qd,Qi],[Qs,Qa,Qc,Qe,QQ,Qb,Qf,Qd],[0xfafa0000fafa,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,0xfafafafa00000000,Qb,Qf,Qd],[Kg,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,QQ,Qb,Qf,Qd,Qv],[Qt,Qa,Qc,Qe,QQ,Qb,Qf,Qd],[Qa,Je,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,0xffff0a0affff0a0a,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,QS],[Qa,Qc,Qe,0xf0fff0ff00000000,Qb,Qf,Qd],[QR,Qa,Qy,Qc,Qe,Qb,Qf,Qd],[Qo,QR,Qa,Qc,Qe,Qb,Qf,Qd],[QR,Qa,Qc,Qe,Qb,Qf,Qq,Qd],[QR,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[QR,Qs,Qa,Qc,Qe,Qb,Qf,Qd],[QR,Qa,Qc,Qe,Qb,Qf,Qd,Qv],[Qt,QR,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,0xff50ff50ff50ff50,Qf,Qd],[0xaa0aaa0aaa0aaa0a,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,0xffff00f0ffff00f0,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,0xffffffff00f000f0],[Qa,0xafafafaf00000000,Qc,Qe,Qb,Qf,Qd],[Ql,Qa,Qc,Qe,Qb,Qf,Qd],[Ql,Qa,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qk,Qb,Qf,Qd],[Qa,Qc,Qk,Qb,Qf,Qd],[0x50f050f050f050f0,Qa,Qc,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Jr,Qd],[Qa,Qc,Qe,Qb,Jr,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,Qj],[Qa,Qc,Qe,Qb,Qf,Qj],[Js,Qa,Qc,Qe,Qb,Qf,Qd],[Js,Qa,Qc,Qe,Qb,Qf],[Qg,Qc,Qe,Qh,Qf,Qd],[Qg,Qa,QB,Qc,Qe,Qb,Qf,Qd],[Qr,Qg,Qa,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qy,Qc,Qe,Qb,Qf,Qd],[Qo,Qg,Qa,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Qb,Qf,Qq,Qd],[Qw,Qg,Qa,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,QI,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[Qz,Qg,Qa,Qc,Qe,Qb,Qf,Qd],[Qs,Qg,Qa,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Qb,Qf,Qd,Qv],[Qt,Qg,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,QB,Qc,Qe,Qb,Qh,Qf,Qd],[Qr,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Qa,QZ,Qc,Qe,Qb,Qf,Qd],[Qa,Qy,Qc,Qe,Qb,Qh,Qf,Qd],[Qo,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[QC,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qh,Qf,Qq,Qd],[Qw,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Qa,Qc,QI,Qe,Qb,Qh,Qf,Qd],[Qa,Qc,Qe,Qb,Qh,Qf,Qd,Qi],[Qz,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Qs,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[0xffaa0000ffaa,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,0xffaaffaa00000000,Qf,Qd],[Qu,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qh,Qf,Qd,Qv],[Qt,Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Qp,Qa,QB,Qc,Qe,Qb,Qf,Qd],[Qp,Qr,Qa,Qc,Qe,Qb,Qf,Qd],[Qp,Qa,Qy,Qc,Qe,Qb,Qf,Qd],[Qo,Qp,Qa,Qc,Qe,Qb,Qf,Qd],[Qp,Qa,Qc,Qe,Qb,Qf,Qq,Qd],[Qw,Qp,Qa,Qc,Qe,Qb,Qf,Qd],[Qp,Qa,Qc,QI,Qe,Qb,Qf,Qd],[Qp,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[Qz,Qp,Qa,Qc,Qe,Qb,Qf,Qd],[Qp,Qs,Qa,Qc,Qe,Qb,Qf,Qd],[Qp,Qa,Qc,Qe,Qb,Qf,Qd,Qv],[Qt,Qp,Qa,Qc,Qe,Qb,Qf,Qd],[0xf0f0a0a0f0f0a0a,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,0xffffaaaa00000000,Qd],[0xffffaaaa,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,0xf0f0fafaf0f0fafa,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,0xffffffff0000aaaa],[Qa,Qc,Qe,Qb,Qf,0xffff00ff00000000,Qd],[0xcc00cccccccccc,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,0xfafafafaf0f0f0f0,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,0xffffaaaaffff0000,Qd],[Jt,Qc,Qe,Qb,Qf,Qd,QF],[Qa,QB,Qc,Qe,Qb,Qf,Qd,QF],[Qr,Qa,Qc,Qe,Qb,Qf,Qd,QF],[Qa,Qy,Qc,Qe,Qb,Qf,Qd,QF],[Qo,Qa,Qc,Qe,Qb,Qf,Qd,QF],[Qa,Jm,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qq,Qd,QF],[Qw,Qa,Qc,Qe,Qb,Qf,Qd,QF],[Qa,Qc,QI,Qe,Qb,Qf,Qd,QF],[Qa,Qc,Qe,Qb,Qf,Qd,QF,Qi],[Qz,Qa,Qc,Qe,Qb,Qf,Qd,QF],[Qs,Qa,Qc,Qe,Qb,Qf,Qd,QF],[Kp,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,QF,Qv],[Qt,Qa,Qc,Qe,Qb,Qf,Qd,QF],[0xffff0000aaaa,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Kf,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Kz,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,0xffff0000ffffaaaa,Qd],[QG,0x5555555500000000,Qc,Qe,Qb,Qf,Qd],[QG,Qa,QB,Qc,Qe,Qb,Qf,Qd],[QG,Qr,Qa,Qc,Qe,Qb,Qf,Qd],[QG,Qa,Qy,Qc,Qe,Qb,Qf,Qd],[QG,Qo,Qa,Qc,Qe,Qb,Qf,Qd],[QG,Qa,Qc,Qe,Qb,Qf,Qq,Qd],[QG,Qw,Qa,Qc,Qe,Qb,Qf,Qd],[QG,Qa,Qc,QI,Qe,Qb,Qf,Qd],[QG,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[QG,Qz,Qa,Qc,Qe,Qb,Qf,Qd],[QG,Qs,Qa,Qc,Qe,Qb,Qf,Qd],[QG,Qa,Qc,Qe,Qb,Qf,Qd,Qv],[QG,Qt,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,0xff55ff55ff00ff00,Qf,Qd],[0xaa00aa00aaaaaaaa,Qc,Qe,Qb,Qf,Qd],[0x88888888cccccccc,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,0xf0fff0fff0f0f0f0,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,0xffff00ffffff0000,Qd],[Qa,Qc,Qe,Qb,QA,Qd]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem l0_8_0 : LevelN true c0_T 8 d0_8_0 := LS (nl := 326) (nx := c0_x_7) (DH c0_P 5845 [0x5e24e10afe20efe1,0x1b40e1b1e041b5e1,0xefe11e05e1001d0e,0xe1ae1b2e01e11e00,0xfe12d2e1b7e01,0x40e170e1b0041b1e,0xe410e420e42e60e,0x4fe68e420e415e3,0x6604fe05e41e61e3,0x772e5b2e25b221e4,0x3e01011b01b3e044,0xa0a1616e03e24e5b,0x41b1b0114227c1e0,0x10e01e21660e10e0,0x1eeb82e22b4e0a61,0xe02eb2b2b3e04477,0xe14e504fe20cfe10,0x100dc0e546e5de25,0x1e11e00cfe11e05e,0x13d2e53e008fe500,0x20e4116e51e000fe,0xe420e404fe64414,0x38e460e415e30e41,0xe5b08fe05e41e61e,0x15053e0447744e22,0x25b5b224e5b1e010,0x616e02e251f0e00e,0x544122fd1e0a0a1,0x4e21eeb2b0e01015,0xe01e21661e044774,0xe22eeb3e0a6110,0x3fe11efe204fe1ae,0xcfe20cfe17e31e70,0xe22e600fe300fe11,0x65e28e460e410e4d,0x21e4665e40cfe2be,0x41b5e65e204fe6ae,0xe0ec0e1b40e1b1e0,0x26162e05e60afe21,0x60e342e23991e1b2,0xe3611600f1b36646,0x1b822991b0e33e23,0x13347d31b3444e9,0x661e0ec1b7e060e,0xab007fc0e061160e,0x2333e20e91e1b1e2,0x44e91b522991b1e,0xe28b1e0410f01b0,0x98b8e267616170e9,0x7a1e9ab5330e721e,0xe30e462e761712e,0xc0e25b4e37221616,0x5b7e20e3616330e0,0x1e347741e0c5e30e,0x131636331420f3cb,0xf0e37ab331616446,0x31e21130e6312261,0xe36116113664663e,0xb2b2e2acac0e22b5,0x748ebeb820e32ebe,0x75e64c0f3cb1e347,0xe74e619e00e720e,0x71e61e704fe62e3,0x24e3be6441421efe,0x5fe460e4118fe04,0x81dffb1e0eccb5e6,0xab5e6331cb1cb330,0x306fe62eab1e3ab,0x310f007d2e01e60e,0x6c0f3320f3e30e63,0x8b7de90e78b3e35e,0xb0e343e9ab53e799,0x3716164462e7644a,0x664666e02271665e,0xe30e7611693fab7,0x870e98b75e90e78b,0xfe64e342e741e9ab,0x71f0e546e5de211,0x3f0e51e22e62e21e,0x704fe19e05e6de2a,0x37de11afe071e11e,0xe01e10e030efe1ae,0xf5f2b3d0f0081f2,0xe10e0281df781df0,0x6c3391f3330f3e30,0x1f3300fe162b336c,0x8b8b338b8bc3f33a,0x424e30cfe60e133,0x6601fe420e4118fe,0x31a9f3db441223e4,0x381dfdbdb2e20e31,0xdb1e3484c4c81b1b,0x21b1b26162e381f3,0x23e361162e236bdb,0x81dfdb1e01103e32,0x61166e060e010e02,0x1b5e28b007d3f0e0,0xdb4433554c4c51b,0xb6bdb21b1b2e0d0f,0xb528b5e02e233226,0xe76441a8b8b773e6,0xb8b28b8b1e346762,0x616330e76e2674e6,0xe5b25b1e24e37221,0x364e330f35b44772,0xe5b25b5b0e361316,0xb331616e32e20e35,0x63644122e3f0e378,0xeeb822b3e2446131,0x63e391f2b2b44771,0xe36110e31e21130e,0xe02e32eb2b22b2b4,0x1e3a1f36e6b578b1,0x78b8b7448b3e7441,0xe3716163e78e6b8b,0x1660e10e74e0f8b8,0xe30e76113e0227,0x8b8b773e6b878b1e,0x78b8b2e3c3f38b44,0x202fe131e71e6b8b,0x204fe11e35e10afe,0x20afe11e35e10cfe,0x17e31e703fe11efe,0xe300fe11cfe20afe,0x410e4de209fe600f,0xe19e40cfe28e460e,0xe5401fe54d0e5258,0x540f505fe10e58d0,0xf0e5f0f01fe59d0e,0x170f3b60f3b7e550,0x5b1f5f3f1e11e55e,0x502fe1506f5c1f6e,0xf1f04fe1f5d1f01f,0xe114f512f55e102f,0x580f3b5522f0b0ef,0xd7e54d3b5532f0b5,0xd90f553e13e5bd5a,0x42f11f0b5524f0bc,0x55e1ed52f21f0bdd,0x34f40b5570b762f5,0xf55e1416f72f0b5d,0xf544f02fe182f5a0,0xe15592f554f6e526,0xf56f46f564f36f50,0xc2f5b2f55e174fa2,0x5e15e2de108fe211,0x71e11e70efe11e3,0xfe1ce3704fe11afe,0x70e16e01e10e0702,0xefe11e35e10e32e,0x55c9f86e5b9f566f,0x6f55e9f85876fd9f,0x50aff9f51e1288d8,0xdf3af2af96f1af8,0xde80df28d80df8c8,0xfe1090df82f80df5,0x84f855b6fa6f5802,0x5fe178557490df48,0xf56af6e55af54af0,0x8af7af50e155890d,0xd90dfc90dfb90df5,0xf5f90df55e1e90df,0x420e44e140e10a0d,0xe18e46141e1ae00e,0x1e11e30e10e6402f,0x619e42e10afe04e4,0xe11e461e15e0410e,0x41e143341e10e03d,0xaf51a0df0dfe10e3,0xaf1e51e13a0df159,0xd2f5c6f2e1594f5a,0xa4f03ff2f31f5e2f,0x5c4f5b4f51d6f5e1,0xe5220e51baf0b2e9,0x522f0b5240f55220,0x66f53a55772e5225,0x10b160b6133554af,0x51a0df51b0b0b556,0x5110b0b1e50bdb95,0xdf81e51b0df50b1e,0xe0b50e0b5580b2b0,0xb2521e56b0be6f50,0x63b6113b1124d3b3,0x5613b3b3e50b0b16,0x5221e95813f3b81e,0xe5225580f3b529d5,0x555afb9f53a55002,0x559af51b3b3b5503,0x50e3bd4f5e50bdb9,0xdf82e9556b3b23f,0xf580e2884881817b,0x1e8228854fad82f0,0x40e8c9f880e480e3,0x8dbdb95561816861,0xb0b8caf852e8aaf,0x86b886e586881188,0x5f6f0501e50e83b8,0xb881e91edb1108d,0xf2e6b1e50b13f33f,0x55221e94e507f543,0xe5225592fbd5250f,0x5576fd9f54a55002,0x95594f5dbdb95504,0x6b0e581e5d4fdbdb,0xe20e8b1e56b3b3b5,0x255cd90f5201f550,0x1770e51a55772e52,0x57aff9f545c5c577,0x55d2f58b8b955345,0xb0e56b5e58b96161,0x6b161617fe4f0e50,0x8dafb0f8527f0b55,0x52522c0df0b0b112,0xb4e50e8b0e60b10e,0xbeaf850b0e5110b0,0x2d1f550e20e8b580,0x5772e5225524f0b5,0x5534558af0af54a5,0x58b955e2f58b0b0b,0x556b0b37f52e0b1e,0x1f3b80e20e2b847f,0x881816c0df88221e,0x71e8228811f0b822,0xb40e81af880e480e,0x2b0b0b61816860e3,0x7f3b3b5852e831f8,0xaf88688115e3b885,0xe80e0b8855880bff,0x4f60f5b0e21e5b2,0x5b225b5bdd42f5b2,0x6f5b1c1c45b3371e,0xf5b331345b5b2af9,0xc5b330e5b15dac0d,0xc5b5bf2f0e5b0c0,0xfe6f0e5b0e0c0e5b,0x5b513f5f4f5b0c23,0xe80b80b37fe4f0c,0xf50e0c0e5b0e0c5b,0x77f2bf67f5b0f51b,0x20b23bf0b0b11e0b,0xb110b0e60b110b0b,0xf560b0b113e3b550,0x20ecb0b5b0b50b87,0x1f0b0b2f1f3b0b0e,0x40b0e71e0b20e0b2,0xb0bc80df3af0b45c,0xb03f0bcb1e3b340,0xb17f4e3bcbcb6c0b,0xdf881140bcc81e0,0x1180e6811884842d,0x118865b83d0df558,0x2b0e8584d0df8688,0x2f8202f70f80e20e,0xe483371e82288ed5,0xac2b40e8d80df880,0xbeb2e8a4f82b2bac,0xea0e8b50e80b0e8e,0x55b2fa0f5712f550,0xfa6f54455772e577,0x57717754414455b6,0x955b4f58b8b95544,0xb527f56b5e52e8b,0xe85e56b4bf0bb0f,0x811884845bf882e5,0xb86bf80e581180e6,0x8b1e5868811880b0,0xf82f8714f580ea0e,0xe480e71e87788c2,0x8b8b95540e884f88,0x7f586b0e52e8c4f8,0xdf51b6161551e84,0x1b26112ebb1e1b1a,0x9bbb54b1bbb3e1b2,0x5fbb97fbb1e9b7bf,0xe9bb8bf58ebb1b50,0x1ebb166139bf1b33,0xe1b1124b1bbb6116,0xfbb15f0e9b521b20,0xbb1e1b9af51bbba7,0xbb1b1b2abf9b9b6e,0xbf1b33e9bbb7f5bb,0xbde13a0df03fe13b,0x555e124b4b0e1b21,0x4b0e1b41b5570e1b,0x1e1b1e5115e1b44b,0xb2e0dfbb0e9b51e1,0xf85e9b55e13e0dfb,0xdfbb1b25f1e1baa,0xb41b46116bb15f5e,0xe9b54b1b6e0df3e1,0xbbb35f1b1b2525f8,0x15548e0df1b43e9b,0xf9e0dfbb1b25f166,0xb1bae0df6116bba7,0xcbf501b00e1b1104,0xe1b94f54e9bdbf9b,0xb5525f9b2e1babf2,0x3e9bbbb45f1b1b21,0xe4b5e1554c7f1b4,0xbab8e155f4b1b1b2,0xebf0e4b40e4b74ba,0xbbae1c6fae140e4b,0x35f9b9b1bab1e11e,0xbd7fab3e11b45f1b,0x5e1f7fbbe7fbbabb,0xd2f58bfbfab08fab,0xab27e9b61610e58b,0x8f0e5bbababd7fab,0x477416168b8b65f1,0xab177ab7715c5cab,0xfbbab48f0dfab4ab,0x85f38f53f28fab75,0x2ab261163e9b1661,0xbbabbb4babbb3eab,0xe2f58b0cfbbef0df,0xbbabab23e9b0e58b,0x44770e8bbb48f51e,0xb616195fab458fab,0x1b0ebb0e82b31f82,0x26116ebb568fbbbb,0xb4bbb11211bb4b4b,0xb5bbbb88f78fbb54,0xbbba5f1ebb2ebbba,0x4b5fbc447742b2bb,0x7f8bf5e5bf2f5b5b,0x7f563f25b22e0dfb,0x48f18fe7f5b5b25a,0xb41feb41fbba5fbb,0x4b498f5b447743e5,0x53314ba8f0e5b133,0xfc8fc5f553fabb8f,0x6114ebb1660ebb1c,0x4bbb11211bb4b4b2,0xbcb5bbb5bb2cf54b,0x5f9ebb0e0bcb03f0,0x4774cbcbd8f1ebb6,0x5515f16614e8f6c4,0xb461165b41f311df,0x4b4b411df3eeb4b4,0xf82bbbbb585f3cf5,0x2eb23e0df0e82ba4,0xfbb41fbbf7febeb2,0x4cfeb447742b2bd8,0xe19e00e720e75e14,0x11e704fe12e30e75,0x1e72e103fe31e71e,0x420e41e11e30cfe1,0x4b5e1ce4ce110fe0,0x4b711df4b1b1b20e,0xb5e120e4b811df0e,0x6fbe140e4b74baba,0xe11bbbf1b9bfce1d,0x1b8e0df9b9b1bab1,0xf8f0dfab1e11bc7f,0x4cfe8f98fb5fab58,0x58b6cfab5cfab7e1,0x7e9b61610e58bb4f,0xfbbab75f08fabab7,0x416168b8b7cfbb53,0x7144ab45cfab4477,0xd5fabab544177ab7,0xb1e9b166155d5fab,0x46116bb85fd11dfb,0x4babe11df3eab4ab,0xe88bc4f81eabd5f,0x5fabfbfabab73e9b,0x546cfab44770e8b9,0xb0e9622155ab5d5f,0xb1b2db921e9220ed,0xb561613db93a77a1,0xe90e1cb1e9cb51b1,0xb9cf2b1e98cf9cb1,0x50ecb99cbcb952bc,0x1220edb994ccbacf,0xa1b1b2db925e9622,0xcbcb16613db93a77,0xb2b0e951e4c1e955,0x55cb51b1b52be5ff,0xfbf8f0e94cbcf3e9,0x40edb0e96441e94c,0x3341b1b2db921e94,0x81b1b861614db944,0xb6cb2b521df2b92b,0x2b94c2b2bae90e12,0xe96600edb50e2bfb,0xdfcb2b2b1660e100,0x51e4c1e9cbe5f621,0x929e9821df9721df,0x4db9443341b1b2db,0x52b1e9bcf951b1b5,0x926e94cfbfb94c95,0xe8b1477abab8b28b,0xb548b94996771770,0xe96b5e9616158b8,0x6a21df921df0e5cb,0x2b8bccfcb996b161,0x3e91122bd21df09f,0xb0e90e1cb4e94e8b,0x552bcbe21df2b8bc,0xabab8b28b929228b,0xe958b8b548b94477,0xf996bcbdcf52ecb1,0x2b610efb222b88ec,0x4bb1ecb0e2612b16,0xb92b52b87e2b4477,0xe15efb5131dffbf,0x31df231df2b5662b,0xecb2b2b8b52b2b3,0xb0c20c220e5b2e2b,0x145b0c44770e5b25,0xe5b330e5b0e0c633,0x431df5b0cf8facf5,0xcf921df0c5b5e5f5,0xe0c5b0e2bcb2bcbd,0xb531df50e0c0e5b0,0xf731df631df509f8,0xb6626cbcb11ecbfc,0x2efb55cb16611cbc,0x5cb931df566cb0e1,0x3efb22cb0b0b5bcb,0xcb0b4cb6c44774bb,0xba21df4efbcb0bcb,0x62b64416ccc2b1ec,0x2ac222b8844612b1,0xb4477ebeb2b22bac,0xb65b2ba31df555e2,0x2bb31df5662b0e12,0x2bacebebac82e2b5,0x79aa8b550e2bcb2b,0xb94477abab8b78b9,0xb544677177644148,0xcf96b5e9616158b8,0xbc31dfcb09fcb8bc,0x3e9114550e2b5e96,0xcb2b19f2b1e94e8b,0xa3e8b2b0e90e12b6,0x477abab8b78b979a,0x6b1e988b8b848b94,0x729e8b51e2becf99,0xe30e746e74e63e72,0xe61efe01e704fe60,0x424e41e60e3704f,0x35e6ee44e64112fe,0xfe6441e7444e6de0,0xe3447741e60e3707,0xe01e704fe112fe00,0x38e72e1ae71e109f,0x741e10e370cfe1ee,0x449e112fe00e3447,0xfe62e74477447447,0xe0424e41e60e370c,0x338e6ee46e64112f,0xe01e41e3444e64e0,0x41e342e63e03ee68,0x1e304fe112fe00e,0x442e1be341e109fe,0x1e11e70cfe108fe3,0x1e427742440e71e4,0xfe4de103fe7441e1,0xe3482df60e44e109,0xde65e45e65e41e11,0x1e1b30e9616117e4,0x3f31df3346111e03,0x1b3662664e34ab0e,0x2e1b37e9de0041df,0x1e04433461160033,0x2660662141df1b,0xe901fe031e1b30e9,0x41e1b44882e1b07,0xe4dbdb1b4e46113e,0x66e03e1b49e97e00,0xab003241df004611,0xe9112660662110e0,0x341df1b5e02e1b40,0xe602fe1b09e97e02,0xe600141df0e1b00d,0xe1b20e1b1e041b5,0xdf1b1b3e01e63e01,0xe05e65e00e600341,0x3fe030e48b44e91,0x675cab9e34e91616,0x31668b8b0e376636,0xb3662667e36113e0,0xe48b40e9441dfa,0xe3747aab334e9de,0x2e2b44884168b8b,0x6115e04429f001b0,0xe4ab0e4641df0e4,0xc8bcbc5e3741df2b,0x5b40e0c2b4e42b8b,0x3fe00e36163310e4,0xc5b5b44841df2b0,0x1df1e3ab3474745e,0x261316362e35b394,0x6113e031130e6312,0xe6c113662666e34,0xe3239fae030e4cb4,0xb4e33e6cb41df2b2,0xb4e46113e041661c,0x22e2b4488c41df2,0xeb8ebeb0e3239f3e,0x3e612b2b1e42b2b8,0xfd41df1e0141df2b,0xab1e3abab8e6492d,0x6fe63312b12b33ab,0xe30e66e01e60e030,0x5e63b41df3841df3,0xe4163e48b40e91e3,0x2e34e4ae902fe031,0x1e41416464410e8b,0xb8b2e46115e04166,0x99e0430e48b44888,0x20e73e60e8b5e44e,0xe717444e619e00e7,0xe741e61e704fe640,0xe50011fe60ffe01,0x526e51e63e0f41df,0xe50e0051df0e010e,0xe65e00e600151dfe,0xfcb0e030efe11e05,0x100592dffb00251d,0xf349f3e36e15e01e,0xb1e38b8b5e13451d,0xe1336cbacac338b8,0x41e11e70cfe11e35,0x37744de116fe01e7,0xe400fe1482df418e,0x1e11e34e4551df1d,0xdb2e302fe41e15e4,0xb2e00e3131651df3,0xc4c50e32692dfdbd,0xdb61611b1b377554,0xf3346111e0331e6b,0x5e00e348b0e3751d,0x33592df0db3e0101,0xb1ba77554c4c55e0,0x3346116003316611,0xae0331e6bdb0e044,0x1e484c4c85e00e1b,0x41b1b0e841611b1b,0x1015e03e46113e04,0xdb2e044606221226,0x4c4c50e02792dfdb,0xe060e011b1b43355,0x3851df00461166,0x4fe041e6bdb008b,0xb5c38b771778e6b5,0x616ae0345e6b8b38,0x3131951df38b8e31,0x8b8b773e6b55e02e,0x36113e03166338ba,0x2b2bde041e6b8b3e,0xe41ebc80e32c41df,0xdb001e2b884e2b0,0xf0e46111e04459f0,0xe03e3448b0e4b51d,0x772e5b1e349f35b2,0xb2261316361e35b4,0xbe00e361633142e5,0x2e369f1e38b34161,0xcb2e044226131636,0x1ecc0b1e3451dfcb,0x31130e60e3cb477,0x41ecccb2e346113e,0x44741df2b2b6e03,0xe04e2b0e41eeb85e,0xe32e2b0e83e46113,0x8b0e4773e6b55e01,0x6b8b0e41416461e4,0x3433431e4161e41e,0x44ab48b5e416143e,0xe04166445e6b85e0,0x348b8b0e81e46115,0xe10e0302fe12e344,0x4e340e11e0443341,0x10e0304fe11e45e1,0xe340e11e0443341e,0x8e61e41b92df5e14,0x1e41e3444e64e033,0x3ee126fe03ee68e0,0xe1be341e109fe01e,0x1e70afe108fe3442,0x27742440e71e41e1,0xde103fe7441e11e4,0xcf7bf1b0df5e2be4,0x1df35c775c562df8,0x2a08fe233751dff3,0x35c775c0e2d51df2,0x2e3d92df582df]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def d0_8_1 := [[Qa,Qc,Qe,Qb,Qf,Qd,Q0],[Ji,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,QB,Qc,Qb,Qf,Qd,Qi],[Jj,Qa,Qc,Qe,Qb,Qf,Qd],[Q1,Qa,Qc,Qe,Qb,Qf,Qd],[Qo,Qr,Qa,Qe,Qb,Qf,Qd],[Qr,Qa,Qc,Qb,Qf,Qd,Qi],[Qa,Qy,Qc,0xeeeeeeeeaaaaaaaa,Qe,Qb,Qf,Qd],[0x22222222aaaaaaaa,Qa,Qy,Qc,Qe,Qb,Qf,Qd],[Qo,Qa,Qy,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Q2,Qb,Qf,Qd],[Jn,Qo,Qa,Qc,Qe,Qb,Qf,Qd],[Jo,Qo,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,QJ,Qb,Qf,Qd],[Qo,Qa,Qc,Qe,Qb,Qn,Qd],[Qa,Qc,Qe,Qb,Qn,Qd],[Qa,Qc,Qb,Qf,Qq,Qd,Qi],[Qz,Qa,Qc,Qb,Qf,Qq,Qd],[Qa,Qc,Qe,Qb,Qq,Qd,Qv],[Qa,Qc,Qe,Qb,Qf,Ke,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,Q4],[QP,Qa,Qc,Qe,Qb,Qf,Qd],[Jk,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,Q5],[Qa,Qc,Qe,Qb,Qf,Jl,Qd],[Qw,Qa,Qc,Qb,Qf,Qd,Qi],[Qw,Qt,Qa,Qc,Qe,Qb,Qd],[QN,Qa,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,QE,Qd],[Qa,Qc,Qe,Qb,QE,Qd],[Qs,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,QI,Qb,Qf,Qd,Qi],[Qa,Qc,Qe,Qb,Qf,Qd,Qi,Jp],[Jq,Qa,Qc,Qe,Qb,Qf,Qd,Qi],[Qa,QT,Qc,Qe,Qb,Qf,Qd],[Qs,Qa,Qc,Qb,Qf,Qd,Qi],[Qa,Qc,Qe,Qb,QH,Qd,Qi],[Qm,Qa,Qc,Qe,Qb,Qf,Qd],[Qm,Qa,Qc,Qe,Qb,Qd,Qi],[Qm,Qa,Qc,Qe,Qb,Qd],[Qa,Qc,Qe,Qb,Qf,Q6,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,Qi],[Qz,Qs,Qa,Qc,Qb,Qf,Qd],[Qs,Qa,0xafafafafaaaaaaaa,Qc,Qe,Qb,Qf,Qd],[Qs,0xa0a0a0a0aaaaaaaa,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Q3,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Q7,Qd],[QK,Qa,Qc,Qe,Qb,Qf,Qd],[Qt,Qa,Qc,Qe,Qb,Qd,Qv],[Qt,Qa,0xaaaaffffaaaaaaaa,Qc,Qe,Qb,Qf,Qd],[Qt,0xaaaa0000aaaaaaaa,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Q8,Qb,Qf,Qd]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem l0_8_1 : LevelN true c0_T 8 d0_8_1 := LS (nl := 326) (nx := c0_x_7) (DH c0_P 1550 [0xdf9cf97f2b0df5e2,0xafe25e31368e3662,0xe4602fe36318e31,0x60e410e44e248e21,0x5e482b05f85e28e4,0x5e29e40e2440bfe2,0xe3762dfacf8bfe6f,0x2246e2d51df35e2b,0x7e37a01fe300fe23,0x410e424224210e46,0x82b15f85e28e460e,0xe2448e244de25e4,0xe066e060e0109e4,0x2a0e033e51df4e01,0x862dfe5fa7f13f8e,0x9f02fe041e226fe0,0x7e24223ce22ea337,0xea962dfbcfabfd4f,0xfe031ea2202fe031,0xdff8fb7f23f2e218,0x4e03a33a25fe0a62,0xe3411b0041e85e1b,0x3e91b80e3244ce91,0xc85e00e1b2e31e42,0x800441b1b8e484c4,0xce03e44b113e041e,0x2b25f803fe00e321,0x60e35e21bfe37e48,0x21df5e0dfcaf3313,0x304fe28e34b62df5,0x2e3a33460e3108fe,0xb8e347e20e4061df,0x2792dfdbdb000e1,0xe6d1e0554c4c50e,0x114b6e01b0e00e1b,0xb008b0e0161df1e0,0xb1bdb0e58e06b6bd,0x7e02982df4c4cdb1,0x53e019010e50e6d,0xe03e6b0e0261df6e,0x9e0df33f62e0102f,0x626fe0c62df621df,0xfae00e200fe010e0,0xfbe08a2df0e0161d,0xa2e0261df0e07a2d,0x21dfcbf43f0e035e,0xc71ea29fe0d62df7,0x821dfdbf07f7d3ff,0xa2df77361dfe62df,0xea33851df241df3a,0xf7b71df79ea779f0,0x79a2df0e32e7d81d,0x92df882df3461df7,0xf18fe4f1e02ea33e,0x9e34774f62df921d,0x7a4e37561df2afe0,0xe23221e404fe21e4,0x72dfa21df65f17f1,0x7404fe20e344e740,0x7f1e71ea00fe344e,0x41e7172dfccf75f2,0x11fe36e702fea8e3,0x82b28f85e0333e72,0xce00e373e41464e4,0xaee03e4661df0042,0x18e4561df332e424,0xfb0f5e0de428e464,0x340e74272df09f53,0x61afe01e762e711e,0xe3773f0e71e412e7,0xe36de00e360e310,0x1df38fdaf5e0ae31,0x4e344774372dfd2,0xe420e410e461bfe,0xf85e03e460e414e0,0x22fe01e75e482b85,0x2dfe21dfef0dfeaf,0x3e31363e34477447,0x6313e3447741efe2,0xb0cf88e273f02fe3,0x14fe23e41464e482,0x6414e40e2445e244,0x7f1e27e3de205fe4,0x4774572dfdcf48f3,0xe34477400fe24e34,0xa7e773f5e37447ad,0xea3ae74abe34e74e,0x2dfecf95f47f1e71,0x25e33e75ea4e3467,0xf131df68f57f06fe,0x459f29f44774772d,0x447740e2861df7e2,0x5e22e40a2dfb82df,0x872df231df78ffaf,0x23e41461e41e70e4,0x6411e41e74e420fe,0xdf88f0bf5e207fe4,0x1df44774972df331,0x89f08fe24b51df64,0x2dfc82df447740e2,0x4246e210e465e41a,0xeb85e28e460e410e,0xe4224409fe24e41e,0xe35e482ba5f85e29,0x9f406fe2861df226,0x5e4a61df30e43e28,0xe365b330e0c01fe3,0x5b6841df0c00fe02,0x99f1e3ab331e0c36,0x5b320f0c2e32e1c4,0x35b2b2df05b0e23e,0xb1c45b3373e5b49f,0xe34e5b635b30f35,0xdf1e38b3314b1be0,0xdf2e2331362e3d61,0x31df63ff4f1e2671,0x10e36e27e3a72df4,0x251f1e204fe360e3,0xf81e01ee013fe36e,0x1ffe01e35e482b41,0xb72df531dfb8f1bf,0x5fe03e38b3ab7e34,0x763e373f6e3536b2,0xe719e00e720e710e,0x67f5e040e723e760,0x1c4c72df631dfc5f,0x1c0ffe06e1c1e71c,0xf5e0a14fe1c1e71c,0x3d72df731dfc8f2b,0xe03e3d61df399f4e,0xe33b2df31b2df15f,0x5e07f61df7e61df3,0xc0e375b2df74b2df,0x7e3f61f7771df007,0xf3e72dffcf1cf77f,0x71df0e03369f941d,0x1df7e71df3e0fd03,0x2a2dff82df1e37e8,0xf931df2cf87f5e23,0xe3462e711e74f72d,0x412e761e741afe24,0x44772e5b5e202fe3,0xe30afe23e31363e3,0x774477a6e363107f,0xfe2a61df42e273f3,0xd8f81e2ae427e400,0x4be20e439f3e482b,0x410e2bae4092df3e,0x1e8335e46ebeb3e0,0xb0e37e48ebeb85e0,0x113e0440e2b0e462,0x4e41eeb85e05e44b,0x262e01033441e833,0x31df311df3d0df5e,0x6ce044334082dfa,0x433071df4e010e,0xfe0ce2422304fe2a,0xfb31df3cf4d0df07,0x1e73e41464e4182d,0x608fe46414421fe0,0x442e70e420e410e4,0xcf4bf5e0de460e41,0xe75e4282dfc31df7,0x5f81e71ea132fe01,0xe7bea1e74e4882bd,0x40e95e041e8bee4b,0x3e9ab85e01e4883e,0xe468b441e74471e4,0x3e44b115e01e48b0,0x1e4880e45e6b85e0,0xf771768e041e7447,0x4382df19fd11df6b,0xe711efe04e340e7,0xe7271e473f4e746,0x6e340e744]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8 := (d0_8_0 ++ d0_8_1)
theorem c0_l_8 : LevelN true c0_T 8 c0_d_8 := (LA l0_8_0 l0_8_1)
def c0_x_8 := toC16 c0_d_8
set_option maxRecDepth 32768 in
theorem c0_n_8 : 192 = c0_d_8.length := by decide +kernel
def c0_d_9 := [[Ko,Qa,Qc,Qe,Qb,Qf,Qd],[Q9,Qa,Qc,Qe,Qb,Qf,Qd],[0xa0a0a0a0a0a0a0a0,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,QQ,Qb,Qf,Qd],[QR,Qa,Qc,Qe,Qb,Qf,Qd],[KC,Qa,Qc,Qe,Qb,Qf,Qd],[Qg,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qh,Qf,Qd],[Qp,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,0xffffaaaaffffaaaa,Qd],[0xaaaa0000aaaa,Qa,Qc,Qe,Qb,Qf,Qd],[Jt,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,QF],[QG,Qa,Qc,Qe,Qb,Qf,Qd],[0xff00ff00000000,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,QB,Qc,Qe,Qb,Qf,Qd],[Qr,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qy,Qc,Qe,Qb,Qf,Qd],[Qo,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qq,Qd],[Qw,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,QI,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,Qi],[Qz,Qa,Qc,Qe,Qb,Qf,Qd],[Qs,Qa,Qc,Qe,Qb,Qf,Qd],[Qa,Qc,Qe,Qb,Qf,Qd,Qv],[Qt,Qa,Qc,Qe,Qb,Qf,Qd]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem c0_l_9 : LevelN true c0_T 9 c0_d_9 := LS (nl := 192) (nx := c0_x_8) (DH c0_P 1577 [0x8e120e11d0e162e1,0x1145f0e12d0e12ea,0xea1e11e202fe10e2,0xe13d2dc20ea21e15,0xe151f0e167e11ea5,0x1fd0e12ea0e11e20,0x2e11e206fe1e7f0e,0xf20ea21e17ea12,0x18e23e11ea5e17d2,0xe110f0e1a0e1fc5e,0xfe29e12e23e165f0,0x120e62211e35e10a,0x261f61e2ae612e21,0xf9b9b2ab1e620e62,0x261e120e1283f2c0,0xe6a3f271f2ab293f,0xe6d0f0e681f0e6a6,0xfabb3fab7e6f5f0,0xe61168f10e23e13,0xc3f0e1a0e1a1f6e1,0x1e2be127e1a5f0e1,0x3f2d3f3c3c28b1e1,0x4d28b2e0f20e122e,0x19d8b40f8b5e18d2,0xe20e150f2e1c8f2e,0xf0e1a0e160f1e17,0x4fe204fe1e8f0e17,0xa24e11e35e15e210,0xf06f1e1c1fb1f1e1,0xfe1f4e1d1f21e101,0x2ff1f1e1aa1e104,0x12e62e114f12f1e1,0x580f11667e122f2e,0x5ad1e5110e65532f,0xf5cd90f561e155bd,0x5665e1dd42f11f24,0xce122f8e152f521f,0x134f2e11b62f1bed,0xf1b5d9b9b1bab22e,0xab16f2e122e11b72,0x4f26f44fab82fa0f,0xe136f0e1a9e192f5,0x6fab1146f0e164f0,0x1660e123e1a2fab5,0x16611663e1211661,0x2f974f06fe611661,0xc2f0e98b110e699b,0xfb9f8b61e19966f9,0x86fe9f76fd9f8bc9,0x10af8bf9f8b665e1,0x605fea76e61aaae6,0xe371af2e622e71e,0xe696f2e31101fe6,0xe1a0e123e1662af,0xdf0e167e120e13af,0xfe1d41df0e1c80,0xe32e71e1cea71e1a,0xdf0e123e11e35e10,0x120e1f80df0e1e41,0xe1611a0e1090df8e,0x1e10e031e1a6f00f,0x14e340e11e044334,0x11a6f01fe611e45e,0x1e61b84f1bb6f2e6,0xf1b490df9b9b1bab,0x1e622e65af1b1b4a,0xf7afab890df6afab,0xe626c90dfb90df8a,0xdfab00fe6d90df2,0xdf2e6a6f90dfabe9,0x1161df0e126e10a0,0xa0df8e120e19af0e,0xaaf06fe1611a0e13,0xb8b1e1dbc6fdb94f,0x1dbe2fdbd2f3c3cd,0xf03f8bf2f31f8b1e,0xc4f8b5e1b4fd6fa4,0x2e1171df2e1baf8b,0x71df0e120e12b0df,0x4f3e120e113f0e13,0xe0304fe1611a0e1d,0x40e11e0443341e10,0xe21e4461df7e14e3,0xf74fed80f7e21260,0x2394fb6f31eac31d,0xe223fa1e260e216e,0xaf0e27b0df0e2aa1,0xa0e2f6f22a0afe2c,0x2e3561df251df31e,0xe210e266e260e212,0xe243f0e233f24ea0,0x1ea19fb2f62f32f7,0xf3eabe200c6f84f0,0xea0e2e4f22a7e207,0x7f13e0661df49f01,0xfc0f21ea64127f61,0x4e31dfc2f5dad2d3,0xfa4d2f490df4433,0x642233f4daf322ab,0xa46f71df141e71df,0x5f275f0e2b0f08fe,0xf44334423321e32b,0xc0df2ea4473f451d,0xb0fa106381df6012,0x1df2243f037f022a,0x7f0ea601eaf10628,0x3f83f2aea6c0dfa4,0xaf31df66f72fbd2e,0x7faa0e0e2f4af01e,0x28f2a1e2b0f8ea20,0xea0200220ea263f2,0xea00861df551df01,0xfa0f90f2e0f93f26,0x76715c1ea041dfb9,0xe23331f6af365c1,0xa2241f253f204fea,0x3faf257f321ea72a,0xdf315c671765c1ea,0x30bf33223389f751,0x1bf3f4f7ac0df3aa,0x1be210e260e267f7,0xe22bf0e2a2260e2,0xdfc9f82fcd5e277f,0x3f2f890df31ea141,0xa0e23bf22a09fe23,0xa33a61df851df31e,0x4f3e21264e287f1e,0x4774241dfd9f44f2,0xe2a1e24403f7af4,0x260e2108fe22d0df,0xa1e24d0df3d0df1e,0x41e25bf7e24bf22a,0xc2e499f951df4477,0x11f24d71f2f7f22d,0xc331c341df76f26f,0x66bf133a4f8af1c1,0x2e4f22f6f26317bf,0x2297f6e0200f2c7f,0x3298f238f0e243f0,0x3225bf2333bf257f,0x1c331c05f4bf305f,0x1df633c61df59f1c,0xfa2e3136891df179,0x15f9bf3a3f4f3a8b,0x21be210e263e2a7f,0xf22a0e2abf0e260e,0xdfe9f54f42f5e2b7,0xfb90df35c775c441,0xf6e2faf07fe233d6,0xdfb51df35c775cbb,0xf6462e0df13e3d61,0x25f01e233f413e0d,0x412a1df64b7f05f3,0x45e0df4a463a1df1,0x208f223d0e2a467f,0x9f86f92fdd28da3f,0x24b4fc90df443342,0x24232427d255f1e,0xf321e32a8f285f0e,0xf69f44334bbf2205,0xfb3f71ea2e4e61d,0x641dff9f56f21f74,0x144c4fe90df44774,0x58f707fea7641767,0x1e34a770bf74b8f7,0x7746e0df427f4f72,0x7644f61dfe51df44,0x5fa435f2ea414671,0xdf6468e0df14aa43,0xae0df7244ea419e0,0x1418a1df642767f4,0xf75ea35f469a1df,0x1df0afa2f52f79d3,0x4baff90df4477474,0xea4c5f795f7eea7,0x79f447740e34487f,0xaa435faa44071df]) c0_cfg c0_l_8 c0_n_8 rfl (by decide +kernel)
def c0_x_9 := toC16 c0_d_9
theorem c0_n_9 : 27 = c0_d_9.length := by decide +kernel
def c0_d_10 := [[Qa,Qc,Qe,Qb,Qf,Qd]]
set_option maxRecDepth 32768 in set_option maxHeartbeats 0 in
theorem c0_l_10 : LevelN true c0_T 10 c0_d_10 := LS (nl := 27) (nx := c0_x_9) (DH c0_P 57 [0xd8d3ddc7cd3faa1d,0xfafc7daf0f00fecf,0xfa83fc1f61f20f10,0xa71f2ea2daa9fa93,0xa4d51fe0fe3faa3f,0x30fb3ff5fad0f81f,0x3f70fa60f50fa91f,0xc3faa1fac0fb1ff]) c0_cfg c0_l_9 c0_n_9 rfl (by decide +kernel)
def c0_x_10 := toC16 c0_d_10
theorem c0_n_10 : 1 = c0_d_10.length := by decide +kernel
theorem c0_L : LowN true c0_R c0_T 11 := lowSearch c0_B c0_l_10 (by decide +kernel)

def T_raw : Nat := 12249982357220944580
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := c0_T) (V := 13) (p0 := 2) (p1 := 3) (p2 := 7) (p3 := 39) (by decide +kernel) (by decide +kernel) c0_B c0_L h hlt

end PEqualNP.Outside.V_meta_129087__k13

theorem PEqualNP.Outside.V_meta_129087__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249982357220944580 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249982357220944580 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129087__k13.upper, PEqualNP.Outside.V_meta_129087__k13.lower⟩
