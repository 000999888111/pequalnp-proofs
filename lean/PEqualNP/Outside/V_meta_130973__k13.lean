import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130973__k13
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xf2f2f2f2f2f2f2f2
def w4 : Nat := 0xa8a8a8a8a8a8a8a8
def w5 : Nat := 0x8888888888888888
def w6 : Nat := 0x2222222222222222
def w7 : Nat := 0xfcfcfcfcfcfcfcfc
def w8 : Nat := 0xc0c0c0c0c0c0c0c
def w9 : Nat := 0x3030303030303030
def w10 : Nat := 0xa0a0a0a0a0a0a0a0
def w11 : Nat := 0xa0a0a0a0a0a0a0a
def w12 : Nat := 0x5050505050505050
def w13 : Nat := 0xe0e0e0e0e0e0e0e0
def w14 : Nat := 0xdcdcdcdcdcdcdcdc
def w15 : Nat := 0xeeeeeeeeeeeeeeee
def w16 : Nat := 0x4444444444444444
def w17 : Nat := 0xfafafafafafafafa
def w18 : Nat := 0xc0c0c0c0c0c0c0c0
def w19 : Nat := 0xff00ff00ff00ff00
def w20 : Nat := 0xaa00aa00aa00aa00
def w21 : Nat := 0xc8c0c8c0c8c0c8c0
def w22 : Nat := 0xf000f000f000f000
def w23 : Nat := 0x7700770077007700
def w24 : Nat := 0x4ccc4ccc4ccc4ccc
def w25 : Nat := 0x5f005f005f005f00
def w26 : Nat := 0xf500f500f500f500
def w27 : Nat := 0x8cc08cc08cc08cc
def w28 : Nat := 0x50f050f050f050f0
def w29 : Nat := 0xfaf0faf0faf0faf0
def w30 : Nat := 0xa000a000a000a00
def w31 : Nat := 0x3f003f003f003f00
def w32 : Nat := 0xf300f300f300f300
def w33 : Nat := 0xfcccfcccfcccfccc
def w34 : Nat := 0xccc0ccc0ccc0ccc
def w35 : Nat := 0x5500550055005500
def w36 : Nat := 0xcc00cc00cc00cc00
def w37 : Nat := 0x8080808080808080
def w38 : Nat := 0x7070707070707070
def w39 : Nat := 0x8800880088008800
def w40 : Nat := 0x4c4c4c4c4c4c4c4c
def w41 : Nat := 0xa000a000a000a000
def w42 : Nat := 0xc4c4c4c4c4c4c4c4
def w43 : Nat := 0x44cc44cc44cc44cc
def w44 : Nat := 0x2a2a2a2a2a2a2a2a
def w45 : Nat := 0xc000c000c000c000
def w46 : Nat := 0xf000f000f000f00
def w47 : Nat := 0xa2a2a2a2a2a2a2a2
def w48 : Nat := 0x22aa22aa22aa22aa
def w49 : Nat := 0x30f030f030f030f0
def w50 : Nat := 0xaaa0aaa0aaa0aaa
def w51 : Nat := 0xa0aaa0aaa0aaa0aa
def w52 : Nat := 0xc0ccc0ccc0ccc0cc
def w53 : Nat := 0x2aa02aa02aa02aa
def w54 : Nat := 0xfff0fff0fff0fff0
def w55 : Nat := 0xaa00aa00aa00aa
def w56 : Nat := 0xf0faf0faf0faf0fa
def w57 : Nat := 0xf0c0f0c0f0c0f0c
def w58 : Nat := 0xf3f0f3f0f3f0f3f0
def w59 : Nat := 0xfc00fc00fc00fc
def w60 : Nat := 0x3300330033003300
def w61 : Nat := 0xaaa8aaa8aaa8aaa8
def w62 : Nat := 0xaaa0aaa0aaa0aaa0
def w63 : Nat := 0x5550555055505550
def w64 : Nat := 0xfc00fc00fc00fc00
def w65 : Nat := 0x300030003000300
def w66 : Nat := 0xa2a0a2a0a2a0a2a0
def w67 : Nat := 0x202020202020202
def w68 : Nat := 0xff22ff22ff22ff22
def w69 : Nat := 0x22002200220022
def w70 : Nat := 0xffccffccffccffcc
def w71 : Nat := 0xcececececececece
def w72 : Nat := 0xff0aff0aff0aff0a
def w73 : Nat := 0xa000a000a000a
def w74 : Nat := 0xeecceecceecceecc
def w75 : Nat := 0xcceecceecceeccee
def w76 : Nat := 0xfffcfffcfffcfffc
def w77 : Nat := 0xaa88aa88aa88aa88
def w78 : Nat := 0x88aa88aa88aa88aa
def w79 : Nat := 0x3330333033303330
def w80 : Nat := 0xcfcccfcccfcccfcc
def w81 : Nat := 0xe0e0e0e0e0e0e0e
def w82 : Nat := 0x8c8c8c8c8c8c8c8c
def w83 : Nat := 0xeaeaeaeaeaeaeaea
def w84 : Nat := 0x5454545454545454
def w85 : Nat := 0xa888a888a888a888
def w86 : Nat := 0xf000f000f000f0
def w87 : Nat := 0xd0d0d0d0d0d0d0d0
def w88 : Nat := 0x2aaa2aaa2aaa2aaa
def w89 : Nat := 0x2a0a2a0a2a0a2a0a
def w90 : Nat := 0xc0f0c0f0c0f0c0f0
def w91 : Nat := 0x3000300030003000
def w92 : Nat := 0xdd00dd00dd00dd00
def w93 : Nat := 0x8a8a8a8a8a8a8a8a
def w94 : Nat := 0xcf00cf00cf00cf00
def w95 : Nat := 0xaff00000aff00
def w96 : Nat := 0x5550fff05550fff0
def w97 : Nat := 0x444ccccc444ccccc
def w98 : Nat := 0xaaaaff00aaaaff00
def w99 : Nat := 0xaaaa0000aaaa0000
def w100 : Nat := 0xccc8ccc0ccc8ccc0
def w101 : Nat := 0xfff000f0fff000f0
def w102 : Nat := 0xffaaff00ffaaff00
def w103 : Nat := 0xfff00000fff00000
def w104 : Nat := 0xff000000ff00
def w105 : Nat := 0xaaa00000aaa00000
def w106 : Nat := 0xfffafff0fffafff0
def w107 : Nat := 0xa0000000a0000
def w108 : Nat := 0xff88ff00ff88ff00
def w109 : Nat := 0xffff0000ffff0000
def w110 : Nat := 0x7777cccc7777cccc
def w111 : Nat := 0xff44ffccff44ffcc
def w112 : Nat := 0xcc88cc00cc88cc00
def w113 : Nat := 0xff000000ff000000
def w114 : Nat := 0xffaa0000ffaa0000
def w115 : Nat := 0x3322330033223300
def w116 : Nat := 0xaaff0000aaff00
def w117 : Nat := 0x555f0000555f0000
def w118 : Nat := 0xfa00f000fa00f0
def w119 : Nat := 0xff0aff00ff0aff00
def w120 : Nat := 0xfff50000fff50000
def w121 : Nat := 0x333f0000333f0000
def w122 : Nat := 0xfff30000fff30000
def w123 : Nat := 0xfffcccccfffccccc
def w124 : Nat := 0xccccc000ccccc
def w125 : Nat := 0x330c330c330c330c
def w126 : Nat := 0xffffff00ffffff00
def w127 : Nat := 0xfff00000fff00
def w128 : Nat := 0xfff0ff00fff0ff00
def w129 : Nat := 0xf8f8f0f0f8f8f0f0
def w130 : Nat := 0x8888000088880000
def w131 : Nat := 0xffffccccffffcccc
def w132 : Nat := 0xf4f4fcfcf4f4fcfc
def w133 : Nat := 0x3333000033330000
def w134 : Nat := 0x4444cccc4444cccc
def w135 : Nat := 0xf0a0f000f0a0f00
def w136 : Nat := 0xf0faf0f0f0faf0f0
def w137 : Nat := 0xccc0ccc0ccc0ccc0
def w138 : Nat := 0xc000c000c000c
def w139 : Nat := 0xffccccccffcccccc
def w140 : Nat := 0x222a222a222a222a
def w141 : Nat := 0x5555000055550000
def w142 : Nat := 0xaaa2aaa2aaa2aaa2
def w143 : Nat := 0x3333330033333300
def w144 : Nat := 0xaaaaa000aaaaa
def w145 : Nat := 0xaaa0aaaaaaa0aaaa
def w146 : Nat := 0xaa000000aa0000
def w147 : Nat := 0xcc00cc00cc00cc
def w148 : Nat := 0xfcf0fcf0fcf0fcf0
def w149 : Nat := 0xcccc0000cccc0000
def w150 : Nat := 0xaaaa8888aaaa8888
def w151 : Nat := 0xaaaa2222aaaa2222
def w152 : Nat := 0xf0000000f0000
def w153 : Nat := 0xcccccc00cccccc
def w154 : Nat := 0xfff0f0f0fff0f0f0
def w155 : Nat := 0xaaaaaa00aaaaaa00
def w156 : Nat := 0xcccccc00cccccc00
def w157 : Nat := 0xaaaa00aaaaaa00aa
def w158 : Nat := 0xf0f0fff0f0f0fff0
def w159 : Nat := 0xcccc0000cccc
def w160 : Nat := 0xff000000ff0000
def w161 : Nat := 0x3f003f003f003f0
def w162 : Nat := 0xfd55f050fd55f050
def w163 : Nat := 0x3ff00f003ff00f0
def w164 : Nat := 0x5252525252525252
def w165 : Nat := 0x300fff00300fff0
def w166 : Nat := 0xfffff0f0fffff0f0
def w167 : Nat := 0xfc000000fc000000
def w168 : Nat := 0x300ff000300ff00
def w169 : Nat := 0x303f0f00303f0f0
def w170 : Nat := 0xfcfc0000fcfc0000
def w171 : Nat := 0xfcfcfc00fcfcfc
def w172 : Nat := 0xf2faf2faf2faf2fa
def w173 : Nat := 0x2aaaaaa02aaaaaa
def w174 : Nat := 0x2aa00aa02aa00aa
def w175 : Nat := 0xfa00fa00fa00fa
def w176 : Nat := 0xaa000000aa000000
def w177 : Nat := 0xa800a800a800a800
def w178 : Nat := 0xa8a80000a8a80000
def w179 : Nat := 0x5700570057005700
def w180 : Nat := 0x5757000057570000
def w181 : Nat := 0xfd00fd00fd00fd00
def w182 : Nat := 0xfdfd0000fdfd0000
def w183 : Nat := 0x5555505055555050
def w184 : Nat := 0xff00f000ff00f0
def w185 : Nat := 0xfeaafeaafeaafeaa
def w186 : Nat := 0x3ff000003ff0000
def w187 : Nat := 0xa8aaa8aaa8aaa8aa
def w188 : Nat := 0xfcff0000fcff0000
def w189 : Nat := 0x202aaaa0202aaaa
def w190 : Nat := 0xa8a8aaaaa8a8aaaa
def w191 : Nat := 0xfc00ff00fc00ff00
def w192 : Nat := 0xaaaaaa00aaaaaa
def w193 : Nat := 0xfa00fa00fa00fa00
def w194 : Nat := 0xa0a00000a0a0000
def w195 : Nat := 0xffff00aaffff00aa
def w196 : Nat := 0xff550000ff550000
def w197 : Nat := 0xff00ffaaff00ffaa
def w198 : Nat := 0xff005500ff005500
def w199 : Nat := 0xddddccccddddcccc
def w200 : Nat := 0xf5f5f0f0f5f5f0f0
def w201 : Nat := 0xff55ff00ff55ff00
def w202 : Nat := 0xaa00ff00aa00ff00
def w203 : Nat := 0x303000003030000
def w204 : Nat := 0xf0000000f000000
def w205 : Nat := 0xaaaaa0a0aaaaa0a0
def w206 : Nat := 0xff00f000ff00f000
def w207 : Nat := 0xf0f00000f0f0000
def w208 : Nat := 0xaaaaffaaaaaaffaa
def w209 : Nat := 0xffaaffaaffaaffaa
def w210 : Nat := 0xffffaaaaffffaaaa
def w211 : Nat := 0xaaaa0000aaaa
def w212 : Nat := 0xffffffffaaaa0000
def w213 : Nat := 0xffffffffaaaaaa00
def w214 : Nat := 0xfffff000aff00
def w215 : Nat := 0xffff0000aaaa0000
def w216 : Nat := 0xcffcc000cffcc
def w217 : Nat := 0xfff0ccccfff0cccc
def w218 : Nat := 0xffffffff00000000
def w219 : Nat := 0xffffffffff00ff00
def w220 : Nat := 0xffffffffaaaaaaaa
def w221 : Nat := 0xfffffffffff00000
def w222 : Nat := 0xaaafff00aaafff00
def w223 : Nat := 0xffffffffffaaff00
def w224 : Nat := 0xfff00000aaa00000
def w225 : Nat := 0xccccc444ccccc
def w226 : Nat := 0xffffff00ffaaff00
def w227 : Nat := 0xfffffffffff0ff00
def w228 : Nat := 0xfffffff0fffafff0
def w229 : Nat := 0xfff05550fff0
def w230 : Nat := 0xc330c000c330c
def w231 : Nat := 0xfff0ccc0fff0ccc0
def w232 : Nat := 0xffcc0000ffcc
def w233 : Nat := 0xfff3ccc0fff3ccc0
def w234 : Nat := 0xfff3ffc0fff3ffc0
def w235 : Nat := 0xffc0ffc0ffc0ffc0
def w236 : Nat := 0xffff00f0ffff00f0
def w237 : Nat := 0xf0f0f0f0
def w238 : Nat := 0xfff0fff0
def w239 : Nat := 0xccc0ccc088800000
def w240 : Nat := 0x333f333f222a0000
def w241 : Nat := 0xcccccccc88880000
def w242 : Nat := 0x333f3300333f3300
def w243 : Nat := 0xfff3ff00fff3ff00
def w244 : Nat := 0xfff3fff3aaa20000
def w245 : Nat := 0x3333333333003300
def w246 : Nat := 0x5555550055555500
def w247 : Nat := 0xfff33300fff33300
def w248 : Nat := 0xaaaaaaaa
def w249 : Nat := 0x333fff00333fff00
def w250 : Nat := 0xfffaaaaafffaaaaa
def w251 : Nat := 0x5550000055500000
def w252 : Nat := 0xfff00000
def w253 : Nat := 0xcccccccc000ccccc
def w254 : Nat := 0xffffff00000fff00
def w255 : Nat := 0xfffff000a0000
def w256 : Nat := 0xfff0ff00
def w257 : Nat := 0xffffffff55550000
def w258 : Nat := 0xfff03330fff03330
def w259 : Nat := 0xffffffff0000ffcc
def w260 : Nat := 0xccc0ccccccc0cccc
def w261 : Nat := 0xffc0ffccffc0ffcc
def w262 : Nat := 0xffccff00ffccff00
def w263 : Nat := 0xfff0ffc0fff0ffc0
def w264 : Nat := 0xff00ffccff00ffcc
def w265 : Nat := 0xff33ff00ff33ff00
def w266 : Nat := 0xffff000055550000
def w267 : Nat := 0xccc00000ccc00000
def w268 : Nat := 0xff0cffccff0cffcc
def w269 : Nat := 0xaaaeeeeeaaaeeeee
def w270 : Nat := 0xfcfc0000fcfc
def w271 : Nat := 0xffffffff0000cccc
def w272 : Nat := 0xfffff0f0
def w273 : Nat := 0xfffc0000fffc0000
def w274 : Nat := 0xfffc0000fffc
def w275 : Nat := 0xfffcfffc
def w276 : Nat := 0xff00fc00ff00fc
def w277 : Nat := 0xfffffcfc
def w278 : Nat := 0xff0cff0cff0cff0c
def w279 : Nat := 0xffffffff00000c0c
def w280 : Nat := 0xf3f30000f3f30000
def w281 : Nat := 0xffffffccffffffcc
def w282 : Nat := 0xffffffff000000cc
def w283 : Nat := 0x3333cccc3333cccc
def w284 : Nat := 0xff00cc00ff00cc
def w285 : Nat := 0xaaaaeeeeaaaaeeee
def w286 : Nat := 0xffffffffaaaaeeee
def w287 : Nat := 0xccc0fff0ccc0fff0
def w288 : Nat := 0xc0c0ccccc0c0cccc
def w289 : Nat := 0xff0fff00ff0fff00
def w290 : Nat := 0xccccccc0ccccccc0
def w291 : Nat := 0x3333333033333330
def w292 : Nat := 0xfffffff0
def w293 : Nat := 0xfffffffffff0fff0
def w294 : Nat := 0xffff0000
def w295 : Nat := 0xfff00000fff0
def w296 : Nat := 0xcccccccc
def w297 : Nat := 0x55555050
def w298 : Nat := 0xfffffcfcfffffcfc
def w299 : Nat := 0xc0c00000c0c0000
def w300 : Nat := 0xffff0c0cffff0c0c
def w301 : Nat := 0xc0c00000c0c
def w302 : Nat := 0xffcc0000ffcc0000
def w303 : Nat := 0x33000000330000
def w304 : Nat := 0xf0fcf0fcf0fcf0fc
def w305 : Nat := 0xcc000000cc0000
def w306 : Nat := 0xffff00ccffff00cc
def w307 : Nat := 0xcc000000cc
def w308 : Nat := 0xff330000ff330000
def w309 : Nat := 0xfcfcf0f0fcfcf0f0
def w310 : Nat := 0x5555444455554444
def w311 : Nat := 0xf0f0c0c0f0f0c0c
def w312 : Nat := 0xf0f0fcfcf0f0fcfc
def w313 : Nat := 0xf3f3f0f0f3f3f0f0
def w314 : Nat := 0xfffffff0fffffff0
def w315 : Nat := 0xccccc0c0ccccc0c0
def w316 : Nat := 0x3333303033333030
def w317 : Nat := 0xcfcfcccccfcfcccc
def w318 : Nat := 0xf0f0f000f0f0f00
def w319 : Nat := 0xccffccccccffcccc
def w320 : Nat := 0xcc00cccccc00cccc
def w321 : Nat := 0xf0fff0f0f0fff0f0

def s0_T : Nat := 0xacacacacacacacac
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x4,0x8,0x20,0x80]
def s0_QM : List Nat := [0x1,0x2,0x10,0x40]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x5858585858585858
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x8,0x10,0x40]
def s1_QM : List Nat := [0x1,0x2,0x4,0x20,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w0,w3],[w4,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w0,w2],[w6,w0,w2],[w0,w2,w7],[w8,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x5656565656565656
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,4,6],[0,3,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x4,0x10,0x40]
def s2_QM : List Nat := [0x1,0x8,0x20,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_1 : List (List Nat) := [[w0,w7]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w1,w7],[w0,w2,w7],[w0,w7],[w8,w0,w2],[w9,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 2 [0x0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 5 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 5) (nx := s2_x_2) (decHints s2_P 5 [0x43210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x6c6c6c6c6c6c6c6c
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,6],[0,1,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x4,0x8,0x20,0x40]
def s3_QM : List Nat := [0x1,0x2,0x10,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_1 : List (List Nat) := [[w10,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w10,w0,w1],[w10,w1,w2],[w10,w1],[w11,w0,w1],[w12,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 2 [0x0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 5 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 5) (nx := s3_x_2) (decHints s3_P 5 [0x43210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x2c2c2c2c2c2c2c2c
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x4,0x8,0x20]
def s4_QM : List Nat := [0x1,0x2,0x10,0x40,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w1,w13],[w14,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w1,w15,w2],[w6,w1,w2],[w10,w1,w2],[w12,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [0x10]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x5c5c5c5c5c5c5c5c
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x4,0x8,0x10,0x40]
def s5_QM : List Nat := [0x1,0x2,0x20,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x2828282828282828
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x8,0x20]
def s6_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w5,w10],[w11,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w5,w0,w2],[w6,w0,w2],[w10,w0,w1],[w11,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 4 [0x1010]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0xe2e2e2e2e2e2e2e2
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x20,0x40,0x80]
def s7_QM : List Nat := [0x1,0x4,0x8,0x10]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 0x1e1e1e1e1e1e1e1e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x4,0x8,0x10]
def s8_QM : List Nat := [0x1,0x20,0x40,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4]]
def s8_d_1 : List (List Nat) := [[w15,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w15,w2],[w1,w15,w2],[w15,w2],[w6,w1,w2],[w16,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 2 [0x0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 5 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 5) (nx := s8_x_2) (decHints s8_P 5 [0x43210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x3636363636363636
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x4,0x10,0x20]
def s9_QM : List Nat := [0x1,0x8,0x40,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4]]
def s9_d_1 : List (List Nat) := [[w1,w17]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w1,w17],[w1,w2,w17],[w1,w17],[w11,w1,w2],[w12,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 2 [0x0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 5 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 5) (nx := s9_x_2) (decHints s9_P 5 [0x43210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x6a6a6a6a6a6a6a6a
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x8,0x20,0x40]
def s10_QM : List Nat := [0x1,0x4,0x10,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4]]
def s10_d_1 : List (List Nat) := [[w0,w18]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w18,w1],[w0,w18,w2],[w0,w18],[w8,w0,w1],[w9,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 2 [0x0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 5 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 5) (nx := s10_x_2) (decHints s10_P 5 [0x43210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x2e2e2e2e2e2e2e2e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x4,0x8,0x20]
def s11_QM : List Nat := [0x1,0x10,0x40,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 0x5558555855585558
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,6,8,10,12,14],[0,1,2,5,7,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x8,0x10,0x40,0x100,0x400,0x1000,0x4000]
def s12_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x200,0x800,0x2000,0x8000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x8e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 0x58f058f058f058f0
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,7,11,12,14],[0,1,2,3,8,9,10,13,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x10,0x20,0x40,0x80,0x800,0x1000,0x4000]
def s13_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x2000,0x8000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x8e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 0x58c058c058c058c0
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,2)]),(0,[(0,0,1)]),(2,[(0,0,1)]),(1,[(0,0,2)]),(2,[(2,0,2)]),(1,[(3,0,2)]),(0,[(2,1,2)]),(2,[(2,0,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[6,7,11,12,14],[0,1,2,3,4,5,8,9,10,13,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x40,0x80,0x800,0x1000,0x4000]
def s14_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x100,0x200,0x400,0x2000,0x8000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,1,3,7,12,10,4,14,20,15,17,22,16,18,21],[24,25,26,28,29,30,5,6,13,19,23,27,9,42,8,35],[36,37,38,39,40,44,45,46,49,52,31,32,33,34,41,43],[47,48,11,50,51,53,54,55,56,57,58,59]]
def s14_d_2 : List (List Nat) := [[w20,w21,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w23,w20,w1,w2],[w24,w0,w2,w19],[w25,w20,w1,w2],[w20,w1,w2,w26],[w27,w0,w2,w19],[w11,w28,w1,w19],[w24,w20,w2,w19],[w20,w21,w2,w19],[w20,w1,w22,w29],[w30,w28,w1,w19],[w28,w20,w1,w22],[w31,w20,w1,w2],[w20,w18,w1,w22],[w20,w1,w2,w32],[w8,w20,w1,w22],[w20,w22,w2,w33],[w34,w20,w22,w2],[w35,w18,w36,w2],[w0,w18,w36,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 1) (nx := s14_x_2) (decHints s14_P 6 [0x440554]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 19 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w37,w0,w1,w2,w19],[w38,w0,w1,w2,w19],[w39,w0,w1,w2,w19],[w23,w0,w1,w2,w19],[w5,w10,w1,w2,w19],[w5,w20,w1,w2,w19],[w5,w0,w18,w2,w19],[w40,w0,w1,w2,w19],[w41,w0,w1,w2,w19],[w25,w0,w1,w2,w19],[w10,w20,w1,w2,w19],[w0,w42,w1,w2,w19],[w0,w1,w2,w26,w19],[w11,w20,w1,w2,w19],[w43,w0,w1,w2,w19],[w28,w0,w1,w2,w19],[w20,w0,w1,w22,w2],[w39,w20,w1,w2,w19],[w43,w20,w1,w2,w19],[w41,w20,w1,w2,w19],[w20,w1,w2,w29,w19],[w30,w20,w1,w2,w19],[w28,w20,w1,w2,w19],[w20,w18,w1,w2,w19],[w8,w20,w1,w2,w19],[w20,w1,w22,w2],[w35,w18,w1,w2,w19],[w8,w35,w1,w2,w19],[w35,w36,w1,w2],[w44,w0,w1,w2,w19],[w0,w45,w1,w2,w19],[w31,w0,w1,w2,w19],[w0,w18,w36,w2,w19],[w0,w18,w1,w22,w19],[w46,w0,w18,w1,w19],[w47,w0,w1,w2,w19],[w0,w1,w2,w32,w19],[w8,w0,w1,w22,w19],[w48,w0,w1,w2,w19],[w49,w0,w1,w2,w19],[w0,w36,w1,w22,w2],[w50,w0,w1,w2,w19],[w0,w22,w2,w33,w19],[w34,w0,w1,w2,w19],[w34,w0,w22,w2,w19],[w34,w0,w2,w19],[w51,w0,w1,w2,w19],[w0,w52,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 19) (nx := s14_x_3) (decHints s14_P 108 [0xdb2cb1bb50025107,0x100ba002b2a08080,0xc10bb7541310b03c,0x14ba0194eb83b443,0xb46b05b4fb01b4b0,0xb5b48b40c41b9117,0x21c9b001e769b007,0x6b2ab05bab09bfb6,0x68b260cab22627b6,0x6]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 48 = s14_d_4.length := by decide +kernel
def s14_d_5 : List (List Nat) := [[w5,w0,w1,w2,w19],[w10,w0,w1,w2,w19],[w11,w0,w1,w2,w19],[w20,w0,w1,w2,w19],[w20,w1,w2,w19],[w35,w1,w2,w19],[w0,w18,w1,w2,w19],[w8,w0,w1,w2,w19],[w0,w36,w1,w2,w19],[w0,w1,w22,w2,w19],[w46,w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 48) (nx := s14_x_4) (decHints s14_P 237 [0xe2a008db3352122,0x513bb223b10b12b1,0xe12b4b00911eb22,0x311fb2231311b13,0xb2280016b0e135b0,0x11b1410b010c3397,0x9b08b401010e016b,0xc0102d1d0dfcab44,0x11e06c042e045c44,0x9c01c8c1c7c0107e,0xccbcb23b13d155e0,0x3224d002c0e237c4,0xe235d113ccbc2ac2,0xe238c5c7d36d0030,0x9c070018d183dc61,0xe02ac029d332c00,0x6c08b1ad190ec2,0xcbc2edddcd2bd22c,0xfd11331e030e0ecd,0x33cc0e030000f223,0xe0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 11 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 11) (nx := s14_x_5) (decHints s14_P 26 [0xb1002ba181db1225,0xb004b20092eb23b0,0x1]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 0xaa30aa30aa30aa30
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],true) := mkSlice (w := 4) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,9,11,13,15],[0,1,2,3,6,7,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x10,0x20,0x200,0x800,0x2000,0x8000]
def s15_QM : List Nat := [0x1,0x2,0x4,0x8,0x40,0x80,0x100,0x400,0x1000,0x4000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0x0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0x540c540c540c540c
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xcccccccccccccccc,3,[0,2,3],true) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
def s16_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],true),(0x5555555555555555,3,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,10,12,14],[0,1,4,5,6,7,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x4,0x8,0x400,0x1000,0x4000]
def s16_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x2000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,2,0,3]]
def s16_d_3 : List (List Nat) := [[w35,w1,w2,w19],[w8,w0,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 2 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 4 [0x3210]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 0x56fc56fc56fc56fc
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,6,7,9,10,12,14],[0,1,8,11,13,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x1000,0x4000]
def s17_QM : List Nat := [0x1,0x2,0x100,0x800,0x2000,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x7e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 0xfcacfcacfcacfcac
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,7,10,11,12,13,14,15],[0,1,4,6,8,9])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x4,0x8,0x20,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s18_QM : List Nat := [0x1,0x2,0x10,0x40,0x100,0x200]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 0x2ac02ac02ac02ac
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(2,0,2)]),(0,[(0,0,2)]),(2,[(2,0,1)]),(2,[(1,0,1)]),(1,[(0,0,2)]),(1,[(0,0,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,7,9],[0,1,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x4,0x8,0x20,0x80,0x200]
def s19_QM : List Nat := [0x1,0x2,0x10,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3,9,7,12,4,13,15,16,18,21,14,17,19],[20,22,23,24,29,6,5,8,25,26,27,28,40,11,30,32],[33,34,35,37,38,39,44,10,31,36,41,42,43,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59]]
def s19_d_2 : List (List Nat) := [[w53,w7,w54]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 1 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w0,w3,w7,w19],[w55,w11,w8,w19],[w55,w11,w1,w54],[w0,w29,w7,w19],[w20,w0,w7,w54],[w0,w56,w7,w19],[w55,w0,w7,w54],[w57,w0,w7,w19],[w0,w58,w7,w19],[w59,w60,w0,w2],[w61,w1,w2,w19],[w62,w7,w19,w54],[w63,w7,w19,w54],[w0,w64,w7,w54],[w59,w0,w7,w54],[w53,w2,w7,w19],[w61,w2,w7,w19],[w59,w65,w0,w2],[w66,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 1) (nx := s19_x_2) (decHints s19_P 6 [0x664404]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 19 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w0,w1,w2,w3,w19],[w67,w0,w1,w2,w19],[w0,w1,w2,w19,w68],[w69,w0,w1,w2,w19],[w55,w6,w1,w2,w19],[w6,w0,w2,w7,w19],[w6,w0,w2,w19,w70],[w0,w1,w71,w2,w19],[w0,w1,w2,w19,w72],[w73,w0,w1,w2,w19],[w55,w11,w1,w2,w19],[w11,w8,w0,w19],[w11,w0,w1,w19,w54],[w0,w1,w74,w2,w19],[w0,w1,w2,w29,w19],[w20,w0,w2,w7,w19],[w8,w20,w0,w2,w19],[w20,w0,w1,w2,w54],[w0,w1,w75,w2,w19],[w0,w1,w2,w56,w19],[w55,w0,w2,w7,w19],[w55,w8,w0,w2,w19],[w55,w0,w1,w2,w54],[w55,w46,w0,w1,w2],[w4,w0,w1,w2,w19],[w0,w2,w7,w19,w70],[w60,w0,w2,w7,w19],[w0,w1,w7,w19,w54],[w0,w1,w2,w19,w76],[w59,w0,w1,w2,w19],[w4,w0,w2,w7,w19],[w67,w0,w2,w7,w19],[w0,w7,w19,w54],[w0,w2,w64,w7,w19],[w0,w2,w7,w19,w76],[w59,w0,w2,w7,w19],[w65,w0,w2,w7,w19],[w77,w0,w1,w2,w19],[w57,w0,w1,w2,w19],[w78,w0,w1,w2,w19],[w0,w1,w2,w58,w19],[w62,w0,w1,w2,w19],[w62,w1,w2,w19,w54],[w62,w1,w2,w19],[w63,w1,w2,w19,w54],[w79,w0,w1,w2,w19],[w51,w0,w1,w2,w19],[w0,w1,w80,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 19) (nx := s19_x_3) (decHints s19_P 109 [0x522bb006ab17061,0x22b28cb7700772b8,0x3b3b2a255a50995,0x4b2c100b2b080b4,0x1b026b13141b005b,0x447b0ba7bb62c401,0x1fb40011ebdb48b,0xb5b9beb104b40cdb,0xe57b205b23c4b09,0x8b]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 48 = s19_d_4.length := by decide +kernel
def s19_d_5 : List (List Nat) := [[w6,w0,w1,w2,w19],[w11,w0,w1,w2,w19],[w20,w0,w1,w2,w19],[w55,w0,w1,w2,w19],[w0,w1,w2,w7,w19],[w0,w2,w7,w19],[w8,w0,w2,w19],[w0,w1,w2,w19,w70],[w60,w0,w1,w2,w19],[w0,w1,w2,w19,w54],[w46,w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 48) (nx := s19_x_4) (decHints s19_P 249 [0x121392b308601211,0xb10010b13ba22bb1,0x2002031b5b302184,0xdb12308b7b07006b,0xb230e252203eb013,0x193c12339bcc30cf,0xe236b2a0e201bdc0,0xb417c6cabab5c4c0,0xe010100282ec0413,0xc1c30ac109c18c10,0xfb41d40d0e04003f,0x2d0e0bc0010044c4,0x1e10103e15d4d3d,0x1e0cb5ccb0c07b1e,0x3131e18c2926d0b1,0x138d223117d01c0,0x8b0113119c11039d,0xdd21b2cdbdad6c9b,0xe0ed11c100bc0ac2,0x300f1fd223003030,0x30e07c30e031]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 11 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 11) (nx := s19_x_5) (decHints s19_P 26 [0xba02922b08201621,0xb01b05b14b100b13,0x6]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 0x2a802a802a802a8
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x8,0x20,0x80,0x200]
def s20_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 4095 4 12 4096 68736258049 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x8e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 0xa8aca8aca8aca8ac
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x4,0x8,0x20,0x80,0x800,0x2000,0x8000]
def s21_QM : List Nat := [0x1,0x2,0x10,0x40,0x100,0x200,0x400,0x1000,0x4000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0xc580c580c580c58
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,6,10,11],[0,1,2,5,7,8,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x8,0x10,0x40,0x400,0x800]
def s22_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x4e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 0x356035603560356
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,4,6,8,9],[0,3,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x4,0x10,0x40,0x100,0x200]
def s23_QM : List Nat := [0x1,0x8,0x20,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x7e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 0x2fc02fc02fc02fc
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
def s24_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x200]
def s24_QM : List Nat := [0x1,0x2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x8e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0xf3a0f3a0f3a0f3a0
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[5,7,8,9,12,13,14,15],[0,1,2,3,4,6,10,11])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x20,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def s25_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x400,0x800]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 0x3c6c3c6c3c6c3c6c
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,5,6,10,11,12,13],[0,1,4,7,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x4,0x8,0x20,0x40,0x400,0x800,0x1000,0x2000]
def s26_QM : List Nat := [0x1,0x2,0x10,0x80,0x100,0x200,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x6e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 0x28cc28cc28cc28cc
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s27_B s10_B s10_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,6,7,11,13],[0,1,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x4,0x8,0x40,0x80,0x800,0x2000]
def s27_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2]]
def s27_d_5 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 12 [0xe01e13e01e1211e2,0x7]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 0x282c282c282c282c
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s28_B s6_B s6_L (by decide +kernel)
def s28_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,5,11,13],[0,1,4,6,7,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x4,0x8,0x20,0x800,0x2000]
def s28_QM : List Nat := [0x1,0x2,0x10,0x40,0x80,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,10,11,18,12,13,14,15,16,17,2,3,4,5,6],[7,8,9,19,20,21]]
def s28_d_2 : List (List Nat) := [[w35,w1,w13],[w35,w14,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
theorem s28_n_2 : 2 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w0,w1,w13,w19],[w81,w0,w1,w19],[w0,w14,w2,w19],[w82,w0,w2,w19],[w1,w83,w2,w19],[w44,w1,w2,w19],[w4,w1,w2,w19],[w84,w1,w2,w19],[w8,w9,w0,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 2) (nx := s28_x_2) (decHints s28_P 2 [0x32]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 9 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w5,w0,w1,w2,w19],[w0,w1,w15,w2,w19],[w6,w0,w1,w2,w19],[w16,w0,w1,w2,w19],[w10,w0,w1,w2,w19],[w0,w1,w2,w17,w19],[w11,w0,w1,w2,w19],[w12,w0,w1,w2,w19],[w0,w18,w1,w2,w19],[w0,w1,w2,w7,w19],[w8,w0,w1,w2,w19],[w9,w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 9) (nx := s28_x_3) (decHints s28_P 42 [0x3b2b0110321b0b01,0x656b01015b4b0110,0x141010a901877b01,0x40]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 12 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 12) (nx := s28_x_4) (decHints s28_P 25 [0xb40e0100a9876532,0xe010e011e0ab9b8]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 0xc5c0c5c0c5c0c5c
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
def s29_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,4,6,10,11],[0,1,5,7,8,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x4,0x8,0x10,0x40,0x400,0x800]
def s29_QM : List Nat := [0x1,0x2,0x20,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0x0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 0x28c828c828c828c8
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s30_B s11_B s11_L (by decide +kernel)
def s30_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(2,0,1)]),(0,[(0,0,1)]),(2,[(0,1,2)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(2,[(2,1,2)]),(1,[(0,0,2)]),(0,[(2,0,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x8,0x40,0x80,0x800,0x2000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[1,0,2,3,6,4,12,14,8,17,18,13,15,16,19,20],[24,26,21,22,28,30,5,9,23,25,27,40,11,29,31,34],[35,42,43,48,51,7,32,33,10,36,37,38,39,41,44,45],[46,47,49,50,52,53,54,55,56,57,58,59]]
def s30_d_2 : List (List Nat) := [[w85,w18,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 1 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w38,w0,w1,w22],[w5,w10,w18,w19],[w86,w5,w10,w1],[w5,w0,w18,w22],[w0,w1,w87,w22],[w6,w0,w18,w22],[w28,w0,w1,w22],[w18,w1,w83,w22],[w44,w18,w1,w22],[w88,w1,w2,w19],[w0,w18,w22,w33],[w34,w0,w18,w22],[w49,w0,w1,w22],[w89,w1,w2,w19],[w0,w90,w1,w22],[w34,w60,w0,w2],[w88,w1,w22,w2],[w85,w1,w22,w2],[w34,w91,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 1) (nx := s30_x_2) (decHints s30_P 6 [0x646440]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 19 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w37,w0,w1,w2,w19],[w38,w0,w1,w2,w19],[w39,w0,w1,w2,w19],[w23,w0,w1,w2,w19],[w5,w10,w1,w2,w19],[w5,w20,w1,w2,w19],[w5,w0,w18,w2,w19],[w9,w5,w0,w2,w19],[w5,w0,w1,w22,w2],[w86,w5,w0,w1,w2],[w0,w1,w87,w2,w19],[w0,w1,w92,w2,w19],[w6,w0,w18,w2,w19],[w6,w0,w1,w22,w2],[w86,w6,w0,w1,w2],[w40,w0,w1,w2,w19],[w41,w0,w1,w2,w19],[w25,w0,w1,w2,w19],[w10,w0,w18,w1,w19],[w86,w10,w0,w1],[w43,w0,w1,w2,w19],[w28,w0,w1,w2,w19],[w20,w0,w36,w1,w2],[w20,w0,w1,w22,w2],[w18,w1,w83,w2,w19],[w44,w0,w1,w2,w19],[w44,w18,w1,w2,w19],[w44,w1,w2,w19],[w0,w45,w1,w2,w19],[w31,w0,w1,w2,w19],[w0,w18,w1,w22,w19],[w0,w18,w1,w22],[w93,w0,w1,w2,w19],[w0,w1,w94,w2,w19],[w48,w0,w1,w2,w19],[w49,w0,w1,w2,w19],[w0,w36,w1,w22,w2],[w78,w0,w1,w2,w19],[w0,w90,w1,w2,w19],[w60,w0,w1,w22,w2],[w50,w0,w1,w2,w19],[w34,w0,w1,w2,w19],[w41,w0,w1,w22,w2],[w50,w0,w1,w22,w2],[w0,w45,w1,w22,w2],[w0,w1,w22,w2,w33],[w34,w0,w1,w22,w2],[w91,w0,w1,w22,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 19) (nx := s30_x_3) (decHints s30_P 108 [0x1b0b0bb170b0265,0x52b095222b571b46,0x1cb7001e80b22859,0x2554b23b54a002a1,0x91b44b43b431147b,0xb25b05b1db8b1100,0xb01c01fb6b006b1e,0x2c5b9b41c41084af,0xab6bdbab01018b4]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 48 = s30_d_4.length := by decide +kernel
def s30_d_5 : List (List Nat) := [[w5,w0,w1,w2,w19],[w6,w0,w1,w2,w19],[w10,w0,w1,w2,w19],[w20,w0,w1,w2,w19],[w0,w18,w1,w2,w19],[w9,w0,w1,w2,w19],[w0,w36,w1,w2,w19],[w60,w0,w1,w2,w19],[w0,w1,w22,w2,w19],[w0,w1,w22,w2],[w86,w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 48) (nx := s30_x_4) (decHints s30_P 225 [0x221b1170b0060e23,0x4bbbbb3ba2922b23,0xdb1138b0030e237b,0x6bebac335b51e23,0x2b2c119b02fb3360,0x7113c81e0ab20e02,0xc22912cc009bbc33,0x2ec2615c14c20e1d,0x30e0ab5ba21d0dfc,0x7c6c030e02d110c0,0x4d11303003d22300,0xe14c25d272e0333b,0x318c31e136d000c0,0xe13138d003117d22,0x115c4029d29b19c0,0x9c118c06c3ad30c4,0x4bd4eb44b03e1011,0xffdeddd42e04cd,0x6bcb7b0ce11e07c0,0x5e03c0cb]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 11 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 11) (nx := s30_x_5) (decHints s30_P 26 [0x2b2111b200720b26,0x8b117b4b3b11a900,0x0]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 0xffacffacffacffac
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,5,7,8,9,10,11,12,13,14,15],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x4,0x8,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s31_QM : List Nat := [0x1,0x2,0x10,0x40]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 15 12 4 16 18764998447377 281474976710655 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 0xf504f504f504f504
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,8,10,12,13,14,15],[0,1,3,4,5,6,7,9,11])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s32_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x40,0x80,0x200,0x800]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 0xe200e200e200e2
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,5,6,7],[0,2,3,4,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x2,0x20,0x40,0x80]
def s33_QM : List Nat := [0x1,0x4,0x8,0x10,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 4095 4 12 4096 68736258049 281474976710655 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 0x1eee1eee1eee1eee
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s34_B s8_B s8_L (by decide +kernel)
def s34_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x400,0x800,0x1000]
def s34_QM : List Nat := [0x1,0x10,0x100,0x2000,0x4000,0x8000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x7e0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 0x5558ccf05558ccf0
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,0,4),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false) := mkSlice (w := 0) s35_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false) := mkSlice (w := 1) s35_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s35_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s35_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s35_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s35_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s35_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true) := mkSlice (w := 4) s35_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (0xcccc0000cccc0000,4,[0,2,3],false) := mkSlice (w := 18) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (0x8888888888888888,4,[2,3,4],false) := mkSlice (w := 3) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (0xaa00aa00aa00aa,4,[1,2,4],false) := mkSlice (w := 1) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_14 : SliceProp true s35_R s35_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_15 : SliceProp true s35_R s35_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false) := mkSlice (w := 2) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_16 : SliceProp true s35_R s35_T (0x1111111111111111,3,[2,3,4],false) := mkSlice (w := 0) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_17 : SliceProp true s35_R s35_T (0xaaaa0000aaaa,3,[1,2,3],false) := mkSlice (w := 1) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_18 : SliceProp true s35_R s35_T (0x555500005555,3,[1,2,3],false) := mkSlice (w := 0) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_19 : SliceProp true s35_R s35_T (0xf000f000f000f00,3,[0,1,4],false) := mkSlice (w := 8) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_20 : SliceProp true s35_R s35_T (0x3030303030303030,3,[0,3,4],true) := mkSlice (w := 4) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_21 : SliceProp true s35_R s35_T (0xf000f000f000f000,3,[0,1,4],false) := mkSlice (w := 12) s35_B s5_B s5_L (by decide +kernel)
def s35_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0x3333333333333333,5,[0,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xff000000ff0000,4,[0,1,2],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0x8888888888888888,4,[2,3,4],false),(0xaa00aa00aa00aa,4,[1,2,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x1111111111111111,3,[2,3,4],false),(0xaaaa0000aaaa,3,[1,2,3],false),(0x555500005555,3,[1,2,3],false),(0xf000f000f000f00,3,[0,1,4],false),(0x3030303030303030,3,[0,3,4],true),(0xf000f000f000f000,3,[0,1,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_21
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(14,[(0,0,1)]),(10,[(0,0,1)]),(1,[(1,1,2),(3,0,3)]),(9,[(1,1,2)]),(1,[(2,1,2),(3,0,3)]),(11,[(0,0,2)]),(0,[(0,0,3)]),(1,[(1,1,2),(1,2,3)]),(1,[(1,2,3)]),(1,[(2,0,3)]),(0,[(3,1,3),(0,0,3)]),(0,[(0,0,3),(1,1,2)]),(0,[(0,0,3),(0,2,3)]),(15,[(0,0,2)]),(0,[(0,1,2)]),(1,[(1,0,2),(1,1,2)]),(1,[(2,0,2)]),(12,[(1,0,1)]),(0,[(0,1,3)]),(1,[(1,1,2)]),(0,[(3,0,3),(1,1,2)]),(0,[(0,2,3)]),(10,[(2,1,2)]),(1,[(3,2,3)]),(0,[(3,2,3)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[4,5,6,7,10,11,14,15,19,20,22,24,26,28,30],[0,1,2,3,8,9,12,13,16,17,18,21,23,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x10,0x20,0x40,0x80,0x400,0x800,0x4000,0x8000,0x80000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def s35_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 47 47 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[10,2,9,5,3,4,11,25,0,1,13,14,6,7,12,16],[8,20,27,23,19,15,47,49,48,53,51,54,55,50,17,52],[56,60,72,22,58,61,64,67,70,71,73,74,75,76,28,41],[57,59,63,66,68,69,39,29,62,65,34,77,44,30,43,35],[78,31,36,83,84,18,24,26,33,42,32,37,79,80,81,82],[85,86,87,88,89,90,91,38,40,45,46,21]]
def s35_d_2 : List (List Nat) := [[w95,w96,w1],[w97,w98,w54],[w99,w100,w101]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_2 : LevelN true s35_T 2 s35_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 1) rfl rfl (by decide +kernel)
def s35_x_2 := toC16 s35_d_2
theorem s35_n_2 : 3 = s35_d_2.length := rfl
def s35_d_3 : List (List Nat) := [[w96,w1,w102,w103],[w95,w99,w1,w54],[w104,w97,w99,w54],[w105,w98,w1,w54],[w104,w99,w100,w54],[w99,w1,w101,w106],[w104,w107,w96,w1],[w96,w98,w1,w54],[w96,w99,w1,w101]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 3) (nx := s35_x_2) (decHints s35_P 8 [0xbbcbcbdbdbbb7bb]) s35_cfg s35_l_2 s35_n_2 rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 9 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w99,w1,w108,w54,w109],[w110,w99,w2,w19],[w99,w1,w111,w54,w109],[w99,w112,w102,w54,w109],[w99,w112,w2,w113,w102],[w99,w112,w2,w19,w114],[w115,w99,w102,w54,w109],[w105,w1,w102,w54,w109],[w96,w1,w102,w54,w109],[w99,w1,w102,w103,w54],[w116,w99,w1,w2,w102],[w97,w99,w19,w54,w109],[w117,w99,w1,w19,w54],[w104,w105,w99,w1,w54],[w99,w100,w19,w54,w109],[w118,w99,w1,w54,w109],[w104,w99,w1,w54,w106],[w99,w1,w19,w103,w106],[w99,w1,w119,w54,w109],[w99,w1,w19,w54,w120],[w107,w96,w1,w19,w109],[w104,w107,w99,w1,w54],[w104,w96,w99,w1,w54],[w96,w99,w1,w19,w103],[w121,w99,w1,w19,w54],[w99,w1,w19,w54,w122],[w99,w19,w103,w54,w123],[w124,w99,w19,w103,w54],[w125,w0,w54,w109],[w124,w0,w103,w54,w126],[w127,w0,w1,w103,w54],[w124,w0,w128,w54,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 9) (nx := s35_x_3) (decHints s35_P 43 [0xbb77b8b708c8b08b,0x72c5b5bcbdb7b7bb,0x7077fb5b4c5bfbcb,0xbeb1c0c5bebdbeb0,0x3e7070b]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 32 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w99,w1,w2,w129,w19,w109],[w99,w1,w2,w19,w108,w109],[w130,w99,w2,w19,w131],[w130,w99,w1,w19,w54,w109],[w86,w130,w99,w1,w19,w109],[w99,w1,w2,w132,w19,w109],[w99,w1,w2,w19,w111,w109],[w133,w134,w99,w2,w19],[w134,w99,w1,w19,w54,w109],[w86,w134,w99,w1,w19,w109],[w99,w112,w2,w19,w102,w109],[w99,w112,w2,w19,w109],[w115,w99,w2,w19,w102,w109],[w99,w1,w2,w102,w54,w109],[w99,w1,w102,w54,w109],[w99,w1,w2,w19,w106,w109],[w135,w99,w1,w2,w19,w109],[w99,w1,w2,w113,w102],[w99,w1,w2,w136,w19,w109],[w105,w99,w1,w19,w54,w109],[w99,w1,w19,w54,w106,w109],[w107,w99,w1,w19,w54,w109],[w96,w99,w1,w19,w54,w109],[w99,w137,w1,w19,w54,w109],[w138,w99,w1,w19,w54,w109],[w104,w99,w1,w54],[w99,w1,w19,w103,w54],[w99,w2,w19,w139],[w0,w137,w70,w54,w109],[w138,w60,w0,w54,w109],[w140,w0,w1,w19,w54,w109],[w141,w137,w1,w19,w54,w109],[w121,w0,w1,w19,w54,w109],[w142,w0,w1,w19,w54,w109],[w0,w1,w19,w54,w122,w109],[w138,w141,w1,w19,w54,w109],[w143,w0,w54,w109],[w0,w1,w103,w54,w126],[w105,w0,w1,w19,w54,w109],[w144,w0,w1,w19,w54,w109],[w99,w0,w1,w19,w103,w54],[w0,w19,w103,w54,w123,w109],[w124,w0,w19,w103,w54,w109],[w124,w0,w19,w54,w109],[w145,w0,w1,w19,w54,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 32) (nx := s35_x_4) (decHints s35_P 273 [0xc2213b3cbb8b4b8c,0xb24bdb24b4b8b4b8,0x8b8bb0f0bb28b8c8,0x2db4b21acb8cc0f7,0x77b7a00cb7b7b002,0x4b8b4cfb2c27b5b0,0x7beb4b1e8b4b4b8b,0xc0c003c01b5b723b,0xb0b7b07eb772c0a1,0xe01924b05c1e0cd5,0xb9c75d0e07bfb1,0xabc7ddd7ac6c0c6d,0xc05b5b09dcc8ded0,0x7b7ec000bdcadcc1,0xcd0077b77c0d0f7,0x9d7d6c1e7fd2e070,0x7dcbc5ba05c1e7ad,0xb1e0fd070d7bfc70,0x1e040f3c40f3c000,0x1d66b775e23e01e2,0xb66bd9b1d69b0066,0x30b705b77679b679,0xf9b3ab6b77cbdec,0xbd9b9bbd1e05e67e,0x6b6000f1e02d79e0,0x6abfc07b5b2b9b38,0x6b6b2d750f0d66b7,0x776b0e10f]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 45 = s35_d_5.length := by decide +kernel
def s35_d_6 : List (List Nat) := [[w130,w99,w1,w2,w19,w109],[w134,w99,w1,w2,w19,w109],[w99,w1,w2,w19,w102,w109],[w146,w99,w1,w2,w19,w109],[w147,w99,w1,w2,w19,w109],[w99,w1,w2,w19,w131],[w133,w99,w1,w2,w19],[w99,w1,w19,w54,w109],[w99,w1,w2,w113,w19],[w104,w99,w1,w2,w19],[w0,w1,w148,w19,w109],[w0,w1,w70,w54,w109],[w0,w1,w58,w19,w109],[w60,w0,w1,w54,w109],[w0,w149,w1,w19,w54,w109],[w150,w1,w2,w19,w109],[w151,w1,w2,w19,w109],[w0,w137,w1,w19,w54,w109],[w138,w0,w1,w19,w54,w109],[w0,w1,w54,w109,w126],[w104,w0,w1,w54,w109],[w0,w1,w19,w103,w54,w109],[w152,w0,w1,w19,w54,w109],[w0,w2,w19,w139,w109],[w153,w0,w2,w19,w109],[w0,w1,w19,w154,w109],[w155,w1,w2,w19,w109],[w0,w156,w2,w19,w109],[w143,w0,w2,w19,w109],[w157,w1,w2,w19,w109],[w0,w1,w158,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 45) (nx := s35_x_5) (decHints s35_P 883 [0xb1b5b1bbb1b20e1b,0xe1b21b3b21b01bd,0x3cfb2c22cb0e24b2,0x5b4b4c5b1b1b0e2,0x1b994b0e12904beb,0x1e24b24b223b21b2,0xe01b01b27b5c1c0c,0x24b29c5d4b4b00a0,0xd5b00ac06c7b026d,0xf00bc001b1b7d5bd,0x1b20e1b911019920,0x1b01b5b1bed1b4b,0xb1e04b001b00e1ba,0xb4b7b5b201b4b4b1,0xb4b27b24b0e11e25,0x20e02202e2023b04,0xf11e01e0b1e2cb2,0x121202e20b1e216,0x12929221e102e13e,0xf0f0b0c2e206e20e,0xe202e204b7b00b4b,0xc772c07b0b7b7b01,0xad9dcc8d0e0ac001,0x7ec7dc0e070e0a0,0xc007c4e00b007b2e,0x3cfd0b7b223c1e0f,0xb0e0bc009009000b,0x22000d022027b20,0x121120f2e19e0202,0x5e21e01e0b1e208e,0x2ba1e41e07c00b00,0x3833be43e01e3a2b,0x1f5e61e32b02b038,0xd60e37a0077a9ba0,0x680e68661e02e61,0xb2b3b1e59b00761e,0x38339e53e21e33b2,0xf3367e32b22b238,0x1ea1e6a60e30337,0x75b6b7e062d1e63e,0x6b3300706b31e05b,0x66b0e060066b2b2b,0xb1e506b000b060e0,0x19101b01b3b1b3b1,0x45e13e01e15e590e,0x1b01b0b1b0b1b1e,0x3e042e15e490e191,0xc66b5b00f5b6b5e1,0x360e86b32b2b50fd,0xe61d6611f006b663,0x2b67ab666b62b2b0,0xbab62b62b21f2b5b,0xe641fec31f2b00e2,0x2b66b62b62b2b2d1,0x9e0a9bacda66769b,0xf080f067e069b67,0x2e368e3080082e09,0xc0a01ea1e603330f,0xf5b51f5e01e62e07,0x6b0700fc071f5b61,0x6b6a1f91f6b681f6,0xb08303830f830,0x2b2b000e2b1e090f,0x2b6b2b62bb1f2b5b,0x2b009b0e00e2b0b0,0xe51e31e3b00e2b00,0x1e53e32e20d23b21,0xade41e51e31e51e2,0x203e30022001e31e,0x2b2ba1e31e61e302,0x1e062b2b61e33e0a,0x2b00e3033833833,0xb1b0b1b21b21b2b,0x15e290e19101b01b,0xb1e41e102e13e01e,0x1e15e43e11e01e0,0x1e3b1e19e55e13e,0x1e080f00b003e11e,0x3a1ba1b21b21b5e1,0xe11e31e290e1911e,0xa2b2ba1e25e13e31,0x11e322b2b23e11e3,0x5e13838331e]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 31 = s35_d_6.length := rfl
def s35_d_7 : List (List Nat) := [[w99,w1,w2,w19,w109],[w0,w36,w1,w2,w19,w109],[w0,w1,w2,w19,w70,w109],[w147,w0,w1,w2,w19,w109],[w60,w0,w1,w2,w19,w109],[w0,w149,w1,w2,w19,w109],[w0,w1,w2,w19,w109,w131],[w159,w0,w1,w2,w19,w109],[w133,w0,w1,w2,w19,w109],[w0,w1,w19,w54,w109],[w0,w1,w2,w113,w19,w109],[w0,w1,w2,w19,w109,w126],[w104,w0,w1,w2,w19,w109],[w160,w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 31) (nx := s35_x_6) (decHints s35_P 856 [0xb00b3d3d0bdb22bb,0xb2023d20b0e902cc,0xb0c3d0eb214c122f,0xc111c00b110b03d0,0xa461e494a490e405,0xe40022001e33ba3b,0x44881e45d70f4481,0x32e4644041410e45,0x541e302203e306e4,0x5953b536631e3b45,0x54434454543e290e,0x69c6ab635245542e,0x41e2ab580e585636,0xe45515152523230e,0x80e46481e4649490,0xab1e4641410e4544,0x22fb4b36633b4b3b,0x30e404437e4c1f3b,0xe503236b22ab31e6,0xdab5581e53b59590,0x51510e50e4881e56,0x21e31e3b40e53b42,0x34455445ab45543e,0x1e36c3ab33554524,0xe4942490e41e31e2,0x204b3b03b4b3b0b1,0x80e424840e122112,0x126e454430e420e4,0xd1f0bac6b0440e14,0x40e53b4211221120,0x3e14c13b11e01e3b,0x5549190e191dd13b,0x53e14150455450b4,0x10b180e182e13e01,0x1191994e102e132e,0xe10b1814117d60f,0x21e40e130e100e18,0x43e11e03b0b3b0b4,0xe0142e10e422e424,0xe13b59590e55e13,0xe560e580e5ab585,0x206601e3b4551e43,0x454540e211eb23b,0x1e60140e1445545,0xaa3a664d21122112,0x4da000c4da4da4d3,0xac6ed6bc6c369c63,0x9d0cc38d030e8600,0x390e31ea6226ad00,0xe0111c0a01e393a,0xec343dc353432626,0x330f38321121e353,0xe101105e383837c,0xa0b1e2330e131033,0xfc120f4e13003a0b,0x132231e29190e191,0xb031d152e10d142e,0x80e182e103008d00,0x91995e103e1310b1,0x18140e150e12da11,0xe1311881e100f0b1,0x15c1a11e31ea1e20,0x30b331e11e31e22e,0x90e1f0136e11e3cc,0xe08040525240e090,0x2a0f0e30e180f1f0,0x1003003aa0fa0ba2,0x123023202f20b001,0xe133011031e0321,0x13]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 14 = s35_d_7.length := rfl
def s35_d_8 : List (List Nat) := [[w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 14) (nx := s35_x_7) (decHints s35_P 28 [0xe81e9bb2e91e81e9,0xc0ceb4cfb2ccbdb1,0x6c6d9c5d4e85c881]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def s36_T : Nat := 0xc5558000c5558
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s36_B s12_B s12_L (by decide +kernel)
def s36_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,4,6,8,10,12,14,18,19],[0,1,2,5,7,9,11,13,15,16,17,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x8,0x10,0x40,0x100,0x400,0x1000,0x4000,0x40000,0x80000]
def s36_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_5 : List (List Nat) := [[w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0xbe0]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T : Nat := 0xcc058f00cc058f0
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s37_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s37_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s37_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s37_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s37_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true) := mkSlice (w := 4) s37_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (0xcc00cc00cc00cc00,4,[0,2,4],false) := mkSlice (w := 10) s37_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (0x5500550055005500,4,[1,2,4],false) := mkSlice (w := 8) s37_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SliceProp true s37_R s37_T (0xcccc0000cccc,4,[0,2,3],false) := mkSlice (w := 2) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_9 : SliceProp true s37_R s37_T (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) s37_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_10 : SliceProp true s37_R s37_T (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) s37_B s6_B s6_L (by decide +kernel)
def s37_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0x5500550055005500,4,[1,2,4],false),(0xcccc0000cccc,4,[0,2,3],false),(0xff000000ff00,4,[0,1,2],false),(0x5555000055550000,4,[1,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_10
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(9,[(2,1,2)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[4,5,6,7,11,12,14,22,23,26,27],[0,1,2,3,8,9,10,13,15,16,17,18,19,20,21,24,25,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x10,0x20,0x40,0x80,0x800,0x1000,0x4000,0x400000,0x800000,0x4000000,0x8000000]
def s37_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 12 12 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[2,0,4,6,5,3,8,1,9,11,7,12,13,10,14,15]]
def s37_d_5 : List (List Nat) := [[w34,w0,w22,w2,w19,w109],[w34,w0,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 5 [0x99330]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 2 = s37_d_5.length := rfl
def s37_d_6 : List (List Nat) := [[w0,w18,w1,w2,w19,w109],[w8,w0,w1,w2,w19,w109],[w0,w1,w22,w2,w19,w109],[w46,w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 2) (nx := s37_x_5) (decHints s37_P 105 [0x32230e0466337171,0x1771660304005665,0x6633546532240e04,0x8227171640631e04,0x40e2301b0b30303a,0x4177140e258852,0xe24a822548524223,0x0]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_x_6 := toC16 s37_d_6
theorem s37_n_6 : 4 = s37_d_6.length := rfl
def s37_d_7 : List (List Nat) := [[w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 4) (nx := s37_x_6) (decHints s37_P 32 [0x1b00b0e17117ae1,0xb54b223b06050203,0x582552b2]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 8 := lowSearch s37_B s37_l_7 (by decide +kernel)

def s38_T : Nat := 0xcc058c00cc058c0
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xffff0000ffff,7,[0,1,2,3],false) := mkSlice (w := 0) s38_B s14_B s14_L (by decide +kernel)
def s38_Z : List SliceD := [(0xffff0000ffff,7,[0,1,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[6,7,11,12,14,22,23,26,27],[0,1,2,3,4,5,8,9,10,13,15,16,17,18,19,20,21,24,25,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x40,0x80,0x800,0x1000,0x4000,0x400000,0x800000,0x4000000,0x8000000]
def s38_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x100,0x200,0x400,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_7 : List (List Nat) := [[w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x1ffe0]) s38_cfg (LevelN_nil true s38_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 0xff33aa30ff33aa30
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s39_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s39_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true) := mkSlice (w := 4) s39_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s39_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s39_B s32_B s32_L (by decide +kernel)
def s39_Z : List SliceD := [(0xffff0000ffff,4,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true),(0x3333333333333333,4,[0,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false)]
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
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[4,5,9,11,13,15,16,17,20,21,24,25,26,27,28,29,30,31],[0,1,2,3,6,7,8,10,12,14,18,19,22,23])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x10,0x20,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s39_QM : List Nat := [0x1,0x2,0x4,0x8,0x40,0x80,0x100,0x400,0x1000,0x4000,0x40000,0x80000,0x400000,0x800000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 5 5 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0,2,1,4,5,6,3]]
def s39_d_4 : List (List Nat) := [[w35,w1,w2,w19,w109],[w0,w2,w19,w70,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 2 = s39_d_4.length := rfl
def s39_d_5 : List (List Nat) := [[w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 2) (nx := s39_x_4) (decHints s39_P 12 [0x2165210043]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def s40_T : Nat := 0x540c0000540c
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s40_B s16_B s16_L (by decide +kernel)
def s40_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[2,3,10,12,14],[0,1,4,5,6,7,8,9,11,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x4,0x8,0x400,0x1000,0x4000]
def s40_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_5 : List (List Nat) := [[w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0x9e0]) s40_cfg (LevelN_nil true s40_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T : Nat := 0x3fc56fc03fc56fc
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s41_B s17_B s17_L (by decide +kernel)
def s41_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[2,3,4,5,6,7,9,10,12,14,18,19,20,21,22,23,24,25],[0,1,8,11,13,15,16,17,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x1000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def s41_QM : List Nat := [0x1,0x2,0x100,0x800,0x2000,0x8000,0x10000,0x20000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_5 : List (List Nat) := [[w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0xbe0]) s41_cfg (LevelN_nil true s41_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T : Nat := 0x2a8fcac02a8fcac
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0x3333333333333333,7,[0,2,3,4],false) := mkSlice (w := 0) s42_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s42_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s42_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s42_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s42_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s42_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s42_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s42_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s42_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_9 : SliceProp true s42_R s42_T (0xaaaa0000aaaa0000,4,[1,2,3],false) := mkSlice (w := 17) s42_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_10 : SliceProp true s42_R s42_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) s42_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_11 : SliceProp true s42_R s42_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s42_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_12 : SliceProp true s42_R s42_T (0x2222222222222222,4,[2,3,4],false) := mkSlice (w := 1) s42_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_13 : SliceProp true s42_R s42_T (0x3333000033330000,4,[0,2,3],false) := mkSlice (w := 16) s42_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_14 : SliceProp true s42_R s42_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s42_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_15 : SliceProp true s42_R s42_T (0x3300330033003300,4,[0,2,4],false) := mkSlice (w := 8) s42_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_16 : SliceProp true s42_R s42_T (0xaa00aa00aa00aa00,4,[1,2,4],false) := mkSlice (w := 9) s42_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_17 : SliceProp true s42_R s42_T (0x555500005555,3,[1,2,3],false) := mkSlice (w := 0) s42_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_18 : SliceProp true s42_R s42_T (0x3030303030303030,3,[0,3,4],false) := mkSlice (w := 4) s42_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_19 : SliceProp true s42_R s42_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false) := mkSlice (w := 6) s42_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_20 : SliceProp true s42_R s42_T (0xff000000ff,3,[0,1,2],false) := mkSlice (w := 0) s42_B s0_B s0_L (by decide +kernel)
def s42_Z : List SliceD := [(0x3333333333333333,7,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xffff0000ffff,4,[0,1,2,3],false),(0xcccccccccccccccc,4,[0,2,3,4],true),(0x5555555555555555,4,[1,2,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x2222222222222222,4,[2,3,4],false),(0x3333000033330000,4,[0,2,3],false),(0xf000f000f000f00,4,[0,1,4],false),(0x3300330033003300,4,[0,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0x555500005555,3,[1,2,3],false),(0x3030303030303030,3,[0,3,4],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false),(0xff000000ff,3,[0,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_20
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(9,[(1,0,1)]),(16,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(14,[(2,0,1)]),(14,[(0,0,2)]),(0,[(0,0,3)]),(0,[(0,0,1)]),(15,[(2,0,1)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(10,[(0,1,2)]),(0,[(0,2,3)])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[2,3,5,7,10,11,12,13,14,15,19,21,23,25],[0,1,4,6,8,9,16,17,18,20,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x4,0x8,0x20,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x2000000]
def s42_QM : List Nat := [0x1,0x2,0x10,0x40,0x100,0x200,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 36 36 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[2,3,4,10,11,1,9,14,5,7,0,8,6,12,13,18],[16,21,22,15,41,17,38,40,36,43,37,25,35,39,42,44],[46,45,47,50,48,49,51,52,53,54,55,61,63,65,68,72],[19,26,56,57,58,71,73,24,27,20,59,60,62,64,66,67],[69,70,74,75,29,28,30,31,34,23,32,33,76,77]]
def s42_d_3 : List (List Nat) := [[w53,w161,w7,w109],[w7,w162,w19,w109],[w163,w0,w7,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_3 : LevelN true s42_T 3 s42_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 1 [0x6b]) s42_cfg (LevelN_nil true s42_T 2) rfl rfl (by decide +kernel)
def s42_x_3 := toC16 s42_d_3
theorem s42_n_3 : 3 = s42_d_3.length := rfl
def s42_d_4 : List (List Nat) := [[w164,w4,w7,w19,w109],[w53,w64,w7,w54,w109],[w161,w0,w64,w7,w109],[w165,w0,w7,w19,w109],[w53,w7,w19,w109,w166],[w0,w167,w7,w19,w166],[w163,w0,w7,w19,w109],[w0,w64,w7,w113,w166],[w168,w0,w7,w19,w166],[w169,w0,w170,w7,w19],[w171,w0,w7,w19,w166],[w53,w148,w7,w19,w109],[w53,w172,w7,w19,w109],[w173,w2,w7,w19,w109],[w174,w2,w7,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 3) (nx := s42_x_3) (decHints s42_P 12 [0xb6bbb5437bfbdbdb,0x7bbb7]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_x_4 := toC16 s42_d_4
theorem s42_n_4 : 15 = s42_d_4.length := rfl
def s42_d_5 : List (List Nat) := [[w4,w17,w7,w19,w109],[w175,w0,w7,w109],[w176,w0,w2,w7,w19,w109],[w8,w176,w0,w2,w19,w109],[w177,w0,w2,w7,w19,w109],[w4,w20,w2,w7,w19,w109],[w20,w0,w2,w64,w7,w109],[w178,w0,w2,w7,w19,w109],[w4,w99,w2,w7,w19,w109],[w99,w0,w2,w170,w7,w19],[w179,w0,w2,w7,w19,w109],[w180,w0,w2,w7,w19,w109],[w0,w2,w7,w181,w19,w109],[w0,w2,w7,w182,w19,w109],[w0,w64,w7,w54,w109],[w0,w170,w7,w19,w54,w109],[w183,w7,w19,w109],[w0,w64,w7,w19,w109,w166],[w0,w170,w7,w19,w166],[w0,w7,w113,w19,w166],[w184,w0,w7,w109],[w2,w64,w7,w185,w19,w109],[w53,w0,w2,w7,w19,w109],[w53,w2,w64,w7,w19,w109],[w53,w2,w7,w19,w109],[w0,w2,w167,w7,w19,w109],[w186,w0,w2,w7,w19,w109],[w0,w2,w64,w7,w113,w109],[w187,w0,w2,w7,w19,w109],[w0,w2,w7,w188,w19,w109],[w189,w0,w2,w7,w19,w109],[w168,w0,w2,w7,w19,w109],[w0,w2,w170,w7,w113,w19],[w190,w0,w2,w7,w19,w109],[w0,w2,w191,w7,w19,w109],[w192,w0,w2,w7,w19,w109],[w0,w7,w113,w19,w154,w109],[w0,w7,w19,w154,w109],[w171,w0,w2,w7,w19,w109],[w192,w8,w0,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 15) (nx := s42_x_4) (decHints s42_P 198 [0x5e37e73e3770e3db,0xa0c7b54b4b6b4b6b,0x31b5a31b4b34b1b5,0x353b58b41b4b6b4b,0x7b1b4b52b4b52b0c,0x7bbe342c77bb77fb,0xb31e47b2e44b7b4b,0xb1e47eb3c449b7bc,0x46b446b70e46c4c9,0x470e48b7eb5c9b7b,0xb4b6b72e46e7470e,0x52b0c7b32b5e46b4,0xc0c9cfb7b7c37b7b,0xaac30ccb7b7b90f0,0xb1beb4b46b53b9b5,0x8b52b4b58b4b58b1,0x34b53b1b44b8b4c5,0x7b6b7454b4b53b8c,0x55444baa74b33445,0x745ca0e54]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_x_5 := toC16 s42_d_5
theorem s42_n_5 : 40 = s42_d_5.length := by decide +kernel
def s42_d_6 : List (List Nat) := [[w0,w17,w7,w19,w109],[w0,w1,w2,w193,w109],[w175,w0,w1,w2,w109],[w30,w0,w1,w2,w19,w109],[w194,w0,w1,w2,w19,w109],[w176,w0,w1,w2,w19,w109],[w20,w0,w2,w7,w19,w109],[w0,w1,w2,w19,w195],[w0,w1,w2,w19,w196,w109],[w0,w1,w2,w19,w196],[w55,w99,w1,w2,w19,w109],[w99,w0,w2,w7,w19,w109],[w0,w1,w2,w197,w109],[w0,w1,w2,w198,w19,w109],[w0,w1,w2,w198,w109],[w0,w199,w2,w19,w109],[w0,w1,w200,w19,w109],[w0,w1,w2,w201,w109],[w202,w0,w1,w2,w109],[w4,w0,w2,w7,w19,w109],[w67,w0,w2,w7,w19,w109],[w0,w7,w19,w54,w109],[w0,w7,w19,w109,w166],[w0,w2,w64,w7,w19,w109],[w65,w0,w2,w7,w19,w109],[w0,w2,w170,w7,w19,w109],[w203,w0,w2,w7,w19,w109],[w0,w2,w7,w113,w19,w109],[w0,w1,w2,w19,w103,w109],[w204,w0,w1,w2,w19,w109],[w205,w1,w2,w19,w109],[w183,w1,w2,w19,w109],[w0,w1,w2,w113,w19,w166],[w0,w1,w2,w206,w19,w109],[w0,w1,w2,w206,w109],[w184,w0,w1,w2,w109],[w207,w0,w1,w2,w113,w19],[w192,w0,w1,w2,w19,w109],[w0,w1,w2,w113,w19,w154,w109],[w0,w1,w2,w19,w154,w109],[w208,w1,w2,w19,w109],[w157,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := levelStep_fast (nl := 40) (nx := s42_x_5) (decHints s42_P 1190 [0xe3a3e375e3db30e5,0x77b342e3fb73e3a0,0xe27446b4b446b4b7,0xb2b2b0b3e32e279,0xb60b1e60b330b1e6,0xb32b339e200fe160,0x9a1b1ba995e61e3f,0x30b3390b80080b93,0x880b11868a81ba98,0x5a81ba90e8339669,0x80e90b9880b8584b,0x37b537885b0b2cbb,0x337b1b1bcb55337b,0x3370e39b337b44bb,0x6b773c36b0e3732b,0xe43e01e169696969,0x8615e01e11e01e13,0x688a1ba778968090,0xe10866885751786,0x6969690e1683e180,0x1e13e7896862e169,0x187781e17188b8b8,0x9223990e09161e,0x36d6d220b1e96969,0xb55336b36b534663,0x3e36b77bb6b1b1be,0x7b2b334336d334c4,0xe16969696946c343,0x1e11e01e13e43e01,0x44600b96919185e0,0x450b3b3b0b1ba1ba,0x69697e00b440b0b5,0x3e462e00b9696969,0xb440b1e00b3b3b0b,0x31b32e25b9e25e00,0x61b81b2b1b2b1b0e,0x32e2866886681e38,0x81e2b3e32e25b5e2,0xe65b886681e3866,0x1e13e31e21e15e28,0xe23e186681e18668,0xb30b2b0b2b0b5b2,0x86683e39e280b683,0x30eaa0f51b1b8668,0x7c44eb5c77cb3355,0xc39b31b1b0e3db33,0xb6b6b36b37b2b334,0x9c1b70e1b2b31b31,0x1b31b1b33ac1b41b,0x6b1b34b34b1b30c3,0x337337373734b37b,0x7a77a2e78c73437b,0xe4774470e54b44bc,0x4343736b34b36b71,0xb77dccc433433443,0x4fc44a44a2e4ec44,0xd3cb77b0e57d477e,0xfa573c300ffd9d38,0x778c778b7a575ab0,0x10f440d1b1b0e7dc,0xf1b31b71d1b771b,0x1b41b70e1b8b71b2,0xe1b74b771b774b2d,0x546c330f3eb46b70,0xe4bc3b4a545ac0fa,0xe1b40f770d1e4ec0,0x50f1b31b43d1b440,0xb60f1b70e1b3b41b,0xe1b0e44b1b444b41,0xb46b73ad3bb46b40,0x744545bd4d453b47,0x1b70f1b0d44fc2e4,0x92871e470e43d71d,0x4514488a1ba44842,0xa92281e150508485,0x40b44880b848a81b,0x31e0696969696969,0x43431e01e3b31e4,0x3cc32b331e0de25e,0xb2e01e31e01e2b1e,0x43b5b06001e61e05,0x70e08445503b44fc,0xb660b29291010e0,0xb3b3b0b1ba1ba44,0x550e00b440b8545,0xe41e00b660b5e62e,0x440b1e00b3b3b0b3,0x5e612e09e15e00b,0x65e01e47d43b441e,0x6681185151500488,0xb1ba880044858544,0x910091190594b5a1,0x9980b1e969611900,0x84d665bd0f80fad8,0x2929ab41010580b8,0xb41ba1ba44bd44b,0x55145050401e80b4,0x2b2b0b3e31e0be21,0x697e00b330b1e00b,0x462e00b969696969,0x40b1e00b3b3b0b3e,0x5e00b4]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_x_6 := toC16 s42_d_6
theorem s42_n_6 : 42 = s42_d_6.length := by decide +kernel
def s42_d_7 : List (List Nat) := [[w0,w1,w2,w17,w19,w109],[w11,w0,w1,w2,w19,w109],[w20,w0,w1,w2,w19,w109],[w0,w1,w2,w19,w209,w109],[w55,w0,w1,w2,w19,w109],[w35,w0,w1,w2,w19,w109],[w99,w0,w1,w2,w19,w109],[w0,w1,w2,w19,w109,w210],[w211,w0,w1,w2,w19,w109],[w141,w0,w1,w2,w19,w109],[w0,w2,w7,w19,w109],[w0,w1,w2,w19,w54,w109],[w46,w0,w1,w2,w19,w109],[w0,w1,w2,w19,w109,w166],[w207,w0,w1,w2,w19,w109],[w0,w1,w2,w113,w19,w109],[w0,w1,w2,w19,w109,w126],[w104,w0,w1,w2,w19,w109],[w160,w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 42) (nx := s42_x_6) (decHints s42_P 1128 [0xe271e22e521e51e2,0xe2a21e5db52b552,0x25e52551e62e2b2a,0x60e2bb12212fb5b2,0x33a90e51e6220202,0x19132c9525a3e0f9,0x52929330906cb933,0x29292793290e520e,0xab662b5d2b72b3e5,0x90e1766ab0e563e5,0xb5b59a2bcd95b5ba,0x9069b90e2532c95,0xe121292929295b5b,0xcd2b3ccd32929220,0x30bab662b0b110b3,0xb610bab6630b311,0xe121232e22b1e216,0x1a2e13e31e262123,0xe152e11e62b1a0e,0x162e161e11e6315,0xa0e18b1a15b1e101,0x1eb04e150e17151,0x2928b98b296c4c11,0xb2925c9122e12797,0xb662b1e1372b7735,0xe161e176631e1318,0xe23252a0e22b2a21,0xe2620200e25b2250,0x110b3e31e2120e17,0xb1e60b110b1e60b,0xdd866a80e0610b16,0x169b856cb86658a6,0x2924929290e26618,0x3220e02025c96296,0xd2b5b2b3dd2b7cdd,0x88008ed35b38008e,0x3e3023e0209e2800,0x32b0a0e0a2e01e2b,0x5b03050e052e01e,0xb0a062e012e05b2e,0x1e050e04050a0e03,0x9290e08cac1e09c1,0x43022e0292929292,0x431e03b2b3b2b31e,0x1e2bc2b22a28e043,0xe2551e2cc32252aa,0x2622ec5b2212dc11,0x20e00e25b5e232e,0x81e380081e2b3e3,0xe5db5586005b880,0x3437c3733c37d3fc,0xd0e59d2e58d550ea,0x41d10f440d00f77f,0x5b2e11e538b38b74,0x8d58b553435b22e1,0x8b8b1a0e1a2e11e5,0xe14e515513e58b44,0x232c0b11010120f2,0x7f0f0b77a0b7720b,0x700b042d0b1e515a,0xb110b1e535d38b7,0x8b0b110b3e5343ed,0xb10b4e510e55d44,0x62e01e6561e51e61,0x3b5540f022e030f0,0xe0a2e01e3b1e59d5,0x3d005507e53b0a0,0xad012e060f050f2e,0x44a8442826cb80e5,0x18142d8505a401f8,0xab1e56ab63b0e544,0xd3b73b3e58008676,0x4d80e504e580085,0xb86ab646ab63b840,0xb1610b28bdab269,0x3b1d1c45b805b086,0xb1c8a3b1c1ca841c,0xf5888b008b80b110,0x41140b2d85480f70,0xe10e04d803d080b,0x1e1615e6110e010,0x2e01e13e422e062e,0x52e01e13b0a0e0a,0xf25e013e0104050e,0xe03b0a021f61e011,0xe01c0050e04050a0,0x62e00b61160b5e60,0xb1e03b00b110b3e4,0xe1012e042e00b110,0xa0e18b1a15b0e120,0xb1c110e050e17151,0x862e1676468b63,0x180081e1473b7748,0x10e01180081e14]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_x_7 := toC16 s42_d_7
theorem s42_n_7 : 19 = s42_d_7.length := rfl
def s42_d_8 : List (List Nat) := [[w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_8 : LevelN true s42_T 8 s42_d_8 := levelStep_fast (nl := 19) (nx := s42_x_7) (decHints s42_P 31 [0xbcb2cbb5fbdb51ea,0x8ea5caa6c4ceb3c9,0xccbc8c5ac59c57c5,0xecdc]) s42_cfg s42_l_7 s42_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 9 := lowSearch s42_B s42_l_8 (by decide +kernel)

def s43_T : Nat := 0x2a802ac02a802ac
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0xffff0000ffff,7,[0,1,2,3],false) := mkSlice (w := 0) s43_B s19_B s19_L (by decide +kernel)
def s43_Z : List SliceD := [(0xffff0000ffff,7,[0,1,2,3],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[2,3,5,7,9,19,21,23,25],[0,1,4,6,8,10,11,12,13,14,15,16,17,18,20,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x4,0x8,0x20,0x80,0x200,0x80000,0x200000,0x800000,0x2000000]
def s43_QM : List Nat := [0x1,0x2,0x10,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_7 : List (List Nat) := [[w0,w1,w2,w19,w109]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_7 : LevelN true s43_T 7 s43_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [0x20fe0]) s43_cfg (LevelN_nil true s43_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 8 := lowSearch s43_B s43_l_7 (by decide +kernel)

def stop_T : Nat := 0xcccc05558ccf0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,0,4),(3,2,10),(4,3,19),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xffffffff,9,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0x5555555555555555,9,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xf0f0f0f,7,[0,1,3,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xaaaaaaaa,7,[1,2,3,4],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0x505050505050505,7,[1,3,4,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0x3333333333333333,6,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],true) := mkSlice (w := 4) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0x55005500550055,6,[1,2,4,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,6,[1,2,4,5],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[0,2,4,5],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xcccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0x5555555500000000,5,[1,2,3,4],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[1,2,3,4],false) := mkSlice (w := 33) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xff000000ff0000,5,[0,1,2,5],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,5,[0,1,3,5],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x4444444444444444,5,[2,3,4,5],false) := mkSlice (w := 2) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,5,[0,2,3,5],false) := mkSlice (w := 18) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0x5555000055550000,5,[1,2,3,5],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0x33333333,5,[0,2,3,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0x555500005555,4,[1,2,3,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0x3030303030303030,4,[0,3,4,5],true) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x5050505050505050,4,[1,3,4,5],true) := mkSlice (w := 4) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xaaaa0000aaaa,4,[1,2,3,5],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0x1111111111111111,4,[2,3,4,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xf0f0f0f0,4,[0,1,3,4],true) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xf000f000f000f00,4,[0,1,4,5],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xf000f000f000f000,4,[0,1,4,5],false) := mkSlice (w := 12) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xf000f000f000f0,4,[0,1,4,5],true) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xaa00aa00000000,4,[1,2,4],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x44004400440044,4,[2,4,5],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x505050500000000,4,[1,3,4],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,3,4],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0x4444444400000000,4,[2,3,4],false) := mkSlice (w := 34) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x8888888800000000,4,[2,3,4],false) := mkSlice (w := 35) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0xcccc0000,4,[0,2,3],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0xff0000,4,[0,1,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0x404040404040404,4,[3,4,5],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0xcc00cc,4,[0,2,4],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0xcc000000cc0000,4,[0,2,5],false) := mkSlice (w := 18) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0x55000000550000,4,[1,2,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0xc0c00000c0c0000,4,[0,3,5],false) := mkSlice (w := 18) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0x505000005050000,4,[1,3,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0xf0f0000,4,[0,1,3],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0x4444000044440000,4,[2,3,5],false) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0xc0c0c0c,4,[0,3,4],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffffffff,9,[0,1,2,3,4],false),(0x5555555555555555,9,[1,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5],false),(0xff00ff00ff00ff,8,[0,1,2,4,5],false),(0xaaaaaaaaaaaaaaaa,8,[1,2,3,4,5],false),(0xf0f0f0f,7,[0,1,3,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x505050505050505,7,[1,3,4,5],false),(0x3333333333333333,6,[0,2,3,4,5],false),(0xcccccccccccccccc,6,[0,2,3,4,5],false),(0xffff0000ffff0000,6,[0,1,2,3,5],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],true),(0x55005500550055,6,[1,2,4,5],false),(0xaa00aa00aa00aa,6,[1,2,4,5],false),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0xcccccccc,5,[0,2,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false),(0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false),(0x5555555500000000,5,[1,2,3,4],false),(0xaaaaaaaa00000000,5,[1,2,3,4],false),(0xff000000ff0000,5,[0,1,2,5],false),(0xf0f00000f0f0000,5,[0,1,3,5],false),(0x4444444444444444,5,[2,3,4,5],false),(0xcccc0000cccc0000,5,[0,2,3,5],false),(0x5555000055550000,5,[1,2,3,5],false),(0x33333333,5,[0,2,3,4],false),(0x555500005555,4,[1,2,3,5],false),(0x3030303030303030,4,[0,3,4,5],true),(0x5050505050505050,4,[1,3,4,5],true),(0xaaaa0000aaaa,4,[1,2,3,5],false),(0x1111111111111111,4,[2,3,4,5],false),(0xf0f0f0f0,4,[0,1,3,4],true),(0xf000f000f000f00,4,[0,1,4,5],false),(0xf000f000f000f000,4,[0,1,4,5],false),(0xf000f000f000f0,4,[0,1,4,5],true),(0xaa00aa00000000,4,[1,2,4],false),(0x44004400440044,4,[2,4,5],false),(0x505050500000000,4,[1,3,4],false),(0xa0a0a0a00000000,4,[1,3,4],false),(0x4444444400000000,4,[2,3,4],false),(0x8888888800000000,4,[2,3,4],false),(0xcccc0000,4,[0,2,3],false),(0xff0000,4,[0,1,2],false),(0x404040404040404,4,[3,4,5],false),(0xcc00cc,4,[0,2,4],false),(0xcc000000cc0000,4,[0,2,5],false),(0x55000000550000,4,[1,2,5],false),(0xc0c00000c0c0000,4,[0,3,5],false),(0x505000005050000,4,[1,3,5],false),(0xf0f0000,4,[0,1,3],false),(0x4444000044440000,4,[2,3,5],false),(0xc0c0c0c,4,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(8,[(3,0,3)]),(5,[(2,1,2),(3,0,3)]),(0,[(2,1,2),(3,0,4)]),(0,[(2,1,2),(1,2,3),(3,0,4)]),(11,[(3,0,3)]),(0,[(1,1,3),(1,2,3),(3,0,4)]),(40,[(1,0,1)]),(0,[(2,1,3),(3,0,4)]),(1,[(2,0,3)]),(1,[(1,0,3)]),(0,[(1,2,3),(3,0,4)]),(5,[(0,1,2),(3,0,3)]),(26,[(3,0,3)]),(13,[(0,0,1)]),(41,[(1,0,1)]),(13,[(2,0,1)]),(5,[(3,0,3),(1,1,2)]),(47,[(2,0,1)]),(42,[(1,1,2)]),(43,[(2,1,2)]),(0,[(2,2,3),(3,0,4)]),(3,[(2,1,2)]),(1,[(2,0,1),(2,5,2)]),(11,[(1,1,3)]),(0,[(3,3,4),(2,1,2)]),(1,[(1,0,2)]),(0,[(1,1,3)]),(1,[(1,0,2),(1,1,2)]),(0,[(1,1,3),(1,2,3)]),(26,[(1,1,2)]),(3,[(0,1,2)]),(2,[(0,2,3)]),(3,[(0,2,3),(3,5,1)]),(1,[(1,0,2),(0,5,3)]),(1,[(1,0,2),(2,5,3)]),(0,[(2,1,3)]),(1,[(2,0,2)]),(2,[(2,1,2)]),(0,[(2,1,3),(3,2,4)]),(1,[(0,0,3)]),(0,[(0,1,4)]),(13,[(0,0,2)]),(0,[(3,1,4)]),(0,[(0,1,4),(1,2,3)]),(0,[(2,2,3),(0,1,4)]),(0,[(1,1,4)]),(1,[(2,0,3),(1,5,4)]),(0,[(2,1,4)]),(1,[(3,0,3)]),(7,[(0,0,1)]),(5,[(0,1,2)]),(3,[(3,2,3)]),(7,[(0,1,2)]),(5,[(0,2,3)]),(2,[(0,2,3),(3,5,1)]),(22,[(2,1,2),(1,0,3)]),(50,[(2,1,2)]),(3,[(0,2,3)]),(1,[(1,1,2),(3,5,3)]),(0,[(1,2,3),(3,5,4)]),(1,[(1,1,2)]),(0,[(1,2,3)]),(46,[(1,0,2)]),(45,[(0,0,2)]),(2,[(2,1,2),(1,0,4),(0,1,2)]),(5,[(0,0,3),(1,1,2)]),(1,[(1,1,2),(1,2,3)]),(0,[(1,2,3),(1,3,4)]),(13,[(0,1,2)]),(48,[(1,0,2)]),(5,[(0,0,3),(0,2,3)]),(13,[(3,1,2)]),(13,[(2,1,2),(3,1,2)]),(1,[(1,1,3),(2,5,4)]),(1,[(1,2,3)]),(0,[(1,3,4)]),(2,[(3,2,3)]),(0,[(3,3,4)]),(1,[(3,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,10,11,14,15,19,20,22,24,26,28,30,38,39,42,43,46,47,50,51],[0,1,2,3,8,9,12,13,16,17,18,21,23,25,27,29,31,32,33,34,35,36,37,40,41,44,45,48,49,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x10,0x20,0x40,0x80,0x400,0x800,0x4000,0x8000,0x80000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000,0x4000000000,0x8000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x4000000000000,0x8000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 132 132 2199023255551 23 41 2199023255552 (ofL [2199023255553,4194304,17592186044424,33554432,140737488355392,268435456,1125899906843136,2147483648,9007199254745088,17179869184,72057594037960704,137438953472,576460752303685632,1099511627776,2097152,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[14,21,11,8,10,9,46,18,22,7,17,5,3,2,28,37],[13,43,15,24,12,36,45,27,26,4,33,1,23,0,32,29],[19,48,59,71,20,47,6,40,72,44,70,82,85,25,16,30],[34,39,49,52,42,41,50,84,38,83,66,110,134,121,132,133],[106,57,136,138,142,143,102,76,135,140,141,144,145,146,147,115],[31,67,104,139,156,107,158,162,74,148,151,152,165,167,68,196],[137,150,153,154,163,164,169,174,178,180,182,192,195,105,207,96],[149,161,168,172,183,184,185,188,189,190,191,198,202,203,209,211],[216,88,114,157,159,166,170,171,173,175,193,197,201,206,208,210],[213,217,218,220,222,242,254,61,92,93,108,155,160,176,181,187],[194,204,205,212,214,215,221,226,51,62,95,100,130,35,177,179],[199,200,219,223,229,236,238,249,250,255,256,257,258,259,111,120],[109,186,53,54,64,94,224,225,227,228,231,232,233,234,235,237],[239,240,241,244,245,246,247,248,251,129,123,116,230,243,252,253],[264,265,266,267,63,81,97,99,103,112,119,126,79,98,127,128],[122,56,260,261,262,263,268,55,77,80,91,281,78,113,125,117],[124,65,69,118,58,60,73,75,86,87,269]]
def stop_d_3 : List (List Nat) := [[w124,w127,w54,w212],[w124,w127,w54,w213],[w214,w1,w54,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [0x7c]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 3 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w216,w0,w217,w54,w218],[w125,w137,w54,w109,w212],[w121,w1,w54,w215,w219],[w1,w54,w122,w215,w219],[w124,w103,w54,w126,w212],[w127,w1,w103,w54,w212],[w124,w127,w99,w54,w218],[w124,w103,w54,w126,w213],[w127,w1,w103,w54,w213],[w124,w127,w155,w54,w218],[w124,w54,w126,w220,w221],[w124,w0,w222,w54,w218],[w124,w128,w54,w109,w212],[w124,w54,w109,w212,w223],[w1,w224,w54,w109,w223],[w214,w1,w54,w109,w212],[w1,w103,w54,w215,w223],[w225,w19,w54,w109,w212],[w1,w103,w54,w226,w212],[w103,w54,w123,w215,w219],[w124,w54,w109,w220,w227],[w124,w103,w54,w215,w219],[w1,w103,w215,w228,w219],[w229,w1,w103,w215,w219],[w229,w1,w103,w226,w218]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 3) (nx := stop_x_3) (decHints stop_P 21 [0xe40f0e30f6b8c6b,0x7c10f9bab4bfc5bf,0x3cf8c7c8c7c10f8c]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 25 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w125,w141,w137,w54,w109,w218],[w124,w141,w103,w54,w126,w218],[w124,w141,w54,w126,w218],[w127,w141,w1,w103,w54,w218],[w124,w141,w128,w54,w109,w218],[w230,w0,w231,w54,w109,w218],[w0,w70,w103,w217,w54,w218],[w159,w216,w0,w103,w54,w218],[w137,w70,w54,w109,w212],[w125,w99,w137,w54,w109,w218],[w216,w0,w137,w54,w109,w218],[w232,w1,w54,w212],[w232,w124,w0,w103,w54,w218],[w149,w1,w103,w54,w220,w219],[w0,w54,w233,w234,w109,w218],[w0,w235,w54,w233,w109,w218],[w124,w0,w103,w54,w236,w218],[w124,w2,w19,w54,w109,w212],[w237,w124,w19,w54,w109,w220],[w124,w2,w54,w109,w220,w219],[w238,w124,w2,w19,w109,w220],[w124,w2,w19,w109,w212],[w239,w1,w19,w54,w109,w212],[w240,w1,w19,w54,w109,w212],[w137,w241,w19,w54,w109,w212],[w121,w1,w54,w109,w220,w219],[w121,w1,w19,w54,w215,w218],[w137,w1,w54,w215,w109,w219],[w238,w137,w1,w19,w215,w109],[w242,w0,w1,w103,w54,w218],[w1,w54,w122,w109,w220,w219],[w1,w19,w54,w122,w215,w218],[w124,w0,w54,w243,w109,w218],[w124,w0,w54,w122,w126,w218],[w1,w19,w54,w244,w109,w212],[w138,w245,w54,w109,w220],[w138,w1,w54,w215,w109,w219],[w238,w138,w1,w19,w215,w109],[w124,w246,w103,w54,w126,w218],[w127,w246,w1,w103,w54,w218],[w1,w103,w54,w126,w212],[w124,w99,w103,w54,w126,w218],[w127,w99,w1,w103,w54,w218],[w124,w127,w0,w54,w109,w218],[w124,w0,w54,w247,w109,w218],[w1,w103,w54,w126,w213],[w124,w155,w103,w54,w126,w218],[w127,w155,w1,w103,w54,w218],[w124,w103,w54,w126,w218,w220],[w127,w1,w103,w54,w218,w220],[w1,w103,w54,w126,w220,w221],[w238,w1,w103,w54,w126,w220],[w248,w124,w103,w54,w126,w218],[w248,w127,w1,w103,w54,w218],[w249,w0,w1,w103,w54,w218],[w127,w0,w103,w54,w123,w218],[w124,w0,w54,w250,w126,w218],[w124,w251,w0,w54,w126,w218],[w124,w127,w0,w103,w54,w218],[w124,w127,w0,w54,w126,w218],[w124,w0,w54,w126,w218,w221],[w252,w124,w0,w54,w126,w218],[w0,w253,w103,w54,w126,w218],[w0,w1,w103,w54,w254,w218],[w124,w19,w103,w54,w109,w212],[w124,w19,w54,w109,w212],[w1,w103,w54,w109,w212,w223],[w1,w19,w224,w54,w109,w212],[w255,w1,w19,w54,w109,w212],[w1,w19,w103,w54,w215,w212],[w124,w99,w128,w54,w109,w218],[w103,w54,w123,w109,w220,w219],[w19,w103,w54,w123,w215,w218],[w124,w128,w54,w109,w218,w220],[w124,w103,w54,w109,w220,w219],[w124,w19,w54,w109,w220,w221],[w124,w19,w103,w54,w215,w218],[w124,w54,w109,w220,w219],[w238,w124,w19,w54,w109,w220],[w1,w103,w54,w215,w219]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 199 [0xf30f30f618cfc6fc,0xf4b4b6b6b0e4b40,0x7c5e4b7e6b1e4b64,0xfcdb0ef5f6b3c01e,0xcab4c4b9bdd9b9fc,0xb10f5b10f3dab7c7,0xdd6b8c7c6bab10f6,0xbd0f3dab8cdc8c7c,0x4b0d4c7c9becd0f5,0xcf0e4b7c7c8c8c0e,0xabd0f6b7c8c4bfc4,0x6b70f8c10e8c7c6b,0x52f80f70f6b52f6b,0xf6b6b81f8c80f80f,0xf0fe0ff0f81f6be0,0xb90ff0fa0f90f90f,0xfcfc5bf70ffc01f4,0x1f4bfc11ffcfcf5f,0xe1f31fabab21f8c1,0xbdd21f9b953f4b6b,0xf4c4ce1f62fab7c9,0xf8c8cf1fbb8ddc01,0x8c02f4b02f8c7cf1,0x72f8c7c02f90f72f,0xcfcdcdcf5fdcdc0d,0x7c72f7cf1f7cf5ff,0xbf9f6b5b5b0e6b8c,0xe1f7d6b06f82f0e6,0x6b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w1,w19,w103,w54,w215,w221],[w238,w1,w19,w103,w54,w215],[w1,w103,w54,w215,w226,w218],[w1,w19,w103,w215,w228,w218],[w229,w1,w19,w103,w215,w218],[w248,w124,w128,w54,w109,w218],[w124,w0,w54,w109,w218,w227],[w256,w124,w0,w54,w109,w218],[w252,w124,w0,w54,w109,w219],[w124,w0,w54,w109,w220,w219],[w238,w124,w0,w54,w109,w219]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 17 [0xcf0afab7c7df9f7c,0xf4c82fe1f62f91f5,0x6bb02f06f91]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 91 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w141,w137,w70,w54,w109,w218],[w124,w141,w2,w19,w54,w109,w218],[w124,w141,w2,w19,w109,w218],[w137,w1,w19,w54,w109,w218,w257],[w141,w137,w1,w235,w54,w109,w218],[w138,w1,w19,w54,w109,w218,w257],[w141,w1,w103,w54,w126,w218],[w124,w141,w19,w103,w54,w109,w218],[w124,w141,w19,w54,w109,w218],[w141,w1,w103,w128,w54,w109,w218],[w0,w2,w19,w233,w109,w218],[w0,w1,w54,w243,w109,w218],[w0,w70,w231,w54,w109,w218],[w0,w70,w258,w54,w109,w218],[w159,w0,w70,w103,w54,w218],[w99,w137,w70,w54,w109,w218],[w137,w70,w54,w109,w218,w220],[w248,w137,w70,w54,w109,w218],[w125,w0,w137,w70,w54,w109,w218],[w125,w0,w137,w54,w109,w218],[w121,w0,w137,w70,w54,w109,w218],[w0,w137,w70,w103,w54,w109,w218],[w0,w1,w54,w109,w259],[w232,w99,w1,w54,w218],[w232,w0,w1,w103,w54,w218],[w124,w0,w70,w103,w54,w109,w218],[w124,w0,w70,w54,w109,w218],[w216,w0,w1,w103,w54,w109,w218],[w216,w0,w1,w54,w109,w218],[w0,w260,w70,w54,w109,w218],[w0,w1,w261,w54,w109,w218],[w0,w137,w262,w54,w109,w218],[w0,w1,w262,w103,w54,w218],[w149,w1,w19,w103,w54,w218,w220],[w248,w149,w1,w19,w103,w54,w218],[w0,w149,w1,w103,w128,w54,w218],[w0,w149,w1,w103,w54,w218,w219],[w0,w19,w54,w233,w109,w218],[w0,w1,w231,w263,w54,w109,w218],[w0,w1,w264,w103,w54,w218],[w0,w1,w2,w19,w103,w217,w218],[w0,w1,w19,w103,w217,w54,w218],[w159,w0,w1,w103,w128,w54,w218],[w0,w137,w265,w54,w109,w218],[w0,w137,w19,w54,w233,w109,w218],[w133,w0,w137,w235,w54,w109,w218],[w124,w0,w2,w103,w54,w126,w218],[w124,w86,w0,w103,w54,w109,w218],[w124,w99,w2,w19,w54,w109,w218],[w124,w2,w19,w54,w109,w218,w220],[w248,w124,w2,w19,w54,w109,w218],[w124,w0,w2,w54,w109,w218,w219],[w238,w124,w0,w2,w19,w109,w218],[w124,w0,w2,w19,w109,w218,w221],[w124,w99,w2,w19,w109,w218],[w137,w1,w19,w54,w109,w218,w212],[w137,w1,w19,w54,w109,w212],[w121,w1,w19,w54,w109,w218,w220],[w137,w1,w54,w109,w220,w219],[w238,w137,w1,w19,w54,w109,w220],[w238,w137,w1,w19,w109,w220],[w137,w1,w19,w54,w215,w109,w218],[w137,w1,w19,w54,w266,w109,w218],[w248,w121,w1,w19,w54,w109,w218],[w121,w0,w1,w235,w54,w109,w218],[w121,w0,w1,w54,w109,w218,w219],[w121,w0,w1,w19,w103,w54,w218],[w242,w0,w137,w1,w54,w109,w218],[w242,w0,w1,w54,w109,w218],[w143,w0,w137,w54,w109,w218],[w0,w137,w1,w103,w54,w126,w218],[w1,w19,w54,w122,w109,w218,w220],[w248,w1,w19,w54,w122,w109,w218],[w124,w0,w19,w54,w122,w109,w218],[w0,w1,w54,w122,w243,w109,w218],[w0,w1,w54,w122,w126,w218],[w0,w1,w54,w122,w109,w218,w219],[w138,w1,w19,w54,w109,w218,w212],[w138,w1,w19,w54,w109,w212],[w138,w1,w54,w109,w220,w219]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 91) (nx := stop_x_5) (decHints stop_P 720 [0x630f7c7c4b4bacac,0xcfcbcb6c6c114b4b,0x9b7c5bddcb0e6cb6,0xb10eac9b9b7cf64b,0xf1110f40f0e66b6,0x66c40f670f4b0e1d,0xf666c6dcfc6fc6fc,0xb119b70f66dc6610,0xec0db7db00dbdb64,0x2b2b67007fbec8d6,0xe04b6b11abfb1b1b,0x116b6b1e13e052f0,0xe100113b63b66b6b,0x81f66b6b1180f162,0xf7c4b60e4b6b6b11,0xb110e4bf0f4b4be0,0xc6b6b4b4bbb0d4b4,0xcbb7c7cbb4b4bbb7,0xb0dbb4b8c0e4b7c8,0x30ff0f0e06b6b0e4,0x101bb3b3b6000d0d,0x3eab3e15eab90f01,0x1e11eab1e1bb6bb6,0x8e4bbe14b3e11eab,0xe11e6b9e4ba0f6b,0xf0606b6b4b4b11fb,0x1f1d6106b6b11001,0x3b8c8c66001163b0,0xd81f1d6108c0e63b,0x66abab00111b61b1,0x3b8c8c2e690f8c8c,0xb7dbd883b3b1e0fb,0x83babfb002b2b1b1,0x3b11003b3b8c8c66,0x27ffb0e3b68c8c3b,0x74c8c7c11f3c8c11,0xbb64b7c6b011f1fb,0xbbb0bb06021f704b,0xfb3b66b6b001b00b,0x67fbfb3b80f3b0e1,0xb110e0fb4bbb64b1,0xfb31ffb031fbbf,0xdc58f6c53fa1f61d,0x1f58f02fdbf1f62f,0x4ecb4d02f3bdb6cf,0x6b9b966cbcb72fdc,0x7c7c4b7c7c6babab,0x9b4b0e9b0f9b4c4c,0x41f6b6b41f4b4b9b,0xf4b4b06fabab82f,0x4b41f4b4c4c0e4be,0xb7c4b8cec4b4b91f,0x84f0bab9b7d7c7c4,0xb6b0d4b4b3c3cb1f,0x7c3d7c5b5b7c84f6,0x3c3c4b3d3dbb0e0b,0xbb4b4bbb7cbb0d4b,0xbbb7c7c94fbbecbb,0xd3c7c3d0bec3cab0,0xb4b3c0b4b0b4b0b8,0xc3c3cec8dbbbb3c4,0xd1ebb7c7cbb0e0b7,0x7c16fbb8cbb7cbb0,0xf8c6babb1f6b5bbd,0xc9b94b16f94ffd0a,0xb884f3d86019b7d8,0xc66abab1b1b2e012,0xbbb64bfb0663f8c8,0x3f1bbbb6b6b11004,0xbabc1f8c9b8ddc6,0xf6a2f8c9becfc92f,0x8c8c0efb1ba2f712,0xffb27f1112f6fbfb,0xcec3dfbab0b6dcc1,0xc7c4c4b7c6b4cab4,0xc6b0e4cec4b4c4b4,0xb4ba4f4cab4c41f4,0xc4bfc4b4c4b4c4c4,0xb3c7c4c4b7c4b8c4,0x5b3cc1f3c6b0e3cb,0x3c3cabab3c0b7c5b,0xdcbb3c4b3c3c0b0b,0xb0e3c22fbb4b4bbb,0xbb7c7c73fb]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w238,w138,w1,w19,w109,w220],[w138,w1,w19,w54,w215,w109,w218],[w138,w1,w19,w54,w266,w109,w218],[w138,w245,w0,w54,w109,w218],[w246,w1,w103,w54,w126,w218],[w246,w1,w128,w54,w109,w218],[w99,w1,w103,w54,w126,w218],[w124,w0,w103,w54,w109,w126,w218],[w124,w0,w54,w109,w126,w218],[w127,w0,w1,w103,w54,w109,w218],[w155,w1,w103,w54,w126,w218],[w1,w103,w54,w126,w218,w220],[w248,w1,w103,w54,w126,w218],[w0,w267,w1,w103,w54,w126,w218],[w0,w103,w54,w123,w126,w218],[w124,w0,w1,w103,w54,w126,w218],[w124,w0,w103,w54,w126,w218],[w127,w0,w1,w103,w54,w126,w218],[w127,w0,w1,w103,w54,w218],[w0,w1,w103,w54,w126,w218,w221],[w252,w0,w1,w103,w54,w126,w218],[w238,w0,w1,w103,w54,w126,w218],[w1,w19,w103,w54,w109,w212],[w124,w99,w19,w103,w54,w109,w218],[w124,w99,w19,w54,w109,w218],[w19,w103,w54,w123,w109,w218,w220],[w124,w19,w103,w54,w109,w218,w220],[w124,w19,w54,w109,w218,w220],[w1,w103,w54,w109,w220,w219],[w1,w19,w103,w54,w109,w220,w221],[w238,w1,w19,w103,w54,w109,w220],[w1,w19,w103,w54,w215,w218],[w248,w19,w103,w54,w123,w109,w218],[w248,w124,w19,w103,w54,w109,w218],[w248,w124,w19,w54,w109,w218],[w0,w267,w1,w128,w54,w109,w218],[w0,w103,w128,w54,w123,w109,w218],[w0,w128,w54,w123,w109,w218],[w0,w103,w54,w123,w109,w218,w219],[w124,w0,w1,w128,w54,w109,w218],[w124,w0,w268,w103,w54,w109,w218],[w124,w0,w19,w54,w250,w109,w218],[w124,w251,w0,w19,w54,w109,w218],[w124,w0,w103,w128,w54,w109,w218],[w124,w0,w128,w54,w109,w218],[w124,w0,w103,w54,w109,w218,w219],[w124,w0,w19,w54,w109,w218,w221],[w252,w124,w0,w19,w54,w109,w218],[w124,w0,w269,w19,w54,w109,w218],[w124,w0,w268,w54,w109,w218],[w124,w63,w0,w19,w54,w109,w218],[w124,w0,w19,w54,w109,w218,w220],[w124,w0,w54,w109,w218,w219],[w238,w124,w0,w19,w54,w109,w218],[w252,w0,w1,w103,w54,w109,w219],[w238,w0,w1,w103,w54,w109,w219],[w0,w253,w19,w103,w54,w109,w218]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 91) (nx := stop_x_5) (decHints stop_P 562 [0xbb3cec0e3c4b0e3c,0x8cdc0ebb7c3cbb3c,0xb92f6b8cf7cb2fbb,0x4cb2f73f32fdc6ba,0xab6fb004bfb0fbec,0xbb4b64b06fb0e0fb,0xac6bbbbfb4b4b22f,0xb1c4f11b4f66b6b1,0xbfbdddd996dfb9b9,0xb5b11abfb9b9b114,0xb6b83f6bac10eac5,0xfd4f01c2f11d4f66,0x6626f612f66e4f40,0xd61dfc8c6610f6fc,0xfc2f11b8c68c1e61,0xc1acacfb11e4f6d0,0x11d2f66b6b37f6ba,0xf0e6b8ce2f8c147f,0x6b93f6b6bf2f6b36,0x3f8c6bac6b6bac2e,0x68f61d6bb3f6b6ba,0x646f61d668c8c1e6,0x2fb4fd2fd3fc3f1e,0xf03ff3fe3f66a3fe,0xf0e1f3f6c4f47ff4,0xf2f11e3f46fb3f36,0xff4f13f6b56f603f,0x4b41f4b41f6b8c93,0x6b41f4b05f42f41f,0x6b99b6b9b923f99b,0x4f6b6b83f6b6b7d,0xfabab57f4c4c0e6b,0xb6b15f4c6b6b4c67,0xfc66cd4f614f42f4,0xcfc05fdcfc60efc6,0xf8c4b8d6dc666c6f,0x76f4b66fbb7cdc24,0x35fdc33f25fe2f8c,0xc8c58fdcdc0ddc0d,0xc45f0edc34fdcdc8,0xf4b0dfcfcdcdcfcf,0x1f4b34f25f0dbb24,0x20f3c3c0e6b8c6b1,0xe0b50f3d20f5b5b,0x6b3c6b6b3c3d3d6b,0x7c1e6b44f20f6b7d,0xf0b50ff2fabdd33f,0xb45fbb3cab0b7d86,0xc6b8c55f3c93f3d0,0xb41f7c35f0af66f7,0xbd6b5b6b5bf9f5b6,0x5b1e6b44f0e6b96f,0x4fa6f6babab86f5b,0xc4bec6b15f55f6b5,0xefca3ffc65f4bfc8,0xfcfc58ffcfc0ddc0,0xc7761d60601dfcdc,0x68d8d1e077ec8d6e,0xbb8d7cbbdc24f776,0xc3f01f1d63b76610,0xd61d667d3f6a1f4b,0x1e665f76f70f14f1,0x5fdc25f06677f75f,0x675f03f33f8c75f8,0xb63b85ff4f6a1fbb,0xb3b0d0d6c6c773b3,0xdc0db6ffc0d6c663,0xdc34fdcb6f0edc6c,0x2e6dcdc6cdc95f0e,0xc13c6b0b95f45f6c,0xbb3c0bab6bab85f7,0xabdd3b03c3d0b95f,0x56f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 137 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w141,w1,w2,w170,w19,w218],[w270,w141,w1,w2,w19,w218],[w138,w141,w1,w2,w19,w109,w218],[w8,w141,w1,w19,w54,w109,w218],[w141,w1,w70,w54,w109,w218],[w141,w1,w2,w19,w109,w271],[w141,w137,w1,w2,w19,w54,w109,w218],[w141,w137,w1,w2,w19,w109,w218],[w207,w141,w1,w19,w54,w109,w218],[w141,w1,w2,w19,w103,w54,w109,w218],[w141,w1,w2,w19,w103,w109,w218],[w152,w141,w1,w2,w19,w109,w218],[w141,w137,w1,w19,w54,w109,w218],[w138,w141,w1,w19,w54,w109,w218],[w141,w1,w54,w109,w126,w218],[w141,w1,w19,w103,w54,w109,w218],[w152,w141,w1,w19,w54,w109,w218],[w272,w141,w1,w2,w19,w109],[w59,w0,w1,w54,w109,w218],[w0,w1,w2,w19,w273,w218],[w274,w0,w1,w2,w19,w218],[w275,w0,w1,w2,w19,w109],[w276,w0,w1,w2,w109,w218],[w277,w0,w1,w2,w19,w109],[w0,w1,w278,w54,w109,w218],[w0,w1,w2,w19,w122,w109,w218],[w138,w0,w2,w19,w109,w131,w218],[w0,w1,w2,w19,w109,w279],[w0,w1,w280,w19,w54,w109,w218],[w0,w1,w2,w19,w243,w109,w218],[w8,w0,w19,w54,w109,w131,w218],[w159,w8,w0,w19,w54,w109,w218],[w0,w70,w54,w109,w131,w218],[w159,w0,w70,w54,w109,w218],[w0,w137,w2,w70,w54,w109,w218],[w0,w137,w1,w70,w54,w109,w218],[w0,w137,w70,w54,w109,w218],[w138,w0,w1,w70,w54,w109,w218],[w79,w0,w70,w54,w109,w218],[w0,w1,w235,w70,w54,w109,w218],[w0,w1,w54,w109,w281,w218],[w232,w0,w1,w54,w109,w218],[w0,w1,w70,w103,w54,w109,w218],[w152,w0,w1,w70,w54,w109,w218],[w0,w1,w2,w19,w109,w259],[w0,w1,w2,w19,w109,w282],[w0,w1,w262,w54,w109,w218],[w283,w0,w1,w2,w19,w218],[w283,w0,w2,w19,w109,w218],[w0,w149,w1,w2,w19,w103,w218],[w0,w267,w1,w19,w54,w109,w218],[w0,w137,w149,w19,w54,w109,w218],[w0,w149,w1,w19,w103,w54,w218],[w0,w1,w2,w19,w231,w54,w109,w218],[w0,w1,w2,w19,w231,w109,w218],[w138,w0,w19,w54,w109,w131,w218],[w0,w1,w19,w231,w54,w109,w218],[w86,w284,w0,w1,w109,w218],[w285,w1,w2,w19,w109,w271],[w0,w1,w2,w264,w54,w109,w218],[w0,w1,w264,w54,w109,w218],[w1,w2,w19,w109,w271,w286],[w0,w1,w2,w19,w54,w109,w271],[w0,w1,w19,w54,w109,w271],[w86,w0,w1,w19,w109,w271],[w0,w1,w2,w19,w258,w109,w218],[w159,w0,w1,w2,w19,w103,w218],[w0,w1,w19,w258,w54,w109,w218],[w159,w138,w0,w19,w54,w109,w218],[w159,w0,w1,w19,w103,w54,w218],[w0,w1,w2,w265,w54,w109,w218],[w0,w1,w265,w54,w109,w218],[w0,w287,w1,w2,w19,w54,w109,w218],[w0,w287,w1,w2,w19,w109,w218],[w133,w0,w137,w2,w19,w54,w109,w218],[w133,w0,w137,w2,w19,w109,w218],[w0,w287,w1,w19,w54,w109,w218],[w133,w0,w137,w19,w54,w109,w218],[w121,w0,w1,w2,w19,w54,w109,w218],[w0,w137,w1,w2,w19,w103,w109,w218]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 2958 [0xbad8ad8b1c8b1c8b,0xcb0c1c1c0c8b8b8c,0xcccbcccccb4bcbad,0xe88b1c8b88b1c8ad,0xc8b1c8b1c8b1c8b0,0xc84b686688b88b81,0xad4bcc4b5e8bad8c,0x88b1c1c8bde41c44,0xea1e11e83ea1e11e,0xfeb2d2deb5ea3e11,0xb44cbecec4b4b678,0xc4c78f6bc5c5cbcc,0x6ecec4b4b88f88f4,0xcac5b688f6c88f1e,0xbec66c6ec9b995ba,0x169b9b8b64b1c0e9,0x67d7d66babab6b61,0xc60fecec6bf6bf99,0x5b1e6d88998861c1,0xe5b9cf5b5b0e9bde,0x664b64b30f60e9b0,0xb964babab6b4b1e1,0xeab6b4b1e1694b64,0xb6babab6b61164b1,0x3ea45c49e9c1ab16,0x43e11ea1e41e11e8,0xb91e41ea1e41ea1e,0x66c60f61c9b999b9,0x51f2deb2deb6c78f,0xb69678f98f98f51f,0xbec0e96c9b94b0e9,0xbbc5c5cbccb44cb9,0xf1e6ec66ec4b6c64,0x84b861e9698f6c98,0xb41140e9b118189b,0xd2d1ac8ab86b9949,0x16d1199166b6b992,0x99b9840f6441460f,0xcbcb1489b960f19b,0xb1cb0ceb0ceb1cb8,0xfcb68bcb1ccbcb6,0x199b19b90e1cb1c1,0x811914989480e19b,0xcebbc5c5cbc1cb11,0x181161c1ccbeb0c0,0xcb8cbbc5c5cbc1cb,0xbac5b3e1cb6b1cb1,0xffdd0f4b4b6fdac5,0x9b9b60e970f9b660,0x6babab6b61164b4b,0x64b60f64b6630f66,0x61f61f661f666c0e,0xc66c660f5bacac5b,0xbabab6b61164b4b6,0x52f4c4c632f32f66,0xc1e64b4b60f6632f,0xe5b61f60f661f666,0x60e5b6b5b5b4e9b5,0x6babab6b66e1611e,0xab6b191192e180f1,0xac1ab5e10e9b6bab,0x6b6b10eac95b95b1,0x4be0f81f0e64b616,0x199b19b9f0f99b16,0x60f0e16b1180f118,0xb60f0e16babab6b1,0x1181864b4b65b995,0xc1ac6babab6b160f,0x1181166b6b14caca,0xe400fea1e160f16b,0x41e11e845c49e9c1,0x2b02b3e05e43e11e,0x2e011e02b0e22b20,0x4c4b4b4c1e22e0ab,0x23c4b4cbb4b4c64b,0xbb3c5e22e061e03e,0xe1c1e01e21e53cbb,0x22e58b9e53e7b8b2,0x3e41e7b5e06e201e,0xb1e01e21e59e41e5,0x1e02e201e29e53e7,0xe7b1e01e21e53e7b,0x9c2e5c1e01e21e51,0x1e55e02e201e2be5,0xe21e51e01e41e202,0xe21e49e53e7b3e41,0xe01e21e53e7b1e41,0x3e41e01e21e51e41,0xe70075e4201e29e5,0x6cec4cecec4c1e22,0x1b073cec4c8dec4c,0x706c77073e21b07,0xe711e72b0e22b207,0xc3c6c63c5e27ab2,0x33dbdbcbcbeb0ceb,0x2b22b6233cb2e3cb,0xc33cbfb71b71b0e2,0x3cb303032c5c5c2,0xdb00dbdb0064b90f,0xe41e5c1e23e30db7,0x21e4211e2de33ea3,0xb95b91e41ea1e41e,0xb72b702bec8d6ec5,0xffb71b80e7227702,0x7ab0b3e21b1b77a0,0xb0c4d4d68d88270b,0x5377ec8d6eceb0ce,0xb22b77a0ffb76753,0x1b1b36fbcbcb7722,0x5007072c5c5c2c3,0x704bbb0088077850,0x8cccc0c0f0bb0e08,0x788003b5e80e2b80,0xe877873b0573b6c6,0xb83b6bd88777dbd0,0x3e11e4b1e0bd8cc3,0x8e00e4b6b4b4b3e0,0x1f01e12e01b001b,0x1e01e10101e6b1e0,0x3e10e011f2e165e1,0xe1ac3b3b4b4b004b,0xb066b6b4b6b6b4b3,0x21f106b06b010103,0x6b1e13b6b3b6b1e1,0x7ec8d6cec73b3b71,0x7007110073b003b,0xc333b73b73b73b70,0xb003b5b9b5b9b3b6,0x1f03b03b4bbb64b3,0x3d3bab3d6113b00d,0x3b03b03b0e03b1e0,0xb3bbb061e03b03b0,0xb4b004b3b4bfd3bb,0xd4b631f4bfd3b3b4,0x53f4be1f7c4b30ff,0x3b0e0d1ff1f62fbb,0xbb3b7c3b02f13b16,0xbb0bb060603b0fb,0x3b7c3bbb3b63b72f,0xb9b5b5b9bbb7c6bb,0x6113b002b03bed03,0x4bbb64b3d3bab3d,0xb061e03b3b2e03b0,0x1b0e01b2e0bb3bb,0xb3b3b4b8e0100ed0,0xe00e4bbb4b4b63e4,0xb3bbb3bbb3b63b6b,0x4b9095b9b5b9b1eb,0x1b0edfb04bbb64b,0x60e03b62e0fb001b,0xb0e03dabfb3dfb11,0xbdd00b08062b2b03,0x4bfbfb4b1e0bbfb0,0xe4b6b4b4b3e03e1,0x6b02b002b01e1ce0,0xb1e01e1010fb6bfb,0xcd3e11b01b04e10a,0x4b1e182fab0e10e0,0x14b1ac4bac4b4b00,0x6b4b6b6b4b2e106f,0xb06b00100106066b,0x1e11e6b1e191f106,0xc8c665b9b5b9b16b,0xb1f84f3b0603b118,0x621f13b13b672f0,0x6168cd016f94f606,0xb3d3b3b118c691f1,0xb5b9b3b113b3daba,0x3f3b3b0e03b3b9b5,0x11c1ffb3b0e083b6,0xc8c663d3bab3d63b,0xfb1183b113b3b118,0x5c7b7b5c13b13b8c,0xb17b87b83ea3e46e,0x8117ba7ba1e47b17,0x1e41ea1e41e182f1,0x3e45e5c1e31e41ea,0x41ea1e43e1de33ea,0x4b3b003b1e41ea1e,0x4ba8f3b3b4b6fbfb,0xb8c4b8c8c4b66116,0x92f3b1b011b03b6,0x3b03b00e103b603b,0xb162bfb3b3b2bfb0,0xfbab6abfb6b01b01,0xb8c3b6b3b611a2f6,0xe71e31e1c16b16b3,0xe01e71e31e7b1e01,0x1e7b3e09e33e7b1,0x1078871c8b8b1c1e,0x78877baa7b335501,0x107b1ea7b3e40110,0x1e47baa7b1e40171,0xcb11cb4d1e47b0a0,0x2525cbcbfbcbcb22,0x8cb1cb63b5cbcb55,0xd0d665b95b9cbcc,0x3b0e2b3b1b1d3b3b,0xb3bab0b60e3b1b1b,0xd0e60d663b63b3b0,0x3b003b3b212120d0,0x20e3b92ffb3b3b11,0xe3b60d663b6003b2,0x3b11a4f12f0d60d0,0x3b00e203b3ba2ffb,0xf3b3b03b600e3b22,0x7c7c11673f3b6622,0xb1b2b7c0f007c0f0,0xb0ceb0c571b2b1b2,0x70e07004b6b11e,0x71e0105c0f35053,0xb711b02b1b01b2b7,0x12b01b2b72b1b76,0x72c5c5c2c233206b,0x64bb2f0c0f660070,0xf0bb0e06704bbb00,0x5b95b903bbbbb0c0,0xe020001f004b6b11,0x100c0f0e0c0f20,0x2b1b01b2bb4f2b1b,0xb21120e06b01770,0x22e06b6b110babab,0xe102fe06e72e01e7,0xe15e00e4b6b4b4b3,0xe33ea3e45e9c1e31,0x1ea1e41ea1e43e1d,0x86b6b1183b3b81e4,0x2b112b331b1b03b0,0x33b83b81e10012b1,0x143b1fb702b32b2b,0x3b3b4b1e13b003b4,0xb6b4b6b6b4b3e1ac,0x103b03b1b011b016,0xb0e12b103b03b010,0x1c4f1e1ab2e10e02,0xedb1e13b6b3b6b1e,0xab3e5cbcaabc3ea5,0xc3ea1e5ca5c5ea3e,0x3b85cbea1e5c0ea5,0xbab119c5c9c5c83b,0x7b37b313b83b3b8a,0x813b83b84e181811,0xba5c5ca14411ab11,0x3b3bab1e13babab3,0xb0e16113eab3e1ab,0x11ab3bab3b1e11e3,0xbab3bab4e1ab5e18,0xb1e82e1815e81e13,0xeab5e13eab7e11ea,0x6b11eb0ceb0c9e11,0x3b33b531183b886b,0xb12b1b11b2b1e153,0x552112b1b2b1b111,0x22cb0e12c5c5c2c2,0x11886b6b1183f0e1,0x9cccc181e153b565,0x1f13b6b6b115b95b,0xe3b21d0e3b23b111,0xb82b1b2b1b11b111,0xb20020e16b11812,0x3b1d3b3b110bab3b,0xe3b006c60e3b007e,0x6dc663b6fcdc0e60,0x113b0e1dc6dc0e3b,0xb6b1122d4f0e1c4f,0xb03b0601121f13b6,0x6b0e16b811c2f3b3,0xb64b4d4d75d5d76b,0x2b10055fb3e04bb,0xd75d7170e02b02b0,0x1b1b2b52b2b55d75,0x4b5e0ccfbcbcb0fb,0xb4b64b110e4bfbfb,0x5e0e4f4e00e4bbb4,0x1b002b0e02b3e01,0xbfb1160e0ab0e01b,0xb2b16b16bfbbbfb6,0xceb0c752b1b2b1b1,0x5534bbb64b74beb0,0xb2b1b2b00e1b02b3,0x2c5c5c2c34431b2,0xb22c0f0bb7bb675e,0x33002290f307522f,0xdb00341e3dbdb64b,0xb60e4b5b95b90db7,0xb72b1b1b020024bb,0xab0b6223b001b2b2,0xb660bb0674e00bab,0xe4f00b2f26f0bbb,0x37f4bbb64b3b0220,0xbbbb0bb0670110e0,0xb6c02451b82b222b,0xb306ccb15303826c,0x6c726c3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w121,w0,w1,w2,w19,w109,w218],[w184,w0,w1,w54,w109,w218],[w272,w0,w1,w19,w54,w109],[w0,w288,w1,w19,w54,w109,w218],[w0,w1,w289,w54,w109,w218],[w0,w1,w2,w103,w54,w126,w218],[w0,w2,w19,w103,w54,w123,w109,w218],[w0,w2,w19,w54,w123,w109,w218],[w124,w0,w2,w19,w103,w54,w109,w218],[w124,w0,w2,w19,w54,w109,w218],[w0,w2,w19,w103,w123,w109,w218],[w0,w2,w19,w123,w109,w218],[w124,w0,w1,w2,w19,w103,w109,w218],[w124,w0,w2,w19,w103,w109,w218],[w124,w0,w2,w19,w109,w218],[w0,w290,w2,w19,w109,w218],[w291,w0,w2,w19,w109,w218],[w292,w0,w1,w2,w19,w109],[w99,w137,w1,w19,w54,w109,w218],[w137,w1,w19,w54,w109,w218,w220],[w248,w137,w1,w19,w54,w109,w218],[w0,w137,w1,w235,w54,w109,w218],[w121,w0,w137,w1,w19,w54,w109,w218],[w121,w0,w1,w19,w54,w109,w218],[w0,w137,w1,w54,w109,w126,w218],[w0,w137,w1,w54,w109,w218,w219],[w0,w137,w1,w19,w103,w54,w109,w218],[w0,w137,w1,w19,w109,w218,w293],[w238,w0,w137,w1,w19,w54,w109,w218],[w238,w0,w137,w1,w19,w109,w218],[w294,w0,w137,w1,w19,w54,w109,w218],[w0,w1,w19,w54,w273,w218],[w274,w0,w1,w19,w54,w218],[w275,w0,w1,w19,w54,w109],[w0,w1,w19,w54,w122,w109,w218],[w138,w99,w1,w19,w54,w109,w218],[w138,w1,w19,w54,w109,w218,w220],[w248,w138,w1,w19,w54,w109,w218],[w138,w0,w1,w54,w109,w126,w218],[w138,w0,w1,w54,w109,w218,w219],[w238,w138,w0,w1,w19,w109,w218],[w294,w138,w0,w1,w19,w54,w109,w218],[w246,w1,w54,w109,w126,w218],[w143,w0,w1,w54,w109,w218],[w0,w1,w103,w54,w109,w126,w218],[w0,w1,w103,w54,w126,w218],[w295,w0,w1,w54,w126,w218],[w152,w0,w1,w54,w109,w126,w218],[w0,w1,w128,w54,w109,w126,w218],[w99,w1,w19,w103,w54,w109,w218],[w1,w19,w103,w54,w109,w218,w220],[w248,w1,w19,w103,w54,w109,w218],[w0,w267,w1,w19,w103,w54,w109,w218],[w0,w19,w103,w54,w123,w109,w218],[w0,w19,w54,w123,w109,w218],[w124,w0,w1,w19,w103,w54,w109,w218],[w124,w0,w1,w19,w54,w109,w218],[w124,w0,w19,w103,w54,w109,w218],[w124,w0,w19,w54,w109,w218],[w296,w0,w1,w19,w103,w54,w109,w218],[w0,w1,w103,w128,w54,w109,w218],[w0,w1,w103,w54,w109,w218,w219],[w0,w1,w19,w103,w54,w109,w218,w221],[w252,w0,w1,w19,w103,w54,w109,w218],[w238,w0,w1,w19,w103,w54,w109,w218],[w0,w290,w19,w54,w109,w218],[w291,w0,w19,w54,w109,w218],[w292,w0,w1,w19,w54,w109],[w0,w260,w1,w19,w54,w109,w218],[w272,w183,w1,w2,w19,w109],[w297,w272,w1,w2,w19,w109],[w0,w1,w2,w19,w261,w109,w218]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 2673 [0xb222b1e30cebeb0c,0xc5c5c2c331b881b2,0x3e16633dbdbcbcb2,0x2b112b0e22b21010,0x3b4c63b1ab2e12b1,0x6b4c6b6b4c3e11e2,0x3c3b6b3b1e11e23c,0xabab3cab4c1e17e2,0x1ab1e13bab3c3b4c,0x13b4cab3b1e0b1e2,0x11e20e165e11e21e,0x95b91e23e10e0b1e,0xffb81b227dbd885b,0xb002b1e21b1b88c1,0x73b6c5d70b8ab0b2,0x63b226bd88278822,0x8811881e21e83b4c,0x80883c7d4cbd7d4c,0x3c3b63b81181e208,0x81b11b182b0e22b2,0xd5d818187e28ab2e,0xd5d87dbd884d4d85,0xe15d8fb6cd2f6c85,0x27f115d85d881181,0xf607076cbdfb0e8,0xb4b7cb63b8b6c07c,0xb64b004d1c4d1c74,0x767674e0707004bb,0x500bb060070bb7bb,0xcccc7bcb8b8bcb05,0xe3b63b1da1f0e07b,0x3bcb3b6d2f6ca1f0,0x1f3b3bfc3b33b33e,0xf40fe2f4dcb3bcba,0xba1f1d3b63bf2f36,0x1f3bdc3b63b1d0e3,0x1d93f6c6c3b6c3ba,0xdba3f3bdbcb63bcb,0xcbcb4dcbcb1ccb1c,0x60cb70cb0766cb4d,0xcb67cb07cb700ecb,0x7bcbcc7bcbcb361e,0x2e1c3e51e01e76cb,0xb1e71e53e03e7b8b,0x1e7b7e55e01e51e7,0x66c3b3bcbcb63125,0xdcb4d3ecb3bcb5cb,0xcbcb61dcb3bcb1d1,0xcb6a1fcb1d1ecb3b,0xbcbb3fdb2ecb1dcb,0xcb4dcb3bcb02fe3d,0xf0ecb68fcb4dcb4d,0xb1d6c1d3b63edb10,0x66cb1edbcb63bcb3,0x41e11e21e35edbcb,0x1e4211e2de33ea3e,0x2fe51e41ea1e41e2,0xe23e7b3e41e01e20,0x41e01e41e21e4201,0x5c1e41ea1e27ea1e,0x11e23e41e5c1e21e,0x4b95e4211e21e41e,0x4bc3f46f4b63e4b9,0x4b0e9b0f9b4c4c4b,0xab6b61164b4b9b9b,0xc0e4b31f4b4b6bab,0xc4b6ec4b4b64b4c4,0xb0d9b3c3c7c7c4b7,0xb0d4b4b9b9bbb0e0,0xbb0eab0d0bd3f6b6,0xbbbbfd5b5bfd0b0b,0xd4b3c3c4bbbbbe1f,0xc8dbbbbfd4b4bbb0,0xbf3f1ebbe3f0ebb8,0x4bfdf4fbb41f03fb,0xb4b56f4b4b94b94b,0xb4b0e0b0d9b4c4cb,0x13f6b6b0d4b4b9b9,0xb53f4b4b0babab0b,0xc4b4b0d4b4c4c0e4,0x6d9bbbb4bbb4b8ce,0xb3b0d0d70fb0f3b9,0xb42f883b0e01b003,0x3bedfb00b3bdd0,0x7c660037f3b03b3b,0x642f06c0217c3b7c,0x295b5b93b02f3b3b,0x1b1b6fb886c1b200,0xbabab0b3b3b0220,0xc63b3b6613fd3f66,0xb5b9b604f605f666,0xfbfb8c8c1e65b9,0x67f657f0e10e6116,0xe60fbfb03dabab3d,0xc7b0f614f15f6000,0x5b9b5b9b7c6008c8,0xbbbbe3fbb7c61f7c,0xb0b05f110d003c3c,0xdbb0e0b7c3d0baba,0xb00bb0d03c3c03d3,0xbb7bbbb7cbb7cbbb,0x103b1cd00bb67cbb,0xb0f3b3b072f04f10,0x2bbbb61f7c14f6c0,0x23b0b0b3b0e0b3b2,0xbb8c02bb0e3bfb3b,0x3b00b00b3b2bb21e,0x27c0bab3d0bf3f70,0x3c0b00b00b227c8d,0xf7c2278dbbbb3c00,0xc22bbbb03fbb7c61,0xb0bbb7c0bbb0e0b7,0xebb8c3b3bbb0d1eb,0xb3bfd4b7c0ebb7c0,0xbab3d0b08c3bab6,0x4c1e25e07c7c0d7c,0xcbb4b4c64b4c4b4b,0x61e03e23e03c4b4,0xe0bb2e06002022e,0xe03e13cbbbb3c5e2,0xc1e25e01e11e2015,0xe23e03c4b4c6b4b4,0xe20e06b002021e01,0x5e04cabab3cab4c1,0xe03cab3cab1e20ab,0xabab4cab4b4c1e25,0x2021e01e2023e0,0xf665b95b91e20e06,0xf3b603b226666f24,0xb1b2663b63b01d76,0x6fb71b61ba0f25ff,0xb0b5e2635ffb633f,0xc4b4c94c4c90baba,0xab4c6110e4cec4b4,0x5f34f4c64e4c6b4c,0xc4b4c4c4b4b4c4c4,0xc4b7c4b64c4b64b4,0xe3c8dbb3cbb3c7c4,0xab3c3c0b24f3c6b0,0x2f5b5b3c0b0b3c3c,0xcbb3c4b3c3cbbbb3,0xcbbbb8c3cbb3c4bd,0x3c41f86f3e3c44f3,0x4c94c94c4c32f55f,0xb4c4b4c3c4c96f4c,0xb66f4c6b0e4cec4,0x4b4c4c4b4b0b4c3c,0x3c4b8c4c4bfc4b4c,0xfb9b5b5b9b3c4c3c,0x33f6fb0e1fbfb006,0xb3da0ffbfb1717fb,0xb8c8cfbfb663dfba,0xfb70efb0066fb00f,0x9b5b5b9b7cfb008c,0xc0b35f113c00bb3c,0xfb70e0b3c3cab3c3,0x7c61f7c0b0b3c3c7,0xcbb3c000e3c44f3c,0x7c1e3ca6ffb00fbd,0xbbfb7c3cfb73c3c,0xbb0e270e3c0023c0,0x7c61f7c0b20b2bb2,0xbdc0ebb3c3c86f3c,0xe3c7c3cfbbb8c3b3,0xb032f4c2ab6b27c0,0x7c7cdc0bab6c0fb3,0x5b6b5b5b3e9b8e5b,0xab6b66e16fbfb60e,0xe165f2e154f16bab,0x5e10e9bfbabfb6b1,0x1b01b00b0f9e01ab,0x4b113e4b4e0ab0e0,0x15f00e4bbb4b4b6,0x6b61161e06b0015e,0x5b9b16b16b6bbbbb,0xf1ac1175f1ac5b9b,0x77f0e6066b6b1180,0xf1fb11616116085f,0xe13dabab3d71f1b6,0xb116b16b2e1cdfb2,0xfac20fac20f66ac6,0x95fac20ffbfbac20,0xc87f20f6b54fac11,0xd8fc6f6c8f6bb8fa,0x61166fbfb14f6e8f,0x1af97f0e16b8c66b,0x1fb6b09ff8f6b71f,0xb16bfb19ffb6bfb1,0x11b0e11b100fae16,0x3e1acfbfbac1e61e,0xe6b1e16fbfb63e6b,0xb1e1fb6bfb6b3e11,0xfb11600fb9b5b5b9,0xdfbab3d2b1fb00f1,0xb1e1fb616b6b1e13,0x115b9b5b9b6b3e1f,0x66b6b65f16d91919,0xf1fb1171760fb0,0xdabfb3d1fb11b1b1,0xb11fb2b12b4e1fb3,0xc5b95b91ac0bdd10,0x66b6b29f6bac10ea,0x4ba7f39f64b64b61,0x199b19b923f99b16,0x14c0e16b1175f118,0x16b4c0e16babab6b,0xf0dbb49f4b0d6b8c,0xb41f6b12f4b59fb7,0x9b6b9b0b50f0b9b6,0xe6b87f6b6bbd6b0b,0x9f0b3c3c1e6b69f1,0x5b20f0b0b6b0eab7,0xf6b3c6b6b3c20f5b,0xe6b2af20f0e6ba5,0x6bac6b6bac9ac9ac,0xf0d4b89f4b0d6b8c,0xb9b6ba4f4ba9f99,0xd6b0b9b6b9b0b23f,0x4c4c3e6bb8f6b6b7,0x4c6b6b4c0babab0b,0xb9f3b604f601cd1d,0xe661f4b61f4bc8f6,0xc7fc9f6089f49f1,0x7f66c6f1e66c6706,0xcbb6c0f1d61d0e6d,0x1e066c0f0e6bb7c7,0x4b4b62e4b3e01e4b,0x2e065e07000e4bbb,0xb7e01ebb1e64e0bb,0x3b1d84f12016c1eb,0x5b9d8f6d9f3b3b66,0xb3b773b1b3b3b95b,0xb0b200212211b1b3,0xd0d663b663b0b3ba,0x1d63b3bb1f63b3b0,0xb663b63b63b62e3b,0x3b0661d3af60d663,0xf39fb5ffc4affc3b,0x7fe7f1d699fb7f81,0x8f77f1da1f1e1d6f,0x3b3b661d08f1d1de,0x3b663bdc28f18fdc,0x8bf1d3bfc3b7bf3b,0xb76f3b62e3b1d63b,0xbfc6fcfc6dc3b0d3,0xffc66a7ffc9bf3b3,0xca9ffc59fabffce0,0x1d685f66a1f1d1dd,0x3b1ddc1d65afdc66,0xc6dc3b6af3bdc3b6,0x3b0bb3bbb3b18c6d,0xf23f6d96d98c00b,0x7fc9f7b9f23f50ff,0x22f667f7fe7fd9fc,0xbfbfb0e11b11c2f,0xb100f1fb110bdddd,0xb9bfb11fb50f50ff,0x9f6b20f6b6b5b9b5,0xf0dbbd7f00d6b6b6,0x116b66b73f05af08,0xb7afab0b0b6b3c3c,0x6b0e0b50f3d0baba,0xb8af6b3c113c3d3d,0x8f7c79f1e16b6b86,0xab6b150ff8fabdd1,0xc3c6b0b1cdbbf60b,0xab7af09fabdd28f7,0x5f3c10b10bab816b,0x8af19f3d0b6afbba,0x21e13b4c63b20bab,0xc6b4c6b6b4c3e11e,0xb3b1e11e20e16113,0xe16b5e12123c3b6,0x29e01e27e01e17e2,0xc4b4c6b4b4c3e11e,0x20e06b2e01002023,0xcabab3cab4c1e15e,0x21ab1e13bab3c3b4,0x1e13b4cab3b1e11e,0x1e11e20e165e11e2,0x65b95b91e23e1212,0xc1ffb3b1b220d0d6,0xb6003b1e21b1b3b8,0x3b63ffb3b0b3bab0,0x2260d662663b223b,0x1e9c1e41ea1e27ea,0x1e11e23e41e9c1e2,0xca5ca5e4211e21e4,0xc0eabcaa5c7ea9e5,0xd3c3cdd4ea5c1eab,0xeab3cab1ea1eabd,0xb88eb0ceb0c5ea3c,0x1ffb81b31b0e3dbd,0x550e83322b22b88c,0x2c5c5c2c8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 152 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w141,w1,w2,w7,w19,w109,w218],[w8,w141,w1,w2,w19,w109,w218],[w141,w1,w2,w19,w70,w109,w218],[w147,w141,w1,w2,w19,w109,w218],[w141,w149,w1,w2,w19,w109,w218],[w141,w1,w2,w19,w109,w131,w218],[w159,w141,w1,w2,w19,w109,w218],[w133,w141,w1,w2,w19,w109,w218],[w141,w1,w2,w19,w54,w109,w218],[w141,w1,w19,w54,w109,w218],[w86,w141,w1,w19,w109,w218],[w141,w1,w2,w19,w109,w166,w218],[w207,w141,w1,w2,w19,w109,w218],[w141,w1,w2,w19,w109,w126,w218],[w160,w141,w1,w2,w19,w109,w218],[w8,w0,w1,w7,w19,w109,w218],[w0,w2,w7,w19,w109,w131,w218],[w159,w0,w2,w7,w19,w109,w218],[w0,w1,w7,w19,w54,w109,w218],[w0,w1,w2,w19,w76,w109,w218],[w59,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w170,w19,w109,w218],[w0,w1,w2,w19,w109,w298,w218],[w270,w0,w1,w2,w19,w109,w218],[w203,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w19,w278,w109,w218],[w138,w0,w1,w2,w19,w109,w218],[w299,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w19,w109,w300,w218],[w301,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w280,w19,w109,w218],[w8,w0,w2,w19,w109,w131,w218],[w159,w8,w0,w2,w19,w109,w218],[w8,w0,w1,w19,w54,w109,w218],[w160,w8,w0,w1,w2,w19,w109,w218],[w147,w0,w1,w2,w70,w109,w218],[w0,w2,w19,w70,w109,w131,w218],[w159,w0,w2,w19,w70,w109,w218],[w0,w1,w2,w70,w54,w109,w218],[w0,w1,w70,w54,w109,w218],[w57,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w19,w302,w109,w218],[w0,w1,w2,w19,w109,w281,w218],[w232,w0,w1,w2,w19,w109,w218],[w303,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w304,w19,w109,w218],[w305,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w19,w109,w306,w218],[w307,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w19,w308,w109,w218],[w147,w0,w2,w19,w109,w131,w218],[w159,w147,w0,w2,w19,w109,w218],[w147,w207,w0,w1,w2,w19,w109,w218],[w159,w0,w149,w2,w19,w109,w218],[w0,w1,w2,w309,w19,w109,w218],[w0,w1,w2,w19,w262,w109,w218],[w133,w0,w149,w1,w2,w19,w218],[w0,w149,w1,w2,w19,w131,w218],[w0,w149,w2,w19,w109,w131,w218],[w0,w149,w1,w2,w19,w54,w109,w218],[w0,w149,w1,w19,w54,w109,w218],[w86,w0,w149,w1,w19,w109,w218],[w310,w1,w2,w19,w109,w131,w218],[w159,w0,w1,w2,w19,w131,w218],[w133,w0,w2,w19,w109,w131,w218],[w0,w1,w2,w19,w54,w109,w131,w218],[w0,w1,w19,w54,w109,w131,w218],[w86,w0,w1,w19,w109,w131,w218],[w311,w0,w1,w2,w19,w109,w218],[w284,w0,w1,w2,w19,w109,w218],[w159,w285,w1,w2,w19,w109,w218],[w0,w1,w2,w312,w19,w109,w218],[w0,w1,w2,w19,w264,w109,w218],[w159,w0,w1,w2,w19,w109,w271],[w0,w1,w2,w19,w109,w271],[w159,w133,w0,w1,w2,w19,w218],[w159,w133,w0,w2,w19,w109,w218],[w159,w0,w1,w2,w19,w54,w109,w218],[w159,w0,w1,w19,w54,w109,w218],[w159,w86,w0,w1,w19,w109,w218]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 152) (nx := stop_x_7) (decHints stop_P 6445 [0xb1e9ad8b1c8b1c8b,0xb2d8beb1c8b1ceb8,0xcc6d6d0e94b6dad4,0x8b2e98b1e96dcc6d,0xc8b1c1e88b1c8b1c,0xb8e96998b991c8b1,0x8b9b1c68b8b1c9b8,0x1c40f48b84830f0e,0x1c9c8b9c1cbc8b8b,0xad4b6d4b8b888bbc,0x6c2deceb6d88b88b,0xc9b698b1e9eb6d2d,0x6c6c9bec10f6c6ce,0x9c6dbc9d6cec4848,0x8b6c8b6dbc9d9c6d,0xe966d7d6d1e97dad,0x96dcbf6dcbf6d6d0,0x88b8b68b60e98b0e,0xf998b6d8bad8b1e,0xd9d68860e9ad6e9d,0xb7e5b86d89d9d6d6,0xb0e5beb5b9b5b5b9,0xbcc5b5b0e9b5b5be,0xb5b9b1c8b1c8b0e5,0x1c1e18b2e9b8b5b9,0x5b6c5b9b1c8b1c8b,0x1c98b5b9b5b5b70f,0xd8b118b6c8b91c8b,0xb9b8b5b5badababa,0xb8b5b9b5b9b5b9b5,0xc1cbc8b8b1c41418,0xb18b18bbc1c9c8b9,0xb960e9beb2e5beb5,0x65b8b5b94b10f664,0x9cabbc9d64b41416,0x5b9b7e5bbc4b9cab,0xe5bacf5b5b1e9b5b,0xb8b5b9b9b8b68b60,0x8bad8b1e18b9b5b9,0x61169b1e5b9b8bab,0x5b9b5b9b9dabab9d,0xb19d5b5b9bad5b9b,0x8beb8b0c8beb8b1a,0xd18cb2d82d2e8b0c,0x9d2da8bd6f8b1cb2,0x6c0e8b980e4a9dcb,0xe8b9b160e8b9b198,0x8bca9c8b9c8bbca0,0xe48b418b8b188b8b,0x68661a8b8ba8b8b0,0x41a8ada88b446c81,0xda8b4aa1ada6148b,0x1e11e88b1c1c8b4a,0xe83eac5f42d441c4,0x1ea48b3e48b43e13,0x1ea8490e492e43e1,0xc5e41ea12e49b2e4,0x4e6f2d44bc4a0e4b,0x410e490e484948b4,0x452fa44bc1e49b0e,0x1e11e81e8bbcbc1e,0x2e43e13e83ea42d4,0xea1e4843e11ea48b,0xb1c4a1e41ea12e41,0xe4eb8b0c1c0c8be,0xb9b1988b1c6c8b98,0xbca0e8b9b18b1c68,0xb1c8bbca9c1c9c8b,0x2d18cb2d82d8b1c8,0xcccbcc2da0e1c1cb,0xb8b18b1c188b1c8a,0x661a8b1ca48b0e48,0x1441a8cca8448168,0xe91e5b4a4aa1cca,0xb9b0e5b9b995b95b,0x95b5beb0e5beb5b5,0xe90e5b9af5b5b0e,0xb5b6c5b9b99d0f96,0xf60f8b681f80f5b9,0xbabab6b61168b610,0xe910e99b999b5e96,0xe96b0e9ab0e9e0f0,0x5b9b5b5b9b85b9b0,0x4190ff0f5b5b9b6d,0x9cabbc6ba0f60f41,0x5b1ab16bbc6b9cab,0xe92e5b9b0e5b9b1e,0x5b9b0e5b9af5b5b0,0x11f601f5b9b5b70f,0xe96babab6b61166,0xb9b5b5b9b21f5b9b,0xf1131f5b5b9b9af5,0x1ab16b6babab6be1,0x5b9b1e5b5e95b7e9,0x5bbcf5b5b0e99b5b,0x6b61169b5b5b9b0e,0x9b5b9b5b9b6babab,0x1e8b1ab16b5b9b5b,0x11e93ea4e91e11e9,0x91ea8b2e48b2e41e,0xb2e41e949946e919,0xbc3e40e91ea12e49,0x9eb9bc453fa1e4bc,0x8b0e86c8eb90c90c,0xb1a0f0e89b194988,0xbca9c89c8bca0e99,0x10e92d992d8b8bcb,0xdcb7d2da0e91cb2d,0xba8448168b11e9ab,0x4e943e9e0f99a6d8,0xe5b4a4aa16da1441,0x9b449b49b5b5b9b5,0xb1e80e5ba5b5b9b4,0x48b2e48b49b5b5b9,0x1f5b85b9b1ea8b2e,0xe492e45b9b5b5b2,0xb45b3e49b41ea849,0xa0e4bc5e45b9b5b9,0xb0c9b0c5beb5bbc4,0xe190e18b0e161eb9,0xbca0e9b0e491a0f0,0xb9b5e5bbca9c19c1,0xb5b5b0e9b5b9b0e5,0x5b5b9b868b80e5b6,0x9baab8ba1144619b,0xba8aba14419b1e5b,0xb9b5b9b49b0e49b9,0x332c3e2b1e94a4a5,0xe0b8bee91e0b4e30,0x1e0b0e353e30e2b3,0xb1e03e0b2e501e5,0xe53e81e01e51e75e,0xb51e73e05753e7b3,0x1e51e7b552b0e52,0x2b552b52b3e580e5,0xb5851e01e51e03e5,0x82b38838831e51e7,0x30e503838b882b73,0x1c551c788787b388,0xc9dcc7b3e801c4b0,0x870876800e37b9d1,0x85608b507b787b87,0x808057b57b85858,0xe97bcc0e87b7b0cc,0x23e00e2b3e0b607f,0x1e0b061e02230e23,0x221b262f01e21b22,0xe2621b2230e21b1b,0x6000e2b5e0b2210,0x1e55e0b1e23e0b0e,0x5eb50c50c51e01e2,0x7b8b2e1ceb5eb50c,0x5201e22e58bee53e,0xf8b555e05055e252,0x2c2c1e502f41e5f1,0x1e7b2c572f7b1e5,0xb51b00c0eb0eb00c,0xe22b2b001b02b52,0xe04040600e52b030,0x705502c05c0e02c0,0x8b4b1c0e04b00722,0xb4b1cbb4b7b64b1c,0x505505505025007,0x62f02205050560,0x62e02727b272722,0x1c7bcc8b7b0e0cc0,0xeb8b0c1c72271c55,0x1c01c4d0eb8b0c1c,0xb30f8bad8b88b88b,0xb52577b9d1c9d4d7,0x2b58382b8b2b538,0xb57b550e8558b505,0x7620322b7222b757,0x1b02727b22722726,0xb2c7b0e51b060e8b,0x8002c7b5c8b5c8,0xc8b8b87b7b0cc08b,0x53e41e01e21e57bc,0xb5eb50c5eb50c50c,0x4201e201fe53e7be,0xb51b51e41e25251e,0x51e082f5051b0e51,0x7b1e52c2c551e454,0x4ebeb440c42c506f,0x2b52b5340c0c44eb,0x41b42b434242b434,0xe4a42c40e51b0e41,0x11072271c551c2c0,0xb1ea7b40f42d3e40,0xb554554505052577,0xb22e421712057b57,0xe47b0a01e4042a27,0x50c5eb5eb50c54a1,0xb551b0e5051b522e,0x21e52c0e57b52c58,0xb8b1c881c1c1e01e,0xe201e22e589e53e7,0x722730031e7b5e06,0x70c7eb70c70fbfb0,0xdb6cec4becec4beb,0x3023dbec4b8dec,0x2b31b02b3033033,0x220030306c37031b,0x522b0227791fd1f,0x8d272727222b72b7,0xfb0fb0fb00e3277,0xe72c0e747476c7db,0xc3db6c6db2c75c0,0x73322e30c3eb3eb3,0x5c32c384f0e340e3,0x4cfb01e21e32c0e3,0xb10f32f4c6ccf4c0,0xf1e24e3b1fbe33ed,0xb0fb0fb02db6e2d1,0xb3eb30c33edb0dbd,0xe36c31b322e30c3e,0xc0e35c32c37331b0,0xb4dcb4dcb1e21e32,0x7e33edb6ccb886cc,0x88cb6e26c1e24e38,0x2737738db82edbcb,0xeb40c40c4e41e172,0x73233eaeb4eb40c4,0x3542b34334337373,0xe4277127a3a3542b,0x2a2a242b4542b422,0x31ea141b0e41b2e4,0xc32c4a0e42c2e40e,0xc0c33eb3ebeb330,0x331b0e3131b322e3,0xc2c1e394fa332c34,0x3ea3e41e11e21e32,0xe41e21e4211e2de3,0x7722737731e41ea1,0xb4dcbeb70c7eb70c,0xddb6ccb88eccb4dc,0x2b37323dbeccb8d4,0x37373572b72b3757,0x222b773737833773,0x22727716f27522b7,0xe763f71b72727227,0xc0e75c72c70e31b0,0xdbdb68ddbcb88cb2,0xf37730e573738cb8,0x77b3732e737830b1,0x755773e801c4b01e,0xf707bec1cbdcc7b7,0xb72b552b2e7077c1,0x55080807b77cc77,0xb7b887b0e37b0cc0,0x32b32b2b0e357b57,0x9e373e32b2e32b6e,0x78871e387e36c338,0x3edb3e8651f7d51f,0xdb87878788792f87,0xe98db1e81edb3e87,0x91fd1f221b20e2b5,0xb2e2521b21b1b1e2,0xe0b16f0e210e21b1,0x7003e0bd0fee95,0xbc1f03b252250e27,0x5d00e2b1e0b092f3,0xb1e23e0b5d6c06c,0x33177cb77133cb7e,0x335d5755d395d6d9,0x5ddd0b00882b222b,0x1b00889b5b5b9b0b,0xab3dcb44cb1bfbfb,0x8008dbfdbf663d5d,0xb1e380806c0e5d0e,0x32c0e1b0e30330e1,0xc9b1e55b9b5b9b9e,0xb7b5b9b8b5b9b5b1,0x35330e1b1e35b7b9,0xb5e51e7b1e71e54e,0x11e51e01e71e7b57,0xa2f07003e7b3e53e,0x1e7b1e52e72e51e0,0x551b0e51b51e0505,0x551b51b3e51551e0,0x131e51e7b514e51b,0x1b0311b373131131,0xd717b31130e58b11,0xe11c551c011071ca,0xc107b9d1c9dcc7b3,0xc758b57101712f16,0xe37b7cc7b17176,0x7b1515117b010101,0xb9b7bcc0e17b57b5,0xb9b5b5b9b9b5b9b5,0xb9b5b9b5b9b5b5b9,0xc5b9b5bec9b5b9b5,0x775bec9b8d5b9b6,0x70a4f370e1b00770,0xb7070706c7707703,0xe1b772b02b0e072,0xe78d0e76c0e760e7,0x72b03702b2b77bb0,0x3b6c0dd770708770,0x6c6bb3b8d3bbb3b6,0x9b5b9b5b9b5b9bbb,0xbebf9b5b9b5b9b5b,0xbaaf5b9b70f5b9b5,0x73f22f0e1b5bebf9,0x2f6a2f06b4f0b2f0,0x2f02bc4f0bb0bb01,0xbb0d4f683f062b0b,0xf66c2f0aafbbaaf0,0xb7c6bbbb7c7cbbe4,0x2b20c2eb2eb20c2b,0x22b20e52b21b51b5,0xc2724240e22b2327,0x1e275572c0e2722,0xcad1c8bec1c01cfb,0x5527bec1c8dcc7b6,0x7b56c77575050552,0x8b0276e271e257b5,0xbcc8b7b7b0fb0fb0,0x4d071c4d71c551c7,0xb0c1ceb8b0c1c01c,0x1c11dcf8b1c1ceb8,0x7b9d1c9d4d7b8b8b,0x8b1b538b50505757,0x50e1558b1b51311b,0x2b706766057b57b5,0x8b7717728b2b728b,0xb08b8b1b07b7cc7b,0xb0cc06108b1038b1,0x5c8b5c8b2c7b0e57,0x57bcc8b8b17b2c7b,0xc50c53e41e01e71e,0xe7beb5eb50c5eb50,0x1e083f070001fe53,0xe7b252b0e52b51e4,0x1e45451e05051e41,0x440c42c57b0e52c5,0x5340c0c44eb4ebeb,0xb0e4242b4341b51b,0xc40e51b434141b42,0x1c2c2c1e426fa442,0x41c4011078871c55,0x7577b1ea7b2e4ecf,0x7b57b55455450505,0xe4741017d4f18105,0x7b0a012e47baa7b1,0xc5eb5eb50c54a1e4,0x552b0e5252b1e50,0x52c0e57b52c58b55,0x1c111c1c1e01e71e,0x3e02e519e53e7b8b,0x31e7b5e01e7b1e7,0xeb20c2eb20c2e230,0xdb64b4c4b4b4c1e0,0x233233db4b4cbb4b,0x30032b21b32b21b3,0x20e3030306300300,0x22b202522b7e201e,0x25c0e22c0e242426,0xbbbbdb0e0bb3e02c,0xe30c3eb3eb30c3db,0x338b332b0e3232b1,0xb1e32c0e35c32c30,0x6cb0cb4d04dcb3bc,0x4e317e33edb6cb11,0xdbcb11cb06fb63b0,0xb1dbdb0db010101e,0xc4e41e01e830031d,0xeb4eb40c4eb40c40,0x33433030303033ea,0xe0303541b3541b34,0x1ea242b0e42b2e44,0x2e041b4541b402e4,0x32c4a0e42c2e40e3,0xc0c33eb3ebeb330c,0x1332b0e3232b1e30,0xc1e337fa332c3433,0x3e401101e81e32c2,0xea1e401e10de33ea,0xb30031e4a0a01e41,0xeb00c2e04dcb4dc,0xdb6cb114bcbeb00c,0x30303db4bcbbb4d,0x501b01b30501b303,0x2b5e030301330033,0xbdbcb11cb202b020,0x501b0e01b0dbbbb,0x2c0e05c02c00e37e,0x1f300303031cb1db,0x3032e030130e50b,0x55003e11e071c4b7,0xe07b4b1c6b4b7b00,0x7b7cc7b055017173,0xe0cc0e01b551b2e0,0xe350507b117b0e30,0x2e31bae31b31b1b0,0x4e312e369e30331b,0x110ac3b3b51f1e31,0x1e101e103edb3e10,0x3e10db1010101edb,0x92203830803231db,0xb772b222b1193b4d,0xb9b0b3bdd0bcb44c,0x1333b5053b39b5b5,0xbab7b771b3bfb1b1,0xe1771fbffbf667b3,0xc6e365d17175d3b0,0xe41e11e87e347e32,0x342e312e38333ea3,0xea1e41ea1e43e11e,0x20c2e237734a1e41,0x7f4c5d4ceb20c2eb,0xd9ddb8b8b888b8b2,0x233233233db9d4c9,0x8387373732b2332b,0x8b2261e20e373737,0x28b21b260e21b6e2,0x25c0e22c2522b22b,0xb27f5ddb8b888b2c,0xd5dfb300388b88bd,0xb8b0c8b0fbfb0fb5,0xb118b8beb8b0c8be,0x3db9d4b9d9ddb8b8,0x331b033033033030,0xfb003030131031b0,0xb2b8b606fbd2f66c,0xb8b118b28b2b8b28,0x1018b00e3dbfb5dd,0x1b18b8bdb0fb08b,0x5c8b5c8b2c8b501b,0x3531e518b18b2c8b,0x5e30e57b7e53532c,0x9fe33e7b1e01e7,0x1e75e31e01e7b3e,0x47f5ae33e7b3e51e,0xe7b1e53e01e35be3,0x8b357b1e51e01e51,0x555e40110788731c,0x37838837b1ea7b44,0x3e2f48b40e501311,0x4552e40171107b3a,0xb0a04552e47baa7b,0x5b95b95452e40e37,0x4d1c3b1c6c3b3b4b,0x2b2b3b1143f43f66,0x1b2b2b3b223b223b,0xb31b1b3b3b6cfb3b,0x8b3b8b323228b33,0x703b03b0b3bab0b0,0x1108b3b53533b37,0x6b3b1160e06c6707,0x3b643f88773b6c3b,0xb7bcb8b43b436fcb,0xb5b693b43f67bcc3,0xb4b03b003b5b3b94,0x1164ba8f3b3b4b04,0xb43f4b43fa8f4b66,0x63bd2f0e61b00e16,0x3b23bf2f3b1b1b60,0x3bab60b3b0e063b2,0x3f3b6006000b6bab,0x3b000e100603b09,0x6b01606106c6603b,0x3b611a3f66b6043f,0xf6b616b3b43f3b6b,0xb7662b74b7ec7143,0x871766c670076c62,0x694b5b694b6b76c7,0x4b04b4b04b004b5b,0xf4bbafa8f4b66116,0x1b01e61b00e16bba,0xb6bab6ab60b6b0e0,0xbb06b000e13e00,0xf6b616b6b06b0101,0x53e41e01e71e51ba,0x2e571e53e7b0c51c,0x751e43e08e540e50,0xe55b51e41e7b72e5,0xe5bc51e45452e02,0x7e32c501fe3bc57b,0x5333e7b3e51e01e7,0xe53e01e352e352e3,0x7b1e51e01e51e7b1,0xc0e542e502e574e5,0x3e53e41e01e71e52,0xe7b1e51e43e03e7b,0x1e45451e01e51e41,0xb1c4b1c74b4b71e5,0x6b5b05b95b909114,0x30070e0c1f72e04b,0x3e0105b1fc0f3505,0x22b02b17170e0707,0x6b76b72022b02b20,0xb01b01b7001b0170,0x55268f0b3f144106,0x17bcccc7b202550,0xe11e4b5e00bab00b,0x5b05b0905b090903,0xa2f1e00e4b6b4b4b,0x7ae010e046f5e0,0x1b083f0e01b1e01,0x3f01e10e06b1e01b,0xe10101e6b20e020c,0x1e70b0ab0e00b01,0xb0e02b01e707072e,0x90903e15e02e702,0x6b4b4b5b05b0905b,0x1b01bde015e00e4b,0x12e0d3f0e01b0e0,0xc20b0ab0e00b01e1,0x1e52b20c2eb2eb20,0x1b0e2721b20e52b2,0x2722c22b230e42b2,0x1c5d01e275572c0e,0xc1cbdcc7b8844880,0x45750505525527be,0x1e42271e257b57b5,0xb7b05d01440272e2,0xc0eb0eb00c04a47,0x20202b01b01e51b0,0x1b030e41b00e52b0,0x705502c05c0e02c0,0x7b1144111e071c5d,0x5050507b4b1c6b4b,0x72e0505054505505,0x7b75d7b14470d3f0,0xa47b0e0cc0e01e40,0x380e383e30c2d334,0x33bc34335b0e310e,0xe81e3bcbc1e3e3fa,0x2e38333ea3e41e11,0xea1e43e11e346e31,0x37734a1e41ea1e41,0xd1eb20c2eb20c2e2,0xdbd7da88448812d5,0x32b233233233a7d2,0xa373734373732b23,0xb3e21e42281e20e3,0x244542b21b280e21,0x4412c25c0e22c22b,0xd830034a4aa15da1,0xc1eb10c1011082d5,0xd6b6ba114411eb10,0x330330330303a6b2,0x30303431b0331b0,0x2b1101103f1f3f10,0xa85da1441212b121,0x41b0a01011e400e3,0xa5c15c12ca1b1445,0xe3e3f9c1e34a4a2c,0xe380e383e3caf5c1,0xe32ca3343310e310,0x8333ea3e41e11e81,0xe43e11e346e312e3,0x34a1e41ea1e41ea1,0xc5c9c5c9c5c35c9c,0x2f9c44caf5c9c5c9,0x8b3acaf5cf4f5ca5,0x35c38b343138b383,0x448142f813f56f1a,0x5c5ca1441a5c5ca8,0x5fe347f5334a4aa,0xe30e57b7e53531e5,0xe09e33e7b1e01e71,0x3e2f8b441e01e7b3,0xe54343434344344,0x58751c51c5443443,0xb57b50e301510578,0xea7b3e4011078877,0xaa7b1e40171107b1,0xb191e47b0a01e47b,0x212b2b13b19910e5,0xf3f111b2b2b12212,0x13232213131b1b11,0x156fab10b0005f3b,0xc3b1c83b3b80b0b1,0x83b68086b6b11ad1,0x8b3b53716c17092f,0xe0817071001533b3,0x6b11773b83b81e10,0x3b7b1441404f13b1,0x15b5b11916b17bcc,0xf0e11b061199115b,0x2120e11b1b101103,0x3fab110b10e057f1,0x103b003b0b0b1e11,0xb4b3e1ac3b3b4b01,0x12f16006b6b4b6b6,0x11067f3b603b1010,0x11081103b03b11e0,0xe115f0e106b10110,0x716b1e13b6b3b6b1,0xb5b11912b711812b,0xe11b061199115b15,0x2fab110b10e01b01,0x80787870b0b1e14,0x4b8787171718187,0x6b6b4b3e101104b0,0xe0110101006b6b4b,0x1010101006b06b11,0x16b2e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w1,w2,w313,w19,w109,w218],[w0,w1,w2,w19,w265,w109,w218],[w133,w0,w1,w2,w19,w54,w109,w218],[w133,w0,w1,w19,w54,w109,w218],[w86,w133,w0,w1,w19,w109,w218],[w0,w137,w1,w2,w19,w54,w109,w218],[w0,w137,w1,w2,w19,w109,w218],[w79,w0,w1,w2,w19,w54,w109,w218],[w79,w0,w1,w2,w19,w109,w218],[w0,w1,w19,w54,w109,w166,w218],[w207,w0,w1,w19,w54,w109,w218],[w0,w1,w2,w54,w109,w126,w218],[w0,w1,w2,w19,w103,w54,w109,w218],[w0,w1,w2,w19,w103,w109,w218],[w0,w1,w2,w19,w109,w314,w218],[w295,w0,w1,w2,w19,w54,w109,w218],[w295,w0,w1,w2,w19,w109,w218],[w152,w0,w1,w2,w19,w109,w218],[w0,w137,w1,w19,w54,w109,w218],[w0,w1,w19,w54,w76,w109,w218],[w138,w0,w1,w19,w54,w109,w218],[w79,w0,w1,w19,w54,w109,w218],[w0,w1,w54,w109,w126,w218],[w0,w1,w19,w103,w54,w109,w218],[w0,w1,w19,w54,w109,w314,w218],[w295,w0,w1,w19,w54,w109,w218],[w152,w0,w1,w19,w54,w109,w218],[w183,w1,w2,w19,w109,w166,w218],[w0,w315,w1,w2,w19,w109,w218],[w316,w0,w1,w2,w19,w109,w218],[w207,w0,w1,w19,w109,w166,w218],[w184,w0,w1,w2,w19,w109,w218],[w272,w0,w1,w2,w19,w109,w166],[w272,w0,w1,w2,w19,w109],[w0,w1,w317,w2,w19,w109,w218],[w0,w288,w1,w2,w19,w109,w218],[w0,w1,w2,w19,w289,w109,w218],[w160,w207,w0,w1,w2,w19,w109,w218],[w246,w1,w2,w19,w109,w126,w218],[w0,w156,w1,w2,w19,w109,w218],[w143,w0,w1,w2,w19,w109,w218],[w318,w0,w1,w2,w19,w109,w218],[w160,w0,w1,w2,w109,w126,w218],[w0,w1,w319,w2,w19,w109,w218],[w0,w320,w1,w2,w19,w109,w218],[w0,w1,w2,w321,w19,w109,w218],[w152,w160,w0,w1,w2,w19,w109,w218]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 152) (nx := stop_x_7) (decHints stop_P 3933 [0xc2eb20c272e27557,0x88ec1c01c5d0eb20,0x7bec1c8dcc7b6cad,0x552b2552b2552552,0x57b57b5877575050,0xb2275e272271e21e,0x2b22b2721b270e21,0xd0802c270e22c232,0x507bcc87b7b05d05,0xc1e04b0071c5d705,0x114b1ceb00c0eb00,0x7b4b1cbb4b7b64b,0xb0551b0550550505,0xf005050510050551,0x2b0202b2e024f014,0xe57b75d7b5d71720,0xb01b3e0cc0062e00,0x7b2c0e05c02c0301,0x2b0e095b5b97bcc1,0x1b2b2b02202202b,0x2205051b1b0014f0,0xb0b3b076f66f0525,0x1c4d1c74b4b70b0a,0x25f33e04bbb64b4d,0x70010e05053533f,0x706b7bb767170e07,0xccc7bcb44cb0bb08,0x1e0905b05b0907bc,0x1b1b1e024f0e01b,0xb060035f02020e,0x113e4b5e00b0e0ab,0x4e00e4bbb4b4b64b,0xe060073e017e034f,0xbbbb6b61160e0bb2,0x2b0702b016b16b6b,0x905e7072e01e700,0xb2e01b1e0905b05b,0xb0e0ab00b06001,0xb4b4b64b114b4b5e,0xb16b9e017e00e4bb,0x1ffd224b5b95b916,0xfdaf80fb0ffd225,0xb21b1b22b2b3b22b,0xe2b3b1b2b2b01b1,0xb45f113b5201b1b7,0xfb703e23b0b3bab0,0xf3b03230e273ba4f,0xb0f0e2b0fed20225,0x6c6c272b0f2bb262,0xaf2db26244feddaf,0xe3eb30c3eb30c32d,0xf51f051f4b072271,0x33edb81ffd51f6b0,0xb331b31b1b332b1e,0xb332b32b2b331b32,0xc32c386f0e340e31,0x3ed4e320e32c0e35,0x2ed7ed201e333f6e,0x60602db7db272727,0x95b5b93edb0dbdb0,0xb1b21b1b22b2b022,0x2b02b1b1b02b2b01,0x3b0b3b0103201b2b,0x64b4b221c72270b0,0x50e070e03e204bbb,0xe27020203b0e252,0x60bb062027272727,0xeb50c52cc27b28b2,0xb1b552b1e50c5eb5,0xb52b51b52b551b51,0x2c58b0e540e51b52,0x72271e52c0e57b5,0x23e53e7b8b2e1c1e,0xe0205e58b5502e5,0x7b5e027b27b27272,0x3e0b5b27e91ee91e,0xe2621e11e20e1611,0x1b23e10e2b1e0b02,0x23e0b55f2121b1e2,0x21b0e21b21b3e212,0xb28e0b0e2b1e0b0e,0x200e25e90b0b96f0,0x54f71f221b2a6f0e,0xb2e2421b21b1b1e2,0xfee95e0b0e2b1b1,0x26c13b6c5d13e0be,0x10e2b1e0b6113b1e,0x42240e23e0b18181,0xb9b5b9b5b9b5e0b2,0xb9b5b5b9b9b5b5b9,0xb85b9b5b89b5b9b5,0xbbd5b9b85b9b5b89,0x6c886c860e85b7d9,0xb78171881186fbfb,0x81e1880e1b6b6c66,0x2e82b12b0e182b0e,0xe811865f86b0e8bd,0xfb6b882b112b82b1,0x881818180e1bfbbd,0xb5b95b9cd22ac1dd,0x3f50ff0f23f4d22c,0x75f03b6c6c622cd2,0x244f0b6f85f3b77f,0x2b2cdcd2123b3b62,0x1b2b12b1b21b2bcd,0x6b0e210e2cd221b2,0xb81b2bcd2b1b2cd2,0xffb865f8fb282b1,0xbabab0b2242150f5,0xb250f26b0e210e20,0xcb4d182284dcb4dc,0xbcb0ccbebcb0ccb1,0xdcb90fcb1123fcbe,0x182284d23fcb50f4,0x8f87f95f563cb166,0x36fcb5cbc6fc8f3b,0x16b50f66bcb04f11,0xf1b22b82cd800f2,0xe12281b212b11b0,0xbcd2bcd1b1282822,0x81800f112b881b12,0xccb0e26b16b100f1,0xcb2c6b5ccb5c50f2,0xe41e11e21e8b1cb1,0x4eb40c4eb40c40c4,0x432e41e11e23eaeb,0x1eae8f4543454d8f,0x2e41e2424e4211e2,0xa1e42c2c6e41ea41,0x19910e5b192c497f,0xb21b1b22b2b13b00,0x12b1b1b12b2b11b1,0xab0b22cd211b2b2b,0xb11ac222d82280b1,0x3b8b2261682286b6,0xe210e210e2812121,0x116b118112128280,0x440c426b2a0e2442,0x4340c0c44eb4ebeb,0xb41b1b442b434545,0xb42b42b41b42b441,0xe8b2c0e4a42c1e41,0x283ea3e41e182281,0x211ea1e48b41e182,0x2e42a2a423e420e1,0xeb2eb20c21e41ea1,0x282e2325252320c2,0xcb2c0e25c22c2cd2,0xb1cb4d11e23bcb4d,0xf4dcba0fcb1138fc,0xbfb11e24d38fcbea,0x23c3b63bcb11cb13,0x18112e212e271f1e,0x3b1cb1cb3c1fb118,0x3b5b3b94b5bfd9,0x4bfd224b04b4b03b,0xffd4b01ffd4b61af,0xd1b00e2bb09f4bf8,0xbed02b3b2b2b19fe,0x13b16f2f3b0e01b1,0x3bab0d0b3b39f29f,0x73fed22f000bbbab,0xf3b000e202ed0ed0,0xd03b03b34f03b093,0x6ed0a7f60b0fede,0x262b7fbbed049fbb,0x6bb279f69f59f2bb,0xe29292e25e0bba5f,0x4c4b4b4c5b25b290,0x3c4b4cbb4b4c64b,0x2e061e0203e2023e,0xb2e060062f202202,0xf11e22af6ae20e0b,0x9fab1e20b0b1e289,0xb2923cbbbb3c0b29,0x1fd1f22ed2290e25,0xb20b2a9f0e213e29,0xcfb03b003b0b0e2a,0x32f4c6b9f4c1e204,0xc7f4cc9f32f4c11f,0x2e2d1f00b2f003c,0x3b067f3b46f03b2,0xf0d7ffb02d1f203b,0x3cd1f0d9ffb0fbd1,0x3c4af63c23af5e2,0x1b000e2905b05b09,0x1b02b2b002b01b,0xab00b060e010e0ed,0x3e4b224b5e00b0e0,0x4f1e00e4bbb4b4b6,0x77e060200e23e0b,0xbb26260e0bb2e060,0x5b9b5b9b1ebb2bb2,0xb5bfaf9b5b9b5b9b,0xb9b5bfaf9b21f5b9,0xfaf9b48f5b9bb5f5,0x1661166d7f6a7f5b,0xf6b8c66be7f6183f,0x7bf28f18f1108ff7,0x8f48f6b28f2b112b,0x16b16b16b0e1b6b4,0x20f66ac148f6b48f,0xac5b20f9ac1acac1,0xfac20f22ac5b20f9,0xbf20f6b31fac118b,0xf16c2f616babfac9,0x7af6af06f2f5af00,0x6e01dffcfbbf8af,0x615f11a3f6622b7f,0xf1b16bf01df66b,0xb00f1b12b011df2b,0x7f00f110ecd2bcd1,0xf6b100f100f108ff,0xe20e16b00f1111d,0x311dfab211df0b6b,0x26b220e1220b6bab,0xc63b16b16b2411df,0x92923e11e21e13b4,0x6b6b4c5b25b290e2,0x11e20e16113c6b4c,0xf202e2511df2621e,0x12123c3b6b3b611d,0x20e16b1155f2123e,0xb0b221e1219e212,0x1910b2711dfab1e2,0xe199115b15b5b1,0xb112b11b1b116101,0xb10e200f111b12b2,0xc1e11e60b0e1ab10,0x16113e6b3e1ac22a,0x11e6b1e16162260e,0x2e16b3e118f1e181,0x2921e126b26b11e2,0x1df0e200e290e25b,0xf2e254f71f2281,0x4c63b0b0e2ab20b2,0x38f4c1e214cfb13b,0xceaf38f4ce1fac11,0xf13be4ffb13c38f4,0xc3b63b6113b1e271,0x171f128f11271f23,0x13e23c71f1eaffb1,0x1e91e8b16b13c1e2,0xe11e93ea0c6e91e1,0x991ea8b2e48b2e41,0x5b2e41e949946e92,0xcbc3e40e91ea12e4,0xb30c3bc40cfa1e4b,0x6172271e3eb30c3e,0xdba8b8b448b8b12d,0xe3232b1e3adb2ddb,0xe31b0e38b31b32b0,0xe35c32c3532b32b0,0x4e343315e32332c0,0x41272a2447267627,0xb50c54a4aa1dba14,0xe5252b1e50c5eb5e,0xe51b0e5051b52b0,0xe57b52c5352b52b,0x1c1c1e072271e52c,0x5521e53e7b8b1c44,0x4720e0202e545e50,0x7b2e044027b27b24,0x2b0e213e21e947b4,0x42e94ae91e0b2c3e,0xe41e0b5e41e13e0b,0xb45e0b0e2b1e0b16,0x1310c1eb1eb10c10,0x210e22b2b1131515,0x12b42b41b10e42b1,0x2d2ca5c15c12ca1b,0x11443e1822868b8b,0xe18228a6b2d6b6ba,0x221a9d8ba1441161,0x2a124411221155f1,0xa4a4aa11a11e4128,0xb2c4e0b1ea1e0b7e,0x45c4e41e11e0b1e8,0x1e0b0cf49c2e40bf,0xb0b8b2e48b2e41e1,0x413e40b0b46e0b20,0xf5ca0bf5c0e0b12e,0xc1e0ba5ca5caa11d,0xc5c9c5c1e0ba5ca5,0xf5c9c5c9c5c1e0b9,0x8b11e0b53f9c440b,0xb96f0b0b8b448b16,0x5eb50c2e514414e0,0xb3e81e07227eb50c,0xe585502e524e53e7,0xe51b52b520e52b6,0xc52b530e52b51b50,0x720e0202c57b0e52,0x1e7b5e027b27b272,0x71e3eb30c3eb30c3,0xb3e8651f7d51f722,0x32b0e3232b1e33ed,0x2b31b0e3b11df31b,0xe35c32c32b0e353,0xe385e36c2e32332c,0x7272727287a6f271,0xc66ac1e81edb1e82,0xb80c81fbfb182286,0xd6b881188eb80c8e,0xfb182286b7dacbd7,0xb8118583858381fb,0x854f71f2216b6c66,0x22b82b81422b1228,0x1811e282820e1282,0x11b12b8fb1fb180e,0xc85c85c82c82b81b,0xb12b2b1b22118182,0x7cb9cb191b21b2b2,0x1442b2b10e212b17,0x9b5b5b9b0bcb10b1,0x1b118181b44800cb,0xb4d113dcb83d181b,0xb5e5b4141414811c,0xb0c49b4e49b5b5b9,0xb5b9b1e80e5ba5b5,0x1ea8b2e48b2e49b5,0x9b5b5bb5f5b85b9b,0x9b41ea82e482e45b,0xe45b9b5b9b45b3e4,0xeb30c3bc4a0e4bc5,0x82d3b81e3eb30c3,0xa8b8b448b8b02d4b,0x232b1e3adb2ddbdb,0x1b0e38b31b32b0e3,0x5c32c3531b31b0e3,0x2e38b3382e32c0e3,0x844806863b0a5e34,0x4aa0db01440a8dba,0xe50c5eb5eb50c54a,0x5051b52b0e5252b1,0xc5351b51b0e51b0e,0x1e71e52c0e57b52,0x3e7b8b1c441c1c1e,0xe57b5542e505e575,0xb74471e0e7f07001,0x247b47b2e04401e7,0x252320c2eb2eb20c,0x2b0e2822b20e4325,0x22c22b21b41b42b2,0x23b8b8b2d2c0e25c,0xda88448812dfb11e,0x3b8b11e2a7d2dbd7,0x281e2a3b8ba84481,0xa1fba14412e21e42,0x85e19b5b5b9b4a4a,0x9b5b9b1ea2c3e1b1,0xb9b9e45b9b5b9b5b,0x1ea5e41e85ba9ba5,0x2e55e40e1b1ea5e4,0xe01e7eb50c5eb50c,0x2e574e53e7b3e11,0x52b520e52b6e5155,0x30e51b51b500e51b,0xe02c57b0e52c51b5,0x31e7b5e01e7b1e73,0x1f1e3eb30c3eb30c,0xdb3e10110ac3b3b5,0xb32b0e3232b1e33e,0xe3531b31b0e3131,0x6332c0e35c32c31b,0x1e101e315e312e3,0xe101010101edb1e1,0xeb20c2e23b4c63b2,0xc6b6b4c7e1eb20c2,0x152325232e23c6b4,0x2214e23c3b6b3b5e,0x1b22b212422b6e21,0xc0e22c21b22b22b2,0xb5b9b2b18be12c25,0x1cb81811600cb9b5,0xcb1cb3dcbab3d00f,0x182e122181cb1cb1,0x5e1cb4d0e1cb1cb1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 127 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w141,w1,w2,w19,w109,w218],[w0,w1,w2,w7,w19,w109,w218],[w8,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w19,w70,w109,w218],[w147,w0,w1,w2,w19,w109,w218],[w0,w149,w1,w2,w19,w109,w218],[w0,w1,w2,w19,w109,w131,w218],[w159,w0,w1,w2,w19,w109,w218],[w133,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w19,w54,w109,w218],[w0,w1,w19,w54,w109,w218],[w86,w0,w1,w19,w109,w218],[w0,w1,w2,w19,w109,w166,w218],[w207,w0,w1,w2,w19,w109,w218],[w0,w1,w2,w19,w109,w126,w218],[w160,w0,w1,w2,w19,w109,w218]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 127) (nx := stop_x_8) (decHints stop_P 1347 [0xebbcebeb0e0c9eeb,0xf10f5b940f30f90e,0x81f80f52f70f5bd0,0xb90f9f0fe0f91ebc,0xf5b1ebc01f9a0f95,0x2b1e95ebc21f5b11,0xe9eb90c9eb90c91e,0xb31f1e2b3e0b30f6,0xf8be1f58b50502e2,0x2b31f2b2b1e0b553,0xf1f51b08e2b62f2b,0x82f572f8b1b502f0,0xe0b2c0b91f506f8b,0x90c95e0b608b02c2,0xb31f1e2b0c9eb9eb,0x31b7b1f384f71b32,0xbc1f763f316f794f,0x1e2b1e92c2e0b2c0,0x1f0e2b3e0b40f6e9,0xf392f7373730e2b3,0x2b12f2b2b1e0b7a2,0xf6c6cd1f0e2b0b6e,0x5b9b5b559b5e0ba4,0x5eb50c9b1e1b5b9b,0xb9b5b1cf9beb5b0c,0x1cf9b1bf5b9b10f5,0xe1b22f1e1b57575b,0x57b5b2f8b73f58b2,0xbc4f1bb4f1b1b57b,0x3f72b5f1f52b71e1,0x1b7b7cc7b6c78b78,0xf5d4f8b5e1b22f1b,0x52c7b26f5e4f8bc2,0xc8b7b2c51bf7b1bf,0xc9beb3eb5b0c37bc,0xb1f337f02b30e1b0,0xf0d2f31b22f1b2b0,0x4f02c336f0e2f347,0x9b39b5b32c064f36,0x50df9b1e1b5b9b5b,0x4f5b9bd0f5b9b5b9,0xe1b03035b64f9b6,0x93f3f2f030e1b22f,0x66a50df3e1b03030,0xe1bdb64f64fdba3f,0xdb64f6db0e1b64f3,0xb3eb30c8beb8b0c3,0xf66cd6fd5f6c38b8,0x8b8bd5fd6f6d6fd5,0x6fe5fd5fdb70fd6f,0x2b3c5fb3f3dbd5fd,0x1b32b8b94f368f8b,0xf8b1b8bd2f346f8b,0x5f3e5f8b2c3f6fc3,0xb38b38b38b32c8be,0xf8bb3f3e3fd3f8b8,0xc03ff3f68b38b3c3,0xfdb6c8b8b6c6f4f6,0x5fdb68b8b6db6ce5,0xe5f9de5f8bdbdb6e,0xb071cad71c551c8b,0x52f2d44e6f1c01c4,0xc0c5eb50ce6f0c1c,0xc2bfcc7beb56feb1,0x592f7e1f577be6f1,0xfd3f8b5f2f073f50,0x2ff6f542f513f4e3,0xf704f05f057b57b4,0xb582f52b78447057,0x14407b7cc7b67f72,0xc015f01b5c2f51b0,0x4a47b13fc5f47b0c,0x2c52bf7b2bf52c7b,0xdeb3ebeb14f2d0c3,0x3d5fb3f30c0cc5f2,0x1b32b863f324f82b,0xf13f41b1e2f366f1,0x325f07f76fa2c3e6,0x8b8b32c2c07fa07f,0xf2d12dac182d7d83,0x7fc5fa80f2d44c5,0xa2f353f8b3ac5f2d,0xb3f3193f3b2f8b38,0x38b335f33f8b13f4,0x448144f845f34f1a,0xaa16ba1441a8bda8,0xeb1c0c5407fa07f4,0xb5e6f42f50c1ceb5,0x1b52b791f586f72,0xfc3f8b1b026f555f,0x7bf6f5f6f7b2c5d5,0xb071cad71c551c2c,0xd1c8b560df1c01c4,0xf6f1cf6fcc7b81fa,0x5c3f8b505057577b,0x7b57b35f33f8b42f,0x8b7054f7a6f96f05,0x608b07b7cc7b6c7,0x1e97bcc8b7b7b0cc,0x1e1b2b2b92b90e2b,0xf2e9eb90c9eb90c9,0xf2b62f0e2b3e0be0,0xe1bb4f1b1b2b2b12,0xfb1f2f1f275f65f0,0x6f34f05ff3f85f77,0xb2b2b1b5e2b1e0b9,0xb95f0e2bb6f0e2b1,0xb0e2b0b0e2b0b0e2,0xe1b0b2e1b87f1b1,0xe8fd8fc6f2c8fb8f,0xb2c2e0b2c0b97f2,0x95b91e1b5b95b91e,0xbf0f5b95b2cf95b,0xf1b1b0b2cf974f5b,0xf09ff8f1af0e1bc4,0xba6f45f04f03f19,0x1b1b0e2b0b74f74f,0x9f0e1b74f2e1b29f,0xf74f0bb7f49fa7f3,0x2b0b74f74f0b0b74,0x91e1b1e95e2b1b7e,0xf4f1e1b3e0b90f2e,0xe1b1e0b54f44f57f,0xf6e91e2b1e91e0b5,0xb90c9eb90c90c9a0,0xb11e2b3e0beb59fe,0xf469f8b8b448b168,0xb1e0b79f8b63f482,0xb2ba5f6e2bb6f2b2,0x41b114411e2ba5f2,0x2b1e0b2af11b4c6f,0x9f0e0b2c2c3e0b0e,0xeb90c92c0b99f0b8,0xf2a9f894f20c9eb9,0x1b22ba5f2bb9f891,0xb0e2b1b897f2c9f8,0x1e2b1e92c2e0b2c0,0x1f1e2b3e0b01f6e9,0xb6c886c6ca3f6c7,0xa5f3e2b95f2b2b1e,0x5e0bc7f8871f4e2b,0x5b9b5b9b5b9b5b9b,0x11f5b443bf9b1e1b,0xb0c4eb40c3bf0c9b,0xb4bf5b9bebd7feb5,0x1e1b86c8b85b3bf9,0x4c2f4d9f8b8b448b,0x1ba9d8ba3af8be2f,0x481e1b29f1b87f1b,0x4af82b4c6f42b884,0x1b1bb5f3e1ba8bda,0xf42ca4a4a4e1bb5f,0xb5b0c9b2c44bfa4b,0x7f1d2f60c9beb5be,0xf12be9ff7f126f6e,0xb5f1b2b197f18f08,0x7f6b17f12c6b1e1b,0x5b9b5b9b5b9b2c11,0xb380df9b1e1b5b9b,0xb17f5b9b21f5b9b5,0x1b6a4f6e9f5b17f9,0x1b6b17f66b61161e,0xf17f6bc7f11e9f3e,0xb4e1bb5f0e1b6be9,0x16b16]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 16 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w19,w109,w218]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 16) (nx := stop_x_9) (decHints stop_P 37 [0x40f2b3e2c30fee0c,0xf1b70fd0f1b2b10f,0xb1e2ce0f81f80f52,0x2b1ba0f2b90ff0f2,0x1f1b1e2c11f2b01f,0x5e2c31f1b2]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xfff3333faaa7330f
def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 12) (p3 := 14) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130973__k13

theorem PEqualNP.Outside.V_meta_130973__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443141247551353615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443141247551353615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130973__k13.upper, PEqualNP.Outside.V_meta_130973__k13.lower⟩
