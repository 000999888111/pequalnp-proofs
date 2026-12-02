import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129919__k13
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


def wBank : List (List Nat) := [[0x5500550055005500,0xffccffccffccffcc,0xf000f000f000f00,0xfffff0f0fffff0f0,0xffff5500ffff5500,0xffffccccffffcccc,0xffcc0000ffcc,0xaa00aa00aa00aa00,0xffffff00ffffff00,0xffffaaaaffffaaaa,0xf0f0f000f0f0f00,0xffffaa00ffffaa00,0xaaaa0000aaaa,0xff000000ff00,0xf5f0f5f0f5f0f5f0,0xff00cc00ff00cc],[0xf0f00000f0f0,0xf000f000f000f000,0xa0a0a0a0a0a0a0a0,0xff00aa00ff00aa00,0xfff0fff0fff0fff0,0x5050505050505050,0xa0a0a0a0a0a0a0a,0xffff0f00ffff0f00,0xf0f0f000f0f0f000,0xa0f0a0f0a0f0a0f0,0xfafafafafafafafa,0xff005500ff005500,0x5f005f005f005f00,0x50f050f050f050f0,0xf0f00000f0f0000,0xffff0a0affff0a0a],[0x5555550055555500,0xfaf0faf0faf0faf0,0xf0f0a0a0f0f0a0a,0xffffffccffffffcc,0xf0f05000f0f0500,0xf5f00000f5f0,0xaf00af00af00af00,0xfffff5f0fffff5f0,0xffff5050ffff5050,0xcc00cc00cc00cc,0xf0f05050f0f05050,0xf0f0a0a0f0f0a0a0,0xfffff000fffff000,0xfff0f0f0fff0f0f0,0xff000000ff0000,0x550000005500],[0xfff0faf0fff0faf0,0xf0f0a000f0f0a00,0xfffffaf0fffffaf0,0xf500f500f500f500,0xffff5f00ffff5f00,0xff000000ff000000,0xa0f00000a0f0,0xfff0f5f0fff0f5f0,0xf0f05000f0f05000,0xff00f000ff00f000,0xaaaaaa00aaaaaa00,0xc0c0c0c0c0c0c0c,0xf000f000f000f0,0xffffa0a0ffffa0a0,0xf0f0fafaf0f0fafa,0xf0000000f00],[0xaa000000aa00,0xf005f000f005f00,0xf050f000f050f0,0xffaaffaaffaaffaa,0xffff50f0ffff50f0,0xfffff500fffff500,0xffffddccffffddcc,0xaaffa0f0aaffa0f0,0xf00af000f00af00,0xccccffccccccffcc,0xffffa0f0ffffa0f0,0xff00ff00ff00ff0,0x554400005544,0xafafaf00afafaf00,0xffffaf00ffffaf00,0xff000f00ff000f00],[0xaa00aa00aa00aa,0xaa880000aa88,0xfff0ff00fff0ff00,0xf0fff000f0fff000,0xa0a0a0aaa0a0a0aa,0xf5f5f500f5f5f500,0xcfcccfcccfcccfcc,0xaaccaaccaaccaacc,0xf0f0a000f0f0a000,0xf0f00000f0f00000,0xccc0ccc0ccc0ccc0,0xff44ff44ff44ff44,0xcc88cc88cc88cc88,0x5550555055505550,0x50f0000050f0,0xf0f0f5f0f0f0f5f0],[0x55ff550055ff5500,0x55ff50f055ff50f0,0x5f5f5f005f5f5f00,0xffffeeccffffeecc,0xafaaafaaafaaafaa,0xf00ff000f00ff00,0xff0cff0cff0cff0c,0x5a5a5a5a5a5a5a5a,0xffff00ccffff00cc,0xffff0a00ffff0a00,0xaaffaa00aaffaa00,0xf0f0f000f0f0f0,0x8888888888888888,0xffffaaccffffaacc,0xf0f050f0f0f050f0,0xff0fff00ff0fff00],[0xf0fff0f0f0fff0f0,0xaacc0000aacc,0xcccc0000cccc,0xafafafaaafafafaa,0xf0a0f000f0a0f0,0xf000f500f000f500,0x55cc55cc55cc55cc,0xf0f0fcc0f0f0fcc,0x5f0f55005f0f5500,0xfa00fa00fa00fa00,0xa0a0a000a0a0a00,0xaaffaaeeaaffaaee,0xddccddccddccddcc,0xfffffafafffffafa,0x3300330033003300,0xf0f0a0f0f0f0a0f0],[0xfafa0000fafa,0xf5f5f5f0f5f5f5f0,0xaaaaa0a0aaaaa0a0,0xfff00000fff0,0xffcceeccffcceecc,0xff00f000ff00f0,0x5500f5f05500f5f0,0xf0000000f000,0xff88ff88ff88ff88,0xf0c0f0c0f0c0f0c,0xfcf0fcf0fcf0fcf0,0xcc44cc44cc44cc44,0xa0aaa0aaa0aaa0aa,0xf0a0f0a0f0a0f0a,0xaafaaafaaafaaafa,0x55cc000055cc],[0xff00fa00ff00fa00,0xaa00aa22aa00aa22,0xf0fff0ccf0fff0cc,0xf0f0faf0f0f0faf0,0xa0a00000a0a,0x5555505055555050,0xaaa0aaa0aaa0aaa0,0xc000c000c000c,0x4444444444444444,0xcc00cc00cc00cc00,0xffff55ccffff55cc,0x505050005050500,0xfffffa00fffffa00,0xf5f05500f5f05500,0xffccddccffccddcc,0xa0a0a0f0a0a0a0f0],[0xfffffff0fffffff0,0xff0aff0aff0aff0a,0xf0a0f0a0f0a0f0a0,0xff005f00ff005f00,0x55ff55cc55ff55cc,0xaaffaaccaaffaacc,0xf0f0a0b0f0f0a0b0,0xf0f05070f0f05070,0xf0fa5f00f0fa5f0,0xf5000000f500,0xf0c0ffccf0c0ffcc,0x55f055f055f055f0,0xcfcfcfcccfcfcfcc,0xf0ff0f00f0ff0f0,0xf0ffc0ccf0ffc0cc,0xfff00f00fff00f00],[0xff0ff000ff0ff000,0xaa0aaa0aaa0aaa0a,0x5555000055550000,0xffa0ffa0ffa0ffa0,0xc0c0c0c0c0c0c0c0,0xfcccfcccfcccfccc,0xefcc0000efcc,0xcc000000cc,0xf0f0f5f4f0f0f5f4,0xf0f0faf8f0f0faf8,0xf0ccf0ccf0ccf0cc,0xffff5000ffff5000,0xf000a000f000a00,0x505050f0505050f0,0xf5f00000f5f00000,0xafafaaaaafafaaaa],[0xffaaaaaaffaaaaaa,0xeecceecceecceecc,0xf050f050f050f050,0xf0faf0faf0faf0fa,0xf040f040f040f04,0x3070307030703070,0xfcf8fcf8fcf8fcf8,0xf040f040f040f040,0xc4c4c4c4c4c4c4c4,0xffff5544ffff5544,0xa500a500a500a500,0xffff0fccffff0fcc,0xfffff0ccfffff0cc,0xff00f500ff00f500,0xff550000ff5500,0xaf000000af00],[0x50ff505050ff5050,0xa0ffa0a0a0ffa0a0,0xff05af00ff05af0,0xa0a0aaa0a0a0aaa,0xa0a0a000a0a0a000,0xf5fff5f0f5fff5f0,0xfafffaf0fafffaf0,0xffffcfccffffcfcc,0xf0c00000f0c0,0xf0005000f000500,0xa000a000a000a00,0x5f0f5f005f0f5f00,0xaf0faf00af0faf00,0xfafafaf0fafafaf0,0xf000f0f0f000f0f0,0x5f505f505f505f50],[0xafa0afa0afa0afa0,0xaf0faa00af0faa00,0xf000a000f000a000,0xf0ff0000f0ff0000,0xaaffaaaaaaffaaaa,0xaaaa0000aaaa0000,0xfcfcfcfcfcfcfcfc,0x4c4c4c4c4c4c4c4c,0xf030f030f030f030,0xf0fcf0fcf0fcf0fc,0xf0f05040f0f0504,0xf0cafcc0f0cafcc,0xa0ffa0cca0ffa0cc,0xffff0aaaffff0aaa,0xf0f5af00f0f5af0,0xf0c0f5ccf0c0f5cc],[0xffffdfccffffdfcc,0xfcc00000fcc,0xfaf00000faf0,0xa0ff0000a0ff0000,0x5f5f50505f5f5050,0xafafa0a0afafa0a0,0xffffaa88ffffaa88,0xffffff0affffff0a,0xffaa0000ffaa00,0xf5f0f500f5f0f500,0xaaaaaaccaaaaaacc,0xf0fafaa0f0fafaa,0xfff050f0fff050f0,0xf0f0a0aaf0f0a0aa,0xffff5a5affff5a5a,0xffff5f0affff5f0a],[0xf0c00000f0c,0x5f0000005f00,0xcfcc0000cfcc,0x500550005005500,0xaff0a0a0aff0a0a,0xf00afaa0f00afaa,0xfafafa00fafafa00,0xaf00aa00af00aa00,0xaaf0aaf0aaf0aaf0,0x5550550055505500,0xdfccdfccdfccdfcc,0xefccefccefccefcc,0xfdccfdccfdccfdcc,0xfff05550fff05550,0xaaaaaa00aaaaaa,0x500050005000500],[0xa0aaaaa0a0aaaaa,0xa0a0aaaaa0a0aaaa,0xaa00aaaaaa00aaaa,0xfafaaaaafafaaaaa,0xf0f0fff0f0f0fff0,0x5050f0f05050f0f0,0xfafaf0f0fafaf0f0,0xf5f5f0f0f5f5f0f0,0xff0faa0aff0faa0a,0xfff0aaa0fff0aaa0,0xeeeeeeeeeeeeeeee,0xa8a8a8a8a8a8a8a8,0x2222222222222222,0x3030303030303030,0xb000b000b000b0,0xc400c400c400c4],[0xb3a0b3a0b3a0b3a0,0xc080c080c080c08,0xf080f080f080f08,0xff08ff08ff08ff08,0xccc4ccc4ccc4ccc4,0xc080c080c080c080,0xfcf4fcf4fcf4fcf4,0xfff4fff4fff4fff4,0xf3f0f3f0f3f0f3f0,0xcc0ccc0ccc0ccc0c,0x5054505450545054,0xc4c0c4c0c4c0c4c,0xf0f0a080f0f0a08,0xffff88ccffff88cc,0xdfcc0000dfcc,0xf0cc0000f0cc],[0xfdcc0000fdcc,0xffccaaccffccaacc,0xf0f5f000f0f5f0,0xa00ff000a00ff00,0xfff0fcc0fff0fcc,0xff00af00ff00af00,0xf0fa0f00f0fa0f0,0xff0a5f00ff0a5f0,0xff0ff500ff0ff500,0x55555a5a55555a5a,0xaaf0a0f0aaf0a0f0,0xccccaaccccccaacc,0xf0f05500f0f05500,0xfff0a0f0fff0a0f0,0x88cc000088cc,0xffff5550ffff5550],[0xa0aa0000a0aa,0x88cc88cc88cc88cc,0xf0faf000f0faf00,0xfffffcccfffffccc,0xafaa0000afaa,0xeecc0000eecc,0xa0f00000a0f0000,0xcc44cc00cc44cc,0x55f0f5f055f0f5f0,0xa0f0a0e0a0f0a0e,0x50f050d050f050d0,0xa0f0a0e0a0f0a0e0,0xfaf0faf2faf0faf2,0x50f0500050f0500,0xa0f0a000a0f0a00,0xf0cffcc0f0cffcc],[0x5f5f5f505f5f5f50,0xafafafa0afafafa0,0xf0c0f0ccf0c0f0cc,0xf0f0f0ccf0f0f0cc,0xf0f5f000f0f5f00,0xfcc0fcc0fcc0fcc,0x5050500050505000,0xf5ff0000f5ff0000,0x55f050f055f050f0,0x5f0055005f005500,0x5f0f00005f0f0000,0xf0f0f500f0f0f500,0xf000f030f000f030,0xf0fff0fcf0fff0fc,0xfafafaaafafafaaa,0xafaaaaaaafaaaaaa],[0xf0005000f0005000,0xf5005500f5005500,0xff55aa00ff55aa00,0xffaa5500ffaa5500,0xfffffa50fffffa50,0xfffff5a0fffff5a0,0xffffaa0affffaa0a,0xfff0ffa0fff0ffa0,0xf000f0a0f000f0a,0xf0000000f000000,0x5500ff005500ff00,0xaa00ff00aa00ff00,0xf000ff00f000ff00,0xff55ff00ff55ff00,0xffaaff00ffaaff00,0xffff00f0ffff00f0],[0xff0fff0aff0fff0a,0xfff0aaa0fff0aaa,0xfff0ccc0fff0ccc,0xfff0f000fff0f00,0xaaff0000aaff0000,0xaaff88ccaaff88cc,0x55ff44cc55ff44cc,0xa0a0f0f0a0a0f0f0,0xf0ffa0aaf0ffa0aa,0xf0fff0faf0fff0fa,0xff00ffaaff00ffaa,0xff00fff0ff00fff0,0xff00aa00ff00aa,0x2a2a2a2a2a2a2a2a,0x3232323232323232,0xb0b0b0b0b0b0b0b0],[0xf2f2f2f2f2f2f2f2,0xecececececececec,0xfc00fc00fc00fc,0xfb40fb40fb40fb4,0x3c783c783c783c78,0xc8c0c8c0c8c0c8c,0xff70ff70ff70ff70,0x4c004c004c004c,0x20a020a020a020a,0xa080a080a080a08,0xc040c040c040c04,0xf3c0f3c0f3c0f3c0,0xa0a2a0a2a0a2a0a2,0x33f033f033f033f0,0x3b0a3b0a3b0a3b0a,0x5f4c5f4c5f4c5f4c],[0xa8a0a8a0a8a0a8a0,0xcc08cc08cc08cc08,0xcc80cc80cc80cc80,0xce0ace0ace0ace0a,0xeca0eca0eca0eca0,0xf5c4f5c4f5c4f5c4,0xff4cff4cff4cff4c,0xffc4ffc4ffc4ffc4,0xfff8fff8fff8fff8,0x88008800880088,0xaaa0aaa0aaa0aaa,0xccc0ccc0ccc0ccc,0x22aa22aa22aa22aa,0x30f030f030f030f0,0x88aa88aa88aa88aa,0x8a8a8a8a8a8a8a8a],[0xaa88aa88aa88aa88,0xcf00cf00cf00cf00,0xf0c0f0c0f0c0f0c0,0xffc0ffc0ffc0ffc0,0xff30ff30ff30ff30,0xfff0fa00fff0fa00,0xf5cc0000f5cc,0xffff40ccffff40cc,0xf0ffa0ccf0ffa0cc,0xffffa0b0ffffa0b0,0xffff5070ffff5070,0xfffffaf8fffffaf8,0xccffccccccffcccc,0xcecfcccccecfcccc,0xcfcfcccccfcfcccc,0xef00cc00ef00cc],[0xffff0a0effff0a0e,0xfff5f000fff5f0,0xfffaf000fffaf0,0xa0a0acc0a0a0acc,0xa0ff5f00a0ff5f0,0xace0acc0ace0acc,0xcfccdfcccfccdfcc,0xffccaa88ffccaa88,0xf00aa000f00aa00,0xc0cc40ccc0cc40cc,0xcfccefcccfccefcc,0xf0c5fcc0f0c5fcc,0xf5c4f5ccf5c4f5cc,0xf5f5f5ccf5f5f5cc,0xfac8faccfac8facc,0xfafafaccfafafacc],[0xfcf05cc0fcf05cc,0xfcf0acc0fcf0acc,0x50ff50cc50ff50cc,0x5f5f5fcc5f5f5fcc,0xa5a5a500a5a5a500,0xafafafccafafafcc,0xffff08ccffff08cc,0xffff80ccffff80cc,0xff00ffccff00ffcc,0xafafa500afafa500,0xf0fff5f0f0fff5f0,0xf5f5a500f5f5a500,0xff0050f0ff0050f0,0xff00a0f0ff00a0f0,0xffffa500ffffa500,0xf0c0faccf0c0facc],[0xf0fc50ccf0fc50cc,0xffcc55ccffcc55cc,0xffff44ccffff44cc,0x8cc000008cc,0xffff0f0cffff0f0c,0xff000000ff0,0x44cc000044cc,0x5f4c00005f4c,0x80cc000080cc,0xa0a00000a0a0,0xaf8c0000af8c,0xfffff0c0fffff0c0,0xf5c40000f5c4,0xfac80000fac8,0xcc88cc00cc88cc,0xccaacc00ccaacc],[0xaff0ace0aff0ace,0x50ff50dc50ff50dc,0xa0ffa0eca0ffa0ec,0xfa00fa32fa00fa32,0xff0ff000ff0ff0,0xff50f000ff50f0,0xffa0f000ffa0f0,0x8cc08cc08cc08cc,0xaff08cc0aff08cc,0xf0c0fcc0f0c0fcc,0xf0f0aaa0f0f0aaa,0xc0c0c0ccc0c0c0cc,0xffffa0aaffffa0aa,0xf0faa000f0faa00,0xffff0ff0ffff0ff0,0x44cc44cc44cc44cc],[0x500050f0500050f0,0x50ff40cc50ff40cc,0x50ff50f050ff50f0,0x5500f0f05500f0f0,0xa0ffa0f0a0ffa0f0,0xaaff0a00aaff0a00,0xaaffa000aaffa000,0xf500f5f0f500f5f0,0x55ff050055ff0500,0xa000a0f0a000a0f0,0xa0ff80cca0ff80cc,0xdfdfdfccdfdfdfcc,0x80cc80cc80cc80cc,0xa5aaa5aaa5aaa5aa,0xefefefccefefefcc,0xf0ff0f00f0ff0f00],[0xffff5f50ffff5f50,0xffffafa0ffffafa0,0xffaffaaaffaffaaa,0xff0ffa0aff0ffa0a,0xfffaafaafffaafaa,0xfdfdfdccfdfdfdcc,0xffffefccffffefcc,0xfffffdccfffffdcc,0xfffffeccfffffecc,0xf000fa00f000fa00,0xff00f5f0ff00f5f0,0xff00faf0ff00faf0,0xfff5faf0fff5faf0,0xfffaf5f0fffaf5f0,0xcccccfcccccccfcc,0xf0a00000f0a],[0xaafa0000aafa,0x5500555055005550,0xa0a0a000a0a0a,0xf0aafa00f0aafa,0xffff0000ffff00,0x5000f0005000f00,0xa000f000a000f00,0xa00aa000a00aa00,0xa00aaaa0a00aaaa,0xaff00000aff0000,0xa0aaaaaaa0aaaaaa,0xfaffaaaafaffaaaa,0xcfccffcccfccffcc,0xf050f000f050f00,0xf0a0f000f0a0f00,0xfaa0faa0faa0faa],[0x5000f0f05000f0f0,0x50ff000050ff0000,0xfafff0f0fafff0f0,0x55005f0055005f00,0x5544ffcc5544ffcc,0x5550505055505050,0x5555555055555550,0x55aa55aa55aa55aa,0x5f000f005f000f00,0x5f550f005f550f00,0xf5fff0f0f5fff0f0,0xaa00aa0aaa00aa0a,0xaa00af00aa00af00,0xaa88ffccaa88ffcc,0xaaa0a0a0aaa0a0a0,0xaaa0aa00aaa0aa00],[0xaaaaaaa0aaaaaaa0,0xaf000f00af000f00,0xafaa0f00afaa0f00,0xf500f000f500f000,0xf555f000f555f000,0xff000500ff000500,0xff000a00ff000a00,0xff005000ff005000,0xff00a000ff00a000,0xff0a0a0aff0a0a0a,0xff505050ff505050,0xff55f050ff55f050,0xffa0a0a0ffa0a0a0,0xffaa0f0affaa0f0a,0xffaaf0a0ffaaf0a0,0xffffafaaffffafaa],[0xffff0f0affff0f0a,0xffffff50ffffff50,0xffffffa0ffffffa0,0xfffffaaafffffaaa,0xfffff050fffff050,0xfffff0a0fffff0a0,0xfffff0fafffff0fa,0xfffafafafffafafa,0xfcfcfcccfcfcfccc,0xffcccfccffcccfcc,0xffccfcccffccfccc,0xfffcffccfffcffcc,0xaaffaafaaaffaafa,0xafffaaaaafffaaaa,0xf000f050f000f050,0xfa00aa00fa00aa00],[0xfaf0aa00faf0aa00,0xffffaaa0ffffaaa0,0xf0000000f0,0xffaa0000ffaa,0xfa00fa00fa00fa,0xfff00000fff0000,0x55ff000055ff0000,0xf0f000f0f0f000f0,0xff50ff50ff50ff50,0xffff00aaffff00aa]]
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

def n1_T : Nat := 0x606060606060606
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4]
def n1_QM : List Nat := [1,8,0x10,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 63 2 6 64 0x41 0xfff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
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

def n2_T : Nat := 0x1818181818181818
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [8,0x10]
def n2_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 63 2 6 64 0x41 0xfff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[3,0,6,13,8,7,9,2,12,5,1,4,11]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d2_0 := decStates n2_I wBank 10 8 [0xbf0d5f4702a0b12,0x5afe2d1b1c8d0d85,0x1811ac00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_0 : LevelN true n2_T 2 n2_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 1) rfl rfl (by decide +kernel)
def n2_d2 : List (List Nat) := n2_d2_0
theorem n2_l2 : LevelN true n2_T 2 n2_d2 := n2_l2_0
def n2_x2 := toC16 n2_d2
set_option maxHeartbeats 0 in
theorem n2_len2 : 8 = n2_d2.length := by decide +kernel
def n2_d3_0 := decStates n2_I wBank 10 7 [0x307a3a3d1c1e0b0f,0x687a343c121e3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 8) (nx := n2_x2) (decHints n2_P 10 [0x7806504321]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
def n2_x3 := toC16 n2_d3
set_option maxHeartbeats 0 in
theorem n2_len3 : 7 = n2_d3.length := by decide +kernel
def n2_d4_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4_0 : LevelN true n2_T 4 n2_d4_0 := levelStep_fast (nl := 7) (nx := n2_x3) (decHints n2_P 12 [0x7531b6120b4a90]) n2_cfg n2_l3 n2_len3 rfl (by decide +kernel)
def n2_d4 : List (List Nat) := n2_d4_0
theorem n2_l4 : LevelN true n2_T 4 n2_d4 := n2_l4_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 := lowSearch n2_B n2_l4 (by decide +kernel)

def n4_T : Nat := 0x2828282828282828
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,0x20]
def n4_QM : List Nat := [1,2,4,0x10,0x40,0x80]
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

def n5_T : Nat := 0x2e2e2e2e2e2e2e2e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x20]
def n5_QM : List Nat := [1,0x10,0x40,0x80]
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

def n6_T : Nat := 0x3e3e3e3e3e3e3e3e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x10,0x20]
def n6_QM : List Nat := [1,0x40,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 7 5 3 8 0x1249 0x7fff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x1e0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x8282828282828282
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n7_B n0_B n0_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,0x80]
def n7_QM : List Nat := [1,4,8,0x10,0x20,0x40]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 63 2 6 64 0x41 0xfff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := decStates n7_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0x1e0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0xacacacacacacacac
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,0x20,0x80]
def n8_QM : List Nat := [1,2,0x10,0x40]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d2_0 := decStates n8_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 3 := lowSearch n8_B n8_l2 (by decide +kernel)

def n9_T : Nat := 0xbebebebebebebebe
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n9_B n0_B n0_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,0x10,0x20,0x80]
def n9_QM : List Nat := [1,0x40]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 3 6 2 4 0x555 0xfff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n9_d3_0 := decStates n9_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 2 [0x1e0]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 := lowSearch n9_B n9_l3 (by decide +kernel)

def n10_T : Nat := 0xe8e8e8e8e8e8e8e8
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,0x20,0x40,0x80]
def n10_QM : List Nat := [1,2,4,0x10]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n10_d3_0 := decStates n10_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 0 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 := lowSearch n10_B n10_l3 (by decide +kernel)

def n16_T : Nat := 0x23e023e023e023e
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0x3333333333333333,3,[0,2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n16_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n16_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n16_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n16_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n16_B n6_B n6_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[1]],[1,2,3,4,5,9],[0,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,0x10,0x20,0x200]
def n16_QM : List Nat := [1,0x40,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0,2,4,1,3,5]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d3_0 := decStates n16_I wBank 10 1 [0x18217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 0 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
def n16_d4_0 := decStates n16_I wBank 10 1 [0xe61f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 := levelStep_fast (nl := 1) (nx := n16_x3) (decHints n16_P 5 [0x52103]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
def n16_d5_0 := decStates n16_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 := levelStep_fast (nl := 1) (nx := n16_x4) (decHints n16_P 20 [0x2414514e032e0300,0x212124]) n16_cfg n16_l4 n16_len4 rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 := lowSearch n16_B n16_l5 (by decide +kernel)

def n19_T : Nat := 0x384038403840384
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false),(0x505050505050505,3,[1,3],false),(0x5555555555555555,4,[3,1,2],false),(0xcc00cc00cc00cc,3,[0,2],true)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n19_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n19_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n19_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 2) n19_B n0_B n0_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,1,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(0,0,3)]),(0,[(3,0,2)]),(0,[(2,0,2),(3,0,2)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(3,1,3)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,1,3)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,2,3)]),(0,[(0,0,1)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[2,7,8,9],[0,1,3,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,0x80,0x100,0x200]
def n19_QM : List Nat := [1,2,8,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 17 17 4095 4 12 4096 0x1001001001 0xffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[3,1,2,0,5,14,18,20,19,21,22,17,16,25,24,27],[4,28,29,30,32,33,31,35,36,38,39,34,26,40,23,37],[6,15,42,41,71,51,61,44,43,11,55,62,58,13,74,53],[50,70,67,79,47,80,54,56,57,52,45,8,65,48,60,68],[66,69,63,64,59,73,72,75,49,76,77,78,46,9,81,7],[85,12,10,90,86,82,88,89,83,84,87]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d2_0 := decStates n19_I wBank 10 6 [0x3060c685b168c430,0x3860c20d0cc2e18a,0x5b31c5a30198c61]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 2 [0]) n19_cfg (LevelN_nil true n19_T 1) rfl rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxHeartbeats 0 in
theorem n19_len2 : 6 = n19_d2.length := by decide +kernel
def n19_d3_0 := decStates n19_I wBank 10 26 [0x251f91f253111e2a,0x767062a425490052,0x5c3143b38221220,0x2e07670330b81d9a,0x14b0881983b34318,0x2460a0b662190b6c,0x320a4a12248d2322,0xc92951149214914,0x622cc8141688b343,0xb84c918b84c0a24,0x5b16890661709186,0x5a48580a0b62d1a0,0x5b31cc92731ca85,0xa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 := levelStep_fast (nl := 6) (nx := n19_x2) (decHints n19_P 28 [0x10170b1090811176,0xa06110ba1e08911]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxHeartbeats 0 in
theorem n19_len3 : 26 = n19_d3.length := by decide +kernel
def n19_d4_0 := decStates n19_I wBank 10 64 [0x3b25cf0141409736,0x312e4e2d12e5a360,0x14168503661c7c6,0x526a8f8f8b68f17,0x54660ec29351f816,0x43f0526a0a076149,0x168293539c292d04,0x5014929661493828,0x3225892b229882b4,0x45c4502c564482c5,0xecf05c484b88b62,0x765a2d0765a330d8,0x60ecd85c0ecb18b0,0x1885c4407658218c,0x12224ac88488b85b,0x68b8629731844958,0x5272847e273207e2,0xb44c1631c3e0a31,0x139cb414168983c,0x20564502456c78f8,0x7264c82d4807c8a6,0x6c90fb223e599324,0x61f6547d941f64c7,0x44e009424ecb8fb2,0x22cb85c494b81419,0xc2e17028459324c,0x649c5b2e16cc72e3,0x64c218cc4ccc1105,0x1416]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 := levelStep_fast (nl := 26) (nx := n19_x3) (decHints n19_P 215 [0xb400010ab3333e0,0x2080001110006063,0xb306bbb7e0221e02,0x70cb1b11138b007,0xc03c0033130102b0,0xb103c1e011a3b004,0xb4b30119101e102,0x262a70db30111912,0xb3e0eb00e5c22316,0x13128b283031200f,0x3036c13031305c32,0xc121119b5327b12,0xb010ab1110110c11,0x2c8c7c031c0303b9,0x4c6c0001115b8c0,0xbfb01100226c6c1e,0x33004b7c00e]) n19_cfg n19_l3 n19_len3 rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
def n19_x4 := toC16 n19_d4
set_option maxHeartbeats 0 in
theorem n19_len4 : 64 = n19_d4.length := by decide +kernel
def n19_d5_0 := decStates n19_I wBank 10 74 [0x25cbc971f0ec972f,0x4c1d8a05ccc8f028,0x40788b140b802140,0x60a0a04c0a0a05c2,0x4943b0a4b4160a4b,0x149382414978fc14,0xc3c2e2603c2e050,0x64c82c5e3f02c5e2,0x3b2e6687801058b,0x3607658360765c4c,0x3b2f1983b2f0ec7c,0x18765c008765a0a0,0x62246c891f66c744,0x4090fc5ece8db383,0x47c14260b8b4260b,0x1711036170d83c73,0x1e1e3986c2c0506c,0x245e4c8245ecf8f3,0x791b1e23078010,0x48f8284c939903ed,0x4168bc5a1f22c7d2,0x6940fb4436d08b82,0x1f1987ca11f2287,0x60a0fb463e598f91,0x42e2d4748a1b6905,0x63c2e0f1163c2196,0x1410cb8881e16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 := levelStep_fast (nl := 64) (nx := n19_x4) (decHints n19_P 1365 [0x82332607002c0,0x20220080b09c7e07,0x12123e11e03e103e,0x11e01011011102e,0x2e1011001110011,0x202102e1011e01e1,0x1e12202121222022,0xe202e21100110330,0x1104e11e01e13331,0x1e15e010323201,0x1131135e13d4e101,0x3b0201100b0a1110,0x110110011102b322,0xfe04b3e01c2e0100,0xf2b00f6b0009b06,0x6b0bb7b03229020,0x110011001001011,0x1315b33e08b04b2e,0x100015b110111010,0x5b3320111010101e,0x2115b1001111e010,0xf22b230ac5d0024d,0x206d1db23bc00210,0x3e202e2cb1327d20,0x2533e11e01e12323,0x100551113e0113,0x11e0101123321e01,0x11e011010110110,0xe106fb0101131311,0x1011233205e1cc5,0x10011011001e11e,0x10101cdcfb0700,0x8c3e02c4b112e09c,0x11010001101000,0x351e08d0dc000110,0x51e07c5000100153,0x103e11e02e103e15,0x100100100123326e,0xc0c9e0eccbec9d00,0x202e208fe020fece,0x7fe11e01e123233e,0x30f21e011101100,0x11b11231b36b232,0x11010010111010,0x434300ad04441101,0x1012e0bdfc2e0,0x311322233532211,0xd11252151e20940f,0x3e122203e23337bc,0x2e21212021e11e0,0x1223e10303001102,0x1010121211101110,0x1105e10101113e01,0x321e011101102e10,0xe01e123233e23222,0x2203e23222321e11,0x250f21e11e03e12,0xdd202cd011d2300d,0x23233e202e29d132,0x23222321e11e01e1,0x21e11e01e122203e,0x3e122203e232223,0x1e231b323221e11e,0xf013312221b121b,0x101015dbc1103b6,0x2323e0ed0110011e,0x1e02e101e1001e13,0x2203220111001101,0x2121202202223032,0x1103301e122020,0x800bd05c00323211,0xe02c00011012e010,0x10808b001010afc2,0x1e11e04e101102e,0x6e103e105e10111,0x11e03232001e11e,0x1d000112e09b2e01,0x1014e032322ddb2d,0xe25b2125b20116e0,0x70fac6d32235b31,0x6c002231311103b,0x1011e03232008d,0x20271e01001009c,0x322202220221212,0x3e10303001103223,0x223431e242214222,0x3131109080fbb0d3,0x1032321110101221,0x11103e101113e011,0x13e0103232111010,0x6e103e104e101011,0xab2d90f3e01e11e0,0xe101106e102fe02d,0x111011e011101105,0x10011101b331010,0x14ca0f1222111b1,0x13e011001103030,0xebc0fb0f3330013d,0x7fe07c2e021e0d0f,0xf0fe0f000ad00020,0xe01cc0001333fd3c,0x1f1011011030034,0x4401017e022211f1,0x32342e100]) n19_cfg n19_l4 n19_len4 rfl (by decide +kernel)
def n19_d5 : List (List Nat) := n19_d5_0
theorem n19_l5 : LevelN true n19_T 5 n19_d5 := n19_l5_0
def n19_x5 := toC16 n19_d5
set_option maxHeartbeats 0 in
theorem n19_len5 : 74 = n19_d5.length := by decide +kernel
def n19_d6_0 := decStates n19_I wBank 10 22 [0x7c291f14078501f,0x43e1d8f82c3e1e,0x787e1f4747d1c1f,0x243e360f0d83e4c,0x47c991f2d07c071f,0x283e008f9cc3e08,0x431e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l6_0 : LevelN true n19_T 6 n19_d6_0 := levelStep_fast (nl := 74) (nx := n19_x5) (decHints n19_P 807 [0x22260f2220222323,0x333233321e312221,0x1e14e3233323332,0x1291f3c20723e11e,0xc2b11e0190133312,0x203300307200a011,0xf8b6e010600011e0,0xb5e06b7e021f4b21,0x21313121000bb007,0x31f2e140f1110111,0x1102e1ab3e19b2e1,0x2022232303e11e01,0x22e0f22233350f22,0x1e1326e322e32302,0x353522e10c4bdbcb,0x60bf0f7c2e011121,0xe1eb51102cfb1100,0x1010011091fd52,0x21001dc0106b0cc,0x1f7e070f20130330,0x11003e1001001e13,0x100113e011e010a0,0x221222333fc32301,0x2ae3230222022212,0x1331122e11e03e13,0x1f04e101130f2113,0x3e102e1b0f01e1a,0x201110111e0105e1,0x11e090f200303300,0xc41fac6e010003d0,0xfc331e07bee041f0,0xe0eb0ed333b1f3e3,0x212221e32309b4d3,0x1e3022201f222122,0x3332333233322e32,0x23331e11e03e1332,0x1d01072c1fcd2121,0x32301dd11e012cfb,0xd222333bd2220222,0x323e325e32302228,0x231e1ac8b0dbc1e1,0x21222022202223b3,0x1e13329e321e3122,0x2e131213124e11e0,0x3e18c2e151f3e1ed,0xe11e02e1010111ad,0x30d0f02030302002,0x7e061fcb61fbc3e0,0x5d11e0d1fc0f001,0x1312102e10007dde,0x3e103e1314c1213,0x103e111f101e1f1,0x1d03e101102e11e,0x213080f022e10011,0x1001010010013030,0xdde0100108c4e02e,0xf024e071fdb71f0,0xe0cc1e0303020301,0xf09d01000a0f01d,0x43e14d410dd10002,0x21342101c2b1181f,0xbb007d001dc00134,0x110110068006d9c0,0x32e0fd051f1112e0,0x2e30ab81f01e3f1f,0x33b]) n19_cfg n19_l5 n19_len5 rfl (by decide +kernel)
def n19_d6 : List (List Nat) := n19_d6_0
theorem n19_l6 : LevelN true n19_T 6 n19_d6 := n19_l6_0
def n19_x6 := toC16 n19_d6
set_option maxHeartbeats 0 in
theorem n19_len6 : 22 = n19_d6.length := by decide +kernel
def n19_d7_0 := decStates n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l7_0 : LevelN true n19_T 7 n19_d7_0 := levelStep_fast (nl := 22) (nx := n19_x6) (decHints n19_P 28 [0xb3938b4b33b37b6b,0xb2bacb9b360beb3b,0x3c74c0c1c8dba]) n19_cfg n19_l6 n19_len6 rfl (by decide +kernel)
def n19_d7 : List (List Nat) := n19_d7_0
theorem n19_l7 : LevelN true n19_T 7 n19_d7 := n19_l7_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 8 := lowSearch n19_B n19_l7 (by decide +kernel)

def n21_T : Nat := 0x3ca03ca03ca03ca
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n21_B n2_B n2_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,8,0x40,0x80,0x100,0x200]
def n21_QM : List Nat := [1,4,0x10,0x20,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d5_0 := decStates n21_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 2 [0xafe0]) n21_cfg (LevelN_nil true n21_T 4) rfl rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 := lowSearch n21_B n21_l5 (by decide +kernel)

def n26_T : Nat := 0x99f099f099f099f0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,0,8)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0x3333333333333333,3,[2,3,0],false),(0xcccccccccccccccc,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[3,0,1],false),(0x5555555555555555,3,[2,3,1],false),(0xf000f000f000f00,3,[0,1],true)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n26_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n26_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n26_B n0_B n0_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[0]],[4,5,6,7,8,11,12,15],[0,1,2,3,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x800,0x1000,0x8000]
def n26_QM : List Nat := [1,2,4,8,0x200,0x400,0x2000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[2,4,0,1,3]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d5_0 := decStates n26_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 28 [0x2321141141e02332,0x1001323123]) n26_cfg (LevelN_nil true n26_T 4) rfl rfl (by decide +kernel)
def n26_d5 : List (List Nat) := n26_d5_0
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := n26_l5_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 := lowSearch n26_B n26_l5 (by decide +kernel)

def n29_T : Nat := 0xace8ace8ace8ace8
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x4444444444444444,3,[2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n29_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n29_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 2) n29_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n29_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 8) n29_B n8_B n8_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[3,5,6,7,10,11,13,15],[0,1,2,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,0x20,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n29_QM : List Nat := [1,2,4,0x10,0x100,0x200,0x1000,0x4000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[2,0,1,3,4,9,12,6,5,10,11,7,8,13,14,16],[15,22,19,17,20,18,21]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d3_0 := decStates n29_I wBank 10 8 [0x3b0a4c4e80ec2931,0x2a563a950524c748,0x430548d3210d2b2,0x2543c219440a99]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 2 [0]) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxHeartbeats 0 in
theorem n29_len3 : 8 = n29_d3.length := by decide +kernel
def n29_d4_0 := decStates n29_I wBank 10 18 [0x270ec292d0ec2925,0x765a748524e74052,0x610c8d272347cb40,0x24c2182a5c0d02a5,0x47c8e1f1747c4305,0x1443e740f8b43e94,0xe91f10ca227]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 := levelStep_fast (nl := 8) (nx := n29_x3) (decHints n29_P 66 [0x8324330022870033,0x1491341313270b04,0x214419a1e0331133,0x50a31411b2423424,0x24614]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxHeartbeats 0 in
theorem n29_len4 : 18 = n29_d4.length := by decide +kernel
def n29_d5_0 := decStates n29_I wBank 10 12 [0x47c3c1f0a47c2917,0x1683e000b82a3e1d,0x7c431f0687c9917,0x862e0a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 := levelStep_fast (nl := 18) (nx := n29_x4) (decHints n29_P 226 [0x1e20b41b42323e0,0x6b4231001281e21e,0x222332721e0227b4,0x338b224144b13443,0x2510013343433434,0x873e252e02344322,0x6101344311022016,0x1311e0113b2b111,0xe01011e05e11e33e,0x222522344322252,0xe21e32321e01e23e,0x202000116161111,0x1331e12b13443110,0x9449b34432022e03,0x242ab435b1413411,0x3113b6e141e3433,0xa44bb7e]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxHeartbeats 0 in
theorem n29_len5 : 12 = n29_d5.length := by decide +kernel
def n29_d6_0 := decStates n29_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 := levelStep_fast (nl := 12) (nx := n29_x5) (decHints n29_P 28 [0x314b3b1512b10121,0xb5b328726321b2a9,0x30]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6 : List (List Nat) := n29_d6_0
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := n29_l6_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 7 := lowSearch n29_B n29_l6 (by decide +kernel)

def n38_T : Nat := 0xfa5cc000fa5cc
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,0,8),(4,0,16)]
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := [(0x3333333333333333,8,[0,3,2,4],false),(0xcc00cc00cc00cc00,4,[4,0,2],true),(0x5555555555555555,6,[1,3,4,2],false),(0xffff0000ffff,6,[2,0,1,3],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xcccccccccccccccc,7,[4,3,2,0],true),(0xcc000000cc00,3,[0,2],true),(0x330000003300,3,[0,2],true),(0x55005500550055,3,[1,4,2],false),(0xaa00aa00aa00aa,3,[1,4,2],false),(0xf0f00000f0f0,3,[0,1,3],false),(0x505050505050505,4,[1,3,4],false),(0x2222222222222222,5,[2,3,4],false),(0x555500005555,3,[1,3,2],false),(0xaaaa0000aaaa,3,[2,1,3],false),(0x1111111111111111,4,[3,4,2],false),(0x101010101010101,3,[3,4],false),(0xf0f00000f0f,3,[1,3,0],false),(0x4444444444444444,4,[2,3,4],true),(0x8888888888888888,3,[4,3,2],true)]
set_option maxHeartbeats 0 in
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n38_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 10) n38_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 1) n38_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 2) n38_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 10) n38_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n38_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n38_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n38_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 1) n38_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n38_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n38_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 3) n38_B n8_B n8_L (by decide +kernel)
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(2,1,3)]),(5,[]),(0,[(1,1,3)]),(6,[]),(7,[]),(0,[(3,1,3)]),(8,[]),(9,[]),(0,[(2,1,3),(3,1,3)]),(10,[]),(11,[]),(12,[(3,0,1)]),(5,[(2,1,2)]),(0,[(0,0,1),(2,1,2)]),(0,[(1,1,3),(2,1,2)]),(13,[]),(14,[]),(15,[]),(12,[(0,0,1)]),(5,[(0,1,2)]),(16,[]),(17,[]),(12,[]),(18,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(5,[(2,1,3),(2,2,4)]),(5,[(2,1,3),(1,2,4)]),(2,[(1,1,2)]),(5,[(0,1,3)]),(4,[(1,2,3)]),(5,[(2,2,3)]),(12,[(3,1,2)]),(5,[(2,2,3),(2,1,4)]),(0,[(3,1,3),(2,0,2)]),(0,[(2,0,2),(1,3,4),(3,1,3)]),(0,[(2,0,2),(2,1,4),(3,1,3)]),(0,[(3,1,3),(2,0,2),(1,4,5)]),(5,[(1,2,3)]),(5,[(1,2,3),(0,1,4)]),(0,[(3,1,3),(0,0,2)]),(0,[(3,1,3),(0,0,2),(1,4,5)]),(0,[(1,2,3),(3,0,1)]),(0,[(3,1,3),(1,2,4)]),(0,[(3,1,3),(2,0,4)]),(0,[(2,1,3)]),(0,[(1,2,3),(2,1,4)]),(12,[(2,1,2)]),(4,[(2,1,3)]),(5,[(3,0,2)]),(5,[(1,0,2),(3,0,2)]),(12,[(2,0,2)]),(4,[(1,1,3)]),(5,[(1,0,2)]),(0,[(2,1,3),(1,2,3)]),(0,[(3,0,1),(1,3,4),(1,2,3)]),(0,[(2,1,3),(2,1,2)]),(0,[(1,0,3),(0,1,4),(2,1,2)]),(5,[(2,1,2),(2,1,3)]),(0,[(0,1,3)]),(0,[(1,2,3),(0,1,4)]),(0,[(2,2,3),(2,1,4)]),(0,[(1,0,3),(0,1,4)]),(0,[(2,0,3),(2,1,4)]),(5,[(3,0,3)]),(5,[(1,0,3)]),(5,[(1,0,3),(3,2,4)]),(5,[(1,0,3),(0,2,4)]),(0,[(2,1,2),(1,3,4),(1,0,3)]),(12,[(2,0,1)]),(12,[(1,0,1)]),(5,[(2,2,3),(1,0,4)]),(0,[(2,1,3),(2,0,2)]),(0,[(2,1,3),(2,0,2),(2,4,5)]),(5,[(1,2,3),(3,0,4)]),(0,[(2,1,3),(0,0,2)]),(0,[(0,0,2),(1,3,4),(2,1,3)]),(0,[(0,0,2),(2,1,4),(2,1,3)]),(0,[(2,1,3),(0,0,2),(2,4,5)]),(0,[(2,1,2),(1,3,4)]),(0,[(0,1,2),(1,3,4)]),(0,[(2,0,3),(0,1,4)]),(0,[(3,0,1),(1,3,4)]),(0,[(0,0,1),(1,3,4)]),(0,[(1,1,3),(3,2,4)]),(2,[(1,1,2),(3,3,4)]),(4,[(1,2,3),(3,1,4)]),(12,[(1,1,2),(3,0,3)]),(0,[(1,1,3),(0,2,4)]),(12,[(1,1,2),(0,0,3)]),(4,[(1,2,3),(0,1,4)]),(0,[(1,1,3),(3,2,4),(2,0,2)]),(0,[(1,1,3),(3,2,4),(0,0,2)]),(19,[]),(5,[(3,0,2),(1,0,3)]),(5,[(3,0,2),(1,0,3),(3,2,5)]),(5,[(3,0,2),(1,0,3),(0,2,5)]),(5,[(2,1,2),(0,1,2)]),(5,[(2,1,2),(2,1,3),(2,2,5)]),(5,[(2,1,2),(2,1,3),(1,2,5)]),(0,[(1,1,3),(0,0,4)]),(12,[(1,1,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(1,1,3),(2,0,2),(2,4,5)]),(0,[(2,0,2),(1,3,4),(1,1,3)]),(0,[(0,0,2),(1,1,3)]),(0,[(1,1,3),(0,0,2),(2,4,5)]),(0,[(0,0,2),(2,1,4),(1,1,3)]),(0,[(0,1,3),(2,2,4)]),(0,[(0,1,3),(1,2,4)]),(0,[(0,1,3),(2,0,4)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(1,2,3),(0,0,1)]),(0,[(3,2,3),(2,0,4)]),(0,[(2,2,3)]),(0,[(2,2,3),(3,0,1)]),(0,[(2,2,3),(1,0,3)]),(0,[(2,1,2),(1,3,4),(1,2,3)]),(0,[(1,2,3),(0,1,4),(3,0,1)]),(0,[(1,2,3),(2,1,2)]),(12,[(1,0,2)]),(0,[(2,0,3),(1,2,3)]),(0,[(2,0,3),(2,1,4),(1,2,3)]),(0,[(1,0,3),(1,2,3)]),(0,[(0,2,3)]),(0,[(0,2,3),(2,1,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(2,0,4)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(0,[(0,1,2)]),(0,[(1,0,3),(0,1,2)]),(0,[(2,1,2),(0,0,1),(1,3,4)]),(0,[(0,1,2),(3,0,1)]),(0,[(2,1,2),(3,0,1)]),(0,[(1,0,3),(2,1,2)]),(0,[(2,1,2),(2,0,3)]),(12,[(3,0,1),(1,2,3)]),(0,[(0,0,1),(1,3,4),(2,1,2)]),(0,[(3,1,2)]),(0,[(3,1,2),(1,3,4)]),(0,[(3,1,2),(2,0,4)]),(0,[(0,0,1),(1,1,2)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,0,3)]),(12,[(2,0,1),(1,2,3)]),(0,[(2,0,3)]),(0,[(0,0,3)]),(12,[(3,0,2)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,3,4)]),(0,[(2,0,2),(2,1,4)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,3,4)]),(0,[(0,0,2),(2,1,4)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[2,3,6,7,8,10,13,15,16,17,18,19],[0,1,4,5,9,11,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t := mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,0x40,0x80,0x100,0x400,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n38_QM : List Nat := [1,2,0x10,0x20,0x200,0x800,0x1000,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 162 162 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_P : List (List Nat) := [[8,15,1,2,25,11,22,9,20,4,27,21,28,5,14,0],[12,30,3,57,29,33,26,35,90,52,16,91,53,75,37,56],[98,23,18,34,126,47,58,95,63,74,68,51,32,24,17,6],[92,70,106,134,71,54,31,89,187,168,190,164,236,198,72,166],[173,374,36,165,162,207,170,182,206,201,305,408,88,43,152,228],[193,191,183,186,204,213,291,296,304,309,377,293,366,1498,217,229],[178,185,171,169,181,176,192,230,208,226,232,76,248,249,237,265],[275,329,343,298,445,664,69,150,188,174,184,189,234,452,273,360],[451,425,247,260,338,290,315,288,284,279,362,356,344,323,297,352],[363,357,294,364,405,414,415,476,439,458,702,19,163,167,196,172],[177,231,235,199,225,209,222,216,227,271,642,700,348,365,371,423],[456,701,246,239,250,263,264,266,272,285,278,340,345,311,351,312],[335,322,332,358,342,375,339,355,367,384,395,413,419,418,404,567],[474,477,493,453,437,509,602,549,663,65,73,1506,60,38,140,220],[175,180,179,202,195,197,233,200,143,361,259,268,267,314,326,281],[292,346,295,303,306,307,310,347,337,317,372,325,373,299,394,400],[416,446,409,553,578,677,436,449,454,457,669]]
def n38_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n38_d2_0 := decStates n38_I wBank 10 7 [0x4063003a0784a60,0x1801c09006301d42,0x88e03180a309006,0xe43830068d29082,0x134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l2_0 : LevelN true n38_T 2 n38_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n38_P 1 [0]) n38_cfg (LevelN_nil true n38_T 1) rfl rfl (by decide +kernel)
def n38_d2 : List (List Nat) := n38_d2_0
theorem n38_l2 : LevelN true n38_T 2 n38_d2 := n38_l2_0
def n38_x2 := toC16 n38_d2
set_option maxHeartbeats 0 in
theorem n38_len2 : 7 = n38_d2.length := by decide +kernel
def n38_d3_0 := decStates n38_I wBank 10 75 [0x408f34062030bc68,0x1c02401836340620,0x1848389a02400871,0x69892020905b1900,0x29a00703c2532014,0x2614812930050742,0x32006d094985284a,0x100c80000240080,0x1c0040320004090,0x480201c0100c8001,0x441018c864882031,0xc6801048018c805,0x380f00c8019c1e0,0x18d009048031a01a,0x298ea018d00c8480,0x80c6805431018d0,0x3094e9600c680743,0x100006400380500c,0x640101c018c80184,0x5180c6411c07018,0x29400164800c6401,0xa80a4b002072120,0x1e70010390e02940,0x4c86501e540381d0,0x5c24008e00f84c07,0x4801b431008e02,0x94a011c00b1a031,0x8c83682e011902,0x41b404008c805996,0x70047033004008c,0x3200834090641b4,0x70038eb2c008d389,0x251848700041c090,0x13028c4760145100,0x63b924691dc921a0,0x13b8b0768ee4907,0x7783a58004a82c0,0x703b0202a3500015,0x21088e7003811290,0x4938068098706200,0x40c049320603f8,0x341c1a0271a03834,0x4c8009202c1c0032,0x403404cc86582e09,0x19a64268040e4c87,0x1068]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 := levelStep_fast (nl := 7) (nx := n38_x2) (decHints n38_P 35 [0x6f000f90f90f080f,0xf40f16f00f00f1,0xe04090f0ed80f40f,0x6f40f080f00f0041,0x4ed0ed042]) n38_cfg n38_l2 n38_len2 rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxHeartbeats 0 in
theorem n38_len3 : 75 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n38_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 75) (nx := n38_x3) hs n38_cfg n38_l3 n38_len3 rfl
def n38_d4_0 := decStates n38_I wBank 10 192 [0x28b7348d20516e69,0x1a8040903f3503e0,0x6018789b0040e03f,0x185e3611e2f1702,0x7168010c45e3c016,0x3a0b00105e7217c5,0x31444c360602485e,0x261b0410184c3a00,0xe00c261d0ea018,0x4c360065300c2622,0x1a90184c3607a030,0x1e6c00cb80184c44,0x4b81891e5c02c102,0x6c6c0c88f2e0b047,0x80306c6c014250,0x3836270481486c78,0x6c6a128240d8d46,0x50021206c7800c24,0x102d0d8d45406c5,0x20d01b1b09a0d8b8,0x100cc968081b1b00,0x202030100cc0205a,0x30a26c0102d100c,0x194e030a2884b0,0x6144d81400c289b,0x2886ac06144d8d50,0xc061b0032e40614,0x61500c06220220,0x180c44050030186c,0x1200f030e80187c0,0x10e2740980f030e8,0x1c4b8120e25c0100,0x9b06d010713604e,0x3601e67954030107,0x706c7244088098e4,0x5b194344b89a0186,0x62689a5b13408098,0x2024174bcd82716,0x4082200804c42041,0x4407820880141310,0x121581e08220090,0x4410440266702066,0x2c5f040d4058021,0x1a8080c01304104,0x18026082200b0c01,0x72a4ca0795255014,0x4d0000f094d80f81,0x53603a129680f094,0x2d00025363580004,0x129b1ae00025363,0x1c11840129b02300,0x26a1e025270c0129,0xa0c84a6c00c1909,0x4252680a0384a6c0,0xe1293857094b811,0x438094d43504a4e1,0x16129384a0949c13,0x4253600a0d84a6c0,0x3005010253600800,0x267919846010253,0xca02826791b008,0x194454c09a0781a4,0x200406a081f03c0d,0x58620101a820102,0x5410081c00406a08,0x6e034e4058b00101,0x2660c07f034e41b8,0x161b81a660103703,0xd330081801a660,0x141c0b8063281618,0x136031a4790b8063,0x1910050f4031a40a,0x58063482a0f02c0,0x31b0280580636014,0x403240040580,0xb8000100c84064,0x642008000040321,0x20192001800010,0x1453008063281c00,0x40319404008063,0x18aa02004031902c,0x19409104063a0820,0x103c032201c07806,0x268001200c6c0681,0x401024018d81200c,0x1880c4d01c31018d,0x2018d205862031b0,0x302422019100184,0x4031a41502806348,0x522a014031a41202,0xa018d239814031,0xc8802c15018d80d,0x3a031a40301c1d0,0x189a0583a031b003,0x2201c000063a1a00,0xc8400c1900006,0x23800031b00301c0,0x18d810800031d0,0x6c12800018d81e80,0x40000c8809c00018,0x1a038c2031b00303,0x46519c062e0c2031,0x680e00c653cc1c01,0x6328060e00c650,0x501a070063a0100e,0x1e80313409070063,0x1012018d83100c4d,0xc6c00c19018d20,0x19086880c4d01019,0x1c06360061c80e0,0x31b04401c0636050,0x1080e032203201c0,0x6018ca2380c4d00c,0x3134f50189a0404,0x6348065380c69134,0x324006328065300,0x21a00c4d11006268,0x940313]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 := n38_g4 (decHints n38_P 158 [0xf790df00ad0df32f,0x2f041fcc90f4af90,0x6f1b01b062f052f4,0xf51f00b0a016f1b1,0xf6d0dfdd0df36f00,0xf0d3f0700070800,0x6eb40f80f080f40a,0xf816f080022440f0,0xf46fb0f82f82f72,0x4000b0b550f282fb,0xf20092fed042f41f,0x56f4004e3f56f61,0xf92fc0f5afa2f2e,0xf5af71fe3ff3f0c,0x4f290f1b081fdd00,0x61f6dd081f004f20,0x446fdb2ffdb2f04,0xf02c0f04f04f92f2,0x20f3f061f071f061,0x202b2ffd22790dfa]) (by decide +kernel)
def n38_d4_1 := decStates n38_I wBank 10 192 [0x34450189a2700c4d,0x9a4e00c4d09c062,0x24032e0063486403,0x7c031a4032e4063,0x18d20181c031a403,0x1038018d8018420,0x400c6c3d8a7018d8,0x18121580c8802c5,0x18d86494c031b0,0x6c3d8b9018d86497,0x700c6c0243e018,0x6360161080c6c01,0xb068063607a0d0,0x7a031b0270100636,0x52019016031b0090,0x829420161880414,0x10480a4e80582e0,0x49a403010240a510,0x13870149e0690282,0x1320060207014a20,0x40e4293202e0985,0x27400c040e429420,0x7026b5e55010cd0a,0xd2108b400844211,0x6020e86a4c4422e,0x1603ce8022644e0,0x40070740203d2013,0x1e55084070080f4,0x3cd81982a079d048,0x1d03ce80f82a0,0x7a40110640003d20,0x1e74038110000,0x72e03e0001e6c0cc,0x740980703ce83381,0x44881e740380703c,0x7503caa2681e5509,0x22701e551540f2a8,0x807c0f3288a0795,0x7994f707c0f328,0x58198f6079d0080a,0x7b03cd80f8f6079,0x1e6c0247503ce8d8,0x121981e740242a0,0x48f8270120f81e6c,0x16d9138046c49c1,0x5c7a2c8080726666,0x14d99647734cb23,0x400a6d4b2003684e,0x49000400090024,0x40ee011c40400424,0x8e403a68011d01,0x10e000009207c800,0x11d06d000023a00,0x7d040011d0cc000,0x190092049040011d,0x4a501c023a002070,0x2601194920600238,0xe0020ae011d0681,0x242a00904070ae01,0x1980b01002330100,0x2174011d02c01002,0x4400800870012400,0x1009080281215004,0x103802480060200,0x25500422104e8020,0x6805868209982310,0x5b7104e805b6c209,0x27402c01104e800,0xe8023704608c091,0xc04120cc0237224,0x9074011ba120e80,0x2cb805b765c01001,0x3c78010eb2e0007,0x8340e03c9000467,0x981e391940f1680,0x2168340681e35066,0x3c00209048780702,0x215c242e0020c848,0x2072121a8a3090b,0x4010243506812168,0x340486c268242e05,0x18080084888010,0x1d0c4f00082a189e,0x418968760c4b8008,0x4f0c4d4020624e09,0x418969350c4b4058,0x312e0160b8626a13,0x47802c680c4d8368,0x20e044740041d08,0x2227010150446a0,0x146a0042a088f01a,0xd2000146a024fb0,0x700a388d2100146a,0x164230700a388020,0x28b2de814596f00a,0x14696fc0a2cb7c0,0x504634814691a401,0xd00a35012150146,0x20ee59350772c812,0x138323b8b4770e85,0x70060226c6a01136,0x4e54168a81d1503,0x480b704b8023805c,0xb4690f80e0004b3,0x6e9b968d21d06069,0x2784e0152d26e3a0,0x345283a5c00c7607,0x26a09c1d2d1aa0e9,0x60203a6a02c1707,0x1d3c0020703a780,0x21c22a80a07]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_1 : LevelN true n38_T 4 n38_d4_1 := n38_g4 (decHints n38_P 236 [0x3f0a2f6af0eb0fd2,0x6f62f052f007af0d,0x8afbc0df02c0df05,0x2d0df00dc0dfd0f0,0xaf066f436fc2f9af,0x76f5000550baf50a,0x41b10f9afaaf000,0xcaf86f91fcaf86fa,0x60df96f760df20f2,0xf220f5c86f0e1b08,0x20bd0df032f11b82,0x80f5af0e3fe0fa1f,0xa0fa6ffd0df64022,0x91f5c2c20d2f2002,0xf2245e0f400a0f22,0xf00d2f00108004a6,0x7af1456f04004a2,0xaf426f3d0df70007,0x2f6eb4d0df601b46,0x1fa1fa1f1dbc0f69,0xd0dfe0f6f3fa1f47,0x6b6f81f40f19af06,0x8af06cc4001460dd,0xf404f5b8bc0df064,0x4ed2ed2ed04f7d0d,0xd0df8844af2c6fed,0x8855660a0b0b36fd,0x3dbdb5c25db40b45,0x20fb0f]) (by decide +kernel)
def n38_d4_2 := decStates n38_I wBank 10 161 [0x44003a0225200074,0xc0108400481240,0x6040740601c080e4,0x80a8490405508c1,0x49702307c2036124,0x1d8b8308ec5c0053,0x8ec780c8762e088,0x1809c070c25a00c2,0x71485c064a42e088,0x4673c0de339680,0x4038712a81c2a828,0x3a002070387408c1,0x107c782700800838,0x351ac0c9681870cb,0x4010193500816832,0x800c04004194405,0xca200301404065,0x38041d85500c4601,0x6039d1c41f00a651,0x4c041f8039980111,0x2d01cc40205a039,0x30131c4ef01cb802,0x41834830e2964230,0x24233b418348460f,0x500c1a4232ec183,0x1468268683413423,0x1980b934457189a2,0x55c70d09a161964d,0x4b8409f45c0d1c82,0x2e6c09c572e08e2b,0x6070ae7800c041,0x4472d00816a746a,0x4252970441a89c1,0x1845098ac2a84c56,0x66131d00807c263,0x247c0283e131b005,0xbe9d9701f1349ce,0x14382d0081c8706a,0x706a0b0040e0d42,0x5010098546602434,0x4c6e330120b8546,0x38dc5a17c6e2d010,0x4f09c01808371a82,0x38b06a240582d04e,0x270120b9fa6a02c1,0x40aa4e72c7c02394,0x11cd27016e61382,0x2026460204404ccc,0x113d270167e1383,0x209c2703e4e7387c,0x84e010442708a1,0x1093350107f13832,0x1a8030389d350060,0x508807168040b40e,0x5c21350580201c6,0x69a8030102135016,0x13808169a8040dc2,0x301037351761b928,0x249b0131fc493a00,0x2026249900417c,0x5c011cf2e0167797,0x20d01c1b09a0e0,0x10e0f00081c1c1e,0x3010010e110138,0x2151e0010382a3c,0x4f0190022c1e0370,0x24170ad101800215,0x35c0905c2b4400a0,0x20da0717004740b8,0x4903a008009467,0x2625c0ddd12e016,0x7c01361fc009703,0x9b00407c0136050,0x5888009b00b0a00,0x4004d81e808009b0,0x3697027268b82500,0x3604e020d06c0c8,0x50101f36064058d,0x60f9b0460101f360,0x5819016e91b0053f,0x40b0a0d802816141,0x86c0140b110d831,0x4e968086c18c0b1,0x74043600a1e8086c,0x1b005128043608c1,0x60da021304612804,0x24343600a048686,0xc040040e441e0,0x722003014040391,0xc46010]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_2 : LevelN true n38_T 4 n38_d4_2 := n38_g4 (decHints n38_P 189 [0xdf6fde2f1b96f1b,0xa2790df20022000e,0x1f472f01b96f4562,0xf0e0df400c2661fa,0x708b2fe2f86f7d0d,0xad0df25db6f07000,0x6daf725d5dbd0df,0xcaf6291fe2f00440,0x3801d6f0db0aaf05,0xf14f88000f2fdb80,0x413b90c6fd6f88da,0x41f0100b0b40b451,0x5c01b542feb0a055,0x2f0a2d0df066fa06,0x4af0dd0dfa4d0dfc,0x50f004a6f0aa5f2f,0xc0dff2f651f6d0df,0x46790dfa550564a2,0x44010fc2f444c01b,0x86605c44a0f0840b,0xaaa4014f]) (by decide +kernel)
def n38_d4 : List (List Nat) := (n38_d4_0 ++ (n38_d4_1 ++ n38_d4_2))
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := (LevelN_append n38_l4_0 (LevelN_append n38_l4_1 n38_l4_2))
def n38_x4 := toC16 n38_d4
set_option maxHeartbeats 0 in
theorem n38_len4 : 545 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n38_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 545) (nx := n38_x4) hs n38_cfg n38_l4 n38_len4 rfl
def n38_d5_0 := decStates n38_I wBank 10 192 [0x8b73a8143d16e79,0x17454028b73c8a60,0x6006031286d115d3,0x1094370024a9287,0x7938030183f36806,0x2e8060207e6e0103,0x575006400da6c200,0x2b85878974113c4b,0x60c80b758f825baa,0x581a2f1b82f178b,0x30d45e370622f168,0x8bc7c04c5e2f01,0x63e00a058bc7c02c,0xb0402f370c6058b,0x179b0030402f370,0x3c1801a179d80504,0xb0082f3b0e8179,0x4179d0490082f3a,0x42f2e06217978010,0x30179786e0bcbc9d,0x370bcbc4985e5e1,0x780b85e4e0c82f2f,0x4490bcf83f892179,0x5e6c04c490bce82f,0xf8288985c010490,0x4806130f80b00c26,0x987c00c06130da0,0x6170030987c29806,0x184c36192030986,0x79700b01c8f3e006,0x75cba02a025d02c8,0x327c7c0d1d82e80c,0x2f04e0227c7c0103,0x402417500dc9fbb2,0x1286c5e010720d8f,0x10d8f80201a1b1b8,0x5e0101e0d8dc0205,0x63e0481b168240d8,0x5000363e0020006,0x21b1f046000363e0,0x363708c1b1740450,0x45e010362f0081a8,0x5c250081b1b8270d,0x7c0d8f8018081b1,0x6c7c010010d8f802,0x8c0206c7c014040,0x8403b06e0688076,0x805e090402f0080,0xcc0206a201985f,0x17830100bc040262,0x6006020806e09c40,0x18513682a030a27,0x9f0a7018513e006,0xd00c289f0b90185,0x6144d87b00c289b0,0x6d05406030f80180,0x4030187c00c06030,0xc3e07c030187c0a,0x90180c36034030,0x1e061f0030180c36,0xf81501e061f0150,0x680f030f81f01e06,0x18920240f030d80,0x480406218080a802,0x285401018980200,0x43b00a0480406230,0x51200c3e0102401,0x4061f0080880c370,0x747d814061e80108,0x40a030f40a814061,0x186e0a80a030f439,0x12050186a0240a0,0x2026030eca10185e,0x185e01426030f80,0x31140b854061e84d,0x6c0c43010018540,0x602013030cc04006,0x270185e02039030c,0x30dc0482e061b8,0xa00c04030dc0405,0x4062600800c3e031,0x2070187c00c010a,0x40c3e06e4f0187c0,0x30280040c3e06e00,0x186c00c090040c4,0x6058028186c0b001,0xf80c4c286160186,0x9f0001c4b801802,0x2e00838974040007,0x51740533cba020e2,0x510d6052885b019d,0x104c421c8f804014,0x1a0e45d1500a1c8f,0x706c723e08a39174,0x391f03004c723e06,0x219016391f027010,0x5d05d02268c88117,0x62e816a29301c4b8,0x6d76c06360da1316,0x20ba5e5d00c06360,0x6040da0781a0819,0x6d04c42040f4018,0x6078206d0240f04,0x104a012078206c0,0x2c31040d40080001,0x208a00422040f20,0x844082600802422,0x281211020880240,0x4c0020c80008260,0x4114028320002,0x47c0001046006070,0x300113c000412801,0x208c00c01000104,0x7000082600301400,0x40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 := n38_g5 (decHints n38_P 971 [0xdf090fea1df0b1df,0x2b152df802df20c1,0x4190ba22dfeaf77,0x700099050070002,0x2b05007000f80f0,0x40f2b352df0002b0,0xb0f904483b2df00,0xf1df1902df81505,0x72df88482f118881,0xf26fed82f9a2df18,0x1df487b2df86b2d,0x2e4c0005166f7010,0xf211df0e6f7e0700,0x572f00024f710b46,0x2e05005005554055,0x5050005e30df02e5,0xf400570ee1df12e0,0xdf053e050545662d,0x1e172f070cc0be62,0x5505557091f6f,0xdf550f82df541e07,0xf505505092df5662,0xa0192df0500f82d,0xf055092df05546f0,0xb660050eb2e0192d,0xb1b00050f01b0001,0xdf761df052fa2f01,0x71dfeb50f1b1bd51,0xdfeb56f07afe3f00,0xdfeb01b01b6af171,0x1b7e0071dfeb171,0x6f6af050f005af1b,0x1b21b8e07af1b005,0x1f92f0001b01b600,0x1b4e0c0f26ff3f7,0xdf552df1b1b04b2b,0xb9c36f77daf2b452,0xf00b8b4c0b8b2df0,0xb00b9c3db61bc62d,0xf9c505062fff0df0,0xdfb02dfdd2c0df9a,0xbe02df0bb2ffdd02,0x61f0e0b04f3e1dfd,0x8b4c4c41b20b0bdd,0x51f972df4c20b36f,0xf00b0b00b0b8bd3f,0xdf00b4c8bfd90b04,0xf481f61fba2df1a2,0xc4c0b07f4c0bbb2d,0x4f00b434f0e01df4,0xe62df60db10702,0x86f0aaf72e09087,0x800d62df8700b00,0xf80800820f00709,0xf482df7030f62df2,0x1507182dff6f072d,0x3f5c17f44f08af5c,0xf0bc0df27f1b50f0,0x1fdc0df271df1be0,0x1b271df1b01b5c09,0x91f01b00663e027f,0xfdc0df050f00caf,0x2f9e0bc0df91f00e,0xf0d2f1bebebeaf0d,0xeb0eba6f37f1ba0,0xfeb00661e01b37f0,0xfeb00a0fa6f1e0d0,0x47f1b3d0dfae0d2,0xf1e047f1b1b2d0df,0x57f613b854f0b054,0x61400b5b7057f60b,0x97f1df02d0df700b,0xbd0f69f1df013b48,0x2df3502df3af1dfd,0x7000dbaf1df6050,0xb614090600bdb30,0x2df0600b33d0df70,0xb0b15040b0b03c6,0x9083e0b62df80b3b,0xb0b55080083b0070,0x6030b056e070000,0x90b306093c62df3b,0x40b17990b0b10b4,0xf00b0992dfa0f615,0x1e0446ad2fa0a92d,0x4440f2e0400044,0x4476063e0400044,0x6f66073e04000440,0xe0661e4066b6b06a,0x2b5c0eb2b5c00442,0x7f07d0df000606eb,0xdf40c6f4d0df0006,0xeb0060600a1f46d0,0xc0eb5c032f4b2b6,0x2df80ad0df5d0c5d,0x24b2b22daf4b2b55,0x4484c0b8bd0df42,0xaf2b64b63e02b2b0,0xe084481e09e61b04,0xdf0fd0dfeb244b2,0x252df002b002b0dd,0xb9e01e2000e0df2b,0xb1b1b96f1e2f8002,0x6f41f5e064f1b002,0x88fe1df18142e0d,0xdf05ba884c2f110,0x880080b460dfa146,0xa0450ad6f460df77,0x6b046b04206b14c0,0x45a]) (by decide +kernel)
def n38_d5_1 := decStates n38_I wBank 10 192 [0x40dc0281c0002098,0x1019040f4018400,0x18206d02013040ce,0x4500207020790141,0x3040dc0401215820,0x600c13040dc0582,0x6081980802413041,0x7401808081b80804,0x41b040f40201c081,0x20980c013040f41b,0x5608220090042b0,0x2812098208c01409,0x40d802826081b00,0x3024010411805802,0x81b00502c103600,0x13680a549746302c,0x6e019dc2e80a0f95,0xa304a6e0002e094,0x25370000f04a6e00,0x270002537006000,0x12a28080002537,0x1c0004a8c00c0e0,0x14f800800129f005,0x1400094d8028001,0x484a5e02020094dc,0x20252780e129781,0x700a1293401094ba,0x6c252f0080704a6,0x70081293804094bc,0x19dd2e84e0204a6,0x281a401b4133c8bc,0x3c802e80c401740,0x1884069d8334c0ba,0x34ea0d8e8069d81,0x50540f034ea0b01e,0x781a750480f034e,0x5330080101a66068,0x40900d370160101,0x2069b80b0c40d370,0x3c10800069d80b07,0x50700d3a8ce069,0xe069d8040640d37,0x4da0284c069d40e0,0x1038034dc0283e06,0x1a6e06c6e034ec0,0x30162c01a6e02c6e,0x1fc0d370263f81a7,0x69b81317c0d3b008,0xd926069d80417c0,0x6034dc05926069b8,0x7602c21034dc0201,0xd81a660dc1b034,0xd3b0160d81a6601,0x404c0d33060098,0x8069b80b04c0d33,0xda19016069b8270,0x542e018da0b05c03,0xc6d0482e018da0,0x603c0b00c6d0682e,0x58063e02a0b00c7,0x31b4030580636800,0x482c031f0080580,0x2018e800004031d4,0x6d04402018ea0000,0x60100c6d05c02018,0x6368100100c6500,0x412078063682a0f0,0x44031741a0780636,0x6268121100c7c0,0x2a031f00a0189205,0xda0182a031b4070,0x1c1d018f80402a03,0x31f01d018ba0,0x18e80c800031f012,0xc00018da038000,0xc6c03800018f8,0x368060000c6c0100,0x5070062e8064a80c,0x1824031b41c018a,0x2018f804024031b4,0x5d02412018f80d02,0x180e031b419018,0x7018f81080e031f,0x46c02c07018d80d0,0x64100c6d00c0701,0x11018da1300c5d0,0xc5d00c11018da16,0x4062e94e031742a0,0x7003174a6018ba15,0x43e018ba5c80c5d2,0x3a1980c5d1c00626,0x45d1e4062e81c031,0x5a01834031b42101,0x439018da04034031,0x50031741f018ba01,0x4170189a1e80c5d0,0x1a0200c4d0a00626,0x46d02c062687a031,0x5a1600c4d00c0901,0x42b018f83e806031,0x1603130040189804,0x483368060480c6c0,0x3c05048833680a0a,0x4f81e9064f0a0832,0x287a0a4f20988414,0x527c14c020a4ea0,0x4816188527c01024,0xd0292e8a8050527,0x2070149f0450a4ba,0xa4f81b836149f00,0x409c040a4f818026,0x2128e7c0c80b0a4f,0x4c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_1 : LevelN true n38_T 5 n38_d5_1 := n38_g5 (decHints n38_P 1074 [0x4c03b8098b0204ca,0x883180560df5ba3b,0x83b88001baf070,0x96ff2f00700088,0xf14f81118b00042f,0x400560df0a0f2fba,0xf560df4c87788008,0x4f1e04c70843b841,0x65e07004c1e0e2f1,0xe092f000c2f4001b,0x1e074e0880006862,0x2b0073e088000686,0xb010f61b4c676f4b,0x1df0f0df5f0df0e1,0xdf77f1f0df77f1b,0xf0df3cf0df74f32f,0x74f13f0dfdf0df3c,0xdfbf0df52013f4c0,0x4c4cfaf03f0df201,0x3f4c13f4c6b6b62f,0xfab33f3f0df4c4c2,0x4f13fff0df904f0d,0x7f323f001df87f07,0xc3b4b4b4c3b97f09,0x9ee0df97f4c23f4,0x90b4cfaf01c101df,0xc84f4c201df00559,0x5c00bef0df00b0b4,0xa2501df1601df3eb,0xb6a7f3c40eb0a7f4,0x43f76f00b7f1b2b4,0xb0074e0a7f032f00,0x1110c7f0bf700b0,0xdf70880070100100,0xb7000f091bfd01,0x151bf0870150c7f,0xb663b13b61b511b5,0x24c6740a45055071,0xf507080f5043f61b,0x1561be01df00b60b,0xd01df50701135501,0x550550e6f08f82df,0x1b505055a092df8a,0xb0511101e5051e1,0xe00bd7f7074e0d7f,0x534f707030030332,0x192df00053f81e0,0x90090080505a00,0x8e05211df7070008,0x511050500853f707,0xf411df2294f22bf0,0x1df3bf811df2511d,0xfb11df1b6811dfa1,0x400a4f1b1b41b4b,0xf221bb4f22004400,0xf0e11dfd4fc4f0e7,0xf2b000f11df0005b,0xf2204022e7f000b1,0x121df223e020f11d,0x6bf811dfd41df2e2,0xfeb00c1fc1f7bf0,0xd0febd1f1b08bfd,0xf4bfe1f9bf1e25e,0x1dfe4f1e27e03e2f,0x8fa7e2abff7f43,0xfcbf218f26bfbbf,0x931df1b0551dfecf,0x8f648f1b038f228f,0xbfeb40041dfb4f25,0xdfd4f0141dfb4f2d,0xf0eb22b22a066c31,0xf400ebf01b1bf31d,0xebf15f05f051dff4,0x1b225fc4ffbfeb40,0xbfbfeb2b2b2e068f,0x8fe11df1e0ebdbfe,0xb2b00440002235f6,0x68f0ebfc31df25f2,0x200f11df1e0e31df,0xfb4f1b045f2b6662,0xa2f1b66411dfa41d,0x41df841dfb4f0e1b,0x63f1b78f1bb41df7,0x1df2d41df63f07bf,0xdf3bf9bfe41df2a4,0xf1f78f0c1f60fb41,0x51dfeb0161df1b20,0xebf0cf88f48f55f0,0x73f1cff31df1b2c2,0xf1b221e0a8fa098f,0x8f0001b931df1b1c,0x73f221e022c21df9,0x441df98f0ebf28f,0xfeb24402022b8f1e,0xb4e0b1f018f0261d,0xb017f003f1b00eb1,0xb02f2eb001b02f2e,0xb761df0ebd51df01,0x7f01b05c44f01b01,0x1b2b666e25e0eaf3,0xa0005ff4f2eb0c8f,0x21b511df065feb24,0xfe1f088f55ff31df,0x2feb01b1b021e0b8,0xe02b2b2e01bf1f0d,0x2b44eb8af2220222,0xebeb08fa11dfeb2b,0x8f2b2b1e02200d2f,0xa4f6e0ebb11dfeb5,0xb2b52f1b2283f05f,0xf1f041df1b1b60f2,0xf1b2b2b1e022001b,0x1df88f5e0bbf1ba8,0x2b1e01b8bf1b22d2,0x8bf221e0b1f2e02b,0x8f0f1f75f00e51df,0x71df85f5bfee0ebd,0xf12f02fe02cf81f8,0x8f9e0e21dfeda71d,0x34b91bf1f3e0d1fd,0x2b1df55a0981df4b,0x2df20c1df0f71df2,0xfa07e1df8e1df001,0xf1df6112dfdde71d,0xf44b71df063f1df4,0x52df225b4b1bf42d,0xdf0f92df6224b1b0,0xad71df0492df592,0x4443a2dfe8f181df,0xea2dfa0554a2df06,0x4c0581dfe8fca2df,0x844da2dffa2df]) (by decide +kernel)
def n38_d5_2 := decStates n38_I wBank 10 192 [0x6dde3e06009a8e7c,0x789206ddf2e06e0,0x5178211780e00002,0x17422108b45e0845,0x8ec098845e21042,0x1e830108bc040262,0x2026211f00304c42,0x108f800826211f08,0x402484108f802826,0x6c8e85a02401108f,0x41d0bc040363a1d8,0x3a1f00306c743d00,0x8363a1f09e06c,0x1acf4028363a1f,0x64a038001acf4a40,0x2e37000991780b1a,0x10702e3a83e000,0xe171b82801c2e37,0xda008f2171d4440,0x20010b8da0f80217,0x1e7c0541603cf81,0x60100b01e7500016,0x580f3e0f60b01e7,0x481e7c5240f2e812,0x3ceaf001e5d1ed4,0x501c0203ce803804,0x1101e5d0440203ce,0x503cf804844079f0,0x752441503cf80382,0x2a501e7c0201503c,0x1d03cf8a501e5d24,0x2079741d03cba038,0xf3e0240001e7c78,0x4070000f3a032000,0x79d0110000f3a,0x4ba07000079f0110,0x70080480f3a83807,0x24079f07b0480f3,0x3cba04824079f01a,0x1747b52c0f3e2960,0x3cf8f101e5d0640f,0x680703cf81080e0,0x81e7c5309103cf8,0x3caa1301e5d0689,0x581e5d0a80f2e84c,0xcc0f2e87c079742,0x681c079743303caa,0x175e303cba3c81e5,0x3ceaa601e5d0840f,0x1741f03cba040340,0x3c9a1e81e5d0a00f,0x13c090ac0f3e03e0,0x4de52f3c83707c85,0x86713813338ac0,0x381b3e0ac0dbcc5e,0x1c32a067602cf82,0x289b3d00e051367a,0x1e4010289b3c8740,0x3814a69e8230289b,0x115e72e80ea69780,0x19d8010380036928,0x143d1e80e0013,0x21e8f2100143d1e8,0x1808c0a1e8f20081,0x40b1e8010541e059,0x740203c0b1b82607,0xa058f4000140b1,0x2c790040a058f210,0xde0a82c7a08c0a0,0x59280a0020a82c98,0x80163d028008000,0x317823080163e030,0x58f25502c5d1e01,0x402026058ec11830,0x2682c5e01426058f,0xa0163709c0b178,0xb1f003010163701,0x20020b1f028004,0x4058f8028080b1f,0x6790602034cf4230,0x529c7a08c1834,0x337a0ba0029c5e0,0x7400a085d001042f,0x24008f400048011,0x47a01c31008f402,0x258047602c310,0x50022e8022580475,0x2600801c1d009249,0x6804790140707402,0x3b0160e8047a0141,0x1000024915600004,0x106400009280403,0x49001419000024c0,0x1250010640000,0xae0000474014070,0x23d0d40000476,0x1d81800002390700,0x5800011d85300002,0x92416000011d80,0x1000024a01007000,0x142e800008e80282,0x12500103800009,0x2000049405c0100,0x60080001250040,0x9200281c0000498,0x80023b002070000,0x11d4180800239874,0xc040011d8230800,0x8ec0c040011c8,0x7400420008e82984,0x6300047608c20008,0x23d00a0c8047901,0x4064023d01c0c8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_2 : LevelN true n38_T 5 n38_d5_2 := n38_g5 (decHints n38_P 856 [0x401e460660606448,0x1312df212df3e066,0x85888512df8881df,0x5818918188558111,0x2df882884781df11,0xc550a8180896f0a7,0xb1781df080e2f8e,0x450b0b1140b712df,0x3cf40b3cf008b40b,0xbe10b4551b00b0b,0x1babf8f0b13e077e,0xdf4cb411df61b6fb,0x4a1b6511df4a4d52,0x1df191df4cf791df,0xcf0691df95f21bc8,0x4a1df19f209f205,0xdf1b22064f8a1df0,0x5a1df19f23c0820,0x3c3cdc1b2b2b1b3c,0x2022dc6cf26b1df2,0xdfe81df00223c01f,0xbc91df202b1e0d81,0xd6f064f6a1df03c1,0x9fa91df201f25c3c,0x1ba91df2b91df202,0xb01f2a12df1b3c22,0x1b3c2d81df291df1,0x1b1b3c2b23c291df,0x2391df21b3c132df,0x3c7cf22b261b2b1b,0xb1bdc00291df1b00,0x2dc322df2222df21,0x391df39f1b95f2,0xf7cf3c232df1e022,0x2b1b1b33f0295f39,0xc23c3c21b791df1b,0xdf1be52df2b1b1b3,0xf25c1b3c5c3c2e81,0x45c5ca91df3c3c01,0xf3cc81df3c3c01f4,0x47f1b032fa5f3d0d,0x2b1b01b3c0f81df2,0xb4cf1e1b19f95f1b,0x6fb5f1b8a1df95f1,0xcee0df01b7cf23c7,0x4f621b21b23c3c25,0xc476f243f5cf01b6,0xa1df01b32f229f03,0x91df1b191df1e1b4,0xb010f1a1df1b64f6,0xb0072e033c41f1,0x80042f00070009,0xe0900b000b572df7,0x700b000d3f0b72,0x72e0331172e07033,0xdf272721008aa1df,0xe50df202dff7f102,0x52dfdb9b2db72f7f,0xb4422c49f774b2b1,0x720bf1df72da1df0,0x2dfff1df20cf1df,0x2df0402dfe4f03,0x5f9811df59fae4f4,0x202021094db69fc,0xdb332df4bf4024bf,0x2608cf4464a432df,0x60df0b42df932df,0xf9cf14f52df162df,0xfc81df6362df262d,0xdff72df562df342d,0x3b4772df382df672,0x1df6acf6a2df1901,0xf6b11df407a2dfa1,0xfa0b01b2df400b2d,0xf1df72fa1df0c42d,0x71b2b0c36b2b0c0b,0x3b1df0fd1df221b,0x2c7fbcf05e1df00f,0x1f1df2f1df04079f,0xf22b4721bfb71df1,0xdf6d81df64106b1d,0xc760df1171108d12,0x442c5760dfa493f2,0xd4f760df004493f5,0x45646466442772a6,0x4442c1df4541e26,0x2780049b1df05ccf,0x12721128b1df1011,0x31270211001d5f72,0xdf11289f11224f70,0x2e244276bd5f0860,0x4ab1df5dcf454500,0xdf0493f56249f00,0x832df42e7f2005a8,0x1df8b1df05ccfe5f,0xf0ecf4042e11df3b,0x255860df06baf11d,0xdf860df593f56c52,0x4f860df005e5f2c1,0x272224722df7227c,0x25b1e27027200722,0x1df22021e042fb22,0x2bb1df00822df2cb,0x12ca2170b2022004,0x15193f]) (by decide +kernel)
def n38_d5_3 := decStates n38_I wBank 10 192 [0x1c023b0a60380476,0x202101c02490080,0x11d8050840700930,0x290c8011cc530e80,0x3008e604054011cc,0x7102028008ce0405,0x5d0047506056008,0x23c80a150047902,0x423060023a80a158,0x30011c4010600238,0xea11830011c4050,0xc53008ea008a601,0x45d02092008ea1,0x8ea02002011d4cc,0x48e008e8160020,0x40047a01011008ec,0x3d012150047a0103,0x10ac02490162c004,0x6e02418008e40401,0x6020046e02c17008,0x23d008070047a00,0x4090ac024c016108,0x4740041b008e802,0x4ae110825e010010,0x255014412e81020,0x4412f02620958011,0x12209d80b104ac05,0x120085620a50080,0x4413a00a048827c,0x9057000482b0120,0x6c482b00a2417408,0x82415804120bc0,0x3800194ec04a0a4e,0x30f49640b1948c0,0x5c15078d601a9e4d,0x3c6e0cc15078f40,0x503e0003c6e21800,0x41c078ea3383c5,0x103c6e0681c078f4,0x8340903c980101,0x4078d6020320f1b8,0xf1b4340789e0b8c,0x40201c0f1b81f004,0x90f4138080f1b,0x5a00400090f8088,0x242d032121781209,0x21216c07090bc0c8,0x45090b6198485b04,0x88487a004242e8,0x2435006020486e01,0x4004243e006020,0x3c0e8625a054312d,0x40101c313e000189,0x74008625d270312d,0x4010c4f805822189,0x38111781d088b405,0x4223e002090447c0,0x44790b0222d80203,0x60084479014110,0x2418088f4150445a,0x12111e81b088bc0,0x9300482e111a82c,0xac223e00a048221,0x12600104c223e002,0xc3d47a00c090042,0x5028f47d8145b024,0x790e815028f40382,0x20a814792b015028,0xa3c80a0a8147900,0x43a2f40a3d0460a8,0xe0e8147a2f40a2d,0x400028f40e8145b0,0x147a04800028f46d,0x32000147a150000,0xa3900e0001476,0x1e80e0000a3d00e0,0x1040051e8620800a,0x28f42a040051e81,0x320420028f44f840,0x4038051cc1c028b,0x31880a2d9b60516c,0x56024051e550028b,0x2028f200824051e4,0x7a08c12028f20282,0x62a0147902412028,0xa3c9582a014797a,0x4051500a3c8022a0,0x28051e8231500a3c,0x40a2d93e0516c091,0x147a37007028f40c,0x42038147a1cc070,0x680a3d034038147a,0x1e8730e80a3d09a1,0x5074051e8dd0e80a,0x980a3984c0516c1,0x68145b3700a2d810,0x1cc0a3caa20516c4,0x51e4011cc0a3c958,0x118e6051e4051cc0,0x30ac0a2d8540516c,0x2d8a60514cfd028b,0x516c55028b619814,0x28a6830145b1e40,0x20145b0a00a2d872,0x7b00a2d87a0516c3,0x58d20512c4e028b6,0x7c0a35810348146,0x51ac0905c0a35810,0x2caa405174080a00,0xa9014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_3 : LevelN true n38_T 5 n38_d5_3 := n38_g5 (decHints n38_P 847 [0xb61410724f009172,0x22754f1172e81df9,0xa57f645b20242002,0x2220242002224222,0x2fb1df222072007,0x2121df220299f220,0xfb1dfcb1df2121df,0xab1df22b0252df0,0x22b1f244a4f402fb,0xf089f0002002224,0x2df10bf007c1df18,0xc372df54f057f8c6,0x70072fd01df104c,0xdf007011001103b1,0x50ecf0007011c71,0x48982df350e5f0b5,0x40461b000afcf511,0xdcf3e0404005500,0xcf7c1df000ecf050,0x44d0df0005bf1e0b,0x1bc1df58f1df1050,0xc1df872b01cc1df1,0xcc1df4fbfb2e454c,0xe8b72df85005502f,0x540d1df00ab60115,0x12e8dc1df4ec1df8,0xbc1df0111d1df01e,0x41d1df87000f5ffb,0xdfbc1dffb555b5b4,0x344fbfc1df75f1d1,0x5b40e0b10b40b453,0x5f81df0b72b6140b,0xb10b40b40e0b334,0x71df6d1df350700b,0xb3d1df5d1df150bd,0xe0b4d1df1e0b50,0x1e01e13e010b1450,0x224221e1071e01e1,0xdf7e041e20022002,0x1b932df69fc5f812,0xc5f1118332df8818,0x2df1b6fb88459f18,0xdf130c7bfbd1df53,0xf59f68b1bd1dfed1,0x1df5b8b8bc1fbd1d,0x9172df1198b1b6ed,0xdf1e1df42b0db00b,0xb8b0b35f3b1df2e1,0xdf0b0bfd1dfdb0b0,0xb8b0b0ba90df0e1,0xd1dfdb99110b0b8b,0xba90df1e1df0b0bf,0xb6db11edb9b230b0,0x6e1df083f0e1df42,0xe0bfd0b9070db,0xe71df9e1df000b0b,0xfd0b00f4e1df0b0b,0x9e1dfbcfa0392df0,0x1118818a1f2cf61f,0x818884ae1df1879f,0xdf1879f113331588,0x1df136b2b0884be1,0xfbe1df6842df20ee,0x2b00c11c21dfce1d,0x111d21dfae1df66c,0xf82fc2f01b292df0,0x891335818c0fe21d,0xf1df1508845f1df1,0xf06f1dfa016f1df8,0x88bfa4ba911a5f1d,0x5b18849f1df33581,0x1119101187f1df18,0x5b3b3b0e5b0e3b00,0xf500bc1dfaa0a05b,0xdb11ad1f0a5b781d,0x332f0f4f0faf1df0,0x72722272621720c2,0x9fdb722027203102,0x227220cef1dfdb1a,0xef1df249bfa9f227,0xf1df24abfa9f29bf,0x33372db292dbabfe,0x5d0c15d720c23372,0xdf431df2722722db,0x9502df03431dfe50,0x2db20272007200c0,0x7221720c2072217,0x2df5d00c0072e07,0xb3b7220db0db7226,0xdb3bbf1dfdb3b3bd,0xb13b3bf71df302df,0x6f90f402dfcf1dfd,0x1e22b0c5d0edb1,0x220022]) (by decide +kernel)
def n38_d5_4 := decStates n38_I wBank 10 192 [0x6553028b2a98145d,0x34051e4010680a3,0x28f404856051e823,0x2417028d4049fa0,0x78303b964181dcba,0x3da4e025542f2a83,0x38002b49ca10fc0b,0x25693403000ad3,0x31552e8060095a6d,0xba259580012cac1,0x545612caaf709657,0x4ac02896550044b2,0x783202def3e01225,0x460c2ac791a9f02,0xc18054f25502a5d,0xaa0a978ae054ba1,0x201f054dc2282a5e,0x660a9f037054b40,0x54f80f8020a9f005,0x140b054f8058020,0x782a6c18c0b054f8,0x74f41017a5e0141,0x400400074f801800,0x3b03a5c01400074f,0x501c1d430c00e978,0x7a1c007074f40406,0x60383a7a0b407074,0x30018020383a9805,0x41d2d8060280e0ea,0x3a5e00c01074f20b,0x41d3720e0e9786a0,0x3a5e04c1d2f0161a,0x41d3d01c0e968040,0x703200c1d3d00605,0x20e9f00b0041d3,0x74f8028160e9f009,0x178267c4ba318160,0x48bc009a05d01cd0,0x1b8037cc003700ef,0x90c001f00321800,0xbc0290c001f00,0x20005c184002f290,0x3b0020c83800250a,0x5070003e0100e000,0x17801070003a00,0x200128310005e36c,0x70064003d0280082,0x2001e82d064003d0,0x3016032001e81706,0x4004a00a08832002,0x419001300a0020c,0xc05064004c0060,0x33e800178d1000bc,0x1c003b0e0038007,0x1c81701c003b05a,0x80e002502d01c0,0x180a038009400c,0x57000e8018ae001f,0x740b53a000f40a0,0x3cfa8005e0050800,0x111c003e3ec001,0x22002480511c003e,0x1c6f0007a0500e0,0xf40181c2c8008a,0x3818000f47c8300,0x38005e05033000ec,0xdc1397c001b9f,0x1b8f9000bc0193a,0x3481c001b9570380,0x5000bc2901c001d8,0x1080076354002f0a,0x5000bc6b0005e020,0x178040b4003727,0x4000bc220005e0dc,0x190005e114002f06,0x7000dc0183e001b8,0x6e00c17000dc0403,0x4380007a0b004000,0x740181c5f0008a03,0x40e000f41681c001,0x7a0b00e000f40b,0x6e168007a00c210,0x44004c008168006a,0x438000f80281c0,0x70007c0042a000f8,0x4600a198007c0043,0x6001280281c5f000,0x1084003e0280081,0x2001d005084003e0,0x780089e001d00108,0x401000f80f802001,0x7c12801000f81e,0x8008008c09c010,0xf80283e001f003,0x144a000f80287a0,0x380a001f06d000b8,0xd81388c001f02,0x301404001180283e,0x1800c46010004600,0x400260030040e001,0x3c0090c5d00c0503,0x52039093b008431,0x441017808070203b,0x203d0306a0407a1,0x6823048203e03009,0x13e101f01827c203,0x60203d1f41017023,0x17881060203d0aa0,0xbc6e8405e15420,0x406e114202f0681,0x7046408407c0201f,0x2723]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_4 : LevelN true n38_T 5 n38_d5_4 := n38_g5 (decHints n38_P 863 [0x24e50dfe50df422b,0x1f2002200221e03e,0xc472df095be1f42e,0x472df3b1e070db00,0x9f222bdb3b007000,0x702df0022299f229,0x2e200225dfa1df5d,0xc24b2b0221e0299f,0x337080c0ab0600,0x2b3001101772e011,0x52df5e01170db24b,0x12df7211020402b3,0xe202000200020012,0xdf110021e0222001,0x2df280d52df113b2,0x25da42df0d42df94,0xdf5d0e42df942df2,0x2df772dff52df342,0x62df462df082df06,0x33b1b562df382df1,0xb0b40b45b10b5151,0x2df4cfa262df9cf0,0xdf08a2df1baacf6a,0xdf804b2dfabbfae1,0x3b362df4666805b2,0x191df1b1b48843b4,0x22c12dfe12df0092,0xdf022dfa26f12dfa,0xdf0a22466a224291,0xdf54ec1b41b04c22,0x2df0032df0b24912,0x12df03380542dfb1,0x5b0628f56912df3d,0xdf880d52df248f63,0xdf00182df9801c72,0x82df9151c12dfe12,0x334022df4f12df17,0x3110831087fc12df,0x31dfbe1df409a2df,0x406b2df5f1df0ec9,0xc73c2b68407b2df8,0xdf2314c62412bf23,0xc232df3c22b49f22,0xb2b21e021b132df3,0x49f022222df001b2,0x661b72b611b85245,0x6225832df666549f,0xb2b26b2b0cb4f1b6,0x15c32df91fb426,0x2c391df6ba9d32df,0x31df0ae32df451b4,0x262642dfaf32dfc,0x7000742df00b700,0xebf422df442dfa1e,0x852dfa0952df4b9f,0xe022e42204752dfa,0xb52df0b002400261,0x226b26400244422,0x42df6b2b36b2b020,0x12df1e31df752df4,0xe1d5f7211582df12,0x1582df701b1df122,0xb2b2e1d5f16b2b1e,0xb12b32df11b316,0xb682df0b700d72df,0x2df19642dfc32df0,0xb26b2b540182df78,0xb83bb192f6f116b2,0x9d32df882df70331,0x50682df9582df311,0xfa82df109882df01,0x82df0b3422dfc52d,0xb742df00b7072e0b,0x2e0b52df0bb82df0,0x4692df039f0a0b07,0x8b1dfa8d1df2b52,0x2b656045526992df,0x2465442c4c0b95f7,0xe62242c1b4242456,0xdf1ba44422df1b41,0x20040461b55f31,0xb507a2df60004002,0xdf4041df0aa2df61,0x8f852df141df0ba2,0x952dfe32df0c2df6,0xb2df04c0b2dfa40a,0x5c0a2df40bb2df09,0x2b1e067f05c0664,0x5c409b1df02b02b0,0xf66444c4c6602b2b,0x91df1b4c1b4c2b2d,0xf32df1c2df6b6b6,0xaa7042df2c2dfaa7,0xdf25f00a0c2dfb9f,0x22df31131c20a1c2,0x9f2c9f272272c9f6,0xdf24c9f2622df26c,0xe245c652df422622,0x2bb1df2002260061,0xb8cf272272512727,0x11554f0df0652dfa,0x8113b43b4a22df]) (by decide +kernel)
def n38_d5_5 := decStates n38_I wBank 10 192 [0x4762e006038ec7c,0xeac1780b1d8b81,0x38ab2f05a03ab07a,0xe309f0077e0bc0,0x4ba0280e309f001,0xc25e02c612f0023,0xbc01842309e832,0xc066064602f3f23,0xbc070c05e0d407,0xce5e084602f1aa3,0x4672e0283396808,0x6eac9780519cb80,0x681c2e8027983875,0x385702018070e6f,0x70ea042140e1d46f,0xd001070ea0a0020,0x8387500c01070ea,0x3a81002838750200,0x60381c2f04604038,0x9838560201a070e,0x241c3b0080e178,0xe1d0050681c3e01,0x28120e1f001068,0x19568dc048020e1d,0x23c178121e0bc020,0x271e0bc070f05e06,0x72e8106f95cdb1f8,0x3116c013d0ba029b,0x1188bafd8c45d060,0x118c45d014622e80,0x7024622f03431178,0x504f81a3f85d5407,0x508c18350f213808,0x11830091e4aa048b,0x105c123715c09174,0x91e803010123701,0x23e060091686f068,0x4004123e0020702,0x91f005010123e0,0x2800834092604601,0x4ae230ba1193e5d0,0x6008327905c192d,0x11064f4350325e0,0x325e01035064dc02,0x4dc250080c9b8270,0xc0e064f4018080c,0x327a00c04064f40,0x6006020326a09c03,0x38193e002070327,0x49f004004193e00a,0x230080c9f0050101,0x68f8ca1f00268974,0x294072e08e03979f,0x300e7c0202601cec,0x1cbc6e00e5e0142,0x397808038073b09a,0x406a1080e863540,0x40d407331ac03978,0x1800e5e3f0072f00,0x609c072f09c03978,0xb80e6e02c1701cd,0x7370101400e6e00c,0x301007370102200,0x4039e8211c0073d0,0x7416842039e80303,0x2d01cf40b842039,0xe7c0040e01cf818,0x21c80e740140e0,0x1cf8018021c80e94,0x1100101cf8140020,0x400e7c0c80101cf8,0x3e00a2200e7c0142,0x218c073e0640280e,0x1800c01084074c06,0x648970030142101d,0x23e006021046e1e,0x80983a3b0fa009,0x3c408745e1343a2f,0x80a03a3709c1d1,0x223974081103a37,0x4262b8100c04c730,0x4c750210b098ea37,0x100284c75020010,0x5cdc1f8460404c75,0xb6029c05d020e02,0x6a5d2b8642e95e32,0x4d2e8302696c013,0xa2697401134baff,0x5b5447e1189a5d0,0x582d82e1516c340e,0x20c16c170acb6270,0x45060b6408305b15,0x20c1ac0807c18358,0x56041760c1ac083b,0x62f56c7e040500c1,0x4f07c6f27a703f7f,0x78047f000fc040b4,0x2787a0b93c2805c9,0x213c2c05c9e0582e,0xd09e160084f0204,0x716c080a01433806,0x1011605b0b00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_5 : LevelN true n38_T 5 n38_d5_5 := n38_g5 (decHints n38_P 833 [0xd22df6912dfe22df,0xb2a2441b25b22df6,0x2244e22df54662c1,0x1b01b6004d22df0a,0xd22df44021e02000,0x8066202000ce1df4,0x41dfb22df2a9b218,0xb20b13838310cf24,0x1000200720072220,0x15f0df00b5f0df01,0xb61b342df1382df1,0x432df13b51513b13,0xb454883b3b1143b4,0x659f44432df4acf1,0x43b43b9cf43bf1b6,0xb166791df1b1b488,0xb72b741df5b61b6f,0x1b34632dfc9f11b1,0xfb65bfb65b4241b6,0xf6fb61b841dfa9f4,0x1ba41dfa9f4fb663,0x22df1b142df1b467,0xa41dfef1df632df6,0x50055111b3149f31,0x35070335e8b72df8,0x311b35fd1df832df,0xdf41e65445b1b444,0xb41df1b4fb1b4bd1,0x55b5b661b8700f5f,0xb1b78f1b6f1dffb5,0x77f310b0b8b8b661,0x1df620c24b2b277f,0x2b62224b212722d4,0x61b2262b22e41df6,0xf2280ab0601e41df,0xb2df775b4b2b452d,0xa32df632df21c0b8,0x32df2532df0702df,0xc332df0b3160df6,0x9f2a1e855885b858,0xdf00aa2df832df04,0xb009b2df658f0e1,0xb432dfa0b00ab2df,0x51dfa95b001b2645,0xd32df000b32df820,0xb0c32df0d72df0b,0xf000974f0b10b8b0,0xe0974f00b99cf32d,0x42df9ce32df0b0b1,0x3fa49f6ba99559c0,0xdf832df013fa6ba9,0xf1e1dfe32df00ba2,0xbf32df00bb2df4db,0x62a0b042df0007f0,0x55e72df11154594f,0x55b11c5f11549cf4,0xc52df23b11543b45,0xe52df1b2b2442df3,0x221e02b1ba12df1b,0x1400b026cf2661b2,0x29b229b2db01f72a,0x8708332b12df104,0x642df70002002009,0x2df380b000742df0,0x2df29b28542df0c7,0xd12df982df7032c1,0x54032df1540b3533,0xf6fe12dfa82df701,0xf3304f22df033150,0x464a2f12df83982d,0x557cf23f062022df,0x53e0c70df05aa,0x8a2dfab8f20c70df,0x69a2dfc22df08f56,0x8f2ad22df551df25,0x4466b2df464b2df9,0x73f566e22df422df,0x26622000e2b2606,0x62322621495a22df,0xc115f442df214142,0x4dd0dfa494942dfc,0x2df5c447a418f4a4,0x2bdb3418f942df12,0xb21127216bf0224b,0xf42b22b6f681df24,0xf422b91df72b22cb,0x21a62df23cbfb91d,0x22295b2cc23c62df,0xc42df1b42df72227,0x42df0c4d42dfcc11,0x13b14b2b0cc1e,0x51b4b2b2812df007,0x3225b9642df0b50b,0x1144b03034b04b42,0x9113b15b19]) (by decide +kernel)
def n38_d5_6 := decStates n38_I wBank 10 192 [0x6c0380cb63e9605b,0x4960b85a4b810af2,0x125d1fc492e80816,0x10b2e868851745f1,0x160897492044ba27,0x55c2e80a07022793,0x3455174051d4baae,0x4010a8f20b9745d0,0x307900c010acf201,0x460d0307908d5e0,0x510c0ccea0412455,0xaa5d050010ccea0,0x14552e8022a97605,0x464097423154ba0,0x5445430ba11a0c5d,0x6e4f17403004903,0x7437004ba181085d,0x4ba220025d0c0012,0x25d128012e86800,0x4012e88a009744e0,0x64009749c004ba13,0x401368060f8026d0,0x340305c01368100f,0x8009b4080a0013,0x40342e80a1a17403,0x40c2717405138ba7,0x749c014ba2280a5d,0x4ba190c65d09c462,0x3e6d8209c2ec0e22,0x1ee0283e6d020050,0x2417368460403e6d,0x1b4d7024173680a0,0x1810141b40801428,0x10da0180a021b42,0x100c010f8f20188c,0x8427900c01038f,0x415cb8070ae5c00c,0x208e5e038472f00,0x3010473704e23978,0x3517803038473d00,0x61a8bc108d45e038,0x1984c560c1072f1a,0x607c262f03613158,0x27064709780b098b,0x7938691909c0babe,0x388bc1bac05a05cb,0x40227a0c0e22d060,0x37058020226e0103,0x4038113d00602022,0x98ea560ac752f00,0x6012092f0163a978,0x18081c1b8270e0b,0x209c382d01c1c168,0x98545e00c040e0d,0x60a8b404012151b8,0x98dc5e0dc2a2d01,0x20113c2700837178,0x482e159b832160b,0xacb404868159b8,0x159a80905c2b3d06,0x72f012ad9780905c,0x499780b17cbc0d8b,0x30f8bc021265e04c,0x986656039612f02,0x6010332f05019978,0x713a5e0100e2f8d,0x40d40e370064e938,0x2501c5e06c0e2f00,0x30100e3701607178,0x1a8426e024552f00,0x4084bc098425e02c,0x206a6e0d01a2f00,0x7270640586a6e09c,0xd9781306cac0589,0x206cbc1b8365e828,0x5d8364e09c1b2f09,0x406c9c018080d9b8,0x51978080dc1b3b05,0x4cbd058265e010,0x190265e110132f06,0x605c13270d209938,0x5a6a5e0203004ce,0x301039370081c938,0x59205e010cd2f00,0x6835632f418b1178,0x2f00816938173009,0x79780b0c0bc0206e,0xa0bc7f83e5e0101,0x58885e590282f016,0xd0042f064221780,0x707a02178ff010bc,0x17845010bc250085,0x787c138085e59404,0x2ca1e978090d0bc7,0x784e02cbc138945e,0xb20165e2700b2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_6 : LevelN true n38_T 5 n38_d5_6 := n38_g5 (decHints n38_P 1055 [0x742df083e072e011,0x8074e00b50b51e0,0x4b2b4af25b0eb5eb,0x22df24b2bfd0df22,0xa22b0352df02b23,0x2df5bc91df72b02b,0x5d5d0a620002b25,0x22822df2722df220,0x224b226262202200,0x602209f62b62262b,0xb7f22a2297f0209f,0xc820be51dfa54b2b,0x5b38f6a22c525b22,0x2161df062b45f622,0x2bc8f2242b261df2,0x2a2b65fa22405f26,0xa444b461b4b88fa,0xfb2df4b2b22f5f44,0x4b2ba5f224b4af22,0x5f224bfd0dfa5f22,0x24c24b2b2244b2bb,0xb42244bb7fb5f224,0xc44c61b65cf44c64,0xb42df8cf1b1a1df4,0x429f41b1b661b5cf,0xaa4a45c29fe42df4,0x422dff4f0aeaf4b6,0xf442b62b64455f66,0x2c1df5444a440a2d,0x52df064222464b9f,0x67f05c000bf0df8,0xdfccf02b60602b60,0x2e1df4852df40952,0xbcf0df31a0262600,0x108bcf0df0b30b38,0x5458811df0df0119,0xf69f1154262df451,0xb40e0b33455062d,0xdf45f72df39910b4,0xf405605162df9362,0x11330072e0119579,0x2e03b11543b4555b,0x2df15140b4511007,0x1d82df0b1712df61,0x885588312df0b0b1,0x1e8512df412df858,0x7000862df962df0,0x1882df1e0700089f,0x1e8001e8555b5901,0xb10b30cb70805160,0x4d1df0700bd02df8,0xb4692df110bb02df,0xb1e199151111c140,0x2df4e0be8fd9f1e0,0xef0df0b11e02dff0,0xe0b181dfa3f0b0b,0x62dfc02df1e0b000,0x5b1bb62df38080f7,0xdf502df7f1df54f0,0x15140b4992df3b62,0xb4a92df0b0b33195,0x1e0b3310b515140,0x182df0bd62df38,0x72e070f62df072df,0x1e02d1df00b00990,0xb92df11000b172df,0x902dfa02df111884,0xdf13b5b11cc272df,0x882cc92df185b8f1,0xfcf118899885b858,0xe92df5b5b9000daf,0x5b3b0e5b3b1e0daf,0x6f900b801cc3b160,0x2df110001df1b0f6,0x3e8551e10f6f148,0x51705082df394880,0x582df1da1df1c93,0x2df11011582df007,0x10ff0df1131f8f68,0x16019110001df01,0xdf1f6f1a82df2e18,0xba1dfc82df15bed1,0x70ca1dfaa1df1,0x1fe1df11101e1017,0xb3003007070881,0x540b08b410338009,0x91e1d82df0b140b4,0x3cfe82df7700b0b9,0x11015700070190b,0x3e1df1a2df700b11,0x2df31ad0df835350,0x35818181885588a7,0x570281df1e070883,0x20ff2f850052e055,0x500f1df460501df0,0x70381df1e070950,0xb054e1df762df55e,0x52e0481df70500b0,0xf60353501581df70,0x95010272df2a2d,0xc82df0b3e07ae070,0xf0b0baaf0000b51f,0x8baf11c0d7f1e82d,0xf014c0b2df01053f,0x43844b2df0512b2d,0x31843846b2df318,0xdf8b00b5505e1df7,0xb9cbb2df00b9c9b2,0xb500b50862df7000,0x18113b43b4acf1c0,0xff5f11553b382df8,0xdf0b050b08060da,0xe160501f1df600ff,0x132]) (by decide +kernel)
def n38_d5_7 := decStates n38_I wBank 10 73 [0x787d598bc190165e,0x49c1403e4e114092,0x38080241f370080f,0x6021766e02c172,0x380b1109c058504e,0x9c250084e0f4042,0x86e0b0042701602,0xf4048684e09c030,0xc04038d40180807,0x367a00c0b084f40,0x5006180267a00c37,0x2417158d80205a4,0x20f86c09c041f0f8,0x3a064059827c00c0,0x5024753e00209822,0x151f004004383e00,0x4802151f00106c,0x1160f802812151b,0x694004130acf8058,0x215a600959c010a,0x20d87c7c00c090,0x24333e0120087c7c,0x1f0040040e3e00a0,0x3008071f0050100e,0x84f805802109f04,0x40140b084f804802,0x8347c18c0b084f,0x23e016008347c0f4,0x6302c1a3e00a0583,0x20d9f0372781b3e0,0x780286e0d9f03700,0x104cf818108099,0x87c0143004cf818,0x12180027c024302,0x10013e0120f8027c,0x1f0090f4013e04e0,0x482e009b03202c01,0x10f801808009b00,0x409c46010f81380a,0x318167c0c80502cf,0x73600a0483e6c0c8,0x57024173600a0482,0x4021b00301404361,0x311]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_7 : LevelN true n38_T 5 n38_d5_7 := n38_g5 (decHints n38_P 517 [0x3b46a2df081601e1,0xb2df4c7a2df81811,0x81b00550b0b994c1,0xdf01010070700033,0x703300112f1df372,0xdf48a2df98b0b00b,0xa2df3355813345b2,0x3355813347b2df49,0xb9cab2df9caa2df,0xf9cba2df0055000b,0x72e055000b0b9c07,0xee1dff6f1124f070,0x303000980030b3,0xf962df89f0007070,0xb0b9900111e06e1d,0xdfdaffb2df5b5b98,0x58f1df5b602dfa62,0x2df353ab85b72df8,0xf9c0c2df91e09c1c,0x10582df009c2c2d,0x31311998b9550909,0xe0800be82dfbd0df,0xc82df0b086f6e07c,0x5b5b1e070000b51f,0x70001c0b9c41b00,0x114991e00b0b1e,0x5005500e30df05aa,0x6d1df06a1df872e0,0xa3f7c1df0a9d1df0,0x5a92df500485fd9f,0x7700661b9f1df0a6,0xd1df047f1b8857f4,0xfb92df4607d1df00,0xba5bc92df5071f12,0x4464054ad8f02cf,0xfe5f8a1df870037f,0x201df0692df0c2d,0xf0faf0b1c2df4fbf,0x4044a084f0b2c2d,0x408404084042c1cf,0xaa8f040460f44460,0x604550b604080408,0xc2c552c8101df00b,0x2c8601df014f80a2,0xd9f61b02cac92df0,0xf201df6d0df871df,0xdf02a2dfb92df6f1,0xe05b5b1e04f3fa71,0xcf1e061b000e0df2,0x4c6f6e09e1dfa3fe,0x84f9c0bfaf0baa00,0x4f1b4c8480044848,0x3e03bfcf3e067666,0x3be92df3e0670068,0xb0b00071b1b3e0,0x75e00b0b1e0aa76e,0xaa0]) (by decide +kernel)
def n38_d5 : List (List Nat) := (((n38_d5_0 ++ n38_d5_1) ++ (n38_d5_2 ++ n38_d5_3)) ++ ((n38_d5_4 ++ n38_d5_5) ++ (n38_d5_6 ++ n38_d5_7)))
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := (LevelN_append (LevelN_append (LevelN_append n38_l5_0 n38_l5_1) (LevelN_append n38_l5_2 n38_l5_3)) (LevelN_append (LevelN_append n38_l5_4 n38_l5_5) (LevelN_append n38_l5_6 n38_l5_7)))
def n38_x5 := toC16 n38_d5
set_option maxHeartbeats 0 in
theorem n38_len5 : 1417 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n38_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1417) (nx := n38_x5) hs n38_cfg n38_l5 n38_len5 rfl
def n38_d6_0 := decStates n38_I wBank 10 192 [0xc00250fc429285f,0x24a1f495250bc0,0x3f2f05e1f97803,0x10a1f95c0c0fcbc2,0x78000fcbc0507e5b,0xe1f978030003f3,0xc3f278060387e7e,0x581f97c390fcae7,0x742d0fcb60b87e4f,0x4ba2487e5d8383f2,0x7e7d0043f2e8ac1f,0x4bc0287e5d00c010,0xc801760f1f8121f,0x400bcbc058bc5e0,0x6c0805e5e21c2f2f,0x40d0bcfc0101a179,0x5e7617c0d0bcfc3f,0x80685e6e04c0d0,0x2c070bcfc0105e5e,0x2217978490bcba0,0x780b0bcbc0d85e5e,0x4b82485e5c00c2f2,0x185d0142f2e00217,0x5011f80c26170061,0x3c0ba805f0f5012f,0x404000363f0001b1,0x6c0206c5e010362f,0xd100fc0101a201,0x7624c0d100fc37,0x16068806e06c0d1,0x1000100fc010805e,0x82017813100bc0,0x7049100b8018805e,0x4ba028805c004402,0x187c018512e00c28,0x40681876004100,0x340c3f02a068187e,0x1f83e0340c3f0540,0x581a061d81a0340c,0x30ba0481a061b81,0x78185d0180c2e00c,0x3640c2f01e061700,0x10187d02002030ee,0x3f054010187a0140,0x10080c3701201018,0x61e8080080c3b01,0x2b004061f03e008,0x2030f800804061f,0x617968030bc028,0xd030bc828185e12,0x6050185f0880c2f1,0x5a0280c2f0140616,0x402a061f80a030,0x15030f80082a061f,0x7c00c00030fc028,0xa000187c0040003,0x3030de0b8185f0,0x185e00c01030fa04,0xf404054061f8260,0x7818030b40185406,0x1c06178080f80c3,0x3c0c2f0100d0187e,0x187e0dc1b030fc2,0x70100d8187600c1b,0x17839030bc098185,0x30dc1b8185e4340c,0x17817030bc048280,0x30bc020185e0a00c,0x1b8030240c370580,0x705806138080240c,0xf80c3d010018186,0x61f0010440c3e006,0x854061f0050440,0x6030f802854061f0,0x7c0143e030f80087,0x20d0187c0041a030,0xc3e13c0d8187c01,0x506c0c3e0020d8,0x2061f0090040c3e,0xd804802061b0030,0x1e3f8407c0281206,0x2408ba1419e5f3,0x3e0010e5e01d452e,0x65d124872e82e439,0x72f00a439740121,0x2081bc06360ba049,0x3a0281a081b40303,0x7e03c102e80c081,0x2010207d0000204,0x10368000f0206e0,0x207a088102d8020f,0xfc050205b024220,0x6400040f44300008,0x207d00400040fa0,0x701c000207e01400,0x103f09e000207,0x1b803000103f008,0x7000081e8030001,0x40f83e000081f0,0x5e01400040f80080,0x2f0ba0817a11040,0x7c00407040f81002,0x1407040]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 := n38_g6 (decHints n38_P 4535 [0x24df0b38bf72df5b,0x64df8b1bb8bed197,0x1158b331c15b1111,0x65df8113b43b426f,0x5940f26f6ad45df5,0xf0505007072e095,0x35e0b0f05055570e,0x505006671e06355,0x639938e05055570,0x500550505006671e,0xb0070082df03b8e0,0x2200db0c0cdb6e03,0x3b593df03b7072,0x6b93397e03b0007,0x505006b6b70e2b,0xf078e0b0f0505557,0xb399305072f2924d,0x505009b9b722209,0x24d4df079e055570,0x5df0500700b0b050,0x3b54b1e0558e0521,0xf071e053b3b5555b,0x2e50007052b15d,0x3b3b1e54b0055,0x57072e080b0b83b,0x4e055e0525df0500,0x505004b071b551b,0x505004051b551bae,0x505007074554ce0,0x5e9f0505006aa6ae,0xf0502f45dfe9fde0,0x4b03b03b006aa682,0x3b5e04b4b70e2b0,0x5b05b007671e064e,0x5b5b5e03993f9f0,0x4b2b2b4b3993500,0xb1b046fae0503300,0xd050f0220001bebe,0x12e0bcbe046f00a,0x5df13c5df1011161,0xf471f0af1be5df2d,0x2f6af82e1462f4f3,0x6001152fc0f7af9,0xe05081574f16671e,0x500b36f520f57073,0x5557059591e053e0,0x5e0505007073e050,0xe1c701c91c91e05,0xe0d3f2e0dd8e01c0,0x5557055051e0dd2,0x500b2f0005000a5f,0x1df513e0500073e0,0x50505a8affa1dfea,0x1df0b1df574f5505,0x5050555abc0df1b,0xf50b1df57073e085,0xab1df0500ea1d,0x75e080505a00091f,0x73e050050504f00,0xf05fa1df51b1df57,0xa000dc0df2e0ab1d,0xb5073e052e0505,0x3e05055570595900,0x3e0e0f0500500707,0x702ab66e051e051f,0x5df5605000887005,0xb52e0505725df582,0x1e5959705ae0eb5e,0x55e054e0773e050,0xb995df17671e060,0x3e00b2b5df00b001,0xb0bfd86f0b2e077,0x7671e063e0900b00,0xdf0cb081cba95df1,0x1f061f00778e0ee5,0x2c0df52fcafaaf8,0xb00e8b7051e0982e,0xdd9e08b98b91af08,0x5650df09af0dd5e0,0xf0091f08af5bc0df,0xa5e0b2f04fe0dc0d,0xa0340df0a00a01e,0xa01ea03fe051f3e,0xfe0d3f5e073e0a0,0xfeb6f1dfeb0001b0,0x1b01b01b02205f1d,0xeba0febd2f4e0d0f,0xfeb0d0f1e0a6f5e0,0xdf4e02d0dfeb3d0d,0xa1f01fe0b3f04d0,0xe2b54b30050356e,0x5bab58810014b4b5,0x350dfc6f5555b555,0x8855b52ab61b8b3,0x1b3b3b6f95b705df,0x116b2b2b6b1c1db6,0x10f1e141c8b13123,0x44df11466f4c2f1c,0xf1cbaf0f0df8b8bf,0x8b8bab00ab0b14f2,0x70070b1414f1c11c,0xdfbb5df00ab0b0b,0xf33fde5df7d5dfee,0xf2f0dfe2f1f0df22,0x7fbd0df3f0dffd0d,0x2f0b41f33f0bd6f8,0x5051c1c1196f76f4,0xe01110b5f0555705,0xe050007000100142,0xbca1dfba1df536f3,0xf520f55051150161,0x15161b3b1df2b1d,0xdf57073e00b50515,0x1df0500ba1df52b1,0xb150166001b0068b,0x54f0df0072e03300,0xb1df57073e050050,0x8b1df05ca1df53,0x1e0150166001b006,0x1300085070003305,0x106671e060103e13,0x2e0111010045e011,0x3e030b6005702cb7,0xf85df8b95df8707,0x760006082b5df080,0x3380088197f12e06,0xdfab7074e023f1e0,0xab00b095dfabc95,0x67600063e0ee5df,0xdf10cf0df5f0df0,0xb30013f0077f1bf,0x13130102e151e03,0x4e0101e10060643e,0x1b01e1ba01b011,0x464601fe066e01b,0x6ae01b0fc01b001b,0x1b001b046467e066,0xb66604fe07060060,0x1df1b7f1df1b0001,0x1b0006d01b02203f,0xb101df1b00660d0f,0xe0ef0df5e0df0df1,0xdf1b001df1b0d0f1,0xe06d0201df4e0ff0,0x446466e0faf7e065,0x5e041e048e041e04,0x1000111005550b0b,0x933e050007000100,0xb50b35061b15010b,0xb355051150161b0,0xb0519015161b0b5,0x30303190161b0b93,0x1e00b000b50b53e0,0xb00b3b0071e0333,0xb000903000300,0x300150166001b006,0x2b1e085000330900,0xdf1b8f1df1b0002b,0x662e01b02202f1,0x1b2e084f1bb7f1b,0xf1b6e0501df0043f,0x43f4e0601df1ba7,0x20026e0c7f7e066e,0xf62df1b172df1b00,0x1df1b664e01b0220,0xe6f01b2e01bf1be0,0xbf1bd01df1b7e0,0x10b1ce069e0e6f4e,0x6640000b60b10b11,0xb40b4509901110b,0x61034f08e2df3b1e,0x6aa6de2df3b0b60b,0xf151115331353f70,0x455a4f111545cf2d,0xb35d7f01104211df,0x1f060cf2df3b0b30,0x3b101453f899805c,0x1313813df513534f,0x111066401b05601e,0xb0bfb11101458998,0x2e071e034fd7f3b0,0x11010003b3e03b05,0x53b1511131353000,0x43b4553b11331034,0x55545453b011101,0x4e046e0400607050,0x503df0500555656,0xe041e04040400050,0x211df3b0b60b68,0xe047077e0400053f,0x1060060101e1313a,0x1313000116e01331,0x65b1513df52e1513,0xbf01131136640005,0x114511df44454057,0xb10b1110b15411df,0x3131136006813df0,0x30b0b40b45099013,0x311060060101e131,0x3e1308130116e013,0x681b43df1943df,0x4f11333115008186,0x7f11813b1484884e,0xdfdb3bdb0b30b38f,0xfdb3bdb603993d83,0x3bdb353dfdbd4f4b,0xfdb0db0220022000,0xdb6e070db3ba11d,0x3bdb0b30b33e0e7f,0xe060d4f00b11dfdb,0xe010011001006671,0xf8e03bdb811dfdbd,0x930b06fe073e0e7,0x21df101035ff11df,0x45b2e40b4bf161b1,0x1b004500466a41b,0xb2e484f1b6604d1f,0x40b0c4f00466a40,0x30b0b661bf1b7007,0x93b9083f13b70939,0xdf1b634df1b004bb,0x40a02b2b00220534,0x6652e02e64ad21df,0xa02200b1b0b1b1e0,0x664a3b46b2b2b6b0,0x5df3b66007076e0,0x609393c1f93935b7,0x65df15040cb8bcb0,0x6a6f0fa6a6235df5,0x2e15131313501dfa,0x6640005691475df5,0x4454057bf0113113,0xbab5f11df114c4f4,0x1df061b0b3c85df0,0x7fe11df101035f41,0xb1110bb11df1b1fd,0x4c21df3130b30b10,0xb1f8101e104440b4,0xe03e10110ce1550b,0x1b0b30bab1e09e19,0x10cb0b03b12cf3b6,0x13d85df1e10b0b10,0x6916a5df103b131,0xb519143b4d21df06,0x930b03b3b0311313,0x110b9101cb3b161b,0x676000601011313,0x11011102e10112e,0xe21df030310b0b3e,0xb30b310b0b10b14,0xb93b0b083f13b470,0xbab0bab1e05bfb,0x1e070003030300b0,0xe0800b3e05bf0b3b,0x303b85df8d95df84,0x82b5df084e03000,0x8813b12e06760006,0x550002f1e0333800,0x76000605000b30b3,0x50052e0100012e06,0x10075f1e0111500,0x60001010102e101,0x1313101313010006,0xb5df1e85df1e13e0,0x48bf3b103b131134,0x313b0b15143b0606,0x31303b3b03b3b131,0x1010111060600011,0xc1f00a4f3b09081,0x7600061e09393f9f,0x12e01001003b1e06,0xf919910b11150010,0x31106064440b44d1,0x110500b0b35f131,0x9091e00bab0bab1e,0x1083f067600063e0,0x111900303000b13b,0x400abf2e01313010,0x5e101067600060,0xb1311304e16e03e1,0x1e100606774f0f98,0x1131313050500018,0x30000b00c85dfab,0x6061b0060090930,0x4f10101f7fcb34f0,0x3031e002f80e7f0d,0x7e19b5dfce10930,0x47431df070409bf0,0x2cf050506e101110,0x35fcb05bf00b1f,0x3b1e043e01af083f,0x11e075fbb0010100,0x33130b10b1110110,0x1e104440b44e1f0b,0x611550b2cf033130,0x40400041e044464,0x44e09bf040e80df,0x40004004446463e,0x40007076e0abf040,0xf5df41b4646445e0,0x500466006df41b4f,0x1b45404d1f01b004,0x4601df1b664c21df,0x6df0b40b41b46464,0x40b0511df0046610,0x1b40b211df470070,0x6df1e461b46660bf,0x45466706df41b460,0x1b00450044e1f1b,0x461b46a7f1b6604a,0x440b3b4660b40b1e,0xdf1b700704a00b00,0x6a41b45b2e466d01,0xb6604a0a004a0046,0x466a40b2e4b7f1,0xe01df1b700704a0a,0x1b06000b1b0b1b66,0xb4e21df401b2e060,0x6df1b1e062e02e60,0x1b0600ff5df1b60,0x650548bf401b2e06,0x1b0b1b1e0661e02e,0x2e01b0601b06000b,0xe07076e0660b43b4,0x6df1b706df1b661,0x6e4f4a404f0f6e00,0x1f2e043f001b8e06,0x6a60f0f1e0c21dfe,0x2e0c7fce041e0d1f,0x1b6061b60646464,0x6a4a41b004500400,0x4641b60a0a0a0a66,0x760001b606106df,0x784a853f004776,0x77e6f001b000a087,0x1011311136e16660,0x593351e07e19e01e,0x34b4b50e2b54b39,0xeb555ebcb50b0b30,0x403f9155eb2bf555,0xe00b0beb5ebeb2cb,0xb3bf1b1e20004b72,0x41df03b003b221b3,0xb6661e02023b5e07,0x269b29b23e69b669,0xe663f06662b3e622,0x312021e040002201,0x116b6b10e2b16b93,0x1013e01115700101,0x705b2b15df070011,0xd051b551b1010,0x4006446005be0505,0x3e047e04240df040,0xe2b04b0404006446,0x115e044e04b4b70,0x319301011176110,0x111e05b10111011e,0x20001bebeb1b046f,0x46f1e0bc0b41df02,0xdfdd123e078f9e0,0x3b22200110473,0x3b00d3f4c2e03b22,0x41df3e03b3e044e0,0x1bebeb1b02b2b0e,0x8fce0bc058f02200,0x1b3c3c1b20022e05,0x1e046e094f022000,0x3e094f2e0b8f0dbf,0x8f0701100e41df,0xffa3df0108f40240,0x117012e0111f13d,0x17e044e01b3df040,0x110018815b191e18,0x5b80b88498f181c1,0xe108009818183b5b,0x3f8818f84c4c15f1,0xb0c0cdb00111c887,0x7003b02200220d,0x1c1ae3df9115e011,0xc8b15111011991e1,0x1e101c05f1141c11,0x4e44df44cbf46bf0,0x44761df521baa1ba,0x43b1baa1ba43b404,0xf110b1104c4704c0,0x110e51df70112017,0x18b18b910ff44df9,0xb1701c05f12f709,0x3df001445fdd27f0,0x17f4d51df301e1ae,0x919910110438f111,0x11c1c8b17f550b0b,0xdf4c161df1c12f1e,0x91c1c900104c261,0xd51df0221e02b2b,0xd51df7e041c1c07,0x221e0ac2fbe3dfa0,0xb2b0d34df0e51df2,0x46bf161df038f02,0x3e038f008f3e0404,0x22000a66fce3dfa,0x61df6b2b2b6b045f,0x70d3f04c0004cbf2,0x21911c17e045f000,0x1111c0101211101,0x10121911c101e14e,0x14e01111c0101211,0x21e022091c1c901e,0xc8f6e011700c8f02,0x220022000644600,0xf04970df04044404,0x64463e042e01c,0x404449b229b04022,0x7e040007000a8f0]) (by decide +kernel)
def n38_d6_1 := decStates n38_I wBank 10 192 [0x3c04040be098205f,0x6081bc08024103,0x3c102d81c0816c08,0x207d00c14040d65,0x6812008207d0044f,0x41036806008207,0x1b4050241036806,0x4856081e8030141,0x604c102f03608178,0x20205e02413040f,0x602c102701608178,0x48206e00c09040d,0x36012008207c020,0x5497ca91f80a0482,0x52f01c0004a7e07c,0x69005f0947e0004,0x5004802e8104017c,0x3f01e0695405200b,0x50580d3e82a0b01a,0x69d8090580d3f00,0x603804069d800008,0x2034ce718040699,0x27502002034ce0b8,0x2c0101a751240203,0xd3a8020101a751,0x7c090080d3b00a01,0x121101a7e0880d2,0x540d3e8280a81a77,0x17c070740d3f00a0,0x30320001a7e0740d,0xd3f00e0001a7,0x695c040000d3701c,0x3e8280901a770700,0x20480d3f00a0901a,0x697c090480d3f03,0x5370420381a7e064,0x5f0980d2b8160381,0x52f8dc0697c2a034,0x697c7f034be1581,0x6034be4981a5f17c,0x1081a5f0380d2f87,0x706c0d2b89e0695c,0x2f8720695c13034a,0x697c28034be0f81a,0x349e0b81a4f0f40,0x601a4f02c0d27808,0x34fc02834069f42,0x69581b034ac04856,0x270120981a7604c0,0x31340b0349c0201a,0x18ba0b00c5d0b80,0x280c5d0780626804,0x62e000031741,0x600e0317412018ba,0x17411018ba0380c5,0x18ba0480c5d06806,0xc4d00c06268060,0x54832f8120317008,0x64193c1220cbe0,0x782d848b6029064d,0xec00a1c5c0090e2,0x58020f0ea000041e,0x7875004020f0ea2,0x7012010787601402,0x3c3f012110787,0x117c7d00c3c3d81c,0x108fc098845e04c4,0x217809108bc04826,0x86b2dc263e06c7,0x500035978001acb6,0x16c071acb4000d65,0x2cb2008d65d13c6b,0x1f4000582e3f0023,0x382a171f8010582e,0xb8fc0082a171f40,0x6048000b8fc0383a,0x5c76064000b8f,0x62f81c0005c7e01c,0x7e004120b8fa0e05,0x40385c7e084070b8,0x330b8be1305c5f06,0x60f85c4f1e42e2f8,0x10682e3e8501713,0x20101e5d0580f2e8,0x5c0000f2e82a0797,0x72e824079740003c,0x79740703cb80381,0x303cba4881e5c244,0x2e01e5d0440f2e8f,0x50680f2eaba07975,0x2a806079740903cb,0x79707b03cb80401e,0x214ae0b10a5f0240,0x690a5f068852f804,0x1748c43cbd0a0bc7,0x15032bc2a3f1590f,0x144d96c6540cac3,0xda3f010051367b,0x190da2f01c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_1 : LevelN true n38_T 6 n38_d6_1 := n38_g6 (decHints n38_P 4196 [0xf701c01813b38998,0xbab99ab65f113b88,0xb0b170011c918b18,0x165f0360df15baba,0xb104730dfc8f13b2,0x1c18b1510b192e13,0x143b4761df11c1c1,0x1101110102e1001,0xe100700010010101,0x1010101111e02,0x51df042007b03b11,0x1b4a61baa1b4000e,0x460f0360df98f44,0xdf40058f730df00,0x730df438f44b0073,0x60064441b64441e0,0x4c002e4761b844,0xc88f778448007007,0x770077dbf360df4,0xf0077004445f44b0,0x311773bbb94f730d,0x71df11981815b111,0x1e1088271df8441,0x16101111c8844f81,0x101010b13b5df11,0x1101e101d8f1e070,0x1e08c0fcb5df87e0,0xdf00fbf1e0700f4f,0xf4f000051df071,0x85f000111eaf01c,0xb37f708998813b30,0x7f7e01c55f018813,0x2e0910f22f91af02,0x1000b0b0027f0007,0x101011161011c01,0x400a8f2e0310af3,0xbe13e081003e1070,0x1e13111311b5df,0x47871df070401cf,0xf0eaf551df5e1011,0x460f3013b111081,0x100ddf4f013b1100,0x7e5dfab03b1e01,0xe0360df1e0f9f03b,0xf003b0073f44f3b3,0xf8e011011e085f55,0xf000c16dfaa1b060,0xf5e015f171df0060,0x3b00400042e0360d,0x77626df3b44c1b4,0xc271df43b1e04770,0x37f77007718f3b44,0x60df000d3f4c0fbf,0x50357007b8f003,0x9914b4b50e2b54b3,0x5555b555b5ab5881,0x1c35553be40dff1f,0x8a71df55b52ab61b,0xdf881df1c091c198,0xe8f281df381dfd81,0xe0df1c001cd71df,0x2519916b2b2b6b01,0x881df0e1c8be8f51,0xcff81df1c981df1c,0xdf4c4c481df1c1c4,0x71df4c4c681df581,0xc71df181dfe71dff,0xb2b2b4b3001c033b,0xc3b8b3b811519914,0xcf8f3b1c1c981df1,0x3b4c4cc81df3b4c4,0x10b2091213b3cf3b,0xb2039feb4f40df9,0xb14f40df91cb9121,0x24064064440640b3,0x44a4f40df2b2b452,0xff40df3e4aa4a4a4,0x2240640644406495,0xa4444b2b2b4ba40b,0xf40df39f0b1e4aa4,0x2001e2ae044691df,0x91df022022020200,0xe0b91dfa91df09fc,0xb61b515b30e41df7,0x6f1f063b54a1df13,0x3a91df064f61ba6,0x1e0100089361b35b,0x5522100102dc201,0xa5f0555700050227,0x141e051e01114e0,0x7000502270552210,0x70700fe0b5f0555,0xe05502001e56e050,0x21e021e03b03b3b2,0x51e050004e252272,0x225022000500b2f,0x72200042e04ae05,0x451f51e048e05022,0x4ae050051e22e0,0xe03b022002200040,0x15e03b2e07071,0x8005b00072e01001,0x911503505b5b1e08,0xb035beb2805b149d,0xb5b08915b5ba9d05,0x41ba402bf043b58e,0x31501b91df8a1df2,0x1529f5525161bec,0x1955225161bec315,0x26a1df5514bd1503,0x3090003003330955,0x1e2150166021b206,0x519f700050547f70,0x30555a1d191e050,0x4e0990525bcf47f5,0xf57072e030229005,0xb5073e056a1df5bc,0xb535335033300220,0x50021e5ab51150e1,0xdf5a1df55b55b05,0x1ba66c6f063b5b25,0xb5b3c91df5a1df26,0x3b5b4a1df9113b61,0x385b09361b35b03,0xc3eb522514bd9115,0x9f19f519015161b2,0x110030003305259,0x99f57072e0332230,0x502285073e0529f5,0x1144554011109959,0x2555eb5eb55cb5,0x61b0b3eb8a1df055,0xb36f355250511501,0xf915525051150161,0xb52eb05b11503430,0x5115034725df915,0x5a825df974f552eb,0xb20f38250eb13055,0xb30b250519015161,0xb250519015161b0,0x7f2eb03155141d91,0x519015161b2c3254,0xb1210011e02519f2,0x2053e020073e014,0x4e034b3200300033,0xb3b0076e00b50b5,0xb02000981e0200b0,0x76e0eb8eb84e084,0xb02053e0208083b0,0xb1c32057e073e054,0x12864f053523ab61,0xeb0eb1521cb403f9,0xf05352361b8b320b,0x1e0e0f500028150d,0xe072e04b02250005,0x51e0992e02250051,0xb5eb51e04b022900,0x3300220b5078e0e,0x4b3223001100300,0x285078e05b55b51e,0x1001001001011002,0x50051e072e04b122,0x39f041b0a04a4022,0x15b115b03430f09f,0x3039e08eb5b5b09,0x7cf6b1df0b4e079e,0x79e09ee0d5f3e00b,0x3e0801f9b1df84e0,0x984e0834e0bb1df,0x808ebeb883b3e070,0xe092e0b0f7e082e0,0xfaa1dfa5f3e0700f,0xe0d5f05cf96fcb1d,0xe0300031e0100018,0x93fda1dfb5f3e07b,0xe0bb1df01a1df7af,0xf1df9e2027e02021,0xf6cfccf0c1df3e29,0xb71df01b7e2fb1d,0x21beb2e1b66a0f1b,0xb01b102df0af1df2,0x7c1df24f1b54f0e1,0x6cfdcf2c1df89f1b,0xb1b222023e0442e0,0xc1df00e5f221bebe,0xcf057f3e0402df0b,0xcc1df0202e5f00e,0x9fe020dc1df0200,0x1dffc1df020200bc,0xb9e0ec1df2c1df0d,0xb64ebdf0df0b4f0e,0xf22eb1b1bebeb1b1,0x2df202dfeb0fe1d,0x54f1beb1b00ebeb5,0xd1df84febeb5d1df,0xfb1df7d1dfec1df6,0x2b2b6b6b2e0662e0,0x8e1dfebbf1dfeb22,0x1e0602df0eb08c1b,0xc5f01beb24feb59f,0x22069f57f2e0202,0x6b23e0650dfbbf3e,0xbed1dfeb0e2b06b2,0xdf008cc5f0bd1dfe,0x2022e0d02df0fd1,0x221e00e1df00ecf,0x66d2f1b032f01b22,0xf1b2021b1beb2e1b,0x2df1b03e1df2e1d,0xdf1b001b1b702df3,0xb7e1df59f0e1b6e1,0x5e1dffc1df4e1df1,0xb9b2e0aa2e00c1df,0x9d1df1ba9f1b1e29,0x1e0802df01b02b1b,0x205d1df1bbe1df1b,0x9e1df1e0c5f01b2,0x9b29b23e0aa3e022,0x1df1bae1df1b2220,0xce1df002bc5f08d,0x79f000222e0e02df,0xde3f4e0220221e0,0xe0eb1beb1b1e2000,0xdf00f1df00e5f221,0xf1df0e5f222e0a02,0x1dfeb101df220001,0xe1df0e1b640eb029,0xebebbe1df0eeb1b6,0xd1dfef1df1b1bb7f,0x95feb0eb22cf1df0,0x62e0ccfff1df0,0xc1dfeb7e1df2b02b,0xf00043f01b3e0eb7,0xdfebeb4f1df0902d,0xb6e01b02020001d1,0x2df0902df0002b02,0xeb1b0c7f0501dff0,0x2027e058f1e0eb1b,0xa6f0fafef0df58f0,0x8f3e0bc0078f0a1f,0xdf4e1df2b0bc2b07,0x9e1df6d1df89fef1,0x1df0e1df69f0079f,0xf1e1df40fb02dfee,0xf000cc1df1e01f1d,0xe27e02082f20002d,0xf5e1df2b222b2202,0xfee27d1dfdcfff1d,0x1df23d1df3e2dc1d,0xf02df07fe02224d,0x2d1dfebebc02df00,0x12df93150143fbe0,0xdf9335b03012df02,0x1100100112df0312,0x23b1e0221e04b122,0xdf4b2224b2e28e02,0x6fe2012df3b3b112,0x800b850087007880,0x1e855883b8885808,0x6671e0610011313,0x46000111015e0111,0x600600600600646,0xb2df17e0666be060,0x11120c2df14b3df9,0x1c9f7212721110,0x2042227b3df3b202,0xdfab2df202002227,0x2242229f2df428b3,0xb202220022242220,0x71e2042229b3df3,0x11011ab3df3b1200,0x6c6c110003b10701,0x1c9f1135764df189,0x99011325df225df1,0x8148cfecec1882c0,0xdb5dfc22df887007,0xdf0c0feb5df09009,0x2dff22df122dfe22,0x2df8e31df032df41,0xf55722df8622dfc2,0xf11ecec051dfd22d,0x2df09902c01fb22d,0x1116101ec8881413,0xf001191101bb1910,0x1e1bb5b14bb4232d,0x111eca22df822df8,0x131034b5df111610,0x832df449f015b5df,0x32df0b1114932df4,0x532df111632df513,0x1136e17cf432dffd,0x102e19e04e101131,0xe12112011e011101,0x10011e0117072e01,0x117072e0105e11e0,0x10111011101011e0,0xb2b6b91de3df12e0,0x17021010121116b2,0x1001001110bb32df,0x32df1010101011e0,0x101010101010b1a,0x6fe104fe011173e,0xde01e1c32df01110,0xe01002e101110101,0x64463e0112e0772,0x4200202b2b002200,0x319fe01e404fe01e,0x32df61bab323b2df,0xf61b6a624b2df20e,0x126e3df16cf0342d,0xe3df20042df61bcb,0xdf0442df41b4a427,0x9d3df128e3df1fb1,0x80142df12d3df61b,0x4df61b32ff3df3ab,0x3df4bd12004df107,0x21b222820b20b17f,0x2220212104df1622,0x1d274df020072007,0x14df1014dfb24dfa,0xbc71df00b514df2d,0x2df8722ab61b3fba,0x261b6a621c4df2f3,0xb075df0c1dff32df,0x12dc4df118d4df61,0xafcb19129161bcb8,0x36c3c50720b2cb42,0x50920df7282ab61b,0xf720b2cb4c20df19,0x3b881b1b8338839c,0x8e32df83b888ab88,0x90b58820df342df8,0xb0b11440b0b40b99,0xe0b042df3b0e0bc,0x42a24a50b3c442df,0xc42df2ccf29cf41b,0x1b660e1b842df1b2,0x2df1b2221b1b3c0e,0xfa72df1b0372df27,0xdf0e1b001b1bd72d,0xb942df642df1b542,0xb2df2a91df742df1,0x1b3c3c1b203e22db,0xd42df1e02f42df22,0x2f42df0022e42df2,0xc3c2952df2020022,0x3c3c641b1b352df3,0x2df3c2223c3c1b1b,0x3cb72df0e62dfd6,0x252df542df1b3c1b,0x91df452df1bf3c3c,0xb2b2b222b28c1b2b,0xdf3c472df3c226b6,0xdf3cb9f1e021b762,0x222c52df21b3c642,0x3df22022d52df1e0,0x26b220e2b1e28cfe,0x52df3cf52df3c26b,0x52df23e02c52df2b,0x2df2201e21e01e2e,0x660e1b262df1b286,0x62df221b3c0e1b,0xb362df1b01bc72df,0x2df1b462dfb9f0e1,0x3e22b1b2bc91df16,0xf1b772df1b229b9b,0x2df1b1e02b1b852d,0xf21b222252df1ba6,0x202d42df21e0c52d,0xb29b6e22b5c4df2b,0x752df1b962df1b29,0xdf2e23e02bc52df2,0x21b2b201e21e0e42,0xb22261e2ae4df1b2,0x2b2652df1b872df1,0xdf1bc62df1b1e00e,0xdf2b2021e01e2352,0x62df1b22206e2ae4,0x3e02b2e2552df1bb,0xf1b2e201e21e01e2,0xf22202b2b1b2ae4d,0x2223c842df3c262d,0x42df3c562df1e02b,0x222021e00e2b23ca,0x3c1b201e23db25df,0x52df2d52df223c1b,0x221e02f42df2200e,0x5df2220200f42df2,0xc1b201e2e25df2e2,0x2b2b22200223c1b3,0x5df2e20200221e02,0x3c1b2022e25df2e2,0x2b2001e200223c1b,0x2c62df3c021e022b,0x1b641b1b672df23c,0xa62df0e3c1b362df,0x2df1b1be01df3c3c,0xf0691df3c03c2257,0xf020264e009f972d,0x3e03c942df3c462d,0x72dfdbf1e0e6f01b,0x202000052df3c3c0,0x3c1b2e02025e01b0,0x2023e094f1e03c1b,0xf2b222b00fe294f0,0xdf742df972df162d,0x4e21e03e23e0452,0x20e2b1e2ae4df222,0x42df3c662df22202,0x1e23e01e2b223cb,0xb8f09fe0201e21e,0xe0152df3c3ce72df,0xf72df39326c3e6fb,0x1e022721e1223b20,0xe23e051912913902,0xfe25b55b55e24e02,0xb1115453c4df1502,0x1543b4515b511153,0x3b0441d5644553b1,0x3b5c4a55c555c505,0x4b4b70e2b04b3113,0x112e010011e01110,0xe01e17072e010110,0x2e10101001101111,0x2df172e011100010,0x11e010019e010b78,0xcdbdb01013e0100,0x220c770c2220c70c,0xb0cdb00c3b0393df,0xc0c882df3b3bdb3,0xf723b3b5da82df3b,0x2df0c982dfcc493d,0xf22ca1d584df5db8,0xf82df11914dfa14d,0xb152e13c4df51131,0x55fb113311975df3,0x3b11543b4]) (by decide +kernel)
def n38_d6_2 := decStates n38_I wBank 10 192 [0x305e196172b42c3f,0x7a3d8143d16c028,0x7815078163d01005,0x3c0b1f400078163,0x28163d8140b16c01,0x1e808054163f0100,0x82a0b1f01405416,0x58fc0282a0b1f00,0x600c00058fc0a000,0x2c7c02000058f,0x63f00a0002c7c004,0x8060163d8101002,0x21682c5b1bc162f8,0x1058fa0a0020b1f,0x47d02001058fa018,0x460402c7d0200505,0x13058bc1302c5e0,0x7c0202c5e0a0162f,0x401058f8040120b1,0x267b01409058f804,0xb8012205e020183,0x7c0e001463f00288,0x56927a083f0ce192,0x7e0d9b25e3647e0b,0x25e178132f0bc5e0,0x1e008f6328045702,0x47b0481e008f60a8,0x480f0047b2301e00,0x2358220f004731,0x47a088022d82e0f,0xe6050045b024220,0x5c4b008be0401401,0xee258045b12c022,0x1415008fa0402a01,0x45b01c1d008f40,0x8f40c800011f81d,0x1c00008ec0c8000,0x47d02000008ee,0x3b00200004750140,0x6000023f02200004,0x11f817000023f01,0x401800011f804000,0x8f404000011d,0x47c15800008f8070,0x2000047c1f00000,0x23a00a000047c0,0x45e5a8022b80200,0xbc04040011dc5d0,0x5c08080023b04001,0x24011f408048023,0x8bc04824011f805,0x1f408230023ba220,0x5c34011780523002,0x2007008ee0c8045,0x38047e01407008fa,0x3f016038047e05c0,0x1c023b00603804,0x11f02101c023d01,0x6080e011f05601c,0x7008f80080e011f,0x60115d12008bc028,0x16008bc588045e5a,0x401178080e8023b9,0x23d8101d004760e,0x408190023b8b2320,0x22011dc05190023e,0xae0a022011cc080,0x45b0a8022dad801,0xb604030011dc2b0,0x473060022983001,0xae298045f020180,0x5c0814c023b8a601,0xaeab8044f0cc022,0x45f0a0022f87201,0x4022f87a0117c040,0x520113c2c008be05,0x46f008ae50804571,0x2eb7004575b4022b,0x4775bc022b8a4011,0x3616004570200900,0x45b038022d87c011,0x22d95e0116c2100,0x4011d452008a6168,0x7a040ac011d41115,0x411008ea02822011,0x45d01411008ea00,0x4023e95c01174ba0,0x7403004023e82e00,0x86011d405024023,0x8ea04002011d401,0x8c08008ea0400a0,0x71c8011788e008bc,0x1d8bf008bcaf8045,0x4856011f80904402,0x8dc04856011e80,0x117913008bc049c6,0x8bc0d8045e86c0,0x20045e300022f026,0x5c0237016011780,0x11f008024023b012,0x4802011f0091580,0x75a07e02812011f0,0x2f012158827e1047,0x20a3f1207e04882]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_2 : LevelN true n38_T 6 n38_d6_2 := n38_g6 (decHints n38_P 4681 [0x4b4b70e2b04b3993,0x119e033000530500,0x3e01e1a13df0ae10,0x31e13e01e11e01e1,0x671e06110101e131,0x111015e011106,0xdb222db7dbdb0cdb,0x3bdb0193df22db77,0xedb3b00dbdbb93df,0xdb3b192dfdb3b3b0,0x723b3b512df392df,0xdfdb1293df0c93df,0xe198190f492df292,0x1181e13df1123df1,0x2df1118c92df8818,0x393884592df1869,0x161b91a2df0023df,0xb6a0923df06a6d9f,0x2c1df592df2a2df1,0x227dbdb0c92229db,0xb3bdb0193df22db7,0xb3b3bdb993b00dbd,0xdfa92dfdb3ba3fd,0x2db0d93df23b3b06,0xdf992dfdb1293df2,0x3df574df060dfb92,0x2df4a2df1c3df33c,0x3b13b61b6a2df18a,0xc1115b111674df11,0x4fcf13b515113b92,0x4df44883b3b1143b,0x46c3df1b45b44477,0xfcf4aa2df1b45466,0x4454f1b66592df44,0x3b45c3df444874df,0x43bacf46644ac3df,0x6542df1b1b48843b,0x2df119323414df26,0xdf103930724df1e9,0x230824dfabbb99a2,0x1ba3f161b8c14df3,0x2b1b52621b1b6aaa,0x64401be34df01b2b,0x665e92dfaba2df2e,0xdf221baaa1b24f1b,0x944df344df1b0734,0x664472b2b7001b1b,0x6642df1baaaca2df,0xb54df22ab0f54df6,0x92dff92dfa0a2df3,0x1a05df1210d05df9,0x323db43a2dff92df,0xb93c92df0415df6c,0x805008700788db61,0xb88858088000880b,0x26835df21e855883,0x5df4a6e92dffcfa2,0x45df89fa606a60d4,0x2df4a6a35df2260e,0x260c55df61bdcfa9,0x742df3b4a6b35df2,0x5df221b0e55df61b,0xdf3a2df0a2df1bc3,0x51116dcf742dfb92,0xdf375df52e12c4df,0x2df1133153451575,0x11514acf4445457a,0x700754a2df692df1,0xdf58001e80008898,0x18188a5880880f95,0xa5df11188339818,0x5dfbb1115e5df3b1,0x4443b44aa2df11bd,0x8a2df8331381e13b,0xab99700711553b,0x5dfec5dfab01a5df,0xb5d5dfab00abab6e,0xca2dfaba2df00aba,0x1d9f9a2dfada2dfa,0xe5df9933550b110b,0x3b161baa5df30307,0xb001b5b001baa938,0x644a1b01bc16df01,0x866a1b7c1df1ba56,0x26df880806df008a,0x8484870078800886,0xe05df1e6942df1ba,0xfea2df1a05df1210,0x1001e1313db4fa2d,0x15e011106671e06,0x60064646000111,0x666be06006006006,0xb8b8ba1d194df7e0,0xab61b36cd71df00,0x2b4b382228350708,0x330322318914b2b,0x4b2df883b2df83b8,0xe0875df5088a20df,0x5df3b000525df3b2,0x331110b30072e021,0x10b4b4b40e2b0b4b,0x4510b0b111099011,0x60b0000b60b0b40b,0xb0b02e14b5df0b7,0xb10b10b0b550b0b0,0x831e0b11332df0,0x84b4b80e2b84b380,0x58fb80833380582c,0x8778000871e85588,0x80385df5888db5df,0xe8558800880c5df8,0xe858722df8622df1,0x6c82c8768000861,0x888fb5b880083338,0x72e03e1885888fb,0x2110100011e0107,0xb1d13df10c010010,0x3df3b0c3bdbfb0bd,0x1003b107023b72,0xdf00100011101110,0xe03b7e03b703b723,0xb999fb292923b072,0xb5b5b3b5b11fb5b5,0xbfb5b105b223b3bf,0x5b3bfb3bfb5b3bf,0x3b5b6c5bfb5b0909,0x5b999fb5b5bd43df,0xfb5bfb3b005b003b,0xfb3bfb5b5b3bfb3b,0x7272e2db0c0cdb22,0x2103b222721e023b,0xb007222020222002,0x123b0072093df23,0x2112721202202220,0x214ab2df9b2df111,0x47427b3df23b73e1,0xe3b112103b3b012,0x7272e215511143b1,0x200220011221e011,0xf10ae2df494df022,0x1150c3df1ba4594d,0x1154d3df11453533,0x1fb2df5111011121,0x115507f467f44454,0x1157d3df11453533,0x14f5f4515b510112,0xf11150e2df4bd2c1,0x552c511995112c2d,0x550e2df559f3df11,0xdf00212151e2df11,0x3c2df554c2df5760,0x3113331151c2dffb,0x266421b256311915,0x474571205304df01,0xe1dc2153e2df1151,0xb0145c2df1bc2df3,0x461ba1dc13b72aba,0xfd2df3b72b1baa1b,0x461b1b5dc5c2df72,0x5422442265551b65,0xfb5fb557f2df1e45,0xfdc0005fb0dc22dc,0x5154512312451157,0x2df11dc125af2df1,0x4df011cc2df114ec,0xf0e2df5329a1d158,0x5007015c9f50d2d,0xf9125200721d2df5,0x4df0b50709ab884d,0xe2df203df700b342,0xf0722d2df53e2df1,0xf0701255b2df8c2d,0xdf103df20200924d,0x272ab1f3df2503d2,0xdc2df722ac2df002,0x20227c2df001c2df,0x219c2df210022dc2,0x5539229559955920,0xf550e2df1e5e24df,0x5d2df5860df5203d,0x2c9f25fb4d2df55,0x6b2751b555dc2df0,0x220021e521e02522,0x59020022250222dc,0x2522a250e2b2291b,0x2dc22002555271e0,0xa1b5a02002225022,0x551e0b80df252522,0x22002e25007c2525,0x2a1b2f3dfa022020,0xe2b221e02ec2df2,0x2df3c2df4d2df727,0x222ec2df720025c,0xf552022dc2202220,0x2dfdc22251b53f3d,0x2df5051d2df0dcfc,0x2df2c2df55d2df0d,0xdf07cdc6c2dfdc4c,0x2dc051f5603df2d2,0x8f3d2df00dc2,0x33133312ecf0dc2,0x21101000100107,0x7272e211fb901001,0x2200125fb1e01122,0xd2df720200212102,0xabfb97d2df8d2df6,0x21e025b227272e29,0x2cd2df22001fb227,0x227202002225b022,0xd2df00722bd2df00,0xf0022dd2df220226,0xdf2022ad2df29d2d,0x4df1ba6cf4df1bf4,0xb9885a4df61b2c4a,0x11106671e0631133,0x11011e01001111e0,0xfa4df1b3b6a10001,0x11106671e063113,0x111011e010011e,0xb4df114591511150,0xf451fb5101121150,0x4fb3b72cbcb4fd2d,0xf5f3b726aa66aa61,0x70d42df5c2df72,0x1072a80df003df05,0xf603cb675df31252,0xf70891d4df803d4d,0x41bc2dffb2df303d,0xf0705257b2df1172,0x4df2504202004d4d,0x22e2df002272cb6c,0xd2df0007f4e2df72,0x211210041e2022e,0xf113312345331532,0x41303df52e15bd4d,0x1112145e2df4445,0x229b27455454e2df,0x41e20021e521e024,0xe231130200222402,0x111211e011126242,0x111210241e210dc2,0xe042424226a56020,0x24003af25dc25551,0xc4df602024220022,0x7272e21e024226a7,0x25c2df67f5e2df,0xf1e2022200222472,0x6272e2311320e42d,0x2221021111e01112,0x9910101020111210,0xe0210013e0500070,0x11126272e231134,0x210241e21022e11e,0x6272e23113020111,0x2221021111e01112,0x6d2df72020111210,0x11126272e2311314,0x10241e21022e11e0,0x2df0022720201112,0x20226d2df007226e,0x4df120211210041e,0x5c6a3b1507e2dfdf,0x60df725b122ef4df,0x21001112723b146,0xb017020102102111,0x210017e05000104,0x5df1115453533100,0xf451cf2df5111570,0x158e2df01124de2d,0x5df1115b45b91fb1,0xf45b1fbfb1115b90,0x5b9e2df01124ee2d,0x4fe2df729d2df122,0x1127272e21e13b12,0x1109c2df23e11e01,0x10224220f2df2221,0x271e120200111221,0x3b3b0121472be2df,0xdf206e1ff2df7e10,0xb0022721e12401f2,0xf27d2df12121002b,0x2f2df2220272ad2d,0xf22722023b002422,0x3f2df72ac2df2e2d,0x23b3b521221612df,0xb13b3bbbbb1e3b1e,0x6e2df2721100211b,0x216f4f2df72bd2df,0x311545315353bbb2,0x143b4515b51e134b,0xe06311353b3b1115,0xe0110111e0106671,0xb010055001101012,0xb3b5555b553b5154,0xf403f91110001513,0xb0b0615df00b815d,0xab99abae2df0141f,0xb3e2df0b3ab15070,0x253b10727f2df21f,0x5df08915df61b8b3,0x603cbcb301018071,0xbc2df89cb80a15df,0xf070253b11724011,0x1cc2df120200b15d,0x325501107248f2df,0x1b4563311975df15,0x111853b811156644,0x3b1115143b4515b5,0x21021e12723353b,0x220023b22720211,0x2990200212102220,0x22200220025b227,0x11127233020011,0xe102011102221021,0xe11e011127272e21,0x2111022212211022,0xb03b127002010111,0x8803e141e0101003,0x43b13b9e2df034f,0x3b1113b13b23b3b1,0x531101e101114bb4,0x153b113312345331,0x1112143b4513b511,0xb1129555999553b0,0x555fb55fb553b114,0x15353b001125fb3b,0x153b114b31234533,0x1112143b4515b511,0x2e013bdf4df153b0,0x12020078e02e1707,0x72e080b0b822001,0xdf0504b010020057,0xf1220001258e0525,0xe011172e213b7e2d,0x100122122121213,0x222b22442e207e20,0x43b223b3b4445b,0x202220023b002227,0x222022be2df24002,0x60df22722ec2df47,0xb2e4224b22f42df6,0x48f2df7c42245b5,0xb224b22e5f660df0,0x477004443b2240e3,0x35df0442224b223e,0x445bfc2df5444051,0xf00242446f2df242,0xdf3bef4df3b5ce2d,0x7077073b2b1e2fa4,0x1e722002723b22e,0x5b1d2df050135df,0xdf4042bc1df42520,0x2503d2df20200f45,0x80f55df8aa8cc1df,0x3bee2df053f708aa,0x22dc2dc24242266,0x2df2202022200240,0x2002223f2df002ce,0x2df2400cd2df2fb2,0x201e2dc1df02e20f,0x220023b727220022,0x20221f2df242200,0x5f2df24f2df002e2,0x28d2df2200635df2,0xf2fe2df0022dd2df,0xdc1df20201e22f2d,0x11127272e21e122,0x29f2df221022e11e,0x2899802011121022,0xbfb1e025b227272e,0x2225b02221021f,0x5007072e0899802,0x51e014e0875df050,0x1007072e089984e0,0xbfb1e0a75df05b01,0x5b2e01011e01000f,0x143b115b5b103104,0xc430f115b10113b1,0x5b3bfb1988395df2,0xf695df5b112c5bfb,0xb5b99fb90e5b795d,0xffb3b1e0fb403dff,0x72e011fb5b5bef2d,0xb805bf9f05b0070,0x5b5b0005b3e080b,0x5e04e107074e0500,0x74e0100101110111,0xbfb6e05b89980070,0x1e060010012e05bf,0x72e0111330b00767,0x101551e0503df00,0x8998007076e01100,0xe072e01c5df05005,0x52e055500e30df1,0x899805007074e010,0x17e055e0ac5df050,0x2e0af2df007072e0,0xbab4d5df0b0b0f05,0xf2df72e0603df000,0xf2df000103df1e0a,0xf100a5f1e06b2dfb,0x1007671e06505f0d,0x1e08e5df0003df01,0x90df1e08cbfd5df8,0xdf01001010170000,0xb5f1e08b2dfdf2,0x8f5df05b71161f0,0x5b5b000f9f75b,0xb003b05b3b3b3e5b,0x7015b555b3b5b5b3,0xb5e03b880003b000,0xff2df013bef2df03,0x5b007071e034f001,0xc5b1e08f5df05b00,0xb5b2e05b1e05b5c5,0xdf05b05b0052e05,0x5b1e0026df05b098,0x4e05b5b2e05b5baa,0xb003b0052e051ffb,0xe08aa81e0726df03,0x3df03b3e03b7072,0xb31130053f6e03b4,0x1e01331124b2b2b4,0x3102011202221021,0xb4b40e2b54b30151,0x1fb53e105ab03e14,0x14903df44a03df54,0xffb10430f5803df1,0xdf11f03df988495d,0x6fb0005b68fb1703,0xfcd5df5b01110017,0x5085005b5b1f5d,0xdffbfb113df5bfb8,0xdf703dffb11fb013,0x1185b03df855be03,0xb40e2b54b3151331,0xe105cb01131134b4,0xf4445415b213df52,0x3315313df114413d,0x1134b2b2b4b310b1,0xb10b111099013313,0xb0b40b4511813df0,0]) (by decide +kernel)
def n38_d6_3 := decStates n38_I wBank 10 192 [0x5800194ac000ca57,0x4ab0e0ca5501c652,0x3d0f0fe1d1f80232,0x25d0048d2e80e469,0x15078faa78f40523,0x47e04800078fc008,0xe0003c760640007,0x1e3701c0003c7e0,0x3c7d0701e2f80800,0x340903c7a004120,0x3c33078be1303c5f,0x9e0b83c4f07c1e2,0x38010681e3e8080f,0x7e000485e0101e2,0xe1897804090bc12,0x45e02c312f0623f0,0x222d80e111781208,0x1117c75088be088,0x3088b6040445f5c,0x4028445d004222e8,0x11088f404822111f,0x45e02475088fc048,0x223f026111782b08,0x8024223f012b80,0x2111f003024223d,0xbe02812111f0090,0x147b0540a2d82a05,0xb6000145f020150,0x145a0000a2f00005,0xa2d8400517c000,0x400516820028bc10,0x412028b6090145f0,0x280517c080480a3d,0x54028f62a0145b1,0xe0516c07028be04,0x407028b4038145e0,0x3c1d0145b0e80a2f,0x45f0e80a2d074051,0xa3d8e60516c7302,0x45b0440a2f810398,0xa2d8300517c1102,0x40516c09028be0c0,0xa2d8100d0147b06,0x60516c09028b60b8,0x2c028b2560145d00,0x2028145d0040a2e9,0x590040a2c8460517,0x22f0460516405028,0x568bc09028b40481,0x29761f1f8065693c,0x12c7e088965b0455,0x2c76258dc1412cae,0xba04ae25e5c47e2,0x22b997d721e822b9,0x47b002202f2e63f0,0x100382a7e0201855,0x4153e0020382a7c0,0x6c080e8153f00a03,0x2280a97c08060153,0x7c17054be3782a5f,0x100a02a77280152,0xc14054f61682a5b,0x2a7d05001054fa0,0x68100082a7d00c01,0x14153e80a0a02a7,0x297823020153e810,0x54bc0d82a5e0cc1,0x517a7e02c152f03e,0x454bc0417a5f0203,0x3a5e005152e800,0x74fc1a80e0e9f80,0x400c07074f40400e,0x383a7c00407074f,0x3074b60403a5f014,0x283a5d0041d2e80,0x70241d2f0160e978,0xbc680fc26884b,0x5e2ac002f10c,0xbc0c838001f86,0x17819568003f038,0x3f028090007e1e00,0x48003f00609000,0x1f001048003e01,0x408832001e805048,0x19000fc1a832001f,0x7e12819000fc0a0,0x100c8007e00c1900,0x4003e0060c8007a0,0x5805064003e0020c,0xe001f83501c003,0xec0a00e001d803,0x2007000ec0180e0,0x38007c00407000f8,0x3a00203800740140,0x3208003f00a03800,0x380005f060002d80,0x5c002f85a0017c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_3 : LevelN true n38_T 6 n38_d6_3 := n38_g6 (decHints n38_P 4684 [0x31003311313311,0x11e01e17072e010,0x131133e0102e101,0x913df176e010013e,0x1013e010013e010b,0x1e01e13e01102e10,0x13e05e1a13df0ae1,0x413fe01e405fe01e,0x2b24b399308fe01e,0x11221224b4b70e,0x2202220022dbdb1,0xb4b70e2b24b31130,0x1021111e01331124,0x229b311301120222,0x22e11e01331129b,0x4e26aa6011202221,0x2001e2aa1e022b2b,0xe03e26aa60222002,0x220022aa22b2b21,0x4b004bae0201e20,0xfe01e402b02b00,0xb4a694df4e0c13df,0xec1df592dfeb3df1,0x3df0b61b8b9f84df,0xb8b4bd8b9094df42,0x113900b011623df0,0x10111066021b2063,0x4df1101001100b70,0xf0b908b08ba1d919,0x992e0e71df0a23d,0xb7072e00b0008b00,0xb623df0ba23df0,0xb52394df0110073e,0xf07005d74df61b3f,0x223df1323df0823d,0x2a4df1b6aff4df1,0x8fc1df523df223df,0xe187a4df33183881,0xdf18323df1123df1,0x1911810b1884523,0x5f4df42af52af4df,0x6c140700b692df15,0x13df50315df061b3,0xb48331833b17010e,0xdf2e18415df18881,0x5b0114923df18023,0xb3b0003b2e0a75df,0x1010072e0d13df3,0xe00b0008b3e09900,0x8e00bd9f0b423df1,0x5df1b40a64a11007,0xe00d1df40523df03,0x7be0195df5e01af5,0xbd6fb23df0b4e0,0xb0b6b10b0000b91e,0x20b8b0b6b6b0b0e2,0xff23df2e0b199012,0xf0b0b133df0b033d,0x3df0b0ba90dfd23d,0x990b30b0b5b2dfc2,0x4b0b0e2b0b4b330b,0xb199112218b0b4b,0x133df0b0be23df3b,0xba90df533df0e0b,0xb70b0b3b233df0b,0xb22f0b770b000,0xb0990b9000b585df,0xe0b712df933df0b0,0x733df6b2df633df1,0xb41f1e0b833df0b,0xb0b77f0b5cf0b42f,0xb822289b31101830,0xe1333115228189b9,0xdf18c33df1b33df5,0x11817b2df1884d33,0xb80e2b84b3110183,0xe1333115228184b4,0xdf18c33df1a33df3,0x8611813b1884f33,0x85df0080af876800,0xdf143df2e1333804,0x8b2df043df1e8812,0x6af8181551df8181,0x18112c0df81a1df8,0x343df19113358180,0x3183b1884443df18,0x28189b229b311018,0x891243df4e133152,0x6c185b1884543df1,0x16c6c193e1221ec1,0xdffb14743df45b11,0x9d6c9188256c1643,0x13b91ec52805b914,0xcb115df321ab2809,0x883b13b49d91f7f,0xe88b84b118011800,0xb5b889c843df98b2,0xaa6443df000a6115,0x61b09d2b2b9d5225,0xda543df1ea443df0,0xdf9d9d5b5be4faa9,0x61d1df9d4498f843,0xf25df228a8680008,0x8872b2b70861b880,0x883b743df88a8aa8,0xa9dec48052df9d84,0x1110005bec115b11,0xb6ce43df6c5b6c5b,0xb991915bc43dffb5,0xa9d285df880116c5,0x91831886c5b9196c,0x884f43df11285df8,0x183b118703df1911,0x888100088987007,0xdf880880385df580,0xb822df818188a053,0xb6c08881898885b5,0x7e5df08988ec96c3,0x3f3ba9d895df3080,0x98f7f83ba43dfcb7,0x3df3088088088000,0x8885b5b8b8889c15,0x5b005baa98b8883b,0xf01bc16df09d009d,0x3df9d9d5b5baf43d,0x3df3eaf43df15f15,0xe4fa9d2d1df9da05,0xdf880df5df008a8a,0x3df7007880088626,0x8a8818f83b883be4,0xdfa888152df9da8a,0xdf3b0cdb61b93e94,0x653df30c33b0ce63,0xdf220c72270c0c5d,0x53df00c693df0483,0xf5d753df4bf0c0c4,0x3df583df215d853d,0x53df783df220c0f9,0x394df15d953df0c5,0x3b0c726b2b399318,0x3f0cf53dfb73df0c,0xbc63df0c263df0ca,0x63df0c0c192df0c3,0x21e02db7274e2720,0x1e0222363df2db1e,0x11b2df4f3df90222,0x12e26b6b70e2b26b,0xf0c463df0c721000,0x4e2002263df163d,0x2dfe53df0c1e01e2,0xe21e01e272e20c0b,0x7e23e02363df272,0x72ab99ab13ab92e2,0x3dfa73df0c3b0c72,0x3df0c0c992df0c66,0xf0c0c292df0cdbd6,0x1e27274e272763d,0x4df902221e05e21e,0xe03e27272e29ab25,0x63df0c963df0c721,0xc1e01e204e200228,0x2e20c292df563df0,0xe03e272e21e01e27,0xb93505df2e207e23,0xbdb883dfdb3b0c61,0xb160dff63df93b9d,0xa63df22db7227dbd,0xf53dfdb0db893df0,0x60df073dfdb373df,0x3df21160df173df1,0x3dfdbd63df22dbb6,0x3b39160df273df66,0xb0cdb3b0c22db61b,0x73df573dfdb3b0ed,0x3df22db7227dbdb4,0x3dfdb0db993df0a6,0xdf673dfdb973df06,0xf21f31df773df912,0xfdbd63df22dbb63d,0x4df300f873df763d,0xdb729b2399330baf,0xf73dfdbd53dfdb3b,0xdfdb263df453dfdb,0xdfd73dfdbdb3b683,0x2db7274e272db882,0xe0363df2db4e21e0,0xd82df8c4df302221,0x221229b9b71e29b3,0xdbe73dfdb7210011,0x4e2002263dfc53df,0xdfc73dfdb1e01e20,0x21e01e272e2dbc82,0x7e23e02363df272e,0x23cbcb339cb32e20,0xdbb53dfdb3bdb726,0xdfdb553dfdb383df,0xdf183dfdbdb0c783,0x1e27274e272db982,0xdf302221e05e21e0,0x21226272e23cbee4,0xb283dfdb72100112,0xe204e20022a53dfd,0x982df083dfdb1e01,0x72e21e01e272e2db,0x93b2e207e23e03e2,0x3b0c22db3b0ca5c3,0xc5d983df0edb0cdb,0x11df0c0cd73df0c0,0xc00c22483df7227a,0xdf5da83df0c31df0,0xdf0c183dfcc5db83,0xc22783dfebf02583,0x227212725dc83df0,0xcdb112223b22723b,0xe2772e200220cdb0,0x721227222e023b01,0x272e21cccc13b222,0xb10011222113b227,0x772e200220cdb0cd,0x2021e023b2e201e2,0x3df19915b6039932,0x83df0d4f0c3b0c37,0xb3b33b0c33b0c0ce,0xdf0c0c3320c23db3,0x3df27273b0c0cf73,0xc22393df3b3b5d4a,0xc383df1203b0c00,0xc22493df5d5a3df,0xe93df2e03b1e070,0xcdb0cdb008a3df,0x20200027702022e,0xf70973df0c0c3b3b,0xf83df0c0c3b0e93d,0x2025e0e7f0db7e0,0x103b00070db0202,0xdb0cdb1e04b12020,0x593df3b02022e00c,0x71b5c5c1b3b00202,0x3bf63df1e03e24b2,0x204e20022653df3b,0xdf3b983df3b1e01e,0xe07e21e02e272573,0xb5e26aa62e207e23,0x3df1e0420a3df0e2,0x53dfa92df4a3df07,0x2e21e05e2001e27,0x21e03e26aa63d1df,0xb3b173df7270e2b2,0x1e01e20022853df3,0x3e21b5c5c1b203e2,0xf273df422a3df1e0,0x22953dfb92df5a3d,0x1df203e21e03e200,0x82dfa83df392df3d,0xe01a3df6e2673dfa,0x4d1df0ae23e09e21,0x2773df3bb83df3b2,0x23e03e272e21e01e,0xdfc83df492df20ce,0xf21e01e2873dfb82,0x3e03e2d50df23a3d,0x671e064d1df20be2,0x8100f9f03b012e07,0xc6a3df003bde0199,0x72e0d4f0003b0c0,0xc0c3b0008a3df3e,0x1e1e7f0afe07a3df,0xae13b00bb1e17007,0x1b3df001e1fa3df,0xe10b3df1e103e104,0xbb01070742b3df1,0x34b2b2b4b311303b,0x2210211e01331311,0xdf24244b22011202,0x22245b52e4e3fc25,0x4224043b3df054,0x21211022e1002e12,0x201012102221712,0x12114b2b2b4b3113,0x4b3df27e11e08e12,0x228b3df222122110,0x101211121110224,0x23e1001112112020,0x102102e2105b3df,0xdf01e172271e1202,0x1ab3df7e10a2f6b3,0xb2e12409b3df204e,0x21211e0113e215b5,0x7e2001001221221,0x2b2b4b31101832e2,0xc1e133152281e14b,0x160068845b111816,0x5b1113306c008189,0x2b221116c811886c,0x74221e71e4772272,0x7221e70042270770,0x4b74b7072b22b277,0x701e707722771e40,0x2127220200770722,0xe2b24b399322721,0x1122111e2124b4b7,0x2002202220022100,0x116b2b2b6b911c12,0x11c7000110110121,0xf4df27201e14e011,0xfcc1005df0f05df4,0x4df6c4df20c4db3d,0x61b0b9c4df12105d,0x522466445b453df1,0x444041e4df01b224,0xdf1b6647c3dfaa4a,0x7c4df22466445d1,0xfa4447227044e4df,0x66252df1b4448c3d,0xf12101f4dfde4df2,0x22553df161b9ee4d,0xdf1210015df4f4df,0xb50c4fb3dfcc1005,0xf4df1215f4df2933,0x5df0c61b93c92dfa,0xb935b01615df1081,0x93505df0cd13df61,0x13b0f15dfbf4df0c,0x885000b70070b0b,0xb3b30b30b5b00b0b,0x40b111e0b5b5b0b0,0x4aff4dfa42cfcf52,0x55df7f4df26d1df,0x53df4a4205df2240,0x3bcf4df61b7d1df7,0xf8f4df2012df0ba4,0x4a4305df2240165d,0xdf261b452df853df,0x5df225c0265df9f4,0x953dffb3df5c1b40,0x1113367d1df452df,0xf375df51112c4df5,0x5c3df45b45b10a5d,0x3df1115b11196c14,0x361015b2c3df33e1,0xf5110110b1100113,0xb45b40b010b1475d,0x9933114c3df0b140,0xf3b1575df1330b0b,0x11bd5df3b1115e5d,0x44ac3df3b446c3df,0x3c3df9811181e13b,0x1336101335b5b3b,0x5df0d5df11675df1,0x111e5df11011ae,0xc3df48c3df47c3df,0x95b5ba33df82e149,0x102f4dfde4df2339,0x161bbc3dfee4df12,0x10c15dfcb22a53df,0xdf161bbc3df3cb12,0x6b2b2b6b911c1b53,0x311c700101012133,0x2206664460114e03,0x667e0662e02b2b00,0xb2b2b6b911221100,0x324df19911211336,0x311ed3df1ec4ec01,0xdf4dc3dfecdd3df3,0xf11cc3df51114ec3,0x3df3cd3df801fc4d,0x1d3df13d3df61bbd,0xf12106d4df6c4df2,0x7f61b0d3dfab8c4d,0x10111d3dfc53df10,0xd3dfcc3df1118101,0x5d3df3130e3df31f,0x46644115546d3df4,0x42e4df01b224522,0xf1b4dc3df41b4646,0xf1b45441e3dffc3d,0x448d1df1b6645d3d,0x5e4df07c4df22466,0x3df41b4646722704,0x3df67f1e43e3dfec,0xcb2266752df1b46d,0xabaf4df1210c15df,0x1011d53df161bec3,0xbb31bbcc3df18101,0x11554bb48d3df313,0xb2b4a22466221e42,0x1b464604545df0a2,0x442e3df1b4dc3df4,0xdf1b6648d3df1b45,0xa22466221e429d1,0x1b464672b2b704bb,0x4bbf5f44bbec3df4,0x133610166852df1b,0xdf2d5df11675df10,0xf00110af11011be5,0x4e3df43e3df41e3d,0x3e1fd3df1fb2df14,0xdf29fbd3dfb33df8,0x10133610133eccd3,0x3df001191101bb19,0xf81e1bb5b14bb42e,0xb1933eccd3df243d,0xc50700b01cb42afc,0xb2b4b330b990b353,0xb0110122132234b2,0xe3df0e0b6e3df3b0,0x1e11c1c111e0b3c7,0x16b2b2b6b1cf44df,0x3df01c8b03123199,0xae3df4cce3df4cbe,0xdf17272e211f13df,0xb2b6b1e0111ec764,0x1e033112239936b2,0xe20020c2df220222,0x4df0b274df0b7274,0x70e2b26b1e020b07,0x22210bd14df16b6b,0x22202223003330b,0x13514bd215584df1,0x5584df553310f3df,0xe2b56b5884df333,0x24df03312216b6b5,0xdf1b53f3df51b054,0x4df51f3df11fb2f3,0xb4bd8be84df0b909,0x94df0b7074e01e18,0x6b2e00b094df0b1,0x310b8b16b6b70e2b,0xffb1155e01000322,0xb93b6a4df3b6f3d,0xb5f3df3231f3df28,0x9a4df1baf53df161,0x1b1baaaaa4df2e6a,0xb2b1b3f3df51b222,0xf3df01bf34df01b2,0x6a3b1ba59f1b6656,0x3df221b2eaba4df6,0x2b2b701b444df02f,0x1911451566b9f1b7,0x211131153b4df119,0x514bf3df45110111,0x34b4df910b1af3df,0x18f3df4bd01024df,0x5df51cf3df31e12c,0x195b4df6b4df8b7a,0x4df8b8b4df18b101,0xcb110b1195b4df7b,0xdf1211f3df22b4df,0x63df11c2df4bd4f3,0x8b118b8b8b4df8b1,0xf98b8bbb4df9b4df,0xb01010098b9ab4d,0x9cef3df9cdf3df0b,0xcb4dfacb4dfa1155,0x1baaaeb4df2e4aaa,0xdf50f3df222cf3df,0x44df0bd2b2bbd3f3,0x2c2dfcf3df50c2f0,0xfdf3dfbdbd4c2df5,0xb4dfabd1dfbd446b,0xb4df44aaadb4dfad,0xdf02f3df221b2eaf,0x3df72b2b7066f544,0xdcbfef3df3c2dfbf,0x3030702244b52dfb,0x37000ec4df00b309,0x61b0260008003908,0x4df0204df100260,0xf19d4df702201014,0xc4df92d4df907d4d,0xdf3cc3df034df704,0x4504dfee3df3624,0x1e1727221225251,0x2102e21022e12210,0x8b18b48b10202010,0xf13131e18b98b98b,0x101011126264604d,0x2800cbac4df72221,0x220b00abe14df72,0xdf1212126221b222,0xd4df420363df2263,0x4df1b1e09b9b64ad,0xe06b6badc3df1ba3,0xf402202062252241,0xb7272e21e04aed4d,0x1e0ec3df1bb34df1,0xc2df2247270e2b22,0x52df2221b1e20205,0x9b664aa49b6b226c,0xa41b6c34df460aa0,0xdf01b224061b66ba,0xb22c5f01b2004504,0x72a270aa04aa49b6,0xb721b2606864646a,0x666722704604df01,0xe21298b3bbe4df3b,0xe121211e03e17272,0x1102221101011124,0x9393bb13b1bb3b72,0x9bb0b3b0b70104df,0xf0b50b50515df191,0xb4df3b709393204d,0x5b304df81ab1500,0x26b2b9393]) (by decide +kernel)
def n38_d6_4 := decStates n38_I wBank 10 192 [0x6c52000ae160005f,0xa088007d0b4002,0x14003e806008007d,0x17014004003a8060,0xdc840005e15c00,0x17975000b801ae80,0x7006238007e11c00,0x3811000fc350005,0x8007e01011000fc,0x3b006088007e0b01,0x6044003d02808800,0x610005e378002f01,0x1000dc070b2001f8,0x17838000bc018b,0xb40c0005e0a8,0x618005e0f8002f03,0x60cc003f0e000178,0x5f0007e0cc002f01,0x6000fc4e8005e038,0x7e0500e000fc1a81,0x6070007e00c0e000,0x2f010070007e09,0x40017916000bc108,0x2f0081a8006e88,0x2001781b000bc278,0x2f0061c8007e0e,0x6001781f000bc168,0x3f006020007e05,0x5e0f4002f04e020,0x2f016001784a00,0x5e09c03000fc160,0x2c01808001b82700,0x3038003d0a4001,0x223e0007c0b4002d,0x4003e0063e0007c0,0x7001044003e16a08,0x1c001f005044003,0xf80281c001f001,0xc01000f8020020,0x20007c01404000f8,0x3a006028007c1180,0x700e232f82800800,0xb6252dc483d2187,0x70a48495852424ae,0x2585d2f028090ba7,0x20222e9d811174bc,0x45d2e0062e9781,0x702e5913c05174b8,0x280952f8060392a7,0x92a7d00c14254f6,0x3f010090407e00c0,0x70e8202f0104f840,0x2e8301016c18080b,0x17811080bc11840,0x80fc0c0405a0602,0x17003080bc04102,0x80b8028405c0042,0x644e3e00e262f046,0xfc072acbc038ec5,0x74075d8b8558f8ab,0x4613f00e30979761,0xe30178611f80603,0x6338f8601f0c03f0,0x798385f5647d140f,0x70d01c2f8280e17c,0x2b8100e17c03070b,0x61750a070ba04038,0x70aa028385d0041,0x48385e0681c2f002,0x1be5f1e07c3c0fc0,0x683f8a47e6f8fc14,0x7b020622f8c43f3,0x100c0247b0201835,0x46f048be8a0245f0,0x6e500245f05c122f,0x42d048b604028091,0x2091f403050123d,0xfa01802091f4140,0x1414048fa0400209,0x247d02005048fa0,0x48fc070245e08c08,0x1f813048bc040340,0x7008091780905012,0x68123d010048247,0x11f001068123e028,0x4802091f0050681,0x27cbe02812091f0,0xaee5d005112e01,0x3020192f82e4617c,0x2e8020c97403064b,0x49780e064bc02832,0x1c0072f9a23f0101,0x680e5f0203501cce,0xb4072d82e0397c2,0x280e7d00c0101cfa,0x1cbc3500e5e00c0,0x384072f04c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_4 : LevelN true n38_T 6 n38_d6_4 := n38_g6 (decHints n38_P 5119 [0xb90d15df1025df70,0x216b2b939311189a,0x1211e03e17272e21,0x2010121323131e12,0xb087074e01021022,0x625df00b0bb0b3b0,0xb5000404df085e0,0xd25df6a1b47e00b5,0x2df72b4a1ba1b724,0x5df41b4df665dfd5,0xf3f4dfaa45dfa015,0x3b69f0a1ba1b504d,0xbba3ba700365dfbb,0x44422a1ba1b604df,0x2df2c6f3df002442,0xe01e21b261e22ce9,0x2b026b6b002dc221,0x44aa865dfa449b6b,0xaa965dfa009b66,0x6b2b2b6b2b664646,0xf240bbf6644df5c6,0x4df06c2df52804d,0x17272e2122020047,0x3316b2b2b6b1e03e,0x4df2201011123311,0x8b021021110222a0,0x9900e8b701af0,0xe2b5e09e3df0101,0x2b2e701e707a71ea,0x70722706b76b702e,0xb8bc65df8b202007,0xf4c4df8b8ba65df8,0x16b2b2b6b8bb65d,0xd04df018b0322310,0xdfe65df9ce04df9c,0x91008b8bc65dfd65,0xfcbf65dfcb7274e2,0xe2b26b1e0282b4d,0x1b2dff14df16b6b7,0x2022203302223381,0xca1d2e122027c2df,0xa5df970115f04dfe,0x53b4df185dfab91,0x3524df10a24df727,0x70f75dfc23df100b,0xdf011011cc2df072,0x1414df721e070085,0x11121200111f04df,0x21104b3df2111022,0x185df2e199195510,0xf55ec56c334df2e5,0x200112f04df5f24d,0x11014df19514df17,0x102222b6b2b6b001,0x1720112010121211,0xb2b6b003316c196c,0x10121213302222b6,0xca1d193a5df01120,0x4df913dfb14df1c1,0x14a5df1714df7011,0xdf2e1002e1114df1,0x10140b01fa3df0b3,0xb1e1885df10b1190,0xb6b16b2b12b6b0b0,0x1221e140b4434df2,0xf10119911213df51,0x10140b110b18c2d,0xb3311d85df10b119,0x534df2b6b2b6b0b0,0x13df5112113340b4,0x4df17210b5101912,0x111cc314df11981,0x12b6b16b2b12b6b0,0x1211221e10222122,0x19c2df211211010,0xe1cc214df172e201,0x1207e21722213e01,0x1e201019c2df2122,0x33111902e10b140b,0x34df2b6b2b6b0b0b,0xb12110b513340b46,0x319fb11fb7201910,0x302222b6b2b6b003,0xf720101212101123,0x9d14df17f3dfb24d,0xb6b002104df004df,0x21001e202222b6b2,0x5a1d111502010022,0x2e311553414df159,0x56b2b52b6b51a5df,0x1916c734df552b6b,0x5524df0335414df9,0x1d2a5df93a5df0b0,0x1cc24df1c9834dfa,0x614df092dfb14df,0x3e10b3a5df17073e,0xb6b76b2b02b6b1e0,0x714df0091911e02,0xf0b1e03311220300,0x4dfa1d5a5df96a5d,0x2df224df0b32dfd2,0xf04df934df12c3d3,0xf8b4df8b31414df5,0xf114dfa65df99a5d,0xf8b098b0f71df017,0x614df0ba65df5b4d,0xf65dfac4dfcb0e8f,0x3df314dfdc2dfa1d,0x814df181df0ab246,0x2e12c142c1b2df12,0x6b2cda5df3311192,0x34dfa34df42b6b2b,0xf5111334b34df44c,0x24df191121e1034d,0x18b7019fe14df016,0xb6b2b6b0033198b1,0x101210110331e02,0x8b8b98b18b8b7001,0x217e02b6b2b6b000,0x5df0b7073e010002,0x9090004b4df0b5a,0x24df74e0ec4df00b,0xb020b2e0234df01,0xb6b0011313955702,0x4df002b6b76b2b02,0x10120010211e0d3,0x671e060020021100,0x1e02e310b6a5df17,0xe02b6b76b2b02b6b,0x2002330b1224df11,0xdf05053939557000,0xb76b2b02b6b004c5,0x100c70df1e02b6,0x2102050052e010,0x21e0c70df705c5df,0x3df0bd24df0b7050,0x19224df90204df8f,0x6b5e0bc5df0124df,0x200102ae02b6b2b,0xc5df1c33111c1c21,0x5df1c01c1c6e5dfe,0xb4ce34df1c01c0fc,0xb1b4c944df344df1,0x23df724df2b6b2b6,0x5e32df824df91910,0xf3dfe24df7033252,0xf9e0f05000304df9,0xb6b1e0b04df1424d,0xdf0002b6b76b2b02,0x2000202120100924,0x9b4df2f5df705021,0xdfb65df922f908b0,0x8b90b0b00709ca44,0xdf8b0a4df9f5df19,0x1c0b0b9c844dfb65,0x5df8b338b3b8b8b1,0xdf8b08b8bce5df6d,0x9cf34df8b08b0dd5,0x12b6b2b6b9c444df,0xf8b8b33252501011,0xf7d5df8b118b7a5d,0xed5df8b08b8bde5d,0x4df9c044df8b08b0,0x1112b6b2b6b9c54,0x17671e0611252501,0xdf0cb0331cb8a5df,0x1e02021e022e0ee5,0xf02b6b76b2b02b6b,0x3df1624df111bc2d,0xf70330202982e0c3,0xa24df11af3dff24d,0xf9524df900fe5df0,0x6b2b02b6b1e0c04d,0x101cc2df0002b6b7,0xdf112022e0102010,0xbc65df8b0f5dfab4,0x5b4df0e8b9f71df0,0xdf8b8b22f2d4df8b,0xc744df9c144dfc65,0x3230b0b2b6b2b6b9,0xaf5df08b7e8f1c2,0xf9a5df8b8b1af78b,0x4df7b4df8b8b3f5d,0xdf8b9007d4df8bbb,0x44dfd65df98b90f5,0x10b1009cb44df9c2,0x72e21998b955000b,0x213e01e10bb14df1,0x1221221207e212,0xb8b4df0e8b1e2001,0x5df2f5df8b9d4df8,0xe65df998b98b8b3f,0x9cd44df9cc44df,0x90090281df0c24df,0x4df072e017f1c550,0x4df0b134df0b040,0xe07f5df0234df009,0x24551b9592710f,0x202222ba522b22b2,0x8b070052221e0252,0x8b900af5df08b00e,0xdf1e02b02b2e08b9,0x1d51df02021e0d51,0xb211100114215155,0x20111210101dc216,0x42424551ba5a022,0x21e03af25dc25220,0xa734dfa022200522,0x24bf3df334df1b,0xb221e02ec2df2272,0xec2df2227270e2,0x4df1ea20e52df3e2,0xdadd4dfacb4dfacb,0xf5aaa906df865df1,0xd5d2df50d2df934d,0xdf5161dfc44df1d1,0xd1b1bf82df222934,0x1df144df01d2b2b1,0xf1eaed1df1daa048,0xed4dfadb4dfadb4d,0x2df334df2eaa06df,0x34df261dfd44df4d,0x44df00834df1b227,0x681df581df381df7,0xaaf52df1d72b2b70,0xa0aeb4dfa906dfa,0x2df1e0a0a00965df,0x4df434df0244df2d,0x2022e0d23dfc2f14,0xf02b02b0fd1df1e0,0xdfc44dfa02bbbf28,0xf0704df0504dfdf3,0x126df0244df670d,0x1e0d04dfa144dfa0,0x2023e038f003d2df,0xf02b02b00e1df1e0,0xafb4dfaa06dfa38,0xa44df7075e0a0a00,0xb66f744df0b0,0xe2b06b00a000202,0xc4dfab06dfa6b6b7,0xdf707000a0a000a0,0xbf2f844df0b0b44,0xb07a00a000202000,0x604dfef3dfd44df6,0x7000926df0a44df0,0xf1e0e04dfa744dfa,0x6b45f0002025e045,0xf2c934df2c2b6b2b,0x490df2804df2cf3d,0x2dc4e23e02a04df2,0xe202e26b226b23e0,0xb0290e15df107002,0x3211c131bb535b18,0x31131e14b2b2b4b,0x4df11c1c11101c8b,0x3e061e061143b4e4,0x4602b02b0064b64b,0xbbe0600600600646,0xb0885000b70070b0,0xb3b80b80b5b00b0,0x72e2121e0b5b5b0b,0x24e121211e03e172,0xe210210222010111,0x3e01e10b054df172,0x1221221207e21221,0x2125fb351e200100,0x1211e0311331131e,0x1022201012122e12,0xe16c196c10210211,0x1022217122121002,0x110111210101211,0x105b3df211102110,0x98b900108b8b1021,0x1e0101002022e08b,0x9b2226b21ea11202,0xe05e23e09b2226b2,0xb2226b21ea208e21,0x20ce21e05e23e09,0x30051e03b00f9f5b,0x1513b3b31e070003,0xe1df26fa60b3b0c9,0x54df22ab154df231,0x63df454dfa554df2,0x54df22ab154df216,0x63df654dfa754df2,0x1cbfe4df16274e28,0xab7272e230033223,0x1e2bc3dfabc54df,0x22026d2df202221e,0x1ccb05df139ab172,0x2dfcc454df9ab9ab,0x74e27d2df272ccf9,0x112211cca05df172,0x2dfcc354df1e2100,0x222721e01e2ccea,0xcd35df5c227d2df2,0x5c1e02222bea4df5,0x5c0a2df5c554df62,0xe28d2df2e21e01e2,0x20011ab96c972201,0x1e025b2201e2772e,0x9b54df972005b222,0x654dfcca54dfccab,0x4e205e2772e20011,0xd2df1e21e029d2df,0xcc72e21e0ad2df29,0x12e2354dfcc954df,0xdf3e208e271e23e0,0xdffe4df1e21e0ad2,0xf0963dfa54dfa064,0x70ab22b54df781d,0x8b98b9001af08b1,0x21e0c8f1e02022e,0x9b2226b21eac8f02,0xe23e09b9ba1e26b2,0x8e21e01e2cd2df2,0x23e09b2226b21ea2,0x5c20ce21e01e272e,0x22b2754df5c064df,0x60df2854df23e01e,0xbe21e0dd2df2e29,0x22e08b98b900102,0x23b02021e03b1e02,0x2213e03e3155b11e,0xe201012121207e21,0x629b2aa4aa49b6b2,0x4df41b60aa1ba09b,0x66baafc3df41b636,0x224001b6464df1b0,0xb12202004264df05,0x11133131139b229,0x122e1721122111e,0x21021110241e201,0x2b2b4b3312121231,0x1211e0311331134b,0x1022201012122e12,0x21ec764df11e2102,0x7e212213e031123,0x4e20010012212212,0x69b69b708c1e22e7,0x2707677671b74646,0xc68c1e2020077072,0x4b708c2b22b22e78,0x677228c6464664b6,0x200770722707677,0x1139b229b1d64df2,0xe3df2e1311392293,0x4df4964df1c64dfe,0x4dfe64df301114a6,0x2b4b33111bb311d6,0x3113922931134b2b,0xb64df1bbee3df111,0x9b71e29b22114bb4,0xb1d82dfbc4df19b,0xb7272e2300322233,0x20b0d3dfab474dfa,0xf02ed2df202221e0,0x24b333e23222174d,0x310b3b14b4b70e2b,0xab0bab1e23003322,0x74e202221e01e20b,0x32f64df0b374df0b,0xe02e20be23e03222,0x4df2e11e31e13e21,0xdf464e1bd5df112c,0x446874df46446774,0xb123df5e1674df11,0x1133b4a1df574df3,0x1014b4b70e2b04b3,0x11011e010011e04e,0x974df17600060001,0x616013e033310b,0x1010101006006006,0x61b3fb50700ab4e0,0x27225a74df5b83ab,0xab11f74dffb315b1,0x5f94df925df424df,0x1b084dffb35bab05,0x107003ab5a63df16,0x3fb1bb020b0e15df,0xdfab8722bb5184df,0x70df284dffb31f3,0xf3dfab5a63df161b,0x80022070dfe74df1,0x3ab984dfab684df8,0xdf384df154df33ab,0x70df1b484df1b070,0xb63df11c74df11b0,0x4b6662b2b5261b55,0x1b05925df0664224,0xb5b561b1b61b5b1b,0xdf44841df1b661e1,0x2466b6b5261b5e74,0xb5b05645df02e642,0xb3f3df51b60e1b61,0x654f74df41b5b1b1,0xf1bf32df5284df56,0xb6b2f3df261b2e1d,0x6f255df066422466,0x77b74df0e2b1b70c,0x3df61b1b61ba84df,0x384df441bc84df2f,0x66062df1e1b5a1df,0x74df463f3df0e1b6,0x4df5084df566645f,0x1b641b6b84df46a7,0x6d84df1b61b1b61b,0x184df41b41b41b1b,0xb3e1df1e1b223df4,0xdf33153e15b145b1,0xf44b84df5b45bea5,0x3df1115b1334a84d,0x5b684df1fb51e132,0x33100176fb0005b6,0xb5b1f5dfcd5df5b0,0x4df5b1b800508505,0xb11fbc84df1bfbd8,0xf855b984df343dff,0x22020303385784d,0xb14b4b70e2b04b33,0xf1e01001322310b8,0xfe00b1a2df0bf84d,0x94df0b294df0b703,0xb32214fe03000300,0xb4b321fb1311fb15,0xdf0311331134b2b2,0x5b1fbfb11105b615,0x5b494df114594df4,0x4b4b70e2b04b3993,0x39e0300312211221,0x34b2b2b4b331110b,0xb11131135220b311,0xb1140b4694df10b0,0x4df4b322254df23a,0xc4b4bf60df0e2b89,0x33223122d63df210,0xf0eabc94dfab35ab,0x994dfabd94df5f3d,0x2f60dfa94dff60df,0xdf254dfab32ab272,0x3df794dff60dfb94,0x1794dfc74df272d6,0xf22db41a4df354df,0x4df1794df121c74d,0x933b5bdb43a4df45,0xdf394df323d74df2,0x915dfdb61b937a4,0xb935a4df03715df3,0x4dfdb93e94dfdb61,0x8500870078813b49,0x551e83b85808800b,0x5bf74df282c8b1e8,0xdf04a66f3dfda4df,0x24e1df6a694df184,0x4a6994df226284df,0x4df61b5e1df073df,0x4df2112df8a63b59,0x3df4a6a94df22638,0x484df261b162df17,0x554df1bb94df221b,0xf162df273df3a4df,0x84df129191165e1d,0x19143b49a4df13b5,0xf574df3b3b3313b5,0x13b61bc94df3684d,0x800088987007913b,0x80880784df58001e,0x8888a4df83b88a58,0x97007982cfb88339,0x5dfab0884df00ab9,0xab000ababce5df6d,0xaa4df00abab9d5df,0x4dfaca4dfaba4dfa,0xf0b3b3b0b423df6a,0x984df0993355e23d,0xdf161bd94df303ab,0x5b1674df11938373,0x143b4da4df13b5b1,0xb3b1112c53313511,0x5b444774df1e4883,0x664016df1b4b84df,0xa4a4523df44da4df,0xdf1e46e1df1b664a,0x3b6643ba84df4874,0x62df1b4aa41b4884,0x5b1b0001b1baa663,0x16df01b001bd84df,0x566443dfaa1b01be,0x8a866a1b7e1df1ba,0x801b86806c84df00,0x2df1ba88a4870078,0x91ab123ab221e646,0x4646a73df14ea4df,0x6006006006006006,0x64467e0666be0,0x44000602b2b0022,0x1bfb35b039305bbe,0xb394df121ab22db6,0x1011b73df14bd91c,0x98b118b8b10b101e,0x611554bb41b4df11,0xb1b4224644642224,0x4745df0bd2b2b61,0xd451e4aa4a444a44,0x8e1dfbd4441b4dfb,0xb01b226446422246,0xa444a4472b2b704b,0x2dfbd4bbfd2df44a,0x584df13919114476,0xb4df4cb4df17a5df,0x8b4df0e2df19914d,0x7881df5b4df111,0x4df0884df00ab997,0xf10fde5df7d5df6b,0xf22f5b4df000e84d,0xfaeb4df00094df10,0x3b4dfa0c4dfafb4d,0xf9b4df7b4df1e2df,0xdf0b623df05fbb4d,0xf033df0bf23df5b4,0x28399116a1df4b4d,0x12214b2b2b4b3822,0xf3df883b03303223,0x1e8e20df1c4df88f,0x9393bb33b3bb3b72,0x82e28007222104df,0x2202e21e05b85b,0x32c3bb83b8702022,0x393204df5b85b8ec,0xa15df7d3df3b709,0x9305b304df0b3cb3,0xb8087074e029b293,0xb8404df088e0bb83,0xd3df765df7e05b85,0xfb64df6c45df6ac8,0xb9e1df25a6a6504d,0x604dfbb63b670bb3,0x75df87274e2a6a6,0x1e29b1e0289d3df8,0x22218dc4df19b9b7,0x1022202220330338,0x259b1675df992e19,0xdf01131139b9b422,0x47c4df44454051d4,0x1100110156c4df11,0x22209b010102e170,0x331022031139b9b7,0x1101011e01]) (by decide +kernel)
def n38_d6_5 := decStates n38_I wBank 10 192 [0x787001cbc0c00e5a,0x4bc8b80e5e038072,0x7835084073f45403,0x34039f808084073,0x1ccc0586a039b808,0x1784f01cbc0406a0,0x1cfc1c80e5e04c07,0x1782d01cbc018720,0x1cbc1400e5e05c07,0xe7e010072f0880,0x70640580e7e00c0b,0xb0072f0060480e7,0x180e7e0c80301cfc,0x1cac1900e5e1f40,0x396803084073d0a4,0x3e0066080e7c0b40,0x5044073e0020880e,0x39f001084073e00,0x834039f005084,0x101cf802834039f,0x67c0240101cf8058,0xa0580e7c00c0101,0x4073e0c60580e7c0,0x7803014073e00a04,0xbe00a245c00e2b2,0x625c00cb12f00716,0x62d1e80a58970012,0x3c2945e560b62e2d,0x45c004962e0064b1,0x23d9404117c0525,0x3004823e8060a1,0x7c0c0745a1f4822f,0x1a0e8fc041ba1d1,0x21d170030e8bc04,0x230e8b8028745c0,0x471faea3d00e302f,0x4098bf188fc6a1f8,0x184c5f138262f82,0x5020262b8101317c,0x2e802131750b098b,0x21c05f3847e0284c,0xc85f8c87e700fc1,0x7cf51f8ac3217417,0x4112f8102697c4d1,0x1c0896c04044be0b,0x42d044b6580225b0,0x60a022731481129,0x45b0202a2f8ea3f0,0x2b2d8101597c030a,0x7b0215e060f6018,0x36048305b0201a06,0x5300c182d8580c1,0x781f8101f17c5206,0x11f8102995c531fa,0x2f81c1997e331faf,0x197c030ccbe0a066,0xccae040665f1143,0x38be4e8fe341f828,0x102a97c551f8100,0x7c081e4be041025f,0x4be0420c5f020212,0x6a4f1bc1a2f8106e,0x435278081a93c170,0x7f1a8fc2c0d49e05,0x71b8fc0813caf1b0,0x5700c1b2f86e0d97,0x4cbf1c0fc0806c,0x40265700c132f86,0x7020392b8281c95c,0x2f8066697ca00e4a,0x7a303f8e47e01920,0x7f1d8fe3a1f9603,0x2f1fc7c3f8f47f1e,0x70dc7e8c8fd0d1f9,0x50be140285f0c07,0x383e5f0201f2f87a,0xfc172f8120b97cf,0x20be040505f9007f,0x60217c441fc821,0x7a5f0d07e138085f,0x44a1fc841e97c080,0x3e190165f00c0b2f,0x61617c4e1f858049,0x230fe451fc883f90,0x79383f09c7e228fe,0x3e4f00c1f278643,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_5 : LevelN true n38_T 6 n38_d6_5 := n38_g6 (decHints n38_P 4903 [0x1207e26e101129e1,0x2d3df8d4df72e27e,0x4df8e3df3dc4df3,0x1e201e29b29b0021,0xf3e1020110122100,0x12764df13113ed3d,0xdf429b29b18a5df9,0x11914ed4df444dd4,0x311133119d4df51,0xac4df0981df2d4df,0x9b100113131e147f,0x2200110011e029b2,0x100113131e131130,0x1e10011e029b29b,0xa5df831113310220,0x1ad4df61bba5df3c,0xfabcc4df010d4df1,0xe2df61b474dfe14d,0x2df121cb2e73df14,0x3df161b0bcc4dfd8,0x7072e05b9121cbf7,0x3003bd3df8ba5df8,0x1010175e08030,0x8cc4df873e282028,0xe2174df23e01d3df,0x1e1204e23e04e206,0xb111b5df01011313,0x41e029b79b2029,0x211011102e1011,0xdf8ca5df87074e02,0x2029b1e090800cd3,0x10d4df11e029b79b,0x3935570002332088,0x29b79b2029b00059,0x100011e0fd4df00,0xf70002112050052e,0xdf87050200100e4d,0x30204df3d3df8ad4,0x9b5e0564df30d4df,0x211200101ae029b2,0x4df4d3dfbd4df70,0x3008e5df03d4df03,0x9b1e0864df31d4df,0xd4df00029b79b202,0x2121002021201004,0xe5df0d5df192e150,0xdf13131d5df1311a,0x29b4444e4df441e4,0xdf5d4df13131129b,0x1324df4e12525042,0xdf1311be5df2d5df,0xdf442e4df13133d5,0x131129b29b4445e4,0x2525142df6d4df13,0xbda5dfab7072e011,0xe5df0ab009dd3dfa,0xe02023030203000e,0x2df029b79b2029b1,0xf12d4df107d4df3e,0xb300ec4df00133d,0xdf4f5df709002323,0x70c64df30af31fd3,0xb3dfbf5df1313181,0x18147e4dfc64df1b,0x381bb33b3bb3b701,0x13131110103e131,0x10129b79b2029b1e,0xdf112021e03e102e,0x1bb3118d64df10e3,0xaf624df2e1318bb,0x4df43e4dfd64df11,0x929811129b29b46e,0x207e24e10112be12,0x2e11e211101122e1,0xf331314f5df034df,0x49e4df48e4dfe64d,0xe011550331301e10,0x8cd4df80404df072,0x1110112fe0664df,0x10262643e0131310,0xe46461120200101e,0x4242200b80df2421,0x20220041e21e07c2,0x422720021e464602,0x42227272e21e02,0x4df1e461b46201e2,0xf364df1b4c34dfa3,0xe4df1b454664c06d,0x3e4df0a224a22448,0x61b46ae1df1b6604,0x444e06dfb34df1e4,0x2449e4df5e2df466,0x1b7227046e4df0a2,0xdfaa4a2e466962df,0xa0a224a224664116,0xfa2e4be1df1b6604,0x4a0a22466444216d,0x1b66a62df1b72270,0xb01b1e3df1bc06df,0x1e01b0606464df01,0x66d33df43e4df44,0x20ce1df1e020200,0x6df1b662a6d0df02,0xe0a0a0a2e3df1bd0,0x202066543df4a43,0xd3df8e4df6620200,0xac0264df0504df5,0x1e0964df63e4df60,0x2fd4df0e4df3e04,0x840202079f1e0202,0x606083e3df8e06df,0xe4df8407075e01b0,0x9b1e600202000846,0x8f06df89b9b62220,0x1b0606084e3df,0x847e4df840707,0xbb83b89b4e600202,0x2084a8407079e08,0xe4df9b229b1e6002,0x671e0604df6d3df9,0x41e0a64df66e4df,0x129b29b40002025e,0x26261e0131310011,0x6461120200101e10,0xb2229b26b2229b24,0x8e21e05e20060066,0x5598b10231070120,0x61e01313100111bb,0x1120200101e10262,0x29b26b2229b24646,0x1e05e20060066b22,0xb2229b24646208e2,0xce21e05e20060066,0x2b0004b04b9e026,0x78806fe01ea02b,0xb85808800b850087,0x1129e11e8551e83,0x101122e1207e24e1,0x13131001111e211,0x200101e1026261e,0xb1b1e29b24646112,0x20060066b2229b26,0xb24646208e21e05e,0x5e20060066b2229,0x3bdb8b35b26ce21e,0x111ee1df6ce4dfa8,0x4df164df8b118b5b,0x8b5818113b43b4ce,0x1207e26e10112ee1,0xdf161bc54df1e27e,0x3df161b9cb121283,0x313100111cb12138,0x101e1026261e01,0xb2229b2464611202,0x66b6b1b1e29b26,0x46208e21e05e2006,0x60066b2229b246,0xb26ce21e01e272e2,0xa21b23e02b2e21e1,0x3100120be21e01e2,0x101e1026261e0131,0x71ea22e2b1120200,0xb2e701e702b2b227,0x722704b74b702e2,0x2bb328b232020077,0xbbb8b8b4c4dfbb8b,0x322310014b2b2b4,0x239cbb9c3f4df011,0xe2cb8cb84e232223,0x4b4b70e2b24b1e01,0x22203303223183b1,0x2b04b10011313220,0x1133111034b4b70e,0x12c51000111015e0,0xbcb1d4df11432729,0xf7d0557da25df91c,0x8b11cb5483df142a,0x2bb54bb028107019,0xf0b507291cb6c4df,0x483df142af7d7f4d,0x4a2dfcbcb6c4df55,0xcb99de4dff11dfcb,0xb0505227d6f4df9,0x49f4df47d8f4df0b,0x583df114f4df147d,0xea55aa5aa2a25255,0x5df04442244b4452,0x41df2af444aa05a2,0x2a9b59b56f4df44a,0x42265aa51ea55aaa,0x4df2e405845df03e,0x4df9bfe1df2af57f,0xc4dfacfaaa2a9b7c,0xdf0444226c4f2ea7,0xf0e2b2af702bf455,0x1df8f4df44775e3d,0x2afd62df2af2af8a,0x11300131344e62df,0xb01010102e101010,0x31134b4b70e2b04,0x1101011e01331022,0x151313131322c151,0x134b2b2b4b12c511,0x4505715df0133131,0x135bf4df114cf4df,0x70e2b04b11010113,0x16e0133131134b4b,0xf45c039150915b01,0x5555c5c5550c723d,0x225422472b2b555c,0x8133bf5c4a055c04,0xb2b2b4b188b2e130,0x4df1331522831134,0x393ee4df311884ff,0xb9c4df6a2df1ecb9,0xb105df4b121dfcbc,0x3df23db4b4b7d0e2,0xdf15cb1122132278,0x4df27d305df7d205,0x5df1502cb272cbee,0x5b783df005df7d40,0x21210b15df07270,0x70216c9ab9ab1210,0x100b3ab10d15df72,0x6c516c191e1233df,0x51ec14d25df45111,0x1002e100111025df,0x100700017100101,0xb80b81122010101,0x15014e052e0776e0,0xe26e10112ae12200,0x11e2111011211207,0x12e0110010011100,0x56c556c505030531,0x552b4b54b2b52b4b,0xab18819916cf25df,0xb3c85dfab053b15,0xdf121cb313df261b,0x11d83df18e2dfea3,0x35df3130b310b0b1,0x115581011040b42,0x21803df2430f91cb,0x83df19e2dfba3df3,0xdf1198b1188b111e,0xb5b0b10110884335,0x210c4435dfcc1115,0x210c4535dfcc1cc1,0x2e10102e10101cc1,0x203e12022e011010,0x22e06e101011120,0x1e0102e100127702,0x22e04e100111202,0xe120200101110012,0x211207e26e10112c,0xb0b30ab1e2111011,0xb0b1210b23b13b61,0x4b88fb808308038f,0x212188fb5b2b4b2b,0x2293938803301221,0x2b4b74b2b22b4b00,0x3b2e2121210222,0x222011013b2221,0x3b22003e20272220,0x3932023b00093df2,0x2222b4b2b4b00229,0x201101221001e20,0x4b2b02b4b1e09393,0x2e0100011e02b4b7,0x6c3916c011005005,0xdf125b31159141d1,0x514835df726c3414,0x8b03b18b706c3101,0xdf6c3ab524dfab09,0x33df161be82dff35,0x161b726c3ab20553,0x414df111850193df,0xb4735df13b3b3313,0x33b3b1113b511143,0x2b02b4b110101131,0x1102e11e02b4b74b,0xe101013113022001,0x1011120131301131,0x74b2b02b4b010101,0x3110102e11e02b4b,0x1ac4df2cb1e032e1,0x213cf023b13b41d9,0xab31c3dfccccab81,0xc14dfab2b54df232,0x935df2b4babaa5df,0x5df2b4bc60df4b2b,0x60dfb35dfc60dfa3,0xb3bcc9191a05df1c,0x4dfab235ab332233,0xf2c60dfc35df72b5,0x4df2350293dfa05d,0x3bb05dfad35df9fe,0x7291cb2312ab3cf0,0xb50b393df14c20df,0x13b61b2c3e14df2a,0xdf72cb120b12123b,0xdf329493df124e35,0x4df91213b161bc54,0xf0591210c61b937a,0x525df03b76e0ac5d,0xb50b51e0223b6e0,0xe0ec4df080009090,0x2e0625df0515df7a,0x35b85b81e028020b,0x101017be030300,0x10174e0101012280,0x30b131122bb4e010,0xb0b2b4b10b0b1131,0xb1140b452b4b44b2,0x35b80b0b29923e10,0xb82b4b8858083080,0x82c188552b4b84b2,0x8852833382588181,0x10020021e072e08,0xb9350b0003b22011,0xb2b4b0e0b5930b30,0xb0b552b4b0b4b2b0,0xb250b00b100b010,0x24df12e0b520b111,0x10b14145df030312,0xb13b4700b30b3101,0xb0bab1e0bb98b0b8,0x7000303035e00ba,0x5b000822000b3b1e,0x2b4b885808308038,0x188552b4b84b2b8,0xdf1e823325808108,0x245df90902c2c0d4,0xb7098988b011882c,0xcb8cb81e0bb31813,0x709082e002f084e0,0x28200065f083b1e0,0xb000501010075e08,0x700075f051e0110b,0x3b22593df03bae0,0xbb593df03b1e075e,0x4705b31000082df0,0x8b153b298b03b13b,0x103b13b045df7095,0x803583b88853b23,0x82b4b2b4b5588083,0x3285353881818918,0x13130102e1010123,0x2b4b000101011300,0x20101e101002b4b,0x110131303e13312,0x4b74b2b02b4b0010,0x110111011011002b,0x81e1202001101101,0xb30b930b5b3b80b,0x4b2b4b5b5b0b0b93,0xb08300b030b0b2b,0x30121120e0b5b151,0x2b4b2b4b0010131,0x1132020011313100,0x8083080358883b83,0x801882b4b2b4b558,0x123328835380810,0x2b4b2b4b00101313,0x2002313103e1000,0x2b4b2b4b1e093930,0x21123031e01011e0,0x100110131302e1,0x2b4b74b2b02b4b,0x1011101110110111,0x12002004e101101,0x131301130102e101,0x2b4b2b4b00010120,0x13131013130100,0x1e02c82c81e02002,0x4b2b4b6e03000303,0x101000812c11e02b,0xf14c3df1e1233200,0xf13b23b13113224d,0x43b2b4b2b4b4345d,0x3b3b131313b0b151,0xc88a4df3b821c8b2,0xc93933b32c0d4df2,0x2b4b2c445df3b2c2,0x3b3b88552c3b2b4b,0x913b21123b3b1919,0x2df0bf15df01412c,0x1018b33b2520b21,0x7e5df25b28312df8,0xd60dfc55df1c30ab,0xab53232883b161b,0x55281c1d55df1c3,0xdaff55df93930c1f,0x39933b905df00060,0x905df0ca5c93b5b,0x2b4b1e093931e035,0x21201003b0002b4b,0x91035fcb50212120,0x93df1403f7d165df,0xd910cb512120e0b6,0x1115eb20b693df17,0x1313bb131bb324df,0x2b4b444bb44545df,0xbc15df1313112b4b,0x1083f8b0112520bb,0x709c365df9ab9ab0,0x8b3b8b198b10b100,0xb0b9c855df0ab0ab,0x4dfababea5df11c0,0xab1f5dfcd5dfab42,0xdf2d54df232ab3ab,0x1df255dfa12df645,0xf4b2b355df2b4b04,0x3dfe15df2b4bad0d,0x793df212605df182,0xb8b30ab552323552,0xab532328893df161,0x115528893df18b30,0xdf11308b1318b8b1,0x12b4b2b4b4bb4745,0xcb3cb301e125283e,0xcb33b11131318170,0x93111814955dfcb3,0x131311643df16093,0xcbcb1d4df7a2dfcb,0xfcb93930f4df37bf,0xb4b7d455df7d845d,0x2b4b7d4b2b555df2,0x52a93df212805df1,0xf1145c9115521215,0xe01313100131643d,0x1301e102b4b2b4b1,0x1010111202001313,0xb4b2b4b1e0131311,0x11202003e101e102,0xb2b4b1e013131001,0xb1120200101102b4,0x5df524dfab2c3dfa,0x2e54df232ab3ab4e,0xf655dfb12df945df,0xb2ba55df2b4b141d,0x5df13b3b2b4b80f4,0x355433df0b18b1c0,0x8b2d4df8b3b55232,0x5df28b2323b33b8b,0x2b4b2b4b9c3b9ca4,0xb1113b1c23230b0b,0xfcb131313111cb1c,0xf2b4b4755df4b45d,0x7e12b4b44b2bb55d,0xdf2e1292955e33df,0xdf3b13131313b624,0x12b4b2b4b43b4c45,0xb724df2e12929811,0xb444d45df3b31313,0x13f72df3b8181e13,0x4dfab3c3dfab134b,0x4df3ab3ab7e5df82,0xdf1bd60dfe45dff5,0x3b3b1bd60df1be55,0x85d93df3b3bd05df,0x533ab38885]) (by decide +kernel)
def n38_d6_6 := decStates n38_I wBank 10 192 [0x3c0305c9e0482e4f,0xae018084f020282,0x1c5b00c3e2d8580a,0x41a2d8061096c030,0x281c9cc2d0e4b616,0x4032c0b6580ec030,0x562ec8e1696caf1d,0x27d0b001044fa0b8,0xa048227d00c0104,0x113a82800822750,0x45d004de2e80a0a,0x4a22e80a61174013,0x5a550f405288ba00,0x4010a8ba018022c9,0x3a008565d0142a2e,0x5d004182e80a159,0x182c8460c1740506,0x20c16401060b3240,0x10f8ba118305901,0x2009865d0143e2e8,0x38174ae1e80a6197,0x10ccba860665d004,0x81c5d014332e80,0x5005172e80a07174,0x2e80a3c974011e4b,0x317405084ba00842,0x3e828008347d0051,0x41a3e80600834,0xd1f4080141a3e81,0x72e8585a97423020,0x279740113cbb2489,0x106cba4f0365d014,0x420265d0141b2e80,0x5014132e80209974,0x3e8021c9764a0e4b,0x5014392e80600872,0x2e83e009742d004b,0x97428004ba0b802,0x4ba1e8025d0100,0x97403024013e816,0x2e8fa018027d0b00,0x39740505cba0283e,0x10ba028505d35c1,0x287a5d118042e80a,0x18c0b2e80a059740,0x6a86161742c014ba,0x154012ccaa0283e4,0x4b3258a45514801,0x647179081f05a0,0x7805238b80091c5c,0x4e42e022721786a1,0x7c838f803930bc00,0x25f970112fcbc708,0x1b580bc08c9a5e00,0x4049c45e04ce22f0,0x1b044bc04856089e,0x4600225e04c112f0,0x7602c112f0080897,0x404c9c5e02414044,0x4e024c22f0123a97,0x22f0081c1780b164,0x2c178090a8bc0d85,0x70acfc098565e02c,0x7e024140acfc04ac,0x6048567a020090ac,0x9060b4048305e00,0x40487c5e06c3e2f0,0x5e025782f0126197,0x10ccbcb08f8095e4,0x1f008071789d1f01,0x70161097a501f49e,0x1781b068bc048425,0x549c058345e0f41a,0x9e5e02c35270081,0x101b2f06e0d97809,0x60d9780906cbc0,0x783004cbc0403656,0x1609978090c0133,0xc132f006048267e,0x26560200904cec0,0x79181f0121c97808,0x1631f2c43e025182,0x9464bc8c8f90d1f,0x40483e5e024302f0,0x5e00c042f0120b97,0x10f4bc9f8f827010,0x18165e0240b2f01,0x8f9661f06405978,0x2417270580497a5,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_6 : LevelN true n38_T 6 n38_d6_6 := n38_g6 (decHints n38_P 5732 [0xb5b3b5b5a4df7007,0xb3b6f35b3b35b005,0xdaf065df5b5b005,0x55b3b5b5be93df00,0x24df4d4df35333b5,0xbb70dff45df5b5b9,0x53b5003b101003b3,0xf8a2dfcb154b103b,0x1f4df35fcbcb5d4d,0x65df47d055dfcb99,0x1ae2dff15df47d42,0xb50b5f93df1015df,0x4df7007511cb10e0,0x7d4df8b9a2df8b6a,0xbe4df8b83f008b00,0x9c155df8b9ed98b9,0xb10b1009c465df,0x111010119119550,0x1e01101e10101700,0xdf0b331310b0b2e1,0x4b1301e1040b4565,0xb9d4df8b3b115503,0x65df98b993b3b8b8,0x903b03b109c3b9c6,0x3b034df2e1550900,0x43b4765df3b33131,0xb11550331301e10,0x70e0b33b30b5b0b,0x30b0050b0b5b5b07,0xb0b00b0b00830b30,0x52e0776e00b80b80,0x100bb0077e056e0,0xf100100101013b4e,0x79e01001bb1125d,0xbb1225df11e011ee,0x10103e1ae07000,0x10013b1425df1001,0xb5b7e01117e079e0,0x7075b5b2e0b83b80,0x880b0b00b050b0b0,0x8f5df05b0000b0b0,0x741df3e05c45c400,0xb0002b4b702b02b0,0x202000202021e03,0x403b3df8f2df045,0xdf0e3f20f1df020,0x84a8a81f1df000d7,0x21e4743df407084a,0x8b3df242422001e,0x2002202220024220,0x2472009b3df242,0x4e2001e246462022,0x22200221e022b2b,0x2b4e2001e2664646,0x46022200221e022b,0xb21e03e200226646,0x646261e2002222b2,0x2b2244e2001e2444,0x2220041e21e022b,0x1e03e20022444646,0x201e2002222b2b2,0xa2df035df2a4df3e,0x4b04b00fe0eb3df2,0xe0402fe02b02b000,0xb3df2b3df0c13df3,0xb464640464461e01,0x4006df1b4534df41,0x4a01b2b2b4522466,0x1b664235df1b4540,0x464640464462f1df,0x644106df0b40b41b,0x2b704a0413df2246,0xdf1b40bde2df472b,0x4a44046040666f62,0xdf542222e4aa4a44,0x61b030f2b2b4a03,0xf444335df30f45b4,0x4808608064f1df30,0x3df2284888a888a,0xe2df472b2b706809,0x64648072df30f88e,0xb22244e2001e22e4,0xf241e21e07c240e2,0x4602221e01e20f2d,0x1e0244e200222e46,0xdf241e27270e2b22,0xb5c1b205e21e01f2,0x2df535df3a4df5c1,0xdf6e20022fb3df3a,0x2cd29a3df1e02fe2,0x1e02f2df2fe2df1e,0x22e10112ae1205e2,0x9e21e42e207e27e1,0xdf2e20f2df2e23e0,0xe21e4208e21e0b13,0x21e01f2df6e23e03,0x5df1a4df20ae272e,0x3e2db3dffa2df43,0xdf21e02f2df8e23e,0x61b46207e2cd2aa3,0xb4634df444640464,0xdf1b454664706df1,0x1b2b2b452244565,0x1b468f1df1b6604a,0x640b0b4446404646,0x4a00b22440b3b46,0x2e6172df1b72b2b7,0x1e200222422464,0x602221e022b2b2e2,0xe2001e2002246466,0xdf262222b2b21e03,0x23e70c3df3b3b4a4,0x7227227701e70772,0x4b7072b22b270770,0xe2a6a627072004b7,0x22b2b2e2001e2001,0x9f1df022202221e0,0x1b2b52b621b65b1b,0x1d21b5b561b1b61b,0xf0664b665735df52,0x791df1b61b05f35d,0xb66b56b621b65b1b,0x2a21b5b1b1b561b1,0x945df02e65835dfa,0x3df1baf1df1b6605,0x6b734df6b621b65c,0x806df734df61b1b6,0x5df0663b3ba2a21b,0x2df0e2b1b70f1f65,0xf1b272df1b1b772b,0xf61ea9a4df66372d,0xdadd4df2a2629a4d,0x1d1d55aad21dfaa1,0xd6221b761df665df,0xf8fa45df062b2b1,0xb61ea3bbf1df1d44,0xa3baaed4df2a2623,0xb6221b0e3bd25dfa,0x2b70c81df0e3b003,0xa6aa44472df1d72b,0x1e02b2b0022ae0a6,0x2e4249b49b441e06,0xa4a44462424aa4aa,0xf9cf54404b45df0a,0x9b49b44cf1dfc20d,0x44462424aaa2e424,0x40e2b4704755df0a,0x4644572dfc20df77,0x34df2e424242461b,0x64d06df1b4c34dfa,0xa2244765df1b4546,0x6604c45df0a2b2b4,0x24242461b46a9f1b,0x3b46643bb34df444,0xb2b7043b0a22443b,0x4642e6772df1b72,0x2b2b00222e0663e,0x4a42cda4df00662e,0x1df06a040a4a2242,0xdfa2244a3df4a4ef,0xfa2243b4a461bff1,0x535df5c1b61b972d,0xdf5c22e35df5a3df,0x5e101016ff1df972,0x2b044e03e102e10,0x112020002b4b702b,0x2e0421e022e05454,0x6a63e020024b0704,0xe022e0d34df0500a,0x2002404042e0421,0x421e022e0a6a63e,0x70e2b002002044e,0x2060b1b0b1b3e07,0xe0601b062b02b006,0x24b1e60b4145df47,0x5b1b5b1b1e060200,0x1b066b06b0060206,0x65054345df47e060,0xb0b1b1e06620022e,0x66b06b00602060b1,0x660b43b47e0601b0,0x1e07070e2b002002,0x4e02000202a8a866,0x88cf245df85e0a08,0x5a53e020024b0708,0xa0a4e020009b09ba,0xa0a0554445df45e0,0x9ba8a83e02602a0,0x85e0a084e020009b,0x26020888f0843b,0x51b51b3e07070e2b,0x50052e0200021e0,0x5a6a63e020024b07,0xe0200023e0fd4df0,0xe020020d05050052,0xdf5020d1e00e4df3,0x200021e0a6a6002,0x203b000bb003b2e,0xb53e07070e2b0020,0x1fe0a6a61e05b55,0x2002b02b000202,0xbe34df1b6c3df1b2,0x61b1b6c16df61b1,0xfd45df01b60c16df,0xfe45df66a0a0923d,0x2df0e1b2525342d,0x1e0662b1b2b1b1b1,0xa6a600026df05b,0xe0202021e0f45df0,0x2b0402df1e02022,0xdfa502b4d41df02b,0xf1ea03fa1e4dfaa2,0x444a0d1f6aa6ad1,0x25442df055df4406,0x2df202df0e03f25,0x4df442b03f2b03f5,0xa0a6e0aba2dfaaa,0x2df0202006020600,0xf4a45df40155df7f,0x2df1e02622e0533d,0x2b648f62b02b060,0xbf34df1b1b016dfa,0x61b1b6e16df61b1,0x4044401b60e16df,0xf302df0e1b252566,0x1b662b1b2b1b702d,0x65e07c3df1b116df,0xe0200020201b0600,0x66f33df4c45df441,0xb0802df1e0202000,0xbf0f662ba7d02b02,0xf843df335dfa1ba1,0xbf043e046a1b902d,0x4008f2df000a6a69,0xf1e02024e0202020,0xd5af02b02b0a02d,0xf843dface4df402b,0x83b864b02df0045d,0xb86626df886344df,0xa0843b8086080681,0x1f28864fc55df880,0x2b4b1e6a72df1b2f,0x26df0f55df004b2b,0x21e03b000a6a6007,0x3b0002022e02020,0xf004b4b70e2b04b0,0x5c1b00826df0065d,0x2021e03b0005c1b,0xdf003b0002022e02,0xa4e4df3ba4b07741,0x444a00b6aa6a0b1e,0x2bf20b0b165df060,0x2b4b2e4b72df03f2,0xaca2dfaba4df4b2b,0x60206000a0a2e0,0x43b40365df1e0202,0x4b00a0002620000b,0xaca4df4b4b70e2b0,0x22e0a0a2e0ada2df,0xb0465df1e02021e0,0x20000b14f855df0,0x883b4b07a00a0002,0x608061b8686444df,0x1b2c6f2804084808,0x4b2b2b4b1e6c72df,0x61e08c3df8216df8,0xe0200020201b0600,0x600202000843b845,0xf84b4b60e2b04b1e,0x61e09c3df8316d,0x45e0200020201b06,0x20200084955df8,0x6a6abf041e04b4e6,0x2020004003b000a,0x2b4b40002024e02,0xdf041e02b4b74b2b,0xbb0005c45c4431,0x2024e02020204,0xdf4641b64b074004,0x944df1b61b1b6ac3,0xb61b681b6626df86,0x41b4844c83b43b41,0x1b8a71dfd55df81b,0x4b661b4b8d72df2e,0x5e20060069e24646,0x205e24b2224b21e0,0x23e09e23e09e21e4,0xe42e203e24b2224b,0x8e23e09e23e09e21,0xffe05b55b59e020,0xe24e1011311136e1,0x1e211101122e1207,0x2022e04e1010111,0x21e41120200101e1,0x6b2229b26b2229b,0x1e01e29f2df2e23e,0x6b2229b21e4208e2,0x3e20ce21e05e23e0,0x232cb3df8175df87,0x2e20be2030300322,0xe16c6c98983e21e0,0x25b2201e2772e21,0x29b21ea005b2221e,0x23e06b2229b26b22,0x18b8b208e21e05e,0x22e098b98b118b00,0xbb02021e0bb1e020,0xad3df8275df872e0,0xf1712fe030300090,0x113135e018775d,0x1100110010019e01,0x111006c118913e0,0x10101111e0171001,0x119fe01ea0111010,0x100102e1006c1189,0x101010101111e017,0x4540b17160101011,0x1513df510b11140b,0xf0b100117b5df0b1,0x708071e0b1e1b75d,0x8a22df8885588078,0x75df0880b03df588,0x188115888d75df8c,0xb1118845b1716010,0x5b1e15811810331f,0x11bbfb1110114bb4,0xc5b6c10111011199,0x1e07017160101116,0xf011010b33111004,0x111011500119b5d,0xf5df00700776e011,0x552e0589983e0c,0x4e0774e011050050,0x111e054e0899805,0xaf2df0073e0772e,0xb1e0fe5df0f75df0,0x2df0000bab8d5df0,0xe75df000085df0af,0x60101501100633df,0x10111011172e0171,0x3e101810e5df1011,0x1001e11e0043df10,0x100110ab3df011,0x10101111e0160111,0x1008101108191010,0xf6c5b076c605b061,0x5df18819916cdf5d,0x5b3b800501505b4e,0x85385df856c285df,0x10101331e0160155,0x3008101108191010,0x3df07e1077e07e13,0x1e102e1da3df11a1,0x5df070b700b071e0,0xb10f2e0bc12dfef,0x13df613df0b0000b,0xf0b0b000b9990b07,0xb785dfbf2dfe75d,0xb685df0b0ba85df,0x11aa1df0e0b985df,0xff5df40b16010b0b,0x110b1100113340b4,0xb1010b1513df5110,0xb3310b5111e85df0,0xb44006df16011e0,0x115b1013344106df,0x2df1001191101199,0xdf943df82e10b1cf,0x1330bb85df0bc85,0x11e84206df171601,0xd03dfc03df11001e,0xdf2df18103313111,0xdf811295df81e181,0xf88070711aaf8da1,0xe8000889888a306d,0x3b0880b03df58001,0x98885b5b88595df8,0xb11fb11406df8811,0xf982cfbfb9882cf,0xdf301ab0e03df043,0xdf1cb44fef2dfca3,0x889c506df9186a3,0xb5b8b80b88801010,0x1601011198b81e15,0x11001e11e0100117,0xf011011819101010,0x43df1cc10101ff2d,0x1de01700011100a,0x1cc10101ff2df010,0xb1601e17e0253df,0x10b13340b4606df4,0x110b11101110b51e,0xe0b33010b10b1101,0x3340b4706df16011,0x10b10183e10b13b1,0x5df0119111011191,0x331e01601330bd9,0x111011010181011,0xfb5b060633008191,0x8fb0018fb010188,0x60688fb2e8033830,0x980115b4e01888e0,0x760061601fb2e081,0xdf10060060060060,0x33010101010b1e95,0x5b076c605b067e03,0xb3b91916c806df6c,0x8505b4e5df033115,0x3385f95df8580050,0xa5df1ae071e01001,0xa5df010010010b13,0x7e031110031e0104,0xaa06dfa906df0707,0x3df185df99ab06df,0xf5df2f5df9a5df20,0x85df0b1a23df12f3,0x5dfab001a5df0b18,0xf81dfd81df22f02a,0xf122f003a5df04cf,0x6a5dfbcf5a5df010,0x3110be19e07e1991,0x6e19e07e11e0131,0x1e013131107e1011,0x4e06df4c06df1601,0xf1303df1334f06df,0x111cb10184e14f5d,0x110af11101110af,0x32cca5df99fba5df,0x3343b4d06df16013,0x3b1910182e13b5b1,0x2cca5df011911101,0x340b45b40b160133,0x1110b11102e10b13,0xb9933010b10b110,0x13b3343b4016df0b,0x1e18b18b181e181e,0xf1601335b5b1118b,0x316df4216df4116d,0xb111cb10183e1334,0xb5b011cb1110111c,0xdf000702fe033995,0xdf0b5e07f5df0bc5,0x382df2e00b76ffa5,0x100703fe013f1e0,0x5df82e0c32df0100,0xe0682df2e0892f0b,0x10012e077600061,0xb0115b5b00010100,0x13e08998000f9f05,0x516df322df416df1,0x8f616df0606d12df,0xb550b1b75df0b16,0x5df1e1d8f5f5df0b,0xdfab5df130386fcc,0xe0e81df6b5df06b1,0xb077600062e0773,0xb5df0b532dfcc5df,0x1e00b0b16b5df108,0xb3000d5f4e0900b,0x62e077600060b003,0x3df10b10b13b1060,0xf800fe0900b033b4,0xdf3e070331e02b5d,0x32df5f5df0606080,0x8b5df11000101006,0xf0b6b5df0b001af0,0xae075e0115e0482d,0xe00b432dfab5df0b,0xdf716df1e0582dfc,0x707e12df816df222,0xf8c75df25f916df0,0xdf88558c22dfd75d,0x22df2c2c071df6f5,0x997fdc5dfc22dfa,0x5df09b1df2c5df09,0x82ca16df0391dffb,0x776000609902c11e,0xf081dc5df10777e0,0x1e088c0ffb5df8ea,0x981e0bb1df4e0338,0xb33b888bb3b70800,0xf5df5e07098988bb,0xb000f4f1e0d22df6,0x182df8fb5df81008,0xf083b5e070f4f4e0,0x800081e08cbcb855,0x75e09083e002f800,0x8b22df2c5df8ae0,0xf6f0023f8e085f1e,0x12e077600061e0,0xe5b005b2e010,0xe0100152e0819801,0x100181ec1001001d,0x16e0606001313be0,0x1336e081ec100819,0x760060060061603e,0xc5df101010060060,0x16013e38e0101818,0x6006076006006006,0x10b19c5df1010100,0xde010017e03e3010,0x10010b13b1001001,0x3b814fe013103000,0x600030302fe082c,0x2c2c800812c16e06,0xdf81e0334e010008,0xb5b2c3b06062cb16,0x82c595df80e3b885,0x2cdb5df3b3b1909,0xc3b012c9003b013b,0x626df81b4cc16df2,0xf11819183b060688,0x4e31c805b0887e5d,0x60f9f00726df2e0,0x10003b3b3e077600,0x3e03b695df000100,0xe03993c1f05b1e01,0xe07001af00926df2,0x14e00b0b00027f6,0x10f922f927f08b2e,0xf226dff12dfd16df,0x7074af326df441d,0xb685dfb23df0f5df,0x5df0e0b33f985df0,0xf0df6b5dfcb1dffa,0xdf8b8b0ab06c5dfb,0x3f10f4cf191dff81,0xbdd0df3b0b0afe03,0x16df900030032e00,0xb0101110606889ce,0x1e04e38b805b0888,0xb111060607760006,0xe04e37e081cb1813,0xe088010100060672,0xff16df130af32e17,0x26df0cf426df022d,0x95df8111060656f5,0x5df93f0b5df88812,0xe10cb07c5dfcaffb,0x60060060061605,0x5df1010101010606,0x616013337e0813e,0x106060060060060,0x7e0813b101101101,0x1e077600061e0333,0x1c43dfbb01013b,0x70713932e17e010,0xdf070f9f0026df00,0xe05b07070f9f7826,0xf8a3df3b3b0005b1,0xf3b5b5b795df395d,0xc5df5b05b05bd43d,0xf5b5b33b0e0f5b01,0x3b6]) (by decide +kernel)
def n38_d6_7 := decStates n38_I wBank 10 26 [0x70041f0b8018084e,0x125a8227c02cc12,0x24113e012008227c,0x1f0090042b3e00a0,0x600289970050242b,0x1700106cb84f0365,0x4cf8420265c0141b,0x1f00104cb8049080,0x2812099f00900413,0x4c02e00a099700,0x60160097004004b8,0x14042e006048027,0x600a0597046010b8,0x318165]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_7 : LevelN true n38_T 6 n38_d6_7 := n38_g6 (decHints n38_P 568 [0x1af0126df000707,0x70701af7a26df07,0x5df103df1e0085df,0xf87f0f5dfa85df78,0xb5df000833df733d,0x5df5c5df0cf0df08,0x99e5df0b0f72f04c,0xaee087f98b0f5df,0xf5df4e076b0006b0,0xf0df9f5df0b000a,0x600616019be00b,0x9b6063f0660066,0x10110110101079b6,0x1113339e081bf5df,0x15b15c101010170,0x5b00113e05b10111,0xaa5b1e0d80df05b0,0x5b5b005b0005b,0x3b0044e0cf5df5b,0xb0007072e08aa82e,0x4e0e43dfbb040003,0xf000406df5baa004,0x30f113df5bf03d,0x43df01be16df030f,0x6df30f30f5b5baf,0x44f43df1ea171df5,0xfc02df30fa306df,0x8013df008a844a3,0xfbb70078801b8880,0xa8a271df8488403d,0x4888e72df30fa888,0x9f416df0b19fe02e,0x7fe07001bae00b4,0xf2e05832df516df5,0x422df001b6e0503d,0x6df0b03fe0650df0,0xe01bae00b932df61,0xe22df716df8ce079,0xdf807fe0700aae08,0x7088aa88132dfa16,0x16df585e0a8ae070,0xae0cf5df05f22df8,0x6df5b03fe0a0a00a,0x6df05b5b232dfb1,0xae0a0a0a053dfaa3,0x37f08bb3b8a5e0aa,0xa82e07079e088aa8,0x2df916df83e081e0,0x9e0a3e0fbf5e0803,0xdf1afe01ea01fe07,0xdf000126df3e0603,0x3df1f0dfd16dfef5,0xf4e0d02df04fe093,0x9e0a000650df931d,0x1ff16df206df01cf,0xe02df04fe0143df7,0xe01b000a7d0df4e0,0x153df506df060f1,0xf0f0f4e0f02dfbe,0x6df3e0a1bae16df6,0xf0df226df0b00092,0x3e075e0a06fe00b2,0xf326df0b000a26df,0xa000a06fe00b3f0d,0xf426df80a8f6e070,0xe075e01b06fe08f3,0x62f526df80871df5,0x7063f0001b06fe08,0]) (by decide +kernel)
def n38_d6 : List (List Nat) := (((n38_d6_0 ++ n38_d6_1) ++ (n38_d6_2 ++ n38_d6_3)) ++ ((n38_d6_4 ++ n38_d6_5) ++ (n38_d6_6 ++ n38_d6_7)))
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := (LevelN_append (LevelN_append (LevelN_append n38_l6_0 n38_l6_1) (LevelN_append n38_l6_2 n38_l6_3)) (LevelN_append (LevelN_append n38_l6_4 n38_l6_5) (LevelN_append n38_l6_6 n38_l6_7)))
def n38_x6 := toC16 n38_d6
set_option maxHeartbeats 0 in
theorem n38_len6 : 1370 = n38_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n38_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1370) (nx := n38_x6) hs n38_cfg n38_l6 n38_len6 rfl
def n38_d7_0 := decStates n38_I wBank 10 192 [0x7e5f00c942fca43f,0x43f1f8041f97c0d0,0x3c0685e5f00c3f2f,0x22017c2f1f01a179,0x5e1007c068805e03,0x42f01a0617c10030,0x617c3c030bc0681,0x5030bc010185e008,0xa0185f0000c2f02,0x50200c2f8060617c,0x2f00a0617401030b,0x61782a030bc08818,0x30bc0d0185e0f80,0x18185e5e80c2f036,0x240c2f028061784,0x70100617803030bc,0x17001030b8048184,0x1c7e0690e5f0140c,0x780816c0d040be4,0x7c1e0409e010205f,0xbc000205e000102,0x205f13c102f80e08,0x102f8860817d7b0,0x60817c09040be0a,0x4030409e040205f0,0x3a008205d050102d,0x3f024102f00a081,0x16034be1701a4f20,0x60101a570080d2f8,0x5e0000d2f82a0697,0x52f8240697c00034,0x697c07034bc0381,0x1034be0d01a5f044,0x401a4f00c0d2f81,0x51240d2e8280695c,0x2f00a0697401034b,0x780c3d94c7e0481a,0xa05e008502f9063,0x4502e8062817c00,0x122817805140ba0,0x78570083c2fa1c3e,0x3c2f8041e16c020,0xe1e178000f0bc00,0x4110f0b6588785e0,0x2e018785f0243c2f,0x5d00c3c2d8281e1,0x3c2f00a1e174010f,0x6358fc090f0bc470,0xb05c5f9507e358e,0x70542e2f8041717c,0x2f80017178000b8b,0x7178070b8be0905c,0xb8be0885c5f01c2,0x72f83f0042e2e834,0x10a3f03c7a04af85,0x7c0243cbe0190a5f,0xbe0102c5f008da2,0x2c5e054162f03c0b,0x162f86a0b17c000,0x100b17c03058be0a,0x5058ba0082c5d0,0x692fa203e024162f,0x40116c1e008be012,0x8be0a8045f07,0x6590045f000022f0,0x5f230022f8240117,0x22f80e0117807008,0x117c64008be7280,0x1008be0880457044,0x718045f164022d8b,0x70d4022f8340117c,0x2f8280117c43008b,0x117c09008be0b804,0x8ae040045f00c0,0x30045d050022d810,0x14022e802011745,0x146e328fc09008bc,0xbe0a83c5f2347e3,0x3c5f0001e2f0000f,0x41e2f00e0f17c120,0x220f16c11078be03,0x401078ba0d03c5f0,0xa1f81211178221f,0x22d8143b0200a2f8,0x11954be0401]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_0 : LevelN true n38_T 7 n38_d7_0 := n38_g7 (decHints n38_P 11697 [0xb14b1331e1911131,0x1d50df1114b12b12,0x24e10112ae101121,0x7101111e27e1207e,0x15f4df101725df11,0x6f11198b1025df3b,0xf00f3b1131313b1,0x181e13b464643b48,0x1e51051190f53b58,0xb1df050070720200,0xf50026f50bcf050,0xfe050d00092f1e04,0x23d25715516e0504,0x53b5acf550007c75,0xd750c0f0571e,0x555af0552f3b5055,0x3b053b3b5555b,0xf04b73595953553b,0x4b4b0d72b02b2b6a,0xf52f3be9fa2f5000,0xf55b55b57007450d,0xd581f5b072f50050,0xd071f0007070e,0xb0051e0500d062f0,0x3b718b8b13e03b3,0xbbb3b000ac73b0bc,0x6fe3f200325df3b3,0xdf3f5b55b53b3b4,0x3b03b0007073b3b,0xb82f3b00a2f3b51e,0x57072021e03053b3,0xfa1df0547f58a1df,0xcaf6e0fd5099f05,0xeb5eb56e0505a00,0xf572e030fd2e05ae,0x1df036f02c0df59a,0xdf2e093f0aaf0bb,0x40f00061f0a2e0dc,0x709078e051f0bfe0,0x7750df99340df4e9,0xa0f000a0d0f00070,0xf91f020f00e0f0a0,0x72021e09052e0b2,0x1df055a1df564f57,0xfd51e06b1df05ea,0x150166001b00633,0xd2e05ae05b55b55e,0xdf5bd0df572e090f,0xdf0ab1df04af0ad0,0xd6f000606cf0dd0,0x26f00010650df61e,0x9e38e032f09fe010,0x41f06160111f33fc,0xdf642f060650df6,0xe01e2f1b6f101065,0x1071dfee13111312,0x103e1611101117b1,0x1e17b11811df11,0x110407b00040f2f,0x93230003032e06e1,0xf5aa1df502200090,0xa1df00b202004a1d,0x6330991e033005e,0xf55e0150166001b0,0xe087f052e014f533,0x909030003032e054,0xdf3e076f510f51e0,0x60087f0ab1df0ee0,0x10fc61e0b3f000,0x8e0baf09fe010ed0,0xe131314e1df11131,0x2e1611101110110c,0x19e01e1011101110,0x13131e011101103e,0xc42df513131e2df5,0x114b2df111712111,0x331fb15121a92df1,0x401b056331915915,0x105e01df0111066,0x23f13f115102e171,0xdf011101477f4501,0xf531101df53155f0,0x1bf0df1171014f0d,0x2d2df510b6f174f1,0xdf067d80df23f13f,0x6e80df700b3f0cf0,0x21df3b00111000fc,0xf0df00170100ed51,0xef0df000e80df0d,0xb0101100110e80df,0x1330baf097f1e013,0x1933a63df5e313e3,0x1101113336111011,0xe10111a4f11134f1,0x46c7f4644643f461,0x330b14fb7f0b5e14,0xdf3336b3332b3330,0x32333bb3df333eb3,0xf09066933fc3df33,0x9f7f911fc69600b3,0x99b1f900333119,0xdf060a60bf061601,0x11bf151010a6d01,0x130122e10121112e,0x1005df013132213,0x13130102e10101,0x1c4f011901313,0x1110010111000606,0x25df1117101113e0,0xe4df1013c4df1117,0xb131398b13138b1c,0x111bf102e171019b,0x1393b13130102f7b,0x64447b44d7f9bb13,0x57be6f0101e10060,0x4dfab02200011050,0xb222002c4dfabcc,0x32203030cbde4df0,0xfabe4fab1e090932,0x3030075f0cb2e0b7,0xb0061e0909303000,0x10e6f5f0df006061,0xb00501df084f1010,0x945df41b60063e07,0x26201b6e35df41b6,0x2b62b01b6465df1b,0xb6d1f41b6aaa1b1b,0xbfa06001b643f41,0x1faa061ba06001b6,0x1b00450040a028fe,0xf01b3e066604d7f0,0x45df41b600600f0d,0x6201b6f35df41b6a,0xb04b6aa8565df1b2,0xb6f0f41b64b72b62,0x1dfa06001b6c7f41,0x760a048f7ba806d0,0x47b077f004770600,0xf0df001b3e070070,0xfae1311132e16662,0x10111980df11895d,0x83f003e1fc161b3f,0xdf2e10402cf00040,0x1e17bf5bf1e1e80,0x313e32e06e10117b,0x5df333a5df6e3133,0x1df463e16101114a,0x3446d21df46446c2,0x11001df111011133,0x1174f2e10111a4f1,0x76f211df0b11153f,0xa5df2e313318e30b,0x116104e1ea5df33d,0x68bf46446e21df46,0xf11bf0df2e133344,0x114f0df11103e135,0x10f511df0b011191,0xb5df2e313316e30b,0x1f46116104e1933a,0x1333446f0f46446d,0xb01119111911108e,0x33303330b33fe4f0,0xa5df333da5df3337,0x2c5df2e302e30333,0x66b3f9bf00661601,0x60fc6abf0600fcfc,0xf4bf110fc6431df0,0x1014f0df0b11f11d,0xb0033301a11df15,0xf0b11df1e090bb1f,0x33fc0330be30ee0d,0x6006600600616010,0x110101006006006,0x3330101ff0df0110,0x30d5df0330ae3be0,0x66006006160103,0x1101010060060066,0x330101201df01100,0x1002e101019e03,0xf0e11df031003031,0x4e010010c4f01d5d,0x110115e060006,0x1110010010e80df,0x5df33373330333be,0x3303334a5df333ea,0x6e1f0616012c5df3,0xaa6648f7ba0660a,0x113f10100660066a,0x199117b01102f7b1,0x87f075f07b0faf81,0x101009900d4f87b0,0xe2f153f1135f117,0x2f7b3c5dfa11df1,0x1a4fbb3193b317b,0x400f70df0bbf0017,0x670f70df7b407b0,0x10113b0100100670,0xe7fbb7b00c1f4e01,0xab1e011100ed3b00,0xf3e0211dfab511df,0x75f04c5df0b11d,0x50df0b1f03000303,0xfc060b3f0006ee07,0x11e0c1f0097f4e0,0x601df01000411df,0x19be37e07b000a7f,0x19696aa628fa6164,0xf1b2e919123f1c4f,0x41f1bc21df1be21d,0xb3f1bce5dfabf00,0xfc3f28fe1fb3f1b0,0x3f00b3fdf0df0083,0xe0fcfc00f2fbbf0b,0x8bf1b01f0df0b3f3,0xdf0042f1bd21df1b,0xc3f48f7bde5df431,0xb0ef0df002cf7007,0xb3f3e0700707b7,0xe50d05fcfc03f0df,0x1df0500707202001,0x61f500110d5f05da,0x4000041df0001,0x2e1313e05de01105,0xb112b12b2b114b13,0xdf11240df2e14b4,0x125f11e31dfae155,0x8f00040141df004e,0x12e06e101110406,0xbeb50d03b1210001,0xdf03b2022e02205e,0x2f1c0011000cfda1,0xb00014000ad0001b,0x3b3e03bf9e01103,0x1fe17b1e13e00cf,0x6e104e109e10110,0x22e1001de0111011,0x3b15111211101171,0x104740ad03b71e1,0xf13b63f103b3b011,0x3b02e10143b4a41d,0x7bee1643df7b113b,0xe017b14007b00111,0x8f001e1b41dfae11,0xe1fe3df1c5e10407,0xb331911911331991,0x8b15121116b2b2b6,0x11c14740ad01c710,0x10101cc8f03e188f,0x494f011c11104e17,0x51df9101e104b8f,0x6b191ca1f1f73df,0x31df10016b72b12b,0xfec3df551df2120e,0xdf706bf07ac15f73,0xdbf11c18f08f1970,0xb2f1c37f98f0111,0x970df0cbf001701,0x10010970df017f00,0x1df015f73f0163f0,0x219b132e1312e0b4,0x64df11123e19b111,0x970dfbe1670df11c,0x5f005e11cffbf111,0x11040161df000404,0x117102e12e06e10,0xf2e13b1e10111201,0x447ad3b0713b551d,0x2e1001143b4eaf0,0x3b3b03b3b01103e1,0x40df0105e10122e1,0x10d51df03e101012,0x1104e1002e1015e0,0x12111612131133e0,0x1df4df01e1221e10,0xe010970df0101110,0x122e11e01105e16,0x1ff4df01011122e1,0x10e51df03e102e10,0x110103e15e01001,0x9113313e0110144f,0xb101116101331911,0x1331e19913318b15,0x102e11c102e1710,0x7074427f7b44f4f,0x5fd41df83e101e10,0x4e101c0261df7b0,0x1173f13b10101171,0x7b44455f5e160f7b,0xb02e1007071e412f,0xbb7b0cf65f7b0017,0x220abcbcbab03b0,0x65f9e4df03b2222e,0xdf03b1212201010,0x10100a8f005f0045,0x400ad4e038f01c10,0x101010065f03b2e0,0x4bacee15e058f03b,0xe485f445e115fae1,0xb3bbb7b2e144f114,0x1100110102e1bb3,0x4f0f25df0761df00,0x1001001001010104,0xe011100fe0100100,0xf40001b4a4a41b49,0x165dfeaf2020141d,0x55fadad2b02b0ad4,0x94f0045f2e4bc85f,0xf4f0adad00ad4cbf,0xdf1e040f2f4871df,0x85f55f00ad004a41,0xdf0ad3e0440078f0,0x1b4a4a41b40741,0x265df3b202068f40,0x2b02b04b77b12f7b,0xb8f00161df2e44b7,0xb4f1f7b27f7b017f,0x3b1e0470077b07,0x77007707b012f7b,0xdf00ad0003bf007b,0x177010071440841,0xfb5df3b010025f10,0x3b9191c317b60f7b,0x871df0017015d5df,0x7b360df000a70df0,0x107077b07b0f1f,0x107b060f7b013b01,0xf00e41df3b11cd8f,0x171df271df7b00a8,0x33e1332e10b2f1c0,0x31114b12b12b14b1,0x117e4df11122e131,0xf445e1991119ce19,0x1444281df2e4181d,0x20bf71dfe8f0b7e,0x22e02e23e0812df2,0xfee25b55b506fe20,0xf550503352e2d00d,0x639959335330a71d,0x588153b16650e1b5,0x5225eb5722755ab,0x5481df555051b1df,0xdf581df555681df5,0xe00d50855853bd40,0x20f500b6f11e0111,0x500017c0023d2001,0x7202001e52200010,0x51e0bcf050052270,0x781df0500881df0,0xd30df00e81df2e,0x2f8f020002002050,0x500157b152df0050,0xc81df00051f5032f,0x10050015d30df00,0xd81df071e506ff8f,0x53cf3b2e0d30df70,0xb55b570070981df0,0x7070baf54cf5b05,0xd30df0f81df00,0xeb50eb0115003b3b,0x399eb9335b1102bf,0xf146eb1b70f1b5b6,0xbcb5b0b0b15bc53d,0xb202eb5557227ebe,0xb50eb2b1df019f5e,0x14febeb5b481df5e,0x5b391dfeb39feb5b,0x303309900b5b5b0b,0x6b330991e0331e03,0x15016b6b00e2b0,0xa1df5707202001e2,0x2e099f050055cf5b,0x201f05eb5eb5022,0x1e09900022056e02,0x2b22b2b026b00033,0xf000e31df06b6b00,0xf57020202222e072,0xf00001f0791df57c,0x222022e093f0a91d,0xf020202000202020,0x5033501e23e0781d,0x593353302d0df550,0x4df16650e1b56399,0x5722755ab5881553,0xf0b91df5520255eb,0xb5f1e5a5f5053b1d,0xc91df050df09f555,0x330991e033085585,0xc209b330991e0330,0x1e20015019b9b028,0xf5ca1df570720200,0xe06b1df05005691d,0xf052205b55b50222,0xe03300022056e001,0x228c2029b030991,0x1050f000109b9b0,0xa1df570202022200,0x29f00001f095f51,0x2020222022e06cf,0x881df0202020002,0x1e0f50011001e23e,0x51e011040022d200,0x200110500011100d,0xe027700022e01e52,0xd5f050d30df05221,0x35b02200052022e0,0xb21f1b5b6399eb93,0x9011515b3b146eb1,0x5cb5b0b0b1109950,0x3febeb5b0eeb5a5f,0xeb8b1dfeb5b27273,0x1dfeb052255b3b55,0xe03300b5b5b0b0f7,0x1a6006d006330991,0x990202332e015b0,0xb681dfebb5f1e033,0x2025e087f053e0e,0x191dfebeb6a1df5b,0x5000202fa1df82e0,0x191f8b00e2f10,0x103b0001ac000bc,0x54e00d3b0202113e,0x20b30df3e0eb5eb,0xbb5e00cf003b1e02,0xe00cf0002020b1df,0x24b2022022e02e23,0xf8f0ffe25b55b51e,0x1e011e02024e06e2,0xc91df02202220001,0x6e02200391df3b3b,0x30df02000202e202,0xd6f1b0002026e0d,0x4b2e0dc0dfcaf1e,0x222e092f000041df,0x2005b55b50022002,0x202020222026e02,0x3e0c81df02020200,0xfa1e041f1b0001e2,0x71f000141df000d0,0xb55b5222040df5e0,0x2026e0221e022005,0x1e022e0220e81df0,0x2f1b0020002001e2,0x68f000a0fa1e04,0xb024b02222e062f0,0xf09f4b4b002b22b2,0x220039f581df8b1d,0xf81df020200226e0,0x1e200022003bf1e0,0xe0381df002202020,0x1f00025f0a2e06d5,0x9fe0991e0337e08,0xfebeb9b1df1e04cf,0xb1dfcb1df6e0291d,0x991e0330087f4e0b,0x104b02b22b24b030,0x20032320010dd000,0x1e022001e9022022,0x2020222022e0909,0x220223e022020002,0xdf0a6fd2f066fc2f,0x4b04b000d3f0441,0xf0c1dfe5fdcf0e2b,0xf24f0057f7c1df54,0xdffc1dfbc1df089,0xccf00ecf01f0df0f,0x741dfdc1dfcc1df0,0xf00ec1df002c1df0,0x30991e03300fb1d,0x104b02b22b24b,0x22200122200100d,0xd1df3b3b1d1df022,0x20222026e022000,0x2022003d1df02202,0x20221e02d1df0002,0x21217c11843df512,0x72e23113010122e1,0x21021111e0111262,0x933020111210241e,0x36b3332b333f04df,0x37b3df333fb3df33,0x9172e20333033323,0x7e212213e033319,0xdf111e2010121212,0x3010102e10101670,0xbb1313b15df3b131,0x1313100111bf4df,0x200101e1026261e,0x45df2229b9b22112,0xb24b1e2835df222b,0x6022202224b22b22,0x60064e2a2e2464,0xb9b22208e21e05e2,0x35df222c45df2229,0xb22b222022203e29,0x60062a2e24646222,0x33326ce21e05e200,0x333fa5df33303330,0x33303330330a5df,0x60061601fc5df933,0x101060600600600,0xfcde37e081910101,0xd1df061601333933,0x7b67b060370df66,0x12e017b15d1df101,0x2df111b43dfc52df,0x112121f82df1118c,0x27272e21e1010121,0x7d1df27e11e0111,0x4229d1df22212211,0x20200101221e1022,0xfce1d43dfd52df11,0x728d1df274e11b2d,0x1df7e103b3b01214,0x1e124059f204e1bd,0x1211e43dfe52df22,0x510212211e212121,0x21213e011172e215,0x7e2001001221221,0x11331214dfec12e2,0x16b2b2b6b3312119,0x17272e2120101211,0x11124e121211e03e,0xf221021110222010,0x12b26b1314df083d,0x1222b80df216b22b,0xc69f172e20221022,0x207e212213e01e1e,0x100127d1df1e21,0x219b1785df1111e2,0x111011122e19b111,0x207e24e101129e10,0x1111e211101123e1,0x11122e1211121119,0x24e10112ae101110,0xe211101123e1207e,0xae102e12114bae11,0x1211207e26e10112,0x119113311e211101,0x101011161013310,0x18f4df81e1991e1,0x3e0102e10102e101,0x120202e100111202,0x1094df111885df2e,0xdfbb101010111010,0xe01003e1002e19f4,0x102e10100112022,0xde10114b2ee12020,0x1211205e24e10112,0x10110111e211101,0xe25df1e010011e01,0x10010010101d25df,0xe0bb1ed1df100100,0x2985dfa1e211108f,0x1e22d22194df1b1e,0x202224b22b22b24b,0xf2e23e09e21e4022,0xe208e23e04e29d1d,0x94df1b1e2a85dfa2,0x222022203e22d222,0x3e03e21e4222b22b,0x120ce23e0259f6e2,0x122e121112111311,0xe10112ae10111011,0x11101123e1207e24,0xdf01000100011e2,0x10001000100098,0xc5dfec5df0001990,0xd1df1e01de01001d,0xc5f1ec10010010b,0x2b14b132e131e17e,0xdf11123e14b12b1,0xdfee10111ac11124,0x117103e17b117e1,0x407b00040be1df0,0xb1115e1df1110111,0x1017102e12e01117,0xf17101017b1ae1df,0x8e1df6e1df109e1d,0xce1df0007b17b7b1,0xe07b07b000170df0,0x14b1331e19111312,0xe13131114b12b12b,0x112ce10111011121,0x32e27e1207e24e10,0x83338282a42df883,0x66881b1b86338898,0x872271e8ab8183b1,0xa9f880bf1df2280b,0xf8879f83b8880088,0xb2851e8720dfee1d,0x29c2dffb21453df3,0xc2223d222d82df12,0x206f2212223b2127,0xb227272e280b0b80,0x23b022200221e023,0xf0b0b11202220022,0x90b3110b20b2e73d,0x1b70f1b0b6330b99,0xbcb0b10bbb1460b,0xf1df220b8872271e,0xb0bef1df0b0b0a,0xe0bfe1df3b80b80,0x20b5b1e0b3c0f1df,0x1e2992332a14df0b,0xf16b6b20e2b26b33,0x7274e2022212f93d,0x1e21e028bb0b3b0b,0xdf280b79f0b2f1df,0x22202221e02224f1,0x6b2b14df183df220,0x26b6b222b22b2b22,0x26b3df2220c3df22,0xb5f1df0b72e202e,0x23e024f1df23f1df,0x33203e21e02e20be,0x883338282754df88,0x166881b1b8633889,0xb872271e8ab818bb,0x3b808806f1df2280,0xf7f1df882f1df888,0x7a4df82851e8d20d,0xc229b331e2982332,0x212854df19b9b228,0x8bb83b87274e2022,0xdf89f1df81e21e02,0x1e04f1df28222fe1,0xff54df2202220222,0xb1e28c2229b2b85d,0x21222364df2129b9,0xdf88f1df872e202e,0xbe23e024f1df21f1,0xf6c2103e21e02e20,0x2222d2221122c85d,0x22bb112ec4dfbb24,0x220b80b8022212,0xe023b2201e2772e2,0x90b30222003b2221,0x1b21f1b0b6330b99,0x90b11210b3b1460b,0xb0bcb0b110b2929,0xe0b9f1df0e0b83b8,0xb0b3cff1df27270,0xb0b00b22cf1df88,0x5dfa1e20b5b0b0b0,0xf222e84df1b1e2d8,0xb1e2735df222e45d,0x4b4b222b22b2b224,0x1dfff1df7f1df022,0x5e23e09e20f1dfee,0xfb1df03e206e21e0,0x24b2331e29922322,0xd4df2124b22b22b,0x81e2023233e21222,0x20be23e0293e2989,0x5df8e0201e21e02e,0xe035e0e95df0001b,0x89980afe0340df91,0x2dfa02df290099e0,0xdf2902df802df221,0xb020e2bc02df2d02,0xfe02df502df04b24,0xdf602df202df002d,0x402df302df22702,0xf2f0df312dff02df,0x2df22b02df03f0d,0xf200841df012df01,0x922322381df0112d,0x22b22b24b2331e29,0x203e212227b2124b,0x2df612dfbb1e2021,0xe20be23e03e2bb41,0x1201e21e0512df3,0xd84df100e85df8b,0x11e010007b012e,0xf712dfbb1e0e9fbb,0x3b1e02022e0bb90,0x82f3b02023e0bb0,0xc7523d25755311bb,0x53b01115b2df3b57,0x5c54912df1599510,0xb112c5a455a12df,0xb555fb55fb50b53b,0x195150e3b5151fb3,0xb2df117c7113d21e,0xa2df3b113a2df516,0x122df154a2df011b,0x11566441b4563311,0xb4515b5111853b81,0x131353b3b1115143,0xe171211195131395,0x13a2df511ca2df21,0xb45633119153013b,0xe1853b8111566441,0xb1115143b4513b52,0x131398131353b3,0x7f2df10111710111,0x918300118f2df811,0x81866881b4863311,0xdf1722df3e15849f,0x813b18848cf18822,0xe313e3c14df13311,0x333b63df33963df2,0x11e32df2e13331e1,0x6e22df464e1042df,0xdf11446f22df4644,0x2df3b722df5e1d22,0xb3339333b481dfc2,0x33323339336b3332,0x3333d3df3332c3df,0x3331199119699960,0xa61641999142df99,0x6432dfa6aa6332df,0x132df151032df1aa,0x79f5232df5822df1,0xdf883030b8722788,0x88052280083837f4,0x58838398833b8880,0x885586861b81b688,0x8588181832df83b1,0x221e171211188858,0x13137d4df3d4df11,0xe1013b193b131322,0x1313032df1d22df1,0x464932df13b93b13,0x1113b51511143b46,0x71011183b3b83b3b,0xdf3b114d4df10111,0x398b13137b011025,0x3b132df2e197b131,0x4a32df93b1313131,0x58181e13b464643b,0x27abab11412df53b,0x6d4df22abcbcb72,0xabab125df605dfab,0xfab32322ab3ab300,0xfcbcbabbd4dfcd4d,0xab9cf232dfabc22d,0x2df9532df9393ab3,0x60dfc32dfb60dfb3,0x60df61bd32df1b6b,0xb1632df13b3b1b6b,0x85a22dfb22df3b13,0xb6aa41b1b6558885,0x1b6055df1b2621b1,0xf1b061b1b2b62b1b,0x4a41b601b1b6e65d,0x32dfa6a1b6e22dfa,0x342dfa61ba6a1b63,0x41b454932df4a1b6,0x56668cf4a32df41b,0xf1e1bee1df5b32df,0xb6aa41b1b61b0c1d,0x806155df1b2621b1,0x81b6285df775df1b,0x1b2b62b1b767b01b,0x1b6f22dfa4a41b67,0x6442df86432dfa6a,0x3b83b43b4a6a681b,0xdfc32df81b41b484,0x666002df2e1b8581,0x3033393373330333,0x35d5df3333b5df33,0x42dfa61641933033,0x968a6442dfa6aa63,0x911813b13b13b186,0xdf88681df9cf8811,0x32b5dfde38999f32,0x742df06160133393,0x107b67b060580df6,0xd53e017b1642df10,0x82df100ac2df5010,0xdf3b07c0023d2000,0xb0b800992df008b2,0xdf0505007072e080,0x5cd03b7e059e0b42,0x72e010b0b12020d0,0x9f2df03b0110070,0xdf100bc2dffb011e,0x3b07c0023d200d72,0x992df002da2df200,0x252df3b3b352df11,0x1010652df019e0,0xb2000cd0b9f2e010,0x2e0452df3b552df3,0x752df000652df07,0xf15b15fe020202fe,0x5b6391fb1331e24d,0xf0b1115b464470f4,0x117121110b5be53d,0xb2e1016a2df15121,0x5b14062df45b1fbf,0x55bf52df252df111,0x9533511133133599,0xb50e2b56b3359959,0x2051a3df011226b6,0xf3b517c7523d2572,0xf011182df1555b2d,0xfb5fb57227057a2d,0xc05fb0212562df51,0xf762dfdc5862df5d,0x955662df0021213a,0xdf26b79535383df5,0x6b3af72b22b2b072,0xb80df962df52226b,0x72f54d3dfb62df00,0xf53af72172df2700,0xf362df5f62dfa62d,0x2df07c562df5462d,0x2727020f55d2dfc6,0xf2472df272dfdc22,0x3af0372df20dc23a,0x27d1df222962df52,0xdf200063fd62df00,0x5b0002781df0e62,0x3000222df05f24df,0xb011007671e06399,0x80dffb2e0bf3df05,0x103b17c0023d200d,0xe82df002ea2df200,0x2e01012e01010011,0x6391513313b4df15,0x4df8111566441b45,0x5121117121118573,0x72df52e1018a2df1,0xf111514b72df451c,0x3319155a72df352d,0x6441b456912df151,0x11185054df811156,0x11015b15122e1712,0x1514f72df4515b51,0x3315e72df452df11,0x5915331331915915,0xb9b428c259b33191,0x1e105b54df011129,0x6b2df1117c7113d2,0x9a2df151262df111,0x2df51122e1712101,0x82df44454015b156,0xf5315f6f01112143,0x82df29b73195064d,0x2229b9b7c7228c29,0x5174df482df00111,0x7c71a82df210050f,0xf5162df11882df11,0x2df582df13af562d,0xdf24217210b6f16d,0x82df2027c7c42b82,0xdf01211221127c0c,0xdf0782df20001682,0x154b4df153312881,0x1e063113331b12df,0x80df111e01110667,0xf23e17c0113d211e,0x101572df011fa2d,0x5000111011e01101,0xc543111995122df1,0xb112c5a4556b4df5,0x555fb550b55b4df0,0x1125152172275fb,0x151fb692df5505fb,0x592df552df492df5,0x21247422d2571e15,0x62df57e105ab4df0,0x4417c173d12115b9,0xf1211407f1e467f5,0x501e1a3f2101aa2d,0xab2df441e13b5d9f,0xb51a3f14b17c1444,0x4ae1cc2dfbe13b53,0x13b2df2e1444f5f4,0x7072e01e1652df5e,0x11e01110ff4df13b,0xe1642df110d2df11,0x117c103d1211003,0x110b2df21e11e010,0x111011101152df0,0xe013b492df11e011,0x11f25df07b2df072,0x110101101013e01,0x11e010010010010,0x8e0219b2df20019e,0x3b007072e080b0b8,0x5af052e03b450df0,0x422df011d2df0fb1,0x2000fc2df05b000,0x13b0011e027c003d,0x2010003b1e03b202,0xdf3e0152df00206f,0x45b6331191fb3981,0x21233115b464421f,0xb5b3b0b11331915,0xb45b17211fbfb4e1,0x21113b1115b11143,0xb85b3b01fb15111,0x227072020080b,0x51010d05240df05,0xdf0511e03e4df050,0xd023e05d1df014d2,0x2df03b11e027c003,0xe0202505e1df018b,0x3993200222d30df1,0x211e02e1227272e2,0x4c2df22003af2521,0x11005121212104e2,0x72e212c2c1202002,0x225b55b51e011172,0x72df2fb12092df21,0x221a3f2108e2006,0x4df3b2020021111e,0x5df03b7054df3b5b,0x3b000450df73b013,0xf3b5b42df05ab4df,0xbb62df482df1e052,0x1fb15b3b7d2df3b5,0x3b3b450df1c2dffb,0xb03b27c3b73d3b27,0x1752df03b3b003,0xf3b53b5b9f3b3b12,0x55213b106f3b253c,0x335b99fb99fb335b,0x1100a6fb06d05b6,0x5b5b225df805df5b,0x9599fbe42df857b0,0x2df7007dc4df85b9,0x1fb005bfb3bfbc7,0xdffb5b00023f13f1,0x10001012727fb3c2,0xdffb3b1fbb92dffb,0x1125255b2b2df852,0x73b0bc03b718b8b1,0x25df3b3b011000ac,0xb52020007b03b3b3,0xdf682df7b7b3b0d3,0x2dffb1fb13b3bd62,0x127273b3bd70df2c,0x3b53b3b1e0101010,0xb11512df3b252acf,0xf227272e2abcbcba,0xc4df20a2df1e02d9,0x62df22782df2f6fe,0x292df2100e62df26,0x2df222872df2fb12,0x23d22202206f225c,0xcf21002e2d9f27c2,0xf8f0202b9f23b12f,0xdf3b592df3b20222,0x206f72bb2df27e72,0xf2a2df003b3b0022,0x2df7227fc4df1a2d,0xb2df0f52df3b3ba7,0xf097f5f0df8d2df2,0x772df22392df192d,0x6c2df202727972df,0x6f27c2df22206f0,0xf1c92df003b3b002,0xdf3b122e92dff92d,0x21e5f8fd30df0b52,0xe04b27c22a3f272e,0x205e20be23e0de23,0xf56b4df51b51e202,0x2224b0e7c1b5a12d,0x35df3b002dab2df5,0x55b55b22500c0f51,0x72df522982df55b,0xc0cf0df59d2df5b0,0xd2027c28d2223b27,0x22ab2df52c31df03,0x3b3b0028d1df2,0x1b52d81df0bb2df2,0x2d67f52221b5a5a5,0x880df3dfb2df3d,0x71f5f65df1c2df,0x2df2b82df55b55b5,0xdf272df862df524c,0xf5b03d5b223d5472,0x267f50df0df5ad2d,0x8d223d29d1df22,0xc7c200a41df2c2df,0x2e81df05c2df207,0x92df1b3b2ccf03d2,0xf2221bf72dfa3ba6,0x875df3b002df5f07,0x2b2b3d2770062f3b,0xfd45df70c2df72b2,0x2df062df3b3bb72d,0xdf762df22c82df38,0x7fbd2df3c2df0372,0x5f07f72270ef0df7,0x3b3b00259f222f,0xdf06c2df20772277,0x102df223d222f81,0x6d09d2df0777c7c,0xdf5b000a7d80df70,0xd2df3b00980dfcc2,0x81f5b1e5df6d5df7,0x52df5b7b0fc2df0,0x7070b5df5b9fb9fb,0xd80df0ad2df000,0x7070d80df0bd2df0,0xbd1df000cc2df5b0,0xdfdc2df003b3b000,0x952df3bfbfbec2,0xd2df5b04cf08d2df,0xe80df13f020ffb03,0xb031991e0330123f,0x4b4b002b02b2b004,0xe020002e17c02011,0x4e2df03e101011,0x13e2df02e2df011,0x6e2df2e010010010,0x100115e0380df000,0xdf16e0101152df01,0x1d12dfc12df0322,0xf01380df005e2df0,0xb2e171011e01152d,0x7b00170107b17b7,0x7311e931017b107b,0xc52224b72b22b24b,0xa05df3b001131327,0x1911911712100dd5,0x1df199199129e2df,0xa2ae2df221721020,0x212212a0be2df202,0xf10b20200013b015,0xb63311910b3034d,0x3df0b10b464470f4,0x1117102e15b0bd5,0xdf1e1010b16f2df1,0xb4de2df10b0b1722,0x1e0110b1252df140,0x330991e0b24df0b,0xb00e2b06b331e099,0x74e01102208b06b6,0xdf00b01110b3b170,0x2df0bee2df5e0af2,0x8e0100f2df010b82,0xc24df583df2e0101,0xb02b2b006b0991e0,0x2000ac006b6b002,0xdf0b1f2df0b77e02,0xf2df0000f2df0fe2,0x41df0dfe0cf2df02,0x191837b4df182e0b,0xf81866881b486331,0x1117102e158634d,0xf2df1101813f2df1,0x4f2df18ee2df1115,0x3311181352df1884,0x3313310101b4df10,0x28c209b331010910,0x3e10220109b9b0,0x101010102e17011,0x1010f2df01102e1,0x64df00311101012e,0x9b0330100095df1,0xdf009b9b00208c20,0x1e100202000670,0x100f2df01e1701,0x10019e01001001,0x95df1012e0110011,0xf1040022d2001e11,0x1008e10220109f4d,0x11e0100117100101,0x52df011010101011,0xf6e0100011101116,0x1020200d25dfdb4d,0x1001002e10101e,0x52dfae0170001001,0x11910b33e0100106,0x10b464421f40b633,0xf0b331010910b331,0x5f2df1e15b0b2e4d,0xf2df170110b0b2e1,0x1110b13b11140b4b,0xa2e01110b1110b10,0xe44df1b1e0295df,0x2b2b3e0202000bc0,0xdf000c35df0002b0,0xde2df8cfbf2df4f2,0x2c1dfce078f11fe0,0x3303df1089998310,0x89994b42b82ba4b8,0x3df282703dfe42df,0x1113138081c4df60,0x9991191303df1414,0xaf19819919403df1,0xaa4a03dfa414418f,0x503df18a4b03dfa8,0x3df3b1852df3b13b,0xf803df88d41df190,0x9997a080a788191d,0xdf080113df052df8,0x5d5df808f95dfe03,0xdf3ea9f03df80838,0x8aa513dfa8aaa413,0x3bd03dfc03df8998,0x3df3b8952df3bc5f,0xf03df88e41df3b31,0x88291df213df83e9,0x3b9faf88999013df,0x3423df93b9f23df3,0x2b22b2bc33df24b7,0xe27c3b2224b4bcd7,0x450df3b001233df1,0xf123df7227100d3b,0x2df3b733df3b223d,0x23df713df613dfa2,0x3df913df22923df7,0x84f443df633df0b1,0xf1e27722770601df,0xf33df202cd2e33d,0x1e2333df233df2cd,0x3bb33df3b00b9f3b,0xbcbcbab20200058f,0x206f23b227272e2a,0x23df12433df1e02e,0x813dfb22df833df3,0x2d23df2b23df0022,0x4e2f13df2d13df2,0xb3e2cd22043df222,0x2433df1e0b52df23,0x9f201e204e2533df,0x523dfe12df033dfc,0x22b9fcd72d33df27,0x70b0f933df0333df,0xf22a23df823df722,0xfa33df0c13dfa13d,0xf220a7f501df543d,0x243df202cd2143d,0x33df622df20202cd,0x272e2623dff12df1,0x33df21e01e2b52df,0xdf23e07e2d50df25,0x13df2e2e23df2c23,0xdf3e207e2023df2e,0x5e201e2cd222343,0xd2001e1395df1012,0x1e1550df1040022,0x1e10104e10220101,0x1101111e01710010,0x3e101e101]) (by decide +kernel)
def n38_d7_1 := decStates n38_I wBank 10 192 [0x7c35054be0382a5e,0x4be0182a5f050152,0x2a5d004152e8100a,0x407074bc8a8fc050,0x2f024001781d1f,0x60015807000bc0c8,0x11000be728005e01,0x61a8005f164002f8,0x5f00c002f8280017,0x2e8020017408000,0x17974000bc0280,0x6000bc2c8005e044,0xa0005e0d4002f01,0x600c002f00800178,0x2e0f80017008000b,0x50fc05000b800800,0x505d2f0282e97d6,0x48be039645e1747c,0x12a5f004b22e8225,0x78201f0101017c03,0x7e03cac5e020202,0x280917c35048be0e,0x408048be018245f0,0x3c028245d004122e,0x23e024122f034091,0x397c191faee3f44,0x301cbe0a00e5f0d4,0x80e5d020072f80,0x6044072f00a03974,0x2f042039785901cb,0x39783501cbc0d00e,0x1cbc0a00e5e10c0,0x180e5e024072f016,0x304072e010039780,0x700a039700101cb8,0xbe588f96b1fa243,0x2c3e050962f0284b,0x403208be009ca5d2,0x3a2f0743e0203a2f,0x62c8225b0987e040,0x5f10c112f86a0897,0x12f8120897c14044,0x897c03044be1602,0x4044b60a02257020,0x3087eb60fcde1f82,0x5c7e018b24f2887e,0x4181f8563f0a87f2,0x182d8303b020182f,0x31fa283f0f87e040,0x387e198fc701f98,0x7c211f8f23f45c7e,0x1a2f86a0d17d161,0x100d17c03068be0a,0x63f13c7e0406a4f0,0x1c97c391f8263f06,0x8fd7b1faf43f00c,0x2da3f9607e378fca,0x62197d6e1f9663f,0x20a17c521f85a3f0,0x3f9647e018285f02,0x40fc171f83e3f5bc,0x163f0f47e020fc2,0x7c08024be018125f,0x32f8fa0197c2c1,0x6e500fca000cbe04,0x6168ec08050ae290,0x5d2d4112e8060a16,0x12e80a0897401044,0xd17401068ba008b,0x110cba0086a5d014,0xa0025d014432e80,0x500c012e81200974,0x2e80a0a17408004b,0x297403014ba02812,0x2387c118105d0200,0x24112f17e3e3907c,0x47c898f8090acbc0,0x48265e04c7c0d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_1 : LevelN true n38_T 7 n38_d7_1 := n38_g7 (decHints n38_P 12344 [0x3339b111219b1313,0xf111064df1112111,0x92e315e30111274d,0xf461e1333c63df33,0x46953df46446853d,0x1df5b753df5b5e14,0xb1018872270b0bfe,0xb10b1af4df0b0,0xb80b800b0b05220b,0xe0b5b930b390b933,0xb1b40b670f0b1b60,0x63df0bbb10b0b5b5,0xb0b0beb0b0b10b11,0x121117121110e0b5,0x3b4df2b4df19a4df,0xd22df1e101405df1,0xf12c92c1313132c1,0x14663df46464363d,0xf111263df5b15b11,0xf53df0b391df063d,0x1117101110b0d1df,0xfbb101bb1ba4df10,0x8b1318b8b2e17b4d,0x464bb4463df13139,0xb0b10b1e1263df46,0xcbcb11bb5bf53df5,0xb222cbcbabcb7227,0xdfcb0da4dfca4dfc,0xb100cbcb425dfb05,0x9b4dfcb12122cb1c,0xdfc22df0ecb8b4df,0xa53df3b7fcbcb753,0xdf7d563df9cb9393,0x70f863df1b67d763,0xf52df063df1b47d6,0x3df1f53df1b53df1,0xb5b713df813df61,0xba4aa45beb0e0b5b,0xaa4fa4dfa242aa41,0x75dfa0470fa2b42b,0xe22dfa4a4a40aa40,0x4a70f4aa4a853df4,0x363df4a43f4aa4aa,0x463df470f41b45b4,0x563df5b444de2df4,0xf70f1b70f0f1df5b,0xa41ba4aa41b54f70,0x5dfa040b4dfa242a,0x7a2b42ba740aa4a7,0x53df4f22dfa4a4a4,0x4a4ac7f4aa4aa4a9,0xbb4062df4663df4a,0x63df0b70f41b40b4,0x1b70f1b70f0b39f7,0xb15e3444202df70f,0x1113334b12b12b14,0x11ac1118a4df1112,0x337b33f63dfce301,0x6046073df061e13,0x132e05e10110467b,0x113339b111219b13,0x4df111064df11121,0x3df3e316e3011137,0x61e1333b73df3317,0x673df46446573df4,0x3df11162df2e1446,0xf373df273df11147,0xb14e313331f1df95,0x1113334b12b12b14,0x111d05df11191112,0xf33173df7e314e30,0x73df461e1333c73d,0xe1446a73df464469,0x111873df11262df2,0x93bb691df773dfbb,0x99244df919699963,0x33999644df993331,0x323339336b3332b3,0x37d3df333383df33,0xa6983dfa61641033,0x83df1aa6a83dfa6a,0x5ee2df1783df1516,0x4df992f1df5883df,0x554df99194999455,0x999654df991111e9,0x19916b42b12b46b1,0xdf283df212d83df3,0x18d3dfe83df01383,0xfa414410483dfa1f,0xa4393dfa4aa4293d,0x2df1d83dfb83df1a,0x3dff83df1462df36,0xc83dffe2dfdbf119,0x63f1df791df093df,0x19b9b96228c2929b,0xdf9001199464df91,0xe32b2b1e30099474,0x333ac3df3336b6b1,0x3339d3df333173df,0xdf993dfa26216210,0xa93df26a2aa62b93,0xdf511693df2112a6,0x93df001593df1562,0xf1df201f0893df24,0x9199196999636b34,0xc93dfa61641be31e,0x30f2df1793df1aa6,0x9917600060d5df39,0xe32b2b1e33e03331,0x333bc3df3336b6b1,0x3303332333f63df,0x60060060061601,0xd257122e01010101,0x1391931311147422,0x4df03e1cb4df1513,0x13911313712105bb,0xb016c11124e19113,0xf452b6b16b2b12b6,0x12a3df1511145a3d,0x17072e0100111210,0x6e19199d4df10b11,0x31391131301011e0,0xb6b01011104e1011,0xe11e02b6b16b2b12,0x12e2df0113a3df21,0x720200221101010,0x9303000bb0b3b0b7,0x4e4df00b00830390,0x93030b50b50222e0,0x2493df0800030390,0xb06b2b02b6b1e020,0x3df00a3df11e02b6,0x2220006e1df014a,0x3e12c3b17275e20,0x32df2c683df1e21e,0x323212693df212c0,0xdf221e0929323222,0x1022b6b2b6b228a3,0x202002110025212,0x8b1ac78b0bc08b70,0x54df18b8b825df3b,0x525dfe05df8b0112,0xf3b8b98b97b08b8b,0xa4dfbb8b98b9d15d,0x32df8b783df70076,0x10793df593df18b1,0x93d93df301bf8b00,0xa3df98b9316f398b,0x6b2b6bac7a3dfac6,0x112525000101002b,0xfcbad4dfcb7274e2,0x4df2cb1e02cb154d,0x32dfcb883df1e27a,0xe0222893df2cbcb2,0x2229293232223231,0x22b6b26b2b22b6b0,0xdf12e93df21662df,0x201e202a13df2913,0x4dfaaa255dfaaa1e,0xa009b9ba2b9baa35,0xa983dfa00aa175df,0xf993df1ea332dfaa,0xb6b3e2b2a222b93d,0x3df25000bfaaa006,0xdf01e2b862df528a,0xb20200e6b094f6a3,0xdfaaa2222b24f1e2,0x9baa454dfaaa355,0xa6e2b00aab75dfa0,0xaaaa83dfa5a4df2b,0x3dfa93df1ea432df,0x1dfaaa002a222c9,0xdf225a3df5e2b00d,0xe2b0b8f7a3df0762,0x6b302df2e2b20201,0xe972e0750df0900e,0xb2b006b0093e0901,0x3df0006b6b002b02,0x202030553df000cc,0xf276e0ba3df09fe0,0xdf591b80df721e3d,0x3df0b3df131952c3,0x3df0111b83df155b,0x26b10e0f5b95df1b,0x80df6b72b3e3df2b,0xe3df2217212b16bb,0x5e3df202b80df24,0xf962df52212b80df,0xf1ad3df2b3df013a,0x52124b3df200e31d,0x13b3df01962df,0x4c3df00172e0202,0xb3df10190904b5df,0x2b06b13e01e10b8,0x10012b16b06b02b,0xdf20001970df019e,0x3e2df00021ed3,0xe0109b3df0001001,0x554df99554dfae94,0x995b5df99464df99,0xa2ba6ba2ba6b2ea9,0xaa7e3df2ea6e3dfa,0xdf5b3df0b3df999a,0xf62dfa62df69f6c3,0xffd3df7c3df8b3df,0xf1c3df1f2df18f08,0xdf269f26c3df2c3d,0xf8c3df03c3df3022,0xdfd71dfc71dfcd3d,0xcf9c3df5c3df0842,0xdf0b7020205f1df7,0x3df000c83df0b5c3,0x93df0309090fc0fc,0xdb5df0dc3df0004,0xb02b02b26b02022e,0x202020222b26b06,0xe3df02d3df000200,0x8e1df07e1df00,0xc74e20002e25e022,0xdf2d83df2c6c3df2,0x785df2aa3df22693,0x6b2e2de3df5e23e0,0xf2201e22b26b22b2,0xe23e023af3e24b3d,0x907722022202204,0x9750df797003e5df,0x9654df9995b5df99,0x72e01e9090474df9,0xf000a08e3df00070,0x3df2b06b70a0ae3d,0x3df2b06ba6b72bbe,0xf5d3df0c62df001b,0xf0b2f2df098fdd3d,0xdfcd3df6d3dfab3d,0xdf0df2df0ba1f6d0,0x3df0b0a91df00dc3,0x7999203fd0df20fc,0xc3df8bac702e3df0,0x3dff83df8bfd3df7,0x70df793df593df19,0xd5dfdd3df5d3df06,0xbba3df091f8b0af7,0xf98bcd3dfbd3df98,0xf000707da3dfea3d,0xce3df000ac09e3d,0xf2b06b72b06b70ac,0x3df0d62df1e03b3d,0xd3df6e015f73f09b,0x2072f46f200d3df1,0xb72e215f970df73f,0xdf2093dfcb9c3dfc,0xdf2fa3df23e02893,0xb22b26b220be2b85,0x2df2e22b26b26b22,0xb3df2cb3df21e0e6,0x2c13df2b13df2e2d,0x8c3e90e6b205e202,0x6b1e2b0993e5df90,0x221e3df2ba2e2b2e,0x6bf2e3df0172df,0xf293dfa6e3dfa202,0x3df2b9bb93df993d,0xf5df8e3df09b9b9a,0xe3df24e3df0d0fa5,0x1e2b472df272df2d,0x200e6b0cbf9e3df0,0xe3dfa2b89f1e2b20,0x93dfa93df393dfa7,0xfa8f5dfae3df09bc,0xe3dfca3df2e2b0a0,0x7fce3df0372df225,0xdf2e2b20201e2b01,0x336b304e30e6b402,0x4b062b02b2b004b6,0x3311b12df000114b,0x30330de31e020003,0x6006006006160133,0x101572df0100100,0x1e12212c3b13e24e,0x3b2c4f3df1e21e03,0x12225f3df211e22c,0x2fb212104e21e022,0x3b2c2e2020021100,0x25f3df4e24f3df2c,0xf3df22004fe23e03,0x4e23e02672df3e27,0xe972272202220220,0x999d5df9039226b2,0x2a29f3df2227270,0x226f3df2a0af3df2,0xe51df8f3df0672df,0x9b6fc5df30320200,0x119b9b06208c200,0x2020001100564df,0x616013330330ce30,0x1010100600600600,0x2d200980df13e010,0x108d4df101114002,0x113131102204e10,0x11e0171601011101,0xa000111010101011,0xdf000455df000c3f,0x2b2b3e0202000f44,0xea000394df0002b0,0x78b8b08fe0aee01,0xf84df008b107b170,0xcf3df3b8b31e1bb0,0xf3b198b91bb8b8b,0x45c49cbb9cff3df0,0xe0b10b1bbef3df5c,0xe211bb5bdf3df5b0,0x4dfcbdd4dfcb7274,0xf1e232cb1e01e2d4,0x1e2cb532dfcb004d,0x206e2204df2cb1e0,0x72df22a22504df22,0xdf22404df2304df7,0x201e202e13df2d13,0x9039226b3e972927,0xdf222727099750df,0x2a0c04df202a2b04,0x4df0872df22604df,0xfcb73e2020038fa0,0xe03e2104dfcb904d,0x3e20be232204df23,0x72df4e2a222d04df,0x804df2704df21e09,0x22023df2f13df2e2,0x9b611f303205e20,0xf0119b9b06208c20,0x2020001100664d,0x6160133303330ce3,0x1010100600600600,0x3383df3e34e01101,0x2b524df1b4b6336b,0x4b4b1a0df62b1b2b,0x333117c52024df11,0xdf5015df124df05,0x924df3e30f14df2d,0x3a24df33383df8e3,0x624df1b1b6164133,0x61b1b1a0df6824df,0x11b1a0df6724df1b,0x1224df1511024df1,0x424df324df53f2df,0x227886f1dfb91df5,0x83cf4df883030b87,0x83b8088052280083,0x1b68858838398838,0xf8bb1885586861b8,0x888588588181a34d,0x24df12111712111,0x5df1e24dfd24df1,0x3df111844df11015,0xdf94f3df13131368,0xdf46464c34df1544,0x1b34df5151114f34,0x4df8c91df934df11,0x1171011181d1df83,0xbb101bb1224df101,0x1bb783df2e1034df,0xb4d34df131393b13,0x181e1b34df46464b,0xabab11bb5834df58,0xb222ababcbcb7227,0x15df0424df324dfa,0xb32322ab3ab30ab1,0x4dfcb134df234dfa,0x4df883dfabcbab34,0x4df9393ab3ab74,0x44dfe60dfe34df9,0x61b144df1b6e60df,0x2df934df1b6e60df,0xf1834df1434df1a7,0x85223df323df123d,0xb6aa41b1b6558885,0xf1b1b26385df20e1,0x2b1b1b6824df624d,0x275df1b061b1b2b6,0x1b6944dfa401b1b6,0x1b6983dfa6a1b6a4,0xa1b6b44dfa61ba6a,0xf41b41b454c34df4,0xdf56664f2df4d34d,0xdcf1e1b7f1df5e34,0x21b1b6aa41b1b61b,0x75df806724df1b26,0xb2b62b1b76081b6d,0xb6a41b6a44dfa471,0xc44df86a83dfa6a1,0xf4f34df4a6a681b6,0x81b41b484bb8b72d,0x2df2e1b809f044df,0x14df13313e366650,0xbb5df33924df2e3c,0x446944df465e1333,0xf11333446a44df46,0x92e15f2df5e1844d,0xa5f344df3b111911,0x333933733303333b,0x322f333a24df3330,0x44dfa61641933033,0x968a6c44dfa6aa6b,0xb1c72df1544df186,0xdf8303df8199181b,0x999444df88b5f744,0x1333933e14dfde38,0x770df6e44df06160,0x72df10107b67b060,0xb132e1312e017b1d,0x1123e14b12b12b14,0x13111ac131d14df1,0xf44df004e19119ce,0x5e10110407b00040,0x4b131e19111312e0,0x12131e14b12b12b1,0x10111315df111311,0xf444e191196e195e,0x1444454df2e4354d,0x11254df11182df2e,0x22bb5cf154dfbb1,0x303bb83b87072020,0xdf08008000303908,0x35b85b80222e05e4,0xf08221e030390830,0x9b8c029b1e0493d,0x4df0a54df11e029b,0x54df0222000101c5,0x22e17211221e1209,0x121210101214df21,0x21313693df21122e,0xb41e201019213132,0x1102121110229b29,0x711bc01e12020021,0x3df111925df111ac,0x31301415df18b187,0xdfbb1313f15df3b1,0x3df1102e17101814,0x301774df1793df59,0x3df13139a74df131,0xb4e54df4d54df9cf,0x25250101e1029b29,0xbfd4dfab7274e211,0xf2ab1e02cb773dfa,0xab964dfab1e2a14d,0x893df2cb222753df,0x29293232223231e0,0x229b29b8c229b022,0xdf2723df12121f6f,0xe201e2954df02823,0xdf41b6755df41b61,0x66b6ba8c6baa973,0x41b6001b6375df1b,0xa2853df41b6484df,0xbb93df993dfaa222,0x4dfa068c8c1e29b9,0xc228c5224001b678,0x200e9b04d54df08,0x1e27c1df8c8c28c2,0x3df41b6855df41b6,0xb6e75df8066baaa7,0x2b22b2b8c28c6001,0xf41b6514df8c1b8c,0x2a2953df41b6584d,0x6c93dfa93dfaa22,0xe28c6001b6b84df8,0xdf0382df2248c8c1,0x220208c228c04e54,0xe10e9b602df228c2,0x11b80df7e1311134,0x18c1219b1e1c95df,0x2084df223e19b19b,0xc2e1240184df2024,0x2110111874df1117,0xf11134e1202006e1,0x11105e131317b5d,0x18c1219b2e11a5df,0xf24e19e03e19b19b,0x114e2df01e1c74d,0xae31e01e101102e1,0x5df33ac3df331331,0x19b1219b2e13338b,0x4df46446284df461,0x882df2e133344638,0x1911123e1d74df11,0x764df0111b74df11,0x38f1df1a1df864df,0xcb5df3393313318e,0x6119b1219b2e1333,0x584df46446484df4,0x11911128e1333446,0xf5b964df5b011191,0x764df87020209f1d,0xf0d64df030273df8,0x493df0003030340d,0xe0eb5df0a64df000,0x9b08c0229b02022,0x20002020201e29b,0x10e74df0074df01,0x2e25e0220009e1df,0x3329e32200b64df0,0x1221333033f04df2,0x1203e29b2229b4e2,0x19e2df2112211212,0x22022202e2333010,0x2693df21e1721221,0x1001314df2114df2,0x22490df4e2122100,0x1211203e29b2229b,0x11100100127c2221,0x1e322022202201e2,0x33311f71e34e5df0,0xf33b73df3338b5df,0x6160103305e39d3d,0x4df06011f6684df0,0x84df209b6011f698,0x101209b11f9b68ca,0x1011574df11582df,0xdf811b74df674df1,0x8029f00a64df0003,0x4e320986f20d64df,0x9b5df333a71e36d0,0xdf333933c73df333,0x616010330333bd5,0x6b84df060a6784df,0xb101209b6209b60a,0x811991101774df15,0x20d64df81e0403df,0x71f74df013332099,0xdf11d74df11670df,0x1ac793df593df473,0x10e2f1cd5df574df,0x4df31b74df974df3,0x4df001701614df71,0xc84df000670df088,0x9b7209b70670df0,0x11011682df010012,0xf20e64dff64df6e0,0xab72e21112050fe3,0x3df2373dfab864df,0x4df2914df23e0289,0x28c2229b220be2b1,0x1e0782df4e29b29b,0x3df21222264df212,0xb64df022a23df292,0x332b3e39b33205e2,0x2e9b16213334e5df,0x2df1212ebf68c262,0x1b202001f74df1a8,0x93df573df1b284df,0xb014df8c6bb93df9,0x1b6f5df684df06b6,0xb82df22084df041f,0x45f884df08c228c,0xf8c8c28c20200e9b,0x73df1b384df1b257,0xdf06bc93dfa93df6,0x8c042f1baf5df984,0x184df414df8c28c2,0x1dfc84df0c82df22,0xc2220208c228c016,0xbae30e9b702df228,0x4df2216213339336,0x7b67b262130df2e8,0x20017b1d82df1212,0x4b030991e0330020,0x4b4b002b02b2b00,0x31e010222df0001,0x93e01e91e030002,0xe37e0e82df09fe09,0x621333ed5df336ba,0x62390df2194df221,0x1212390df6294df2,0x2001094df1f82df,0x9212122e12121112,0x212122e121210101,0x201015f3df213132,0x2111021211104e,0x2221222e12121202,0x221001001925f3df,0x222112112000fe21,0x21110010012092df,0xbae322022202201e,0x21621333fd5df336,0xf262590df2794df2,0xdf1212590df6894d,0x6202001694df1092,0x6955df00631f1b0,0x600262006073df0,0xf3df0002b62b2b00,0x600600646460000,0xe0666ce060a00060,0xe3df102e17101117,0x3df11198b101bb1e,0x313c94df3b11bbd9,0xdf46464bb4b94df1,0x5994df58181e1a94,0xe4dfab7274e211bb,0xcb1e01e2e63dfab1,0xdfabf94dfab1e292,0xb3232221e01e2a53,0x1b2220222204df2c,0xf12121192df22622,0x1e202c23df2b23d,0x2133311f336bce32,0x2960df21a4df2216,0x212960df62a4df26,0x20010a4df1292df1,0xdfabe94dfab73e20,0x2204df23e03e2d63,0x2223a4df3e20be29,0x1e0392df4e2960df,0x3df21222d94df212,0x205e2022e23df2d2,0x199931993064df31,0xdf11e32df1911414,0x34f19911e9199064,0xba2b2bea4dfa4b49,0x529a4df314b4ba42,0xdfaa4df05111317c,0x4410d73df2bf5715,0xa4aaa44fa4dfa441,0x19a4df11aa40b4df,0xf56f2df1ba4df151,0x1df19f5da4dfca4d,0xe0ce1011001fe1af,0x11103e1d50df1e19,0x2e03e1fb4df24e10,0x1a95df0510b80b8,0x2d02027700023e01,0x9f05101221e02400,0xe4df05005000101e,0x101eb4df0bb11e06,0x132002221e052200,0x2110b80df2121e13,0x21211104e2171221,0x104e1210101843df,0xe14b3df2be120201,0x7122121106f3df23,0x422535df22212211,0x1b43df21211103e2,0x10121a3f21e1010,0x1371012020202011,0xc102e19113139113,0x1a166d1010102e16,0x11127274435df45b,0x1991e101615df1fb,0xe1011101f43df81e,0xf4e12525503df6c3,0x55df105e1bb12b3d,0xb4235df1550df17f,0x101124472dbb274b,0x103e13b2dfaa2df,0x2555003e103e1010,0x3e1bb3b3df4e125,0xbb4335df1ac17bc1,0x1bb13b101127274,0x102e10c4df01001,0x2cbabcbab1125250,0x604df26c12121002,0x222d22201e2772e2,0xdf1e006f2d9f2224,0xd9f1e2453df2353,0x33df2233df121210,0x7f3dfee1201e2023,0xf201e2ae1d95df11,0xfc43df2e1240635d,0x3f2e1625df11d43d,0x120201110c4df11a,0x21221221222e1212,0xbe21722210010012,0xdf2a43df22a3f220,0x1e2111001001e43,0xe1311132e11e2022,0x14b1e17b116b3df8,0x5df221e12b14b12b,0x23e12407b2024273,0x110111ac1117c111,0x3032e0202005e12,0xae05b55b59090300,0xb04b04b02b02b04b,0x11e0100d0001ee02,0xfe37e0992df6e020,0x330a5df337b3df05,0x1e12b14b12b14b13,0x35df26242835df22,0x7c11121113332469,0x12110111915df111,0x1311132e1202005e,0xb12b14b1e19119ae,0x42a35df221e12b14,0x133e1240b35df202,0x111a15df1117c13,0x1fe1202005e1211,0xd35df00be19b3df,0xdf743df8e1070704,0x2e103b0bb03e1643,0x1108e1313191113,0xe12b14b12b14b1e1,0x117b01e124e19e01,0x11101104e1011101,0xdf7e316e315e31e0,0x4b13334a5df33bb3,0xdf461e12b14b12b1,0x446f35df46446e35,0x10e2df1112111333,0x1a92df2e10111911,0x2c4df0b1113c4df1,0x1911132e10b4a1df,0xb1e191196e194e13,0xf441e12b14b12b14,0x44145df48444045d,0x111dd2df11123e18,0xf11b92df2e101313,0x1df4c4df81115c4d,0xdfce1311132e186a,0x14b1e1ba5df11cb3,0x112b14b14b12b12b,0x242245df22117121,0x7b24e1240345df20,0x111550df1117c1e1,0xe92dffcf1e121e10,0x20200111ac4df111,0x4df434dfcbabcbab,0x22b53df632df7c,0x704df2304df12121,0x45df22205e2772e2,0x6f2c92df5e24224,0xdf2e2cd2433df1e0,0x12221e0f92df2c92,0x202533df2433df12,0x264df2e17121201e,0x4df1db3dfe93df12,0x210411df1ca5df8c,0xdf221d50df7545df,0x45df202d50df2645,0x1bc4df212d50df07,0x19c4df1e92dffcf,0x6c4df334df2e2020,0x3e03e2653df542df,0x4df21222d94df212,0x8e271e2804df240,0xd50df222845df3e2,0x33df21e0f92df4e2,0x19e3205e2022cd25,0xdf33eb3df2e317e3,0xb12b14b2e1333ea5,0x46446945df462b14,0xdf2e1333446a45df,0x1123e1725df114b2,0xb01119111c42df1,0xf1e00baa1dfcc4df,0x30c53df3b3b534d,0xb04bee0909030003,0x2de00dae02b04b02,0x5fe35e020100010,0x1333fa5df33fb3df,0xf222b14b12b14b2e,0x46c45df26242b45d,0x1211105e12113332,0x111b15df1117c11,0xbb3b3bbb72272020,0x54df9bb33b93b3bb,0x3dff93df22364df8,0x24b7272701e7b00c,0x2e45df222b24b72b,0x1e27b07b202030df,0xb007b7b003b1e2bb,0xbac7b007c3b1e21b,0xf6e327b07b200017,0xe36b2c3df6e3963d,0x3333b5df332c3df5,0xf45df2b1b4b61641,0x2b1b4be90df4b62b,0x1be90df6055df1b6,0x1be90df6155df1b6,0x4df1951192d4df11,0xf13a2df517d4df3d,0xf053337f2df14d4d,0xfa71df5c15df5d4d,0xf1df56d4df50942d,0x91191244df14141b,0x1e93129244df3199,0x7f19919919464df1,0xa4b42ba4b414419f,0xdfa4aa4255dfa42b,0xbcb4df1999aa4355,0x25df3b15b2df3b13,0x23b32d4df3b88f18,0x3bd15df3b03b3111,0xfad4df3b03be71df,0x91191171013bba1d,0x10564df199319931,0x4b7170107b199199,0x455df002b04b72b0,0x10011e0a07b000a0,0xd4dfbb0017b013b0,0x7b30222df3b20201,0x13138e11e03111ac,0x4b5e1911997e1311,0x42b14b14b12b12b1,0x44655df2e4555df4,0x11199e1311131114,0x5ed4df50111e15df,0x2e317e319e3cf1df,0x13339b5df33ac3df,0xf462b14b12b14b2e,0x46855df46446755d,0xdf116b2df2e13334,0xdf111911123e1925,0xdffd4df3b0111f15,0x3bc3df05fe33bca1,0xb12b14b2e13337b3,0x6046955df062b14,0x105e10113330467b,0xac111b12df111211,0x930e0b83b82e0111,0x270e0b5b930b390b,0x1b40b621f0b1b627,0xf0b3b1880b0b5b5b,0xb91010b10b1a25d,0xb00b22500910b19,0xe0b5b0b0beb0b00b,0x3132c2e1844df110,0x5df172112c92c131,0x15b2e143b46464a5,0x3132c11121e13b5b,0x1012c192c1313221,0x4e10b3b3b0b3b3b1,0x198b13131318b8b,0x1464643b4b55df17,0x8b1010b10b1e13b1,0x98b131301118b111,0x12df5b3b5b001313,0xdf1ecb344dfcb116,0xf94df3e4fcbcb964,0xc55df27279cb9393,0x55df1b67dd55df7d,0x3bcbab1b47d621fe,0xdf3b13b17c4df13b,0xb22ed4df733df833,0x910e4df10e8fcb0c,0xb5b0b5b9cb912122,0x5b55b51e25beb0e0,0x2b64df2954df23e0,0x208e23e0ae2001fe,0x17101222812df202,0xc64df195319532e,0x1fb5df5b1ec3df51,0x2b04b717010811df,0xb240df4b72b065df,0x40df0165df002b04,0x240df0265df0002,0xc57bae1df1102011,0x13b01501100117,0xd5450df3b00111,0x30da1df09e4df002,0x3ab5df3337333033,0xdf3e302e3a63df33,0xc3df1e302e36bfc3,0x60103332c5df333f,0xb62b365df2b04b61,0x6465df062b04bfc4,0x110fc6565df060fc,0xdf0b11205dfbe4df,0x301ce4df15101c42,0xdf002090b90b0033,0x71e0770ea1df0de4,0x9f32df899444df87,0x3099983d64df389,0x1e900090d64df81e,0xb7070700d4f89800,0xba4b72b665df2b04,0xa0765df002b04,0xffe4df180a0865df,0xe42df81fd1df305d,0x261df0f4df05005,0x4df0020383800999,0x5b570070fa1df01f,0x64df5953595355b5,0xc5df5b00d3df500e,0x2b04b707070e7f5c,0x4be9f4b72b965df,0xe9f0a65df002b,0x7bbb150e9f0c65df,0xdf05000107bb25df,0xbbbb00acf50002f4,0x50dfbb000da2f500,0x1df03f4df0020155,0xdff64df8b18b100b,0xb075b55b5bbbb1d3,0x9fb65df0acbb7bcb,0x7bbb7b10707bbbbe,0xb3b0c25df03b0001,0x1bb03b3b1e0bb0b,0x54f4df3b0bbbb200,0xe32ce3bbbb0a2f3b,0xe212213330336b27,0x1e22b24b22b24b4,0xd2df211221121212,0x202201e23330101c,0x21222e1212122022,0x19292312232312,0x22b24b4e21221001,0x211211201e22b24b,0x11101017c2112211,0xce322022202201e2,0x2213330336b27e32,0x22b24b22b24b4e21,0x11ca2df21221201e,0x2e23330101921122,0x4df634df3e202220,0x3234e2d53df49f2e,0x4b8e23e092923222,0x22b24b24b22b22b2,0xe2122da2df4e201e,0x201e23e0cd2cd211,0x2e1212112022202e,0x2312232312921222,0x4e21221001001929,0xe22b24b22b24b22a,0x2312231211211201,0x2201e211101017c,0x2293e21e93e20222,0xe23e092923222323,0x24b24b22b22b24b8,0x12ea2df3e201e22b,0x1e21e07e2df21222,0xe32de32022232e20,0xe212213330336b27,0xb22b24b2e2385df1,0x1211211201e22b24,0x233301017c211221,0x2ce322022202201e,0x12213330336b27e3,0xb24b22b22b24b4e2,0xdf21221201e22b24,0x18e2df2112211fa2,0x22202e202333010,0x39300ac08b010122,0x13b1010026265e09,0xbb2e020201100010,0x202dd3b0202ef4df,0xf3ba34dfbb700711,0x3dfbb832df3ba25d,0xdf00074dfa54df16,0x3b93b3bb2d3df0a3,0x77007701e7b09bb3,0x70270df0d65df1e0,0x7b002b04b72b04b,0xf3b1e0eb4dfbb07b,0xfbb001e7b2e08b2d,0xb07b00100d3b20e9,0x1212017bac7b0007,0xf21122c74df23e12,0x223231ed3df23a3d,0x1221001001929231,0x480df222485df2e2,0xb24b22b22b24b222,0xb4df211201e22b24,0xb2df20b2df21122f,0x7c21122d50df2119,0x222021110010012,0x4df1e02202220222,0x3031e02c3b2c54,0xe0c4f01019093030,0xfb01012021e06062,0x2000113b12c1000,0x990202105df82e02,0xdf3b3bb34df11202,0x8b10694df0100263,0xe02c12c1008f3df0,0xb00010c4df01202a,0x1100044f010103,0xb00202022f4df3b0,0x27b7b002d1df0007,0xae3112020d3b020,0x16213e3906e30333,0x24b6206026202022,0x10101212b24b62b,0x2200011b15df011,0x1213332200220022,0x1001001001202e10,0x2102100303190903,0x290df1e020020202,0x212b24b02b24b02,0x110110111b2df01,0x22002202200011ac,0x3b63df6e31112200,0x35d5df3333d3df2e,0x616412e395d5df6e,0x61bd90df6e65df1b,0xf6285df775df1b1b,0xb62b1b4b61b8d90d,0x5df3b13b13b12b84,0x1191c118f2df8102,0x1df125df605df898,0x5df8e4df8a9f81b,0x3328a71dfb71df27,0xdf3b3b734df70073,0xf00174dfb54dfe53,0xf805df04d3df1a3d,0xdf1e5df6d5df225d,0x3bbf3df0121dfe01,0x93b34d0df9905df3,0x50df0f65df000707,0x450df0875df0004,0x4b72b975df2b04b7,0xab4df2b04b450df,0x3b325df3b003b1e,0x3b13b2001009f2df,0x3e4df0cd933dfcd,0xdf20240df3b0bcf0,0x14152f0d3b201f31,0x74df11042df19114,0x199a4f11e9199192,0x1441993a4f319993,0x5dfa44aa4075dfa4,0x4b42ba4b4aaa44a7,0x16a2df1405df12ba,0xb31acbb310b11bb1,0xdf425dfb05df0b00,0xe4df0bef1df0b2b1,0x20b2bfb4f2c05dfa,0x644df9771e077111,0x474df999142df999,0x90b1f2e900991e0,0x71e93b1f39020030,0xf000a0175df00070,0x5df2b04b70a0b75d,0x4df2b04ba4b72bc7,0xfe05df07a2df00bb,0x10baf2df0c8f525d,0x17d0dfd15dff05df,0xf004e4df0ef2df0b,0x999203ab2030b099,0x7d3df5e3bb5df3e3,0x2e3922f6e322f333,0xdf6275df1b61641,0xdf6d75df1b61b0a,0x2b84b62b1b4b680a,0xbb118a2df1505df1,0xdf80811acbb11811,0xfee4df883b1df115,0x82d0df3d0df2215d,0xb5df333733303e32,0x3330333c63df333c,0x2e3bd5df1e39d3df,0x102e39bd5df3e30,0x6011f6375df0616,0x2b04b6011f6e75df,0x4b11f4b62bf75df,0x15df119a2df1012b,0xf15df515df110114,0x5e4df0103df811,0x3209cb209806b1df,0xdf8b3b8bbb700733,0x2f7b1018b00774,0xb933b398b93bb300,0x7079c7b9c475df98,0x4df8101010006060,0xf00903df83b18b5c,0xe105b05b08b00f4d,0x11131398b93bb31,0xe0cb9cfcb744df1e,0x30300075f0cb3,0xd0062022e0909303,0xf05f02b2df00a066,0xf01803dfcbcb4c4d,0x33df0633df108c4d,0x202021f4df82e0a,0x932322030300cb00,0x10874df2e1710190,0x15df11ad3df2a3df,0x107bf5bf110e5df6,0x17019bb319815df3,0x550df0575df00,0x4b70550df0085df,0x50df4b72b185df2b,0x10625df012b04b5,0x1bb0113b2dfaa2df,0xbd50df9c4df11001,0xf006e4df1e011acb,0xd56f20e9fbb0d5,0xb8ba74df8b3b1112,0x98b91c94df3b13b8,0x49c3b9c675df8b8b,0xed1df3b07075c45c,0x3df8b3b0e0b10b1,0xf4df712df5b3b5b9,0xe6f1e034e108b06,0x4df01cbabcbabc1f,0x22e0a04df08b100a,0x3b2e0ac00bc00020,0xac4df0100065f00,0xdfbb2e0b33df03b1,0x65f000202023f4,0x3b121220550df0bb,0xf3b3b994df1e00d0,0x8b104a4df01df3d,0x3b5e02022e0e04df,0xdf3b0b33df03b000,0xdf003b00020204f4,0x834df1e20d03b2d1,0x23e03e2f53df3b3b,0x20be292923222323,0x1e22b24b22b24b2,0x121205e2cd2cd21e,0x2f3df12594df2e17,0x2107b17b7b13f3df,0x2480df2585df2217,0x12bc4df127b07b20,0x17b7b19b2df0b2df,0x3b934df2e202007b,0xfe23e03e2063df3b,0x2123e0206f5e2000,0x21227b5e201e2122,0x4dfc54df70072022,0xdf0e3df4a3df00e7,0x3df4d1df035df494,0x685df0001e7b01f,0xb07b0007070270df,0x7b0007af0b25df07,0xdf05fe07b7b007b0,0xdfe0ef3df3b3ba94,0x4e07b7bce0c25df0,0xf113e3df03fe144f,0x113d114b45e15e5d,0xe123e10111f55df1,0x2402d202422d2206,0xe4a41b4a41b42020,0xd44e3df522084df2,0x46e5df5b02d5b222,0xf2d8d67f5222083f,0xf235df008d2d943d,0x5df200141df4575d,0x2d22467f522253,0x2020442004335df,0x1b4a41b42ecf02d2,0xa3df22184df2e4a4,0xe5df435df05e3df5,0x7f222722702cf47,0xf4085dfbb008df5f,0x2b22b2b2d2770068,0x5df2253df7153df7,0x4bb00f5f07f22263,0x2d22202077227700,0xf0a000440b02df22,0x400742df01b0ae5d,0x5df21e0ad02fe01e,0xb1e06e2df0002048,0xe0ce2df0002b02b2,0x4dfa400fe0d35dfd,0xa484df4aa4a4a494,0xf4aa4aa4a21f4aa4,0x5b4a55df4a1b4ad1,0xdf4b55df421f41b4,0x4aa242a555df4bf2,0x4aa04aa2b42ba21f,0x55df5b4440a181df,0x21f1b21fff1df5bc,0x4a44dfa41be5f21f,0xaa4a584df4aa4a4a,0xa1b4a4a4af0f4aa4,0x41b40b43b43b43b4,0x4aa242a655df43b,0x42ba740a281df4aa,0x8b1dfd55df0b7a2b,0xf21f1b21f1b21f0b,0x5b55b5444e02d,0x6d1df01b04f5df0a,0x5df8e0221e0221e0,0xf0be1df0685df0d6,0x8e0220022000ce1d,0x200022001e2230df,0xb3e2a21ea2000202,0x2df2e23e03e26b26,0xae2df2e2a35df24c,0xb22b24b8e21e01e2,0xa203e20222024b22,0x23e06b26b3e2a21e,0xbe2df2e2b35df6e,0xb2e20222000fe21e,0xdfc34df202222b22,0x3e2363df932dfa55,0x1b4e2de3df28a3df,0x9f3df2a2e2794df2,0x28d9e2535df23e0,0x4b22b24b2207e23e,0x22022202201e22b2,0xaa342dfaaab44dfa,0xe06daaa1e0784dfa,0xe028fe1faa0a0aa1,0xdf06d006d5b005b2,0x2ea045dfa0f4f475,0x65dfa1e0aa0a03df,0xc1df06d0020aa207,0x1ba2b0aa2b06da0b,0xa32dfb55dfd34dfa,0x884dfd54df463df,0xbcbc9e3df6a3df0,0x7f5df475df0bcbc0,0xdf1bb94df0bbfd7f,0xfaff3df1b80fa675,0xbc2c2df1e0335d,0x85f55f0d35df0bc,0xdfb65df1e0acac3e,0xbc02071ff3f20a65,0xdc1dfcc1dfbc0bc0,0xf2b0bcbc2b0bcbc0,0x55dfe34df85fad55,0xe09e2563dfb32dfc,0xf2a2e21a4df21b23,0x1e25c2df2e2b04d,0xe2645df2245df21e,0x2e2143df2e33df2,0x2b24b22ec1df0ae2,0xf2022b24b24b22b2,0x4e2663df3b3bf34d,0x3df2a2e2894df21b,0x3e2635df2e23e0af,0x7b06e208e23e028d,0xb22b2e23d1df01e2,0xf8aac44df8202222,0xa1e0b84df8aa442d,0x772e048f7ba80a0a,0xc2df00435df771e0,0x145df8027f0e7b03,0x1e07007b03df81ea,0x6d0020aa20865df8,0xb7aa0a1b8f02df00,0x3b3bbb4b72b02b04,0xdf00c84dfe54dfbb,0x701e7b0ce3df7a3,0xabb1b3ba3b1bbb70,0x12f7b07b03b1e0bb,0xf00bc6e077007700,0xf3b20c65dfbb012d,0x12f7b7bacac02062,0x44df2b04b72b04b7,0x763dfc32dfd55df0,0xa4df21b2e23e03e2,0xdf2e2c04df2a2e22,0xf2345df2e21e06c2,0x3df2f33df2e2745d,0x1e2112df9e202224,0xb22b22b24b220220,0x55df144df2b24b24,0xe03e2863dfd32dfe,0x4df2e23a4df21b23,0x7c2df8e2d04df250,0x2845df2445df21e0,0x5e2343df2043df2e,0xf202202112df7e20,0x2e171214b222ec1d,0x931df19916b9123,0x202a2985df221721,0x8c2df1212a0a85df,0x7227202001885df1,0x70399906b92232e9,0xb202a2d85df22272,0x9c2df22c85df2a07,0xe97007202007b7b0,0x399909900f85df2,0xa0295df000707,0xc2df00195df0a07b,0x5df00712e07b7b0b,0x101a980df776d5e,0x980df06e5df0017,0x70980df07e5df00,0x80dfcc2df5b00107,0x25f10e5dfbb01d,0x3df5b9196c695df1,0x2df5b010d95df005,0xc795df1001bb01cc,0xb1e0d03dfc03df16,0x1e10e0f6c0995df5,0x5dfa414410174047,0x88a49e5dfa8aa48e,0xa5df695df1991849,0x1fd2dfed2df0107,0x19f03df8083122f8,0xdc2df18a5df795df,0x8f1aa5dfbb1ec2df,0xdf8f03df8911e98d,0x96a5df889b1df9a5,0xf0017011701e1899,0xe10a07b000a0ae5d,0xdf1017b10d2df102,0x72e03199199106b5,0xfc7be5df07070,0xde5df000fc0ce5df,0xdf0c5df495df0fc0,0xf00895dfd42df3e1,0x71df3c5df02d2d,0xaf750df1c5df0333,0xab1df04c5df00098,0xdf7ee5df0707070,0x340df00f5df00034,0xf0340df03f5df000,0xdf0e1df5c5df595d,0x3d2df00995dff42,0xf09990171df9c5df,0x30e0df11f7c5d,0x7070bb1df0bc5df,0xaa776dfe5df0077,0xf5df000a01f5df1e,0x5df8007700770a02,0xe1df4d5df6c5df69,0x5b052df82e1df1,0xf80271df8c5df05b,0x999013df81e96a5d,0x5df4e038bd5df800,0x2e9000cb1df0ac,0x9d4f8]) (by decide +kernel)
def n38_d7_2 := decStates n38_I wBank 10 8 [0x83e024142f1803e,0x25e00c092f0163e0,0x92e012009700802,0x28]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_2 : LevelN true n38_T 7 n38_d7_2 := n38_g7 (decHints n38_P 371 [0x70a04f5df000707,0xa95df0a07b0007,0xf907b7b01e94d2df,0xe039993e0990340d,0xd80df3e0d95df0cf,0xe03b2c2c8a5df4e0,0x1e02d5df3d5df07f,0xdf000707c4f1e099,0xf5df000750df05f5,0x79f5df070750df08,0x2df00b95df0750df,0xf037f0af7d5df05d,0x6f8d5df2a5dfcf2d,0x3f00db5df0ff2dfc,0x90396f0fc1c5df09,0x1f06f5df00070799,0x7011f0af5df0001,0xc95df011f7bf5df,0xd5df1a5df06d2df0,0x5df5a5df01cffbfc,0xeb5df0203df04fdd,0x340df7c5df06cf00,0x70733309bc0df0,0xb000180df07f5df0,0x770077070707b07,0xf7b07b03b1e0bb0,0x3b8b8baa5dfbb006,0x5df8c5df4e0313df,0xcc5dfbb091f8b09c,0x2f7b7b0081f3b00,0xb98b22fbb60f7b7b,0xa0006d07fe098b33,0xf0a8f1e08d2df4e0,0xdf0213dfcbcb9a5d,0x43df2e0ca5df0ba5,0xfac5df6e0543df04,0x5df1e075f7e0bc5d,0xdf9090300011f0bd,0x6d006dad2df006e5,0xe5df0871df7f5df0,0xdf1e0aa0413dfaa8,0xd0fa00f5df1f5,0xda06d6d0fc1df06d,0x7e5df28f31fe1f06,0xf1f0e7b0bd2df00,0x7007513dfaa9e5df,0xfa03f5df2f5df1e0,0x7b312df006d000a0,0x7007aa048f7b]) (by decide +kernel)
def n38_d7 : List (List Nat) := (n38_d7_0 ++ (n38_d7_1 ++ n38_d7_2))
theorem n38_l7 : LevelN true n38_T 7 n38_d7 := (LevelN_append n38_l7_0 (LevelN_append n38_l7_1 n38_l7_2))
def n38_x7 := toC16 n38_d7
set_option maxHeartbeats 0 in
theorem n38_len7 : 392 = n38_d7.length := by decide +kernel
def n38_d8_0 := decStates n38_I wBank 10 30 [0x7e080fc0c1f0183f,0x61f8783f1407e068,0x787e010fc161f85,0x7c001f0003f0547e,0x63e01c7e090fcb21,0x2c8fc111f9ca3f01,0x78863f0d47e0d0fc,0x7e018fc091f8283,0x91f00a3d0047a04,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l8_0 : LevelN true n38_T 8 n38_d8_0 := levelStep_fast (nl := 392) (nx := n38_x7) (decHints n38_P 2218 [0x3334b3332b34b1e3,0x333dc1df3333d1df,0x9333e1df3337e1df,0xfd333fc33331f333,0xf33351f3336af333,0x17b3320f9af1e392,0x61b31f662f1b6164,0x1c0f11b31f681f1b,0xff3f7b7b171f152f,0x304f3fc331f37b5a,0xdf61f3b2f50f3d3f,0x1ffcc3f20f9aff12,0xfc86f31ffc31ffc3,0xfccaf31ffc31f31f,0xf56f2c0dfdd7b31f,0xaf7b7be3f36f7b7a,0xb1319191317ba2fa,0x17b7b14b42b12b44,0xf18e1df3d0df8af,0x7d0df2e1df2d0df9,0xf2e14141470df32f,0xf1d2fa0f14d0dfa6,0x17be3f1dd0df6d0d,0x70df4bd0dfad4144,0xb870df44afad4ad8,0xdf91f1ad0dfa1f17,0x7b32f7d0df7b1dc0,0xbbc0dfc6f7b7bd0f,0xfed9050f346f72f7,0xb87f04b030b0f982,0x4b4b230df02b04d2,0xf00f4d1df08afe0f,0x3f07b7b0cc1df040,0x14fc2f7007700df3,0xf2f66fd6f0e0df,0xf2f0df76f042f41f,0xf0df0007070a2f5a,0x1f0df000230df00,0xee0df0baf0230df,0xbc0df10f0e2f96f,0x37bfd0df033f07b0,0x34b3332b34b39b33,0x933ecf3335d1df33,0xbe37b3334f1df333,0x621333bf0df3374f,0xf262b90df223f221,0x177f1212b90df697,0x91bf13120200113f,0xb1df3faf191912df,0x4f14b22b12b24b13,0x1780dfa7f2880df8,0x17b090f15f1df07b,0x1df12201df2e1712,0xbf501df1101df00,0xf243f221721056f1,0x190df0c7f202190d,0xdfdf0dfa7f284f12,0x7f601df1ff0dfef0,0x7b7b322020091f1b,0x1df37b7b92a12df9,0x22b24d2b7b24b21b,0x6d1df7b7b24b4b7b,0xdf7b27c1df7b7b2,0x511df72277b7b070,0x4ff7f211dfd7f4bf,0x1e7b0411df53f22e,0xdf2a11df2227270,0x811df27b07b202a0,0xb27b007b7b034f22,0xb34b1e37bfd0df07,0xe1df3339334b3332,0xf1df3337d1df3339,0xf2e35bf7e37b3336,0x1641333c21df3302,0xb61bc90df683f1b6,0x7bf11bc90df62cf1,0xf75fb1f1c1f1a4f1,0x3121dfd7f0e0df35,0x4b7c3bbf9c4f92bf,0xc2b8d4d2ba41df8d,0xdf63f25f4b4b8d7,0xf880dfc31dfb4f78,0x7f1df441df7be21d,0xd7c7bf31df40f80f,0xa4f041dfe1f7c8d8,0xf77f68f48f28ff0f,0x1df0cf931dfabf9b,0xd7c431df7af52fd4,0x7cb41df8d7c8d7c8,0xd8d7c78f8d7c8d8d,0xf63f25fc31dfb4f8,0xbfff0dfef0dfdf0d,0xbfdc0df3bfe31dfe,0xdf741df141dfd1f8,0x7b3034fe2f96f841,0xf37b7b90b12df97b,0xb04d2b7b04b0a91d,0x70df7b7b4b4b7b02,0x7f07b0ae1df07b04,0x18f08f70077b7b05,0x98f551dfdbfb1f,0x70701e7b0b8f94f,0x7b000570df06bf00,0xf8bf0015f73f07b0,0x11e07bd0f1e7b0d1,0x334b42b12b44b199,0xb1df991be1df9913,0x437b9918f1df991c,0x61df35bf33913343,0x44196af399399392,0x44fa4aa4761dfa41,0x165f1f0f105f1aa4,0x11dfd6f88fc8fdbf,0xb4d6b96b4b6b9992,0x98d1df9994b4b1e6,0x1df999333c91df99,0xe6b30e6b37b9999f,0xf339902f39985f30,0x1df374f3399d8f12,0x8f3e6b9992f39907,0xdf0e6b871df2e6ba,0xdf9bf001dffbf171,0xf37f94fa0f1cf271,0x81df6b6b53f41f60,0xf27f9c71df90e6b2,0x2dff71df99bd8f12,0x1df3e6bf1fb0f942,0xf0e6b481df2e6b38,0xbf101dfe71dfa71d,0xfb8fd2fe8fb71dfa,0x11df42f181dfd71d,0x4d2b904b0c3f9994,0xd1df9904b4b902b0,0xe1df090b91df9909,0x37301e32b1df090c,0x9339930981df3939,0xa0f8f0007077b339,0x1df003cf0a07b000,0x34b1e32e07b7b043,0x79f3339334b3332b,0xaf1df333191df333,0x5f6e301f3e37b333,0x1b616413337cf338,0x1b61bf90df6691df,0xdf11bf90df6791df,0xf08f139f1e1f1391,0x3511dfc2f95f291d,0xb4b1e34d9b334b1e,0x355f333bd1df3334,0x7b333bf1df3336b3,0x1df3339b3339b333,0xa1df33261df3336a,0x1df333d8f12f1e38,0xdf3e9b981df333ba,0xf10e9b29f2e9b1a1,0x551df1b5f128f1a5,0xf9b3f7f66f5cf09f,0x35a1df39b9b3ea1d,0xa1df36bd8f12ff4f,0xf3e9b4cf50f3c9fa,0xe9b0b1df2e9bfa1d,0xf48f201df64f19f0,0xf98fa6fca1df4a1d,0x333e4ff2fda1df47,0xb1e34d2b334b331f,0x3eaf333c5f3334b4,0x3581df333ee1df33,0xe37b33071dfae393,0x990df6d5f0616011,0x31df10107b67b060,0x913141412e017b19,0x1fb1df19f2e19131,0xdfccf1a71df171df,0xf2b44b13cfdd1c12,0x4b880df4b44d702d,0x4802df2d414412b1,0x4902df2d42d880df,0x190df84f12d880df,0x1df7b18dc31dfb4f,0x161df8af1ef1df2c,0x4f1dcf89f0c1df7b,0x54f93f1c31dfb4f8,0xbaf24f6cf15f73f1,0xf7b91317101811df,0x191d21df7b31e12d,0xdf271df104a1df2e,0x4b107b17b7b1b71,0x2b14b7b4b04d7b2b,0x80df0a02df001701,0xdf7b107b07b0002,0x2df1f1df7b07b187,0x58fe41df7b07b130,0xdfebf1093f17b7b0,0x7b17bbc1df7be31,0x3301f3343431e07b,0x399396a1df399191,0x2b44b114419fd399,0xaa4b02dfa42b14b4,0xdf1333aa4c02dfa4,0x1fd1df1041df1ed1,0x199e6f19959f118f,0x1df69f99b6f1997b,0x91df70074bf14f0e,0xb97b30c8f75f69f2,0xcf0df7b37b222df7,0x1df37f0047f09f90,0x4b0070701e7b0d7,0x2b04b7b4b04d7b2b,0x40df0d02df00,0xf1df7b7b007b07b,0x7bd01df7b502df7b,0x1df006cf7b0e01df,0x230df7b007b7b014,0x7b07b1e1df07b7b0,0x1df33939373237b0,0x39936b96b999338a,0x2e02df222727051f,0x202b24b22b24b22a,0xf22fb1df2a0f02df,0x51df99292e5f968,0x33304d0dffe1df0,0x923f0df0927b0202,0xbfed1df391df7227,0xffbf2264fa5f05f7,0x6b1df99f3bcfe71d,0xf781df9681df3292,0xf322df2f1df0881d,0xdf22272702c0dfc0,0x2b24b22780df2012,0xdf0412df202b24b2,0x2dcf89f0c1df2780,0x3f8d25f63f25fa7f,0xfa1f602df3f1df06,0x20a7f190df20ad0d,0x27b02ee0df0402df,0xa37b25f0df0202df,0x1df3997cf399a399,0xdf399ba1df399c2,0x20f9af337b3399bf,0xdf2ea112df3ea2e9,0x94b92b94b9aaa512,0xf501df2f1dfccf2b,0x7b6d0dfcf1df7b0c,0x9f7bcbf2e9ec1df9,0xf2e94e1df97b76fa,0xfacbcbcac333b11d,0xb5f65fc1ffd1df39,0x1cf13ffe1dfca1df,0xf622dfcf1df7be8f,0x1df38b1df7b36f71,0xcac9c81df316f9ff,0xac212dfbcacbcacb,0x612dfbcacbc470df,0xbbc4bac7b470dfac,0xf1df54f2bbc4bac2,0xbfb7f601df602df3,0xf7d0df7bbc1df7b3,0x7b10f002df3e7b32,0xf102df5e1df6e1df,0xff11df40f26f202d,0x2f870df7d0dfe11d,0x35f0e1df95f72273,0x60f22da1df5cf88f,0x3f722dfa9f0181df,0xbb1df39b1df0aaff,0xf9d81df3292ab1df,0xf222727e81dff81d,0x2df202700df2312d,0xf2b24b22700df071,0x4b700df4b24d812d,0x1df2402df224f2b2,0xc6f002df0841df74,0x2d1dffc1df0d1df0,0xf90f2202df21d1df,0x38f45fd51dfe51d,0xb27b233f07b1e1df,0x91df33f230df07b7,0xdf761df83fb02df6,0x23fe02dffa1df1a1,0x2b2b4d4d381dfa8f,0x22df112dfd5f4d4d,0xf802dff8f86f62f8,0x2b4db41df43f012d,0xdf212dfa02df4d2b,0xfd02df0e4b6bfbd0,0x4da11df0f0df312d,0x1df2b4f0df4d4d2b,0x29f44f2cfc02df79,0x1df97ff02df0b1df,0xcf512df7b481df87,0xd2b2b4d7bcaf81f8,0x8fc7f412df902df4,0xb4d7b4af612df7b7,0xf0df712df7b4d2b2,0xe7f4d2b4d2b4d7b1,0xc3fac3fac3fa0e4b,0xc3fac3fc3fa822df,0xdfa99ac3fc3fa8cf,0xd41df0bf322dfc12,0xdf7bdd0df622df7b,0xf722df7b17f99d12,0x22df122df7b2f0d,0xf31f9afd4fb0f99,2]) n38_cfg n38_l7 n38_len7 rfl (by decide +kernel)
def n38_d8 : List (List Nat) := n38_d8_0
theorem n38_l8 : LevelN true n38_T 8 n38_d8 := n38_l8_0
def n38_x8 := toC16 n38_d8
set_option maxHeartbeats 0 in
theorem n38_len8 : 30 = n38_d8.length := by decide +kernel
def n38_d9_0 := decStates n38_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l9_0 : LevelN true n38_T 9 n38_d9_0 := levelStep_fast (nl := 30) (nx := n38_x8) (decHints n38_P 38 [0x46f82fc0fa2f1e4b,0xf50f40ff3f52f56f,0x6f90f61f81f7afe3,0xd2e4b04f3e4b5af1,0xf26f62f6af0e4bf,0xf71f72f00fdd92fb,0xed80fd3]) n38_cfg n38_l8 n38_len8 rfl (by decide +kernel)
def n38_d9 : List (List Nat) := n38_d9_0
theorem n38_l9 : LevelN true n38_T 9 n38_d9 := n38_l9_0
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 10 := lowSearch n38_B n38_l9 (by decide +kernel)

def n41_T : Nat := 0x505cdc03730
def n41_R : List Nat := [0,1,2,3,4,5]
def n41_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,0,8),(4,4,20),(5,0,32)]
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := [(0x5555555555555555,10,[1,3,4,2,5],false)]
set_option maxHeartbeats 0 in
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n41_B n38_B n38_L (by decide +kernel)
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[4,5,8,9,10,12,13,22,23,24,26,27,30,31,32,34,40,42],[0,1,2,3,6,7,11,14,15,16,17,18,19,20,21,25,28,29,33,35,36,37,38,39,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t := mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [0x10,0x20,0x100,0x200,0x400,0x1000,0x2000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x40000000,0x80000000,0x100000000,0x400000000,0x10000000000,0x40000000000]
def n41_QM : List Nat := [1,2,4,8,0x40,0x80,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x2000000,0x10000000,0x20000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 1 1 70368744177663 18 46 70368744177664 0x4000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_P : List (List Nat) := [[0]]
def n41_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l10_0 : LevelN true n41_T 10 n41_d10_0 := levelStep_fast (nl := 0) (nx := []) (decHints n41_P 2 [0x32fe0]) n41_cfg (LevelN_nil true n41_T 9) rfl rfl (by decide +kernel)
def n41_d10 : List (List Nat) := n41_d10_0
theorem n41_l10 : LevelN true n41_T 10 n41_d10 := n41_l10_0
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 11 := lowSearch n41_B n41_l10 (by decide +kernel)

def raw : Nat := 18446738551224649935
def wit : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [14, 12]⟩, ⟨.not, [7]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n41_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 6) (p3 := 22)
    (by decide +kernel) (by decide +kernel) n41_B n41_L h hlt

end PEqualNP.Outside.V_meta_129919__k13

theorem PEqualNP.Outside.V_meta_129919__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738551224649935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738551224649935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129919__k13.upper, PEqualNP.Outside.V_meta_129919__k13.lower⟩
