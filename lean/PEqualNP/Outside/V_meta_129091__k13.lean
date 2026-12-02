import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129091__k13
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

def w0 : Nat := 0x8888888888888888
def w1 : Nat := 0xa0a0a0a0a0a0a0a0
def w2 : Nat := 0xa0a0a0a0a0a0a0a
def w3 : Nat := 0x2222222222222222
def w4 : Nat := 0xaaaaaaaaaaaaaaaa
def w5 : Nat := 0xf0f0f0f0f0f0f0f0
def w6 : Nat := 0xcccccccccccccccc
def w7 : Nat := 0xd0d0d0d0d0d0d0d0
def w8 : Nat := 0x8a8a8a8a8a8a8a8a
def w9 : Nat := 0xc0c0c0c0c0c0c0c0
def w10 : Nat := 0x3030303030303030
def w11 : Nat := 0x8c8c8c8c8c8c8c8c
def w12 : Nat := 0xeaeaeaeaeaeaeaea
def w13 : Nat := 0xfafafafafafafafa
def w14 : Nat := 0x5050505050505050
def w15 : Nat := 0xc0c0c0c0c0c0c0c
def w16 : Nat := 0xc4c4c4c4c4c4c4c4
def w17 : Nat := 0xa2a2a2a2a2a2a2a2
def w18 : Nat := 0xeeeeeeeeeeeeeeee
def w19 : Nat := 0xf2f2f2f2f2f2f2f2
def w20 : Nat := 0xf4f4f4f4f4f4f4f4
def w21 : Nat := 0xb0b0b0b0b0b0b0b0
def w22 : Nat := 0xcececececececece
def w23 : Nat := 0xdcdcdcdcdcdcdcdc
def w24 : Nat := 0xfcfcfcfcfcfcfcfc
def w25 : Nat := 0xaeaeaeaeaeaeaeae
def w26 : Nat := 0xbabababababababa
def w27 : Nat := 0x4444444444444444
def w28 : Nat := 0xc8c8c8c8c8c8c8c8
def w29 : Nat := 0xff00ff00ff00ff00
def w30 : Nat := 0xffaaffaaffaaffaa
def w31 : Nat := 0xcc88cc88cc88cc88
def w32 : Nat := 0x8a088a088a088a08
def w33 : Nat := 0xa200a200a200a200
def w34 : Nat := 0x8a0a8a0a8a0a8a0a
def w35 : Nat := 0xffccffccffccffcc
def w36 : Nat := 0x8088808880888088
def w37 : Nat := 0xaa00aa00aa00aa00
def w38 : Nat := 0xaa08aa08aa08aa08
def w39 : Nat := 0xf300f300f300f300
def w40 : Nat := 0x8aa08aa08aa08aa
def w41 : Nat := 0xf000f000f000f00
def w42 : Nat := 0x8a888a888a888a88
def w43 : Nat := 0x2a222a222a222a22
def w44 : Nat := 0xc0ccc0ccc0ccc0cc
def w45 : Nat := 0xc000c000c000c000
def w46 : Nat := 0x3f003f003f003f00
def w47 : Nat := 0xc000c000c000c00
def w48 : Nat := 0xff0cff0cff0cff0c
def w49 : Nat := 0xcc00cc00cc00cc00
def w50 : Nat := 0xfcf0fcf0fcf0fcf0
def w51 : Nat := 0x30f030f030f030f0
def w52 : Nat := 0xccc0ccc0ccc0ccc
def w53 : Nat := 0xf000f000f000f000
def w54 : Nat := 0xcfcccfcccfcccfcc
def w55 : Nat := 0xfa00fa00fa00fa00
def w56 : Nat := 0xcccc0000cccc0000
def w57 : Nat := 0xf8f8f8f8f8f8f8f8
def w58 : Nat := 0xffaaff00ffaaff00
def w59 : Nat := 0xf7f70000f7f70000
def w60 : Nat := 0xfff0fff0fff0fff0
def w61 : Nat := 0xfafaf0f0fafaf0f0
def w62 : Nat := 0xff88ff88ff88ff88
def w63 : Nat := 0xc4c4ccccc4c4cccc
def w64 : Nat := 0xffff0000ffff0000
def w65 : Nat := 0xaaaa0000aaaa0000
def w66 : Nat := 0xf0f00000f0f0000
def w67 : Nat := 0xf000f000f000f0
def w68 : Nat := 0xfff8fff8fff8fff8
def w69 : Nat := 0x70007000700070
def w70 : Nat := 0xff880000ff880000
def w71 : Nat := 0x77000000770000
def w72 : Nat := 0xff8f0000ff8f0000
def w73 : Nat := 0x3333000033330000
def w74 : Nat := 0xcc88cc00cc88cc00
def w75 : Nat := 0x8f8f88888f8f8888
def w76 : Nat := 0xffa0ffa0ffa0ffa0
def w77 : Nat := 0xffb30000ffb30000
def w78 : Nat := 0xcc80cccccc80cccc
def w79 : Nat := 0xfffafff0fffafff0
def w80 : Nat := 0x5000f0005000f0
def w81 : Nat := 0xcccc0000cccc
def w82 : Nat := 0x4400cc004400cc
def w83 : Nat := 0xcc8ccc0ccc8ccc0c
def w84 : Nat := 0xaeae0c0caeae0c0c
def w85 : Nat := 0xf0f00000f0f00000
def w86 : Nat := 0xf8f80000f8f80000
def w87 : Nat := 0x707000007070000
def w88 : Nat := 0xff08ff08ff08ff08
def w89 : Nat := 0x7070707070707070
def w90 : Nat := 0xf080f080f080f080
def w91 : Nat := 0xf080f080f080f08
def w92 : Nat := 0xf8f8f0f0f8f8f0f0
def w93 : Nat := 0xff88ff00ff88ff00
def w94 : Nat := 0x7777000077770000
def w95 : Nat := 0xf8f88888f8f88888
def w96 : Nat := 0x4c4c00004c4c0000
def w97 : Nat := 0x4c4c4c4c4c4c4c4c
def w98 : Nat := 0xcc80cc80cc80cc80
def w99 : Nat := 0x4c004c004c004c
def w100 : Nat := 0xffa00000ffa00000
def w101 : Nat := 0x5f0000005f0000
def w102 : Nat := 0x5f5f00005f5f0000
def w103 : Nat := 0xc4c40000c4c40000
def w104 : Nat := 0xff0aff00ff0aff00
def w105 : Nat := 0xf5f50000f5f50000
def w106 : Nat := 0x4040c0c04040c0c
def w107 : Nat := 0x4444cccc4444cccc
def w108 : Nat := 0xc8c8c0c0c8c8c0c0
def w109 : Nat := 0x5050f0f05050f0f0
def w110 : Nat := 0xf0a0f000f0a0f000
def w111 : Nat := 0xf0a0f000f0a0f00
def w112 : Nat := 0xeaeac0c0eaeac0c0
def w113 : Nat := 0xff3fff00ff3fff00
def w114 : Nat := 0x3f0000003f0000
def w115 : Nat := 0x3f3f00003f3f0000
def w116 : Nat := 0xc0c0ccccc0c0cccc
def w117 : Nat := 0xff0cff00ff0cff00
def w118 : Nat := 0xc0c00000c0c0000
def w119 : Nat := 0xf3f30000f3f30000
def w120 : Nat := 0xc0000000c0000
def w121 : Nat := 0xf300ff00f300ff00
def w122 : Nat := 0x5555000055550000
def w123 : Nat := 0xfff3ff00fff3ff00
def w124 : Nat := 0xf3000000f30000
def w125 : Nat := 0xff0cffccff0cffcc
def w126 : Nat := 0xc00cc000c00cc
def w127 : Nat := 0xc0ccccc0c0ccccc
def w128 : Nat := 0xffc0ffccffc0ffcc
def w129 : Nat := 0xc000cc00c000cc
def w130 : Nat := 0x808080808080808
def w131 : Nat := 0x8888000088880000
def w132 : Nat := 0xa0a00000a0a0000
def w133 : Nat := 0x2a2a2a2a2a2a2a2a
def w134 : Nat := 0xa0aaaaa0a0aaaaa
def w135 : Nat := 0xa0a0aaaaa0a0aaaa
def w136 : Nat := 0xfbfbaaaafbfbaaaa
def w137 : Nat := 0x3377222233772222
def w138 : Nat := 0xfff00000fff00000
def w139 : Nat := 0x7373000073730000
def w140 : Nat := 0x3377000033770000
def w141 : Nat := 0x3322332233223322
def w142 : Nat := 0xf3a2f3a2f3a2f3a2
def w143 : Nat := 0xffffaaaaffffaaaa
def w144 : Nat := 0xffffcc88ffffcc88
def w145 : Nat := 0xf0a0f0a0f0a0f0a
def w146 : Nat := 0xffaa0000ffaa0000
def w147 : Nat := 0xf0a0f0a0f0a0f0a0
def w148 : Nat := 0x5050000050500000
def w149 : Nat := 0x5500000055000000
def w150 : Nat := 0xcc88cccccc88cccc
def w151 : Nat := 0x55000000550000
def w152 : Nat := 0xccddccccccddcccc
def w153 : Nat := 0x5151000051510000
def w154 : Nat := 0x5550000055500000
def w155 : Nat := 0xccc0ccc0ccc0ccc0
def w156 : Nat := 0xfffaaaaafffaaaaa
def w157 : Nat := 0x4040404040404040
def w158 : Nat := 0xff0aff0aff0aff0a
def w159 : Nat := 0x5500550055005500
def w160 : Nat := 0xf050f050f050f050
def w161 : Nat := 0xff550000ff550000
def w162 : Nat := 0x4444000044440000
def w163 : Nat := 0x505000005050000
def w164 : Nat := 0x5550555055505550
def w165 : Nat := 0xaa00aa00aa00aa
def w166 : Nat := 0xffffcc00ffffcc00
def w167 : Nat := 0xeeffaaaaeeffaaaa
def w168 : Nat := 0x5ff00aa05ff00aa
def w169 : Nat := 0xfcfc0000fcfc0000
def w170 : Nat := 0x44ff000044ff0000
def w171 : Nat := 0x5ff000005ff0000
def w172 : Nat := 0xfa00fa00fa00fa
def w173 : Nat := 0x3232323232323232
def w174 : Nat := 0xeeaaeeaaeeaaeeaa
def w175 : Nat := 0xc8fac8fac8fac8fa
def w176 : Nat := 0xccff0000ccff0000
def w177 : Nat := 0xfffffa00fffffa00
def w178 : Nat := 0xfafa0000fafa0000
def w179 : Nat := 0xfa00ff00fa00ff00
def w180 : Nat := 0xff05ff00ff05ff00
def w181 : Nat := 0x5454000054540000
def w182 : Nat := 0xfc00fc00fc00fc00
def w183 : Nat := 0x4455000044550000
def w184 : Nat := 0xf3f0f3f0f3f0f3f0
def w185 : Nat := 0xfefeaaaafefeaaaa
def w186 : Nat := 0xc0f00000c0f0000
def w187 : Nat := 0x7700770077007700
def w188 : Nat := 0xee00ee00ee00ee00
def w189 : Nat := 0xdd00dd00dd00dd00
def w190 : Nat := 0xdddd0000dddd0000
def w191 : Nat := 0x4400440044004400
def w192 : Nat := 0xbb00bb00bb00bb00
def w193 : Nat := 0x3300330033003300
def w194 : Nat := 0x44cc44cc44cc44cc
def w195 : Nat := 0xfaf0faf0faf0faf0
def w196 : Nat := 0x55ff000055ff0000
def w197 : Nat := 0x88cc88cc88cc88cc
def w198 : Nat := 0x1111000011110000
def w199 : Nat := 0x5454545454545454
def w200 : Nat := 0xbbaabbaabbaabbaa
def w201 : Nat := 0xfff8fff888888888
def w202 : Nat := 0xfffafff0aaaa0000
def w203 : Nat := 0x7373ffff00000000
def w204 : Nat := 0xaaaa8888aaaa8888
def w205 : Nat := 0x3377ffff00000000
def w206 : Nat := 0xcc880000cc880000
def w207 : Nat := 0xf300ff00000000
def w208 : Nat := 0xf3f3ffff00000000
def w209 : Nat := 0x8080808080808080
def w210 : Nat := 0xffffffff88888888
def w211 : Nat := 0xffffffff00000000
def w212 : Nat := 0x3300ff883300ff88
def w213 : Nat := 0xfff8fff088880000
def w214 : Nat := 0xfff0fff000000000
def w215 : Nat := 0xf0f0f0f000000000
def w216 : Nat := 0xff00ff0000000000
def w217 : Nat := 0xffffffffaaaa0000
def w218 : Nat := 0x3322ff003322ff00
def w219 : Nat := 0xccc00000ccc00000
def w220 : Nat := 0xffffccccffffcccc
def w221 : Nat := 0xffeeccccffeecccc
def w222 : Nat := 0xa0a00000a0a00000
def w223 : Nat := 0xd5d50000d5d50000
def w224 : Nat := 0x8080aaaa8080aaaa
def w225 : Nat := 0xccc0cccc0000cccc
def w226 : Nat := 0xc4c44444c4c44444
def w227 : Nat := 0xa2a22222a2a22222
def w228 : Nat := 0xfff3000033330000
def w229 : Nat := 0x7878787878787878
def w230 : Nat := 0x7770777077707770
def w231 : Nat := 0x7070000070700000
def w232 : Nat := 0x7777777700000000
def w233 : Nat := 0x8f8f00008f8f0000
def w234 : Nat := 0x7777ffff00000000
def w235 : Nat := 0xff00ff00000000
def w236 : Nat := 0x7700770000000000
def w237 : Nat := 0x77007700000000
def w238 : Nat := 0xff88ff8888888888
def w239 : Nat := 0x5555ffff00000000
def w240 : Nat := 0x7070f0f07070f0f0
def w241 : Nat := 0xffffffff88880000
def w242 : Nat := 0x7700ff007700ff00
def w243 : Nat := 0x7770fff07770fff0
def w244 : Nat := 0x7770000077700000
def w245 : Nat := 0xf0f0f0f00000000
def w246 : Nat := 0x5500ff005500ff00
def w247 : Nat := 0xc0c00000c0c00000
def w248 : Nat := 0x888f0000888f0000
def w249 : Nat := 0x333f0000333f0000
def w250 : Nat := 0x7f7fffff00000000
def w251 : Nat := 0x8c8c00008c8c0000
def w252 : Nat := 0x4040cccc4040cccc
def w253 : Nat := 0xff8cff00ff8cff00
def w254 : Nat := 0xafaf0000afaf0000
def w255 : Nat := 0x4040c0c04040c0c0
def w256 : Nat := 0x8c8c0c0c8c8c0c0c
def w257 : Nat := 0x4440ccc04440ccc0
def w258 : Nat := 0x5a5af0f05a5af0f0
def w259 : Nat := 0x5550fff05550fff0
def w260 : Nat := 0x5500ff0000000000
def w261 : Nat := 0x5500ff00000000
def w262 : Nat := 0xffaaff00aaaa0000
def w263 : Nat := 0x44cccc0044cccc
def w264 : Nat := 0x888c000c888c000c
def w265 : Nat := 0xccccc000ccccc
def w266 : Nat := 0x8c8c88888c8c8888
def w267 : Nat := 0xf0000ffff0000
def w268 : Nat := 0x7700ff00000000
def w269 : Nat := 0x2a2aaaaa2a2aaaaa
def w270 : Nat := 0xc0000cccc0000
def w271 : Nat := 0xc000ccccccccc
def w272 : Nat := 0xaeae0000aeae0000
def w273 : Nat := 0xff80ff80ff80ff80
def w274 : Nat := 0x7f7f7f7f00000000
def w275 : Nat := 0x7f7f00007f7f0000
def w276 : Nat := 0xf7f7f7f700000000
def w277 : Nat := 0x8888888800000000
def w278 : Nat := 0xcccccccc00000000
def w279 : Nat := 0xff77ff7700000000
def w280 : Nat := 0x88880000ffff0000
def w281 : Nat := 0x8880888088808880
def w282 : Nat := 0x808888808088888
def w283 : Nat := 0x8080888880808888
def w284 : Nat := 0xcc00cccccc00cccc
def w285 : Nat := 0x4040f0f04040f0f0
def w286 : Nat := 0xbbbb0000bbbb0000
def w287 : Nat := 0xf4f44444f4f44444
def w288 : Nat := 0xb3b30000b3b30000
def w289 : Nat := 0x5f005f005f005f00
def w290 : Nat := 0x4c4ccccc4c4ccccc
def w291 : Nat := 0x5f5fffff00000000
def w292 : Nat := 0x8080cccc8080cccc
def w293 : Nat := 0x8080000080800000
def w294 : Nat := 0xc8c80000c8c80000
def w295 : Nat := 0x3737000037370000
def w296 : Nat := 0x404cccc0404cccc
def w297 : Nat := 0x3b3b00003b3b0000
def w298 : Nat := 0x808cccc0808cccc
def w299 : Nat := 0xffa0ff00ffa0ff00
def w300 : Nat := 0xf5f5ffff00000000
def w301 : Nat := 0xaaaa000000000000
def w302 : Nat := 0xffff000000000000
def w303 : Nat := 0xff55ffff00000000
def w304 : Nat := 0x88880000cccccccc
def w305 : Nat := 0x2a2a00002a2a0000
def w306 : Nat := 0xa2a20000a2a20000
def w307 : Nat := 0xff330000ff330000
def w308 : Nat := 0xaaa00000aaa00000
def w309 : Nat := 0x7070303070703030
def w310 : Nat := 0x8888cccc8888cccc
def w311 : Nat := 0xd5d5c0c0d5d5c0c0
def w312 : Nat := 0xeaea0000eaea0000
def w313 : Nat := 0xbfbfaaaabfbfaaaa
def w314 : Nat := 0x808aaaa0808aaaa
def w315 : Nat := 0x88aaaa0088aaaa
def w316 : Nat := 0xb0b0f0f0b0b0f0f0
def w317 : Nat := 0xa2a2aaaaa2a2aaaa
def w318 : Nat := 0x8a8a0a0a8a8a0a0a
def w319 : Nat := 0xaaa0aaa0aaa0aaa0
def w320 : Nat := 0x222a222a222a222a
def w321 : Nat := 0xaaaaa000aaaaa
def w322 : Nat := 0xc8c88888c8c88888
def w323 : Nat := 0xaeaeeeeeaeaeeeee
def w324 : Nat := 0x2a2a22222a2a2222
def w325 : Nat := 0x22aa222222aa2222
def w326 : Nat := 0x88008800880088
def w327 : Nat := 0xff000000ff0000
def w328 : Nat := 0xaa000000aa0000
def w329 : Nat := 0xcc00cc00cc00cc
def w330 : Nat := 0xa0a0f0f0a0a0f0f0
def w331 : Nat := 0xaa22aa22aa22aa22
def w332 : Nat := 0xf030f030f030f030
def w333 : Nat := 0x2222aaaa2222aaaa
def w334 : Nat := 0x3030f0f03030f0f0
def w335 : Nat := 0xfafaaaaafafaaaaa
def w336 : Nat := 0xaa00aaaaaa00aaaa
def w337 : Nat := 0xf000f0f0f000f0f0

def s0_T : Nat := 0x2828282828282828
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x8,0x20]
def s0_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w5],[w3,w4,w5],[w1,w4,w6],[w2,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [0x1010]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x3210]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0x7a7a7a7a7a7a7a7a
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x8,0x10,0x20,0x40]
def s1_QM : List Nat := [0x1,0x4,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w4,w7],[w8,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w4,w5],[w3,w4,w5],[w4,w9,w5],[w10,w4,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x2626262626262626
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x4,0x20]
def s2_QM : List Nat := [0x1,0x8,0x10,0x40,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w11,w4],[w6,w12]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w6,w13],[w14,w4,w6],[w4,w9,w6],[w15,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x5c5c5c5c5c5c5c5c
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x4,0x8,0x10,0x40]
def s3_QM : List Nat := [0x1,0x2,0x20,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x6e6e6e6e6e6e6e6e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x8,0x20,0x40]
def s4_QM : List Nat := [0x1,0x10,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w4,w16],[w17,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w1,w4,w6],[w2,w4,w6],[w4,w9,w6],[w15,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [0x10]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x7e7e7e7e7e7e7e7e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40]
def s5_QM : List Nat := [0x1,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 6 2 4 1365 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s5_d_2 : List (List Nat) := [[w0,w18,w5],[w4,w6,w19],[w4,w6,w7],[w4,w6,w20],[w4,w21,w6],[w1,w6,w13],[w4,w22,w5],[w4,w16,w5],[w4,w23,w5],[w11,w4,w5],[w4,w9,w24],[w25,w6,w5],[w17,w6,w5],[w26,w6,w5],[w8,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 15 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w4,w6,w5],[w4,w6,w18,w5],[w3,w4,w6,w5],[w27,w4,w6,w5],[w1,w4,w6,w5],[w4,w6,w5,w13],[w2,w4,w6,w5],[w14,w4,w6,w5],[w4,w9,w6,w5],[w4,w6,w5,w24],[w15,w4,w6,w5],[w10,w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 15) (nx := s5_x_2) (decHints s5_P 18 [0xb22a98711654300,0x3b2b1b]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 12 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 12) (nx := s5_x_3) (decHints s5_P 12 [0xb2a987165430]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 0x2e2e2e2e2e2e2e2e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x4,0x8,0x20]
def s6_QM : List Nat := [0x1,0x10,0x40,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 0x7272727272727272
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x10,0x20,0x40]
def s7_QM : List Nat := [0x1,0x4,0x8,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 0x6262626262626262
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x20,0x40]
def s8_QM : List Nat := [0x1,0x4,0x8,0x10,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w4,w28],[w25,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w4,w6,w13],[w14,w4,w6],[w4,w9,w6],[w15,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [0x10]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x7676767676767676
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x4,0x10,0x20,0x40]
def s9_QM : List Nat := [0x1,0x8,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w4,w23],[w26,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w4,w6,w13],[w14,w4,w6],[w4,w6,w24],[w10,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [0x10]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x2a882a882a882a88
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,7,9,11,13],[0,1,2,4,5,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x8,0x80,0x200,0x800,0x2000]
def s10_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x400,0x1000,0x4000,0x8000]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x7e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 0x3b7a3b7a3b7a3b7a
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,8,9,11,12,13],[0,2,7,10,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x100,0x200,0x800,0x1000,0x2000]
def s11_QM : List Nat := [0x1,0x4,0x80,0x400,0x4000,0x8000]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,4,3,5,6]]
def s11_d_3 : List (List Nat) := [[w6,w5,w13,w30],[w4,w31,w5,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w4,w6,w5,w13,w29],[w14,w4,w6,w5,w29],[w4,w6,w5,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 9 [0x450023423]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 15 [0x1e10e060052321e1,0x5e0]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 0x7af87af87af87af8
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3],false) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(2,[(0,1,2)]),(0,[(2,0,1)]),(1,[(0,1,2)]),(0,[(0,0,2)]),(1,[(2,1,2)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,6,7,9,11,12,13,14],[0,1,2,8,10,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x8,0x10,0x20,0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000]
def s12_QM : List Nat := [0x1,0x2,0x4,0x100,0x400,0x8000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 11 11 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,2,0,11,4,6,12,13,14,3,5,9,10,7,24,15],[19,16,17,18,22,8,20,21,23,25,26,27,28]]
def s12_d_1 : List (List Nat) := [[w32,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w0,w33,w5],[w34,w5,w35],[w36,w37,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 1 [0x3]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 3 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w15,w38,w6,w5],[w0,w4,w5,w39],[w33,w4,w6,w5],[w40,w4,w6,w5],[w34,w6,w5,w29],[w41,w42,w5,w29],[w36,w4,w5,w29],[w43,w4,w5,w29],[w37,w4,w44,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 3) (nx := s12_x_2) (decHints s12_P 7 [0x7756334]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 9 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w15,w4,w9,w5,w29],[w4,w45,w6,w5,w29],[w46,w4,w6,w5,w29],[w47,w4,w6,w5,w29],[w15,w4,w6,w5,w48],[w15,w4,w6,w5,w39],[w4,w6,w5,w39,w29],[w4,w6,w5,w39],[w15,w4,w49,w5,w29],[w4,w6,w5,w50,w29],[w51,w4,w6,w5,w29],[w41,w4,w49,w6,w5],[w52,w4,w6,w5,w29],[w41,w4,w6,w53,w5],[w41,w4,w54,w5,w29],[w41,w4,w44,w5,w29],[w4,w44,w6,w5,w29],[w4,w44,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 9) (nx := s12_x_3) (decHints s12_P 32 [0x2118756135451e42,0x6b5425500ab014b,0x45b8b7b]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 18 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w4,w9,w6,w5,w29],[w15,w4,w6,w5,w29],[w4,w49,w6,w5,w29],[w4,w6,w53,w5,w29],[w41,w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 18) (nx := s12_x_4) (decHints s12_P 109 [0x71160e0399092929,0xb80e03a22a400300,0x3aa0a8b7b6b0e14,0x2b02b22b22b05b0e,0xe05b0e0cb8bb6011,0xb20b20e0b9b1010,0xb1e13b11510db061,0xcfb0e0eb81b221b3,0x19b10e1b13b111c0,0xe13b]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 5 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 5) (nx := s12_x_5) (decHints s12_P 14 [0x4b11801070603de2]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 0xbaf8baf8baf8baf8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,6,7,9,11,12,13,15],[0,1,2,8,10,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x8,0x10,0x20,0x40,0x80,0x200,0x800,0x1000,0x2000,0x8000]
def s13_QM : List Nat := [0x1,0x2,0x4,0x100,0x400,0x4000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 0x26fe26fe26fe26fe
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,13],[0,8,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x2000]
def s14_QM : List Nat := [0x1,0x100,0x800,0x1000,0x4000,0x8000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,4,3,5,6]]
def s14_d_3 : List (List Nat) := [[w6,w18,w13,w29],[w4,w6,w55,w13]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w4,w6,w18,w5,w29],[w27,w4,w6,w5,w29],[w4,w6,w13,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 9 [0x454211233]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 15 [0x1e11e00e16115232,0x5e0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 0x5cfc5cfc5cfc5cfc
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,6,7,10,11,12,14],[0,1,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x4000]
def s15_QM : List Nat := [0x1,0x2,0x100,0x200,0x2000,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0x0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0x77fe77fe77fe77fe
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,5,[0,1,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,12,13,14],[0,11,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s16_QM : List Nat := [0x1,0x800,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 7 13 3 8 78536544841 549755813887 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0xcfe0]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 0x7a2a7a2a7a2a7a2a
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,9,11,12,13,14],[0,2,4,6,7,8,10,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x8,0x20,0x200,0x800,0x1000,0x2000,0x4000]
def s17_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x100,0x400,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x5e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 0x3b2a3b2a3b2a3b2a
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,8,9,11,12,13],[0,2,4,6,7,10,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x2,0x8,0x20,0x100,0x200,0x800,0x1000,0x2000]
def s18_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x400,0x4000,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 0x3722372237223722
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,5,8,9,10,12,13],[0,2,3,4,6,7,11,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x2,0x20,0x100,0x200,0x400,0x1000,0x2000]
def s19_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x800,0x4000,0x8000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 0x2622262226222622
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,5,9,10,13],[0,2,3,4,6,7,8,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x2,0x20,0x200,0x400,0x2000]
def s20_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x100,0x800,0x1000,0x4000,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0xae0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 0x5c005c005c005c00
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[10,11,12,14],[0,1,2,3,4,5,6,7,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x400,0x800,0x1000,0x4000]
def s21_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x2000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 4095 4 12 4096 68736258049 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0x7f287f287f287f28
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s22_B s7_B s7_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xcccccccccccccccc,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,5,8,9,10,11,12,13,14],[0,1,2,4,6,7,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x8,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s22_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x80,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[1,0,2,4,3]]
def s22_d_4 : List (List Nat) := [[w4,w9,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0x2]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 1 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 1) (nx := s22_x_4) (decHints s22_P 10 [0x5e124231e19e0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 0x6e2a6e2a6e2a6e2a
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s23_B s4_B s4_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,5,9,10,11,13,14],[0,2,4,6,7,8,12,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x8,0x20,0x200,0x400,0x800,0x2000,0x4000]
def s23_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x100,0x1000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x5e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 0x7e7a7e7a7e7a7e7a
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff00,5,[0,1,2],false) := mkSlice (w := 8) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,9,10,11,12,13,14],[0,2,7,8,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s24_QM : List Nat := [0x1,0x4,0x80,0x100,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0xcfe0]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 0xbfa8bfa8bfa8bfa8
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,5,7,8,9,10,11,12,13,15],[0,1,2,4,6,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x8,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def s25_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x4000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 63 10 6 64 18300341342965825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 0x3f283f283f283f28
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,5,8,9,10,11,12,13],[0,1,2,4,6,7,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x8,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000]
def s26_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x80,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 0x2f2a2f2a2f2a2f2a
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,8,9,10,11,13],[0,2,4,6,7,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x2,0x8,0x20,0x100,0x200,0x400,0x800,0x2000]
def s27_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x1000,0x4000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 0x7f7a7f7a7f7a7f7a
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
def s28_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,5,6,8,9,10,11,12,13,14],[0,2,7,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s28_QM : List Nat := [0x1,0x4,0x80,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 15 12 4 16 18764998447377 281474976710655 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x5e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 0x1f0a1f0a1f0a1f0a
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,8,9,10,11,12],[0,2,4,5,6,7,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x2,0x8,0x100,0x200,0x400,0x800,0x1000]
def s29_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x80,0x2000,0x4000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 0x2e002e002e002e00
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,10,14),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[9,10,11,13],[0,1,2,3,4,5,6,7,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x200,0x400,0x800,0x2000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x1000,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 4095 4 12 4096 68736258049 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w4,w6,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 0x3b7afff83b7afff8
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) s31_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (0xaa00aa00aa00aa,5,[1,2,4],false) := mkSlice (w := 1) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s31_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (0xcccc0000cccc0000,4,[0,2,3],false) := mkSlice (w := 18) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (0x4444444444444444,3,[2,3,4],false) := mkSlice (w := 2) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SliceProp true s31_R s31_T (0x5555000055550000,3,[1,2,3],false) := mkSlice (w := 16) s31_B s3_B s3_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xaa00aa00aa00aa,5,[1,2,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xff000000ff0000,4,[0,1,2],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0x4444444444444444,3,[2,3,4],false),(0x5555000055550000,3,[1,2,3],false)]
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
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(5,[(1,0,1)]),(2,[(1,0,1)]),(5,[(2,0,1)]),(5,[(3,0,1)]),(3,[(1,0,2),(0,0,3)]),(5,[(2,0,2)]),(2,[(1,0,2)]),(5,[(0,0,2)]),(5,[(3,0,2)]),(5,[(3,1,2)]),(3,[(0,0,1)]),(5,[(0,0,1)]),(1,[(1,0,2)]),(3,[(0,1,3)]),(5,[(0,1,2)]),(5,[(1,1,2)]),(5,[(2,1,2)]),(1,[(1,0,3)]),(0,[(0,1,2)]),(8,[(0,1,2)]),(0,[(2,1,2)]),(9,[(0,1,2)]),(7,[(2,1,2)]),(0,[(0,1,3),(2,1,2)]),(0,[(0,1,3)]),(0,[(0,1,3),(3,2,3)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,24,25,27,28,29],[0,1,2,16,18,23,26,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x8000000,0x10000000,0x20000000]
def s31_QM : List Nat := [0x1,0x2,0x4,0x10000,0x40000,0x800000,0x4000000,0x40000000,0x80000000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 40 40 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[1,4,5,6,2,3,7,10,0,11,8,9,19,14,21,42],[12,40,41,46,27,32,39,43,49,51,58,66,67,31,33,23],[26,48,50,52,57,70,71,79,24,16,17,20,44,47,55,56],[63,64,65,22,25,82,84,35,37,36,45,60,61,62,69,13],[18,78,83,29,111,112,53,54,59,68,72,74,77,85,86,87],[88,90,91,92,103,109,124,127,30,38,34,73,75,76,80,81],[89,93,96,120,128,15,28,94,95,97,98,99,100,101,102,104],[105,106,107,108,110,113,114,115,116,117,118,119,121,122,123,125],[126,129,130,131,132,133,134,135,136,137,138,139]]
def s31_d_3 : List (List Nat) := [[w56,w5,w57,w58],[w6,w59,w30,w60],[w56,w5,w61,w62],[w63,w30,w60,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 4 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w6,w5,w57,w58,w64],[w65,w56,w5,w57,w29],[w66,w4,w56,w57,w29],[w6,w5,w59,w29,w30],[w4,w6,w59,w29,w60],[w67,w4,w6,w59,w29],[w2,w6,w62,w68,w64],[w69,w2,w6,w62,w64],[w6,w5,w61,w62,w64],[w65,w56,w5,w62],[w65,w6,w5,w70,w62],[w66,w4,w56,w5,w62],[w71,w4,w56,w5,w62],[w4,w6,w5,w62,w72],[w73,w4,w5,w70,w62],[w0,w56,w5,w61,w29],[w0,w74,w5,w58,w64],[w0,w56,w5,w58],[w75,w4,w56,w5,w29],[w4,w6,w5,w76,w77],[w4,w78,w5,w76,w64],[w63,w5,w29,w30,w64],[w4,w63,w29,w60,w64],[w67,w4,w63,w29,w64],[w2,w6,w58,w79,w64],[w80,w2,w6,w58,w64],[w15,w4,w56,w61,w29],[w15,w4,w56,w5,w58],[w81,w4,w74,w5,w58],[w82,w4,w56,w5,w58],[w4,w83,w5,w58,w64],[w4,w84,w56,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 4) (nx := s31_x_3) (decHints s31_P 30 [0xa74b4b5b7b7b6b6b,0x76b1b4b27ecfceca,0x79bcbcb40d1b0b0b,0x2]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 32 = s31_d_4.length := rfl
def s31_d_5_0 : List (List Nat) := [[w4,w6,w5,w57,w62,w64],[w65,w6,w5,w57,w29,w64],[w4,w56,w5,w57,w29,w64],[w4,w6,w85,w57,w29,w64],[w66,w4,w6,w57,w29,w64],[w4,w6,w5,w86,w29,w64],[w87,w4,w6,w5,w29,w64],[w4,w6,w5,w88,w64],[w4,w6,w5,w59,w29],[w89,w4,w6,w5,w62,w64],[w2,w6,w5,w62,w64],[w65,w6,w5,w62,w64],[w4,w56,w5,w62,w64],[w4,w6,w90,w5,w62,w64],[w4,w6,w5,w62,w68,w64],[w69,w4,w6,w5,w62,w64],[w91,w4,w6,w5,w62,w64],[w4,w6,w85,w5,w62,w64],[w66,w4,w6,w5,w62,w64],[w4,w6,w5,w70,w62,w64],[w71,w4,w6,w5,w62,w64],[w4,w6,w5,w92,w29,w64],[w4,w6,w5,w93,w64],[w94,w4,w6,w85,w5,w29],[w0,w6,w5,w61,w29,w64],[w0,w6,w5,w58,w64],[w0,w65,w56,w5,w29],[w66,w0,w4,w56,w5,w29],[w4,w6,w5,w95,w29,w64],[w75,w4,w6,w5,w29,w64],[w96,w4,w6,w5,w29,w64],[w97,w4,w56,w5,w29,w64],[w4,w98,w6,w5,w76,w64],[w99,w4,w6,w5,w76,w64],[w4,w56,w6,w5,w76,w64],[w4,w6,w5,w100,w76,w64],[w101,w4,w6,w5,w76,w64],[w102,w4,w56,w6,w5,w29],[w4,w103,w6,w5,w29,w64],[w15,w4,w16,w5,w29,w64],[w4,w63,w5,w29,w64],[w4,w6,w5,w104,w64],[w66,w4,w6,w5,w105,w29],[w2,w6,w5,w58,w64],[w106,w4,w6,w5,w29,w64],[w107,w4,w9,w5,w29,w64],[w4,w6,w5,w61,w58,w64],[w4,w9,w6,w61,w29,w64],[w15,w4,w6,w61,w29,w64],[w4,w108,w6,w5,w29,w64],[w4,w56,w6,w5,w61,w29],[w109,w4,w6,w5,w58,w64],[w4,w9,w6,w5,w58,w64],[w15,w4,w6,w5,w58,w64],[w4,w74,w6,w5,w58,w64],[w82,w4,w6,w5,w58,w64],[w4,w56,w6,w5,w58],[w4,w6,w110,w5,w58,w64],[w4,w6,w5,w58,w79,w64],[w80,w4,w6,w5,w58,w64],[w111,w4,w6,w5,w58,w64],[w4,w6,w112,w5,w29,w64],[w4,w84,w6,w5,w29,w64],[w15,w65,w4,w56,w5,w29],[w4,w6,w5,w29,w113,w64],[w114,w4,w6,w5,w29,w64],[w115,w4,w6,w29,w60,w64],[w15,w4,w6,w5,w88,w64],[w15,w4,w6,w5,w59,w29],[w15,w4,w116,w5,w29,w64],[w15,w4,w6,w5,w117,w64],[w118,w4,w6,w5,w119,w29],[w118,w4,w116,w5,w29,w64],[w118,w4,w6,w5,w117,w64],[w4,w6,w5,w29,w117,w64],[w4,w6,w5,w117,w64],[w120,w4,w6,w5,w29,w64],[w118,w4,w6,w5,w121,w64],[w118,w4,w6,w29,w60,w64],[w67,w118,w4,w6,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5_0 : LevelN true s31_T 5 s31_d_5_0 := levelStep_fast (nl := 32) (nx := s31_x_4) (decHints s31_P 240 [0x934b004b7b7b6b23,0x3221e32fd1d3cb79,0xe20e36c2d8b79229,0xb979ec97c77db971,0xc9eb90b0bfcec97d,0x920b320b25b8b328,0xc7ceb23322b2db0f,0x6c331b8c20bc0f2e,0x9c9774d0e36b223d,0x77b500540e042277,0xb773d544577db1b7,0xb4eb4b7fb22779c1,0x874400f77d0f900f,0x7380e735d20f310f,0x4233227d6d773322,0x1c233233240c3d0c,0xc7730f2ae0f21b4d,0x71c70d1baa71b779,0xac732a29b6d3230f,0x1c0c7bcbc03b7d2a,0xcf1f2c82c83c882c,0x883cf1f2c3]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_1 : List (List Nat) := [[w15,w4,w56,w5,w119,w29],[w122,w4,w6,w5,w119,w29],[w4,w6,w119,w29,w60,w64],[w67,w4,w6,w119,w29,w64],[w66,w4,w6,w5,w119,w29],[w4,w6,w5,w29,w123,w64],[w124,w4,w6,w5,w29,w64],[w15,w66,w4,w56,w5,w29],[w66,w4,w116,w56,w5,w29],[w4,w6,w5,w29,w125,w64],[w126,w4,w6,w5,w29,w64],[w127,w4,w6,w29,w60,w64],[w66,w4,w63,w5,w29,w64],[w66,w4,w6,w5,w104,w64],[w66,w4,w6,w5,w117,w64],[w27,w4,w116,w5,w29,w64],[w4,w6,w5,w29,w128,w64],[w129,w4,w6,w5,w29,w64],[w4,w116,w6,w29,w60,w64],[w67,w4,w116,w6,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5_1 : LevelN true s31_T 5 s31_d_5_1 := levelStep_fast (nl := 32) (nx := s31_x_4) (decHints s31_P 13 [0x2c33c44003c83c30,0x2c]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5 : List (List Nat) := (s31_d_5_0 ++ s31_d_5_1)
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := (LevelN_append s31_l_5_0 s31_l_5_1)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 100 = s31_d_5.length := by decide +kernel
def s31_d_6 : List (List Nat) := [[w0,w4,w6,w5,w57,w29,w64],[w4,w6,w5,w57,w29,w64],[w130,w4,w6,w5,w29,w64],[w89,w0,w4,w6,w5,w29,w64],[w0,w4,w6,w5,w62,w64],[w4,w6,w5,w62,w64],[w131,w4,w6,w5,w29,w64],[w94,w4,w6,w5,w29,w64],[w2,w0,w6,w5,w29,w64],[w0,w65,w6,w5,w29,w64],[w0,w4,w56,w5,w29,w64],[w0,w4,w6,w85,w5,w29,w64],[w66,w0,w4,w6,w5,w29,w64],[w97,w4,w6,w5,w29,w64],[w4,w6,w5,w76,w64],[w102,w4,w6,w5,w29,w64],[w1,w4,w56,w6,w5,w29,w64],[w4,w16,w6,w5,w29,w64],[w132,w4,w6,w5,w29,w64],[w4,w6,w5,w105,w29,w64],[w2,w65,w6,w5,w29,w64],[w2,w15,w4,w6,w5,w29,w64],[w2,w4,w56,w6,w5,w29,w64],[w2,w66,w4,w6,w5,w29,w64],[w107,w4,w6,w5,w29,w64],[w65,w4,w6,w5,w61,w29,w64],[w4,w6,w5,w61,w29,w64],[w109,w65,w4,w6,w5,w29,w64],[w65,w4,w6,w5,w58,w64],[w4,w6,w5,w58,w64],[w65,w4,w9,w6,w5,w29,w64],[w15,w65,w4,w6,w5,w29,w64],[w65,w4,w56,w6,w5,w29],[w133,w4,w6,w5,w29,w64],[w115,w4,w6,w5,w29,w64],[w130,w15,w4,w6,w5,w29,w64],[w15,w17,w4,w6,w5,w29,w64],[w17,w4,w6,w5,w29,w64],[w118,w15,w4,w6,w5,w29,w64],[w118,w4,w6,w5,w29,w64],[w15,w4,w6,w5,w119,w29,w64],[w4,w6,w5,w119,w29,w64],[w15,w4,w56,w5,w29,w64],[w15,w66,w4,w6,w5,w29,w64],[w66,w4,w56,w6,w5,w29],[w134,w4,w6,w5,w29,w64],[w127,w4,w6,w5,w29,w64],[w132,w66,w4,w6,w5,w29,w64],[w66,w135,w4,w6,w5,w29,w64],[w135,w4,w6,w5,w29,w64],[w118,w66,w4,w6,w5,w29,w64],[w66,w4,w116,w6,w5,w29,w64],[w4,w116,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 100) (nx := s31_x_5) (decHints s31_P 1085 [0x5454334535b6b133,0x4540f40f5b7b5b5b,0x5b81dcb3340f4b45,0x5b370e38b00fd85b,0x30e03388332d2b38,0x5b2b2b799332b6c9,0xb30e233a2fdb3145,0x223229393822db36,0xe27c5e2790e23323,0xb50f0b50f1e2eb3,0x50f0b90b8c50f3e2,0xfb999c4d3dc0fb0f,0x10f160e300f99d0f,0xb63883320f1b3813,0xb915005400431b31,0x390d90d3380d9818,0x5344310e4165d663,0x27c2313315593225,0x5540e04227922932,0x443300322eb2337b,0x662255227d2336d3,0x94b50e054422660c,0x566590e06998c1b9,0x4422660c6791b91b,0xc1cb13e0f11b61c6,0x5338b30f3355d0a9,0x451134431cafb11d,0xe133700ac82b7854,0x5e23e11e212b7bc1,0x9701f702f7f0f1e1,0x300322f9912f5e17,0xe183b985005944ac,0xac161e13b911f331,0x4141711f0a01fbc4,0x784554338d778d33,0x74c7cc770060f84c,0x32f730e41e34c4c9,0x93883342f3b38dc3,0x19d93b3b7733b73,0x7749460f3399d01,0x385c98ad95c5c505,0x322557310e015c93,0x2270f23133173300,0x35cc454431e27755,0x377953074960f363,0x7133044035ad0500,0xfc3350058fc781bd,0x31f1330e621f7fc7,0xb5050339b6d0539b,0x4bd452f51f41f9b9,0x9b9b8dcdc33dc61f,0x2f71f3105dc50058,0x71f331f37373233b,0x7232232322322822,0xf6e270f5e27d0e27,0xf7d2f7c2f762f781,0x2fe2f780faa72f80,0x280faa80f13f03ff,0x141f21f41323f13e,0x533bd33f3350b81f,0x450091f0b62f151f,0xf1b7761f70e4650e,0x1b660c6756657772,0x11b691f6220071b7,0x3834c8455474431,0x5314c9338d117390,0x3f43f84004600635,0xcc50e163f661e185,0x532b83f60b73f40f,0x2b854451441332b3,0xb2b7932b73900383,0x390f60b93f6a1f02,0xb3fa3f80e6a0f355,0xf690f88e3fd3fc3f,0x382f41690f004ff3,0x4066010114f6535,0xf44f8b1f634f24f4,0xe019963c690f854,0x1f82f0e06cdcd441,0xc1f6cdcd44166169,0xfa1f4b1f04006cd6,0x92f0e4610e4177c1,0x616610061cdddd00,0x507443110edd6c1f,0xd11739003835c805,0x44011355315c9339,0x6116006874f64f80,0x4fdc94f650e184f6,0x440e33b3533badaa,0x3b1001833b850057,0xfab4f643b3b77933,0x92f016a0f4a0f6b1,0x40046a0fc4f65353,0xa1f610018e4fd4f8,0x5ff4f0e62c]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 53 = s31_d_6.length := by decide +kernel
def s31_d_7 : List (List Nat) := [[w0,w4,w6,w5,w29,w64],[w1,w4,w6,w5,w29,w64],[w2,w4,w6,w5,w29,w64],[w65,w4,w6,w5,w29,w64],[w4,w9,w6,w5,w29,w64],[w15,w4,w6,w5,w29,w64],[w4,w56,w6,w5,w29,w64],[w4,w6,w85,w5,w29,w64],[w66,w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 53) (nx := s31_x_6) (decHints s31_P 518 [0xcb4b37b6b13451e4,0xb3881e2fd21d2821,0x6c2e53e42d903068,0x422e41e5db5522e5,0x8c66eb1e21e47c2e,0xb0f14140e15151e2,0x881e1c0f211810e5,0x7e515e53d10100e1,0xe12117974d1e21e1,0xc743474b35151e24,0x309fb382e2820e59,0x26e512e56c5d0f90,0xe2110f711e500f55,0x19122122179720f1,0x743468b30e01e25d,0x8211cfb30c7d136d,0x50881e230f2e0f2,0xe0522e500f5e5db5,0xf0f01e26bc6ac53,0x50e11e022e01e21e,0x8d0b1e11e45102f1,0x11e4148d66ac0b4c,0x10100e180e1d1f18,0x1d1f117e411e401f,0x2b4b12fd1f660b4e,0xb1e41411f22f52b5,0x6cc60f80b1eab80,0xf2b11e442f32f06,0x2b66bc0b2b2b0b11,0x1abab11e4ad7e414,0xab660b70f1610bab,0xd1e47c450e6568b6,0xf0a1b1ba1b20f1b4,0x8616cc0e6164e0f0,0x4ad1e404086ed0e6,0xaededa44e04ed2e,0x19d66ebed2e0bd2e,0xc9da1e15121f150e,0x14131f140e11e0a5,0x1f1814e06e1f6a1e,0xe1e1f1101080e1e,0xb53bfb41f1e013e0,0x646cc61f52f51f53,0x1ebb8a0e081f71f4,0x5d3b13b668c0108a,0x170f611e0a3b3ba1,0xbbbb11e0bd06bb6a,0x6e010abb1]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
theorem s31_n_7 : 9 = s31_d_7.length := rfl
def s31_d_8 : List (List Nat) := [[w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 9) (nx := s31_x_7) (decHints s31_P 32 [0xcb1e854b57b5446b,0x8b1e84fd41d500,0x1e86c002d1e84]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 9 := lowSearch s31_B s31_l_8 (by decide +kernel)

def s32_T : Nat := 0x3b7a2a2a3b7a2a2a
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,16,24),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s32_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (0xcccc0000cccc0000,4,[0,2,3],false) := mkSlice (w := 18) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (0x5555000055550000,3,[1,2,3],false) := mkSlice (w := 16) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (0xf000f000f000f0,3,[0,1,4],false) := mkSlice (w := 4) s32_B s7_B s7_L (by decide +kernel)
def s32_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xff000000ff0000,4,[0,1,2],false),(0x5555000055550000,3,[1,2,3],false),(0xf000f000f000f0,3,[0,1,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(3,0,1),(1,0,3)]),(0,[(3,0,2)]),(0,[(1,0,2),(1,0,3)]),(0,[(1,0,2)]),(8,[(0,0,1)]),(0,[(1,0,3)]),(6,[(3,0,2)]),(7,[(1,0,2)]),(7,[(3,0,2)]),(7,[(2,1,2)]),(8,[(0,1,2)]),(6,[(0,1,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,5,9,11,13,17,19,20,21,22,24,25,27,28,29],[0,2,4,6,7,8,10,12,14,15,16,18,23,26,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x2,0x8,0x20,0x200,0x800,0x2000,0x20000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x8000000,0x10000000,0x20000000]
def s32_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x100,0x400,0x1000,0x4000,0x8000,0x10000,0x40000,0x800000,0x4000000,0x40000000,0x80000000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 23 23 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[1,5,4,3,0,8,2,6,9,7,10,16,12,23,26,28],[29,36,46,17,24,15,25,27,30,31,34,35,37,38,14,44],[45,47,32,33,39,43,48,49,50,18,40,41,42,53,54,55],[63,70,71,72,73,19,11,13,20,21,22,51,52,56,57,58],[59,60,61,62,64,65,66,67,68,69,74,75,76,77,78,79],[80]]
def s32_d_3 : List (List Nat) := [[w6,w5,w136,w30],[w137,w4,w5,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 2 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w1,w4,w6,w29,w138],[w139,w4,w6,w5,w29],[w122,w4,w31,w5,w29],[w140,w4,w31,w5,w29],[w122,w4,w31,w5,w30],[w141,w122,w4,w5,w30],[w6,w12,w5,w30,w64],[w4,w6,w5,w142,w64],[w4,w6,w5,w119,w30],[w140,w4,w6,w5,w30],[w4,w31,w5,w30,w143],[w4,w31,w5,w30,w144],[w140,w4,w31,w5,w30],[w145,w4,w31,w5,w64],[w4,w31,w5,w146,w64],[w141,w4,w147,w5,w64],[w148,w149,w4,w6,w5],[w122,w4,w150,w5,w29],[w151,w122,w4,w152,w5],[w151,w122,w4,w150,w5],[w122,w6,w12,w5,w29],[w153,w4,w6,w5,w29],[w122,w4,w6,w5,w48],[w154,w4,w6,w5,w29],[w122,w4,w155,w5,w29],[w4,w6,w5,w136,w29],[w124,w4,w6,w5,w119],[w4,w6,w5,w29,w156]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 2) (nx := s32_x_3) (decHints s32_P 9 [0xbabad8bab9b8b52b,0x2]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 28 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w89,w4,w6,w5,w29,w64],[w4,w6,w5,w62,w64],[w94,w4,w6,w5,w29],[w157,w4,w6,w5,w29,w64],[w4,w21,w6,w5,w29,w64],[w27,w4,w6,w5,w30,w64],[w27,w122,w4,w6,w5,w29],[w27,w4,w9,w5,w29,w64],[w97,w4,w6,w5,w29,w64],[w4,w6,w5,w76,w64],[w102,w4,w6,w5,w29],[w1,w4,w6,w29,w60,w64],[w67,w1,w4,w6,w29,w64],[w4,w6,w5,w13,w30,w64],[w122,w4,w6,w5,w13,w29],[w4,w9,w6,w13,w29,w64],[w4,w28,w6,w5,w29,w64],[w4,w16,w6,w5,w29,w64],[w4,w16,w5,w29,w64],[w4,w6,w5,w158,w64],[w4,w6,w5,w105,w29],[w11,w4,w6,w5,w29,w64],[w14,w4,w6,w5,w30,w64],[w14,w159,w4,w6,w5,w64],[w14,w122,w4,w6,w5,w29],[w14,w4,w9,w6,w29,w64],[w15,w14,w4,w6,w29,w64],[w122,w4,w6,w5,w29,w30],[w4,w31,w5,w29,w64],[w4,w6,w147,w5,w29,w64],[w122,w4,w6,w5,w30],[w4,w9,w6,w5,w30,w64],[w15,w4,w6,w5,w30,w64],[w4,w31,w6,w5,w30,w64],[w4,w31,w5,w30,w64],[w141,w4,w5,w30,w64],[w4,w6,w147,w5,w30,w64],[w145,w4,w6,w5,w30,w64],[w4,w6,w160,w5,w29,w64],[w4,w6,w5,w29,w161],[w159,w122,w4,w6,w5],[w162,w122,w4,w6,w5,w29],[w148,w122,w4,w6,w5,w29],[w163,w122,w4,w6,w5,w29],[w149,w122,w4,w6,w5],[w151,w122,w4,w6,w5,w29],[w151,w122,w4,w6,w5],[w122,w4,w9,w6,w5,w29],[w15,w122,w4,w6,w5,w29],[w122,w4,w6,w5,w29,w60],[w67,w122,w4,w6,w5,w29],[w4,w6,w12,w5,w29,w64],[w4,w25,w6,w5,w29,w64],[w4,w6,w5,w48,w64],[w4,w6,w5,w119,w29],[w164,w4,w6,w5,w29,w64],[w4,w155,w5,w29,w64],[w4,w6,w5,w29,w138]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 28) (nx := s32_x_4) (decHints s32_P 213 [0x211884428221100,0x18844282211003bd,0x838a32e13cd02b01,0x4028811442811008,0x72bbab729bb5169b,0xb518515227723bab,0x77c5eb5db215b4bc,0xc6b20cfb27cb8c27,0xc22c4bec2720e721,0x15852544126b2c2e,0xb85851b9c3c910e5,0xd3e5fc9589c1e50,0x55c4c81ac8b8551d,0x24c402ac5b96c87b,0x33aeb4cbc2a5cdda,0x76ced72247b00cca,0x3253fd7bdc5232b2,0x253]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 58 = s32_d_5.length := by decide +kernel
def s32_d_6 : List (List Nat) := [[w0,w4,w6,w5,w29,w64],[w27,w4,w6,w5,w29,w64],[w1,w4,w6,w5,w29,w64],[w4,w6,w5,w13,w29,w64],[w2,w4,w6,w5,w29,w64],[w14,w4,w6,w5,w29,w64],[w4,w6,w5,w29,w30,w64],[w4,w6,w5,w30,w64],[w165,w4,w6,w5,w29,w64],[w159,w4,w6,w5,w64],[w122,w4,w6,w5,w29],[w4,w9,w6,w5,w29,w64],[w15,w4,w6,w5,w29,w64],[w4,w6,w5,w29,w60,w64],[w67,w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 58) (nx := s32_x_5) (decHints s32_P 502 [0x129b2102b3316166,0xe10e6bb910e41100,0xb333b61669769672,0x74b0e6194490220c,0x1eb66133976db5b9,0xe41100127c2101b,0xe80cfb2e13318c81,0xc1c3ca6b31b0e311,0x43c0230336369c32,0xdfc30e633133ca34,0xe43300331d230330,0x38a31e13133ac830,0x220114c663b3388,0x1b7b5c31311b441b,0x2e02001b1bccbc6c,0x262600f270220dc5,0x202032310f02206,0x5c16b14b17124452,0x4d73d2d810b510e0,0x70b40f72230f20f7,0xb550b60f2250f75,0x3327662000b2520e,0xf520e4220b0270f,0xce00b00201100208,0xd515517b1a171715,0x89990f0e41e55e75,0xd0f8c0f58b0f8a0f,0x16c11c15b1915e0f,0x9597d96d5d512ddc,0x3b1f0f159d8d598b,0xe636d973dbc2cdb6,0x9676366944902200,0xe631301f39799776,0xe433003311f2300,0x637d974dcc321f93,0x331023fb9739730e,0x641f3720378d531f,0xf532031e03006363,0x766212a23443451,0x79d502a0c5442030,0x20e030027]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 15 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 15) (nx := s32_x_6) (decHints s32_P 33 [0xb04bcb3bbb9b662b,0x6fb8c2e47c0ebdb5,0x1c6b01e4076060c,0x7e4]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 0x7af82a887af82a88
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,11,15),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xffff0000ffff0000,7,[0,1,2,3],false) := mkSlice (w := 16) s33_B s12_B s12_L (by decide +kernel)
def s33_Z : List SliceD := [(0xffff0000ffff0000,7,[0,1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,7,9,11,13,19,20,21,22,23,25,27,28,29,30],[0,1,2,4,5,6,8,10,12,14,15,16,17,18,24,26,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x8,0x80,0x200,0x800,0x2000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s33_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x400,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x1000000,0x4000000,0x80000000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7 : List (List Nat) := [[w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x1cfe0]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 0x3bff2a883bff2a88
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,11,15),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s34_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s34_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s34_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s34_B s18_B s18_L (by decide +kernel)
def s34_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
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
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,7,9,11,13,16,17,18,19,20,21,22,23,24,25,27,28,29],[0,1,2,4,5,6,8,10,12,14,15,26,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x8,0x80,0x200,0x800,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000,0x20000000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x400,0x1000,0x4000,0x8000,0x4000000,0x40000000,0x80000000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 6 6 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1,3,2,4,6,5]]
def s34_d_4 : List (List Nat) := [[w4,w6,w5,w29,w166]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 1 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w4,w49,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 1) (nx := s34_x_4) (decHints s34_P 5 [0x40531]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 1 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 1) (nx := s34_x_5) (decHints s34_P 25 [0xe11e01e2131e11e2,0xe032e11e04645131,0x5]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 0xbaf8aa88baf8aa88
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s35_B s13_B s13_L (by decide +kernel)
def s35_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,7,9,11,13,15,19,20,21,22,23,25,27,28,29,31],[0,1,2,4,5,6,8,10,12,14,16,17,18,24,26,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x8,0x80,0x200,0x800,0x2000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x80000000]
def s35_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x1000000,0x4000000,0x40000000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_5 : List (List Nat) := [[w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x2e0]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 0x37ff228837ff2288
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,26,30),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s36_B s22_B s22_L (by decide +kernel)
def s36_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,7,9,13,16,17,18,19,20,21,22,23,24,25,26,28,29],[0,1,2,4,5,6,8,10,11,12,14,15,27,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x8,0x80,0x200,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000]
def s36_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x8000000,0x40000000,0x80000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_6 : List (List Nat) := [[w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x1efe0]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def s37_T : Nat := 0x26fe22aa26fe22aa
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,16,20),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s37_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s37_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s37_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s37_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s37_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s37_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s37_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SliceProp true s37_R s37_T (0xff000000ff000000,4,[0,1,2],false) := mkSlice (w := 24) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_9 : SliceProp true s37_R s37_T (0x5555000055550000,3,[1,2,3],false) := mkSlice (w := 16) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_10 : SliceProp true s37_R s37_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false) := mkSlice (w := 2) s37_B s7_B s7_L (by decide +kernel)
def s37_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xf000f000f000f00,4,[0,1,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xff000000ff000000,4,[0,1,2],false),(0x5555000055550000,3,[1,2,3],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false)]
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
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(3,0,1)]),(0,[(1,0,1),(1,0,2)]),(0,[(1,0,1)]),(7,[(0,0,2)]),(0,[(3,0,3),(1,0,2)]),(0,[(1,0,2)]),(6,[(3,0,2)]),(8,[(1,0,2)]),(7,[(2,0,2)]),(7,[(0,1,2)]),(6,[(0,1,2)]),(8,[(2,1,2)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,5,7,9,13,17,18,19,20,21,22,23,25,26,29],[0,2,4,6,8,10,11,12,14,15,16,24,27,28,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x2,0x8,0x20,0x80,0x200,0x2000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x20000000]
def s37_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x1000000,0x8000000,0x10000000,0x40000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 23 23 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[3,2,5,4,0,7,1,6,9,8,10,16,11,23,27,28],[29,30,36,43,46,17,24,14,25,26,31,33,13,39,47,32],[34,35,37,38,40,41,42,44,45,50,18,48,49,51,57,62],[63,70,71,72,73,19,12,15,20,21,22,52,53,54,55,56],[58,59,60,61,64,65,66,67,68,69,74,75,76,77,78,79],[80]]
def s37_d_3 : List (List Nat) := [[w6,w167,w13,w29],[w168,w4,w6,w13]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 2 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[w0,w4,w5,w169,w29],[w170,w4,w6,w5,w29],[w122,w4,w6,w5,w55],[w171,w4,w6,w5,w55],[w122,w4,w6,w55,w13],[w172,w122,w4,w6,w13],[w172,w4,w28,w6,w64],[w173,w4,w6,w55,w64],[w6,w174,w13,w29,w64],[w4,w175,w6,w29,w64],[w4,w6,w176,w13,w29],[w171,w4,w6,w13,w29],[w4,w6,w55,w13,w143],[w4,w6,w55,w13,w177],[w171,w4,w6,w55,w13],[w4,w6,w55,w178,w64],[w162,w148,w4,w6,w29],[w122,w4,w6,w5,w179],[w163,w122,w4,w6,w180],[w163,w122,w4,w6,w179],[w181,w4,w6,w5,w29],[w122,w4,w6,w5,w182],[w122,w6,w174,w5,w29],[w183,w4,w6,w5,w29],[w122,w4,w6,w184,w29],[w4,w6,w5,w185,w29],[w4,w6,w167,w5,w29],[w186,w4,w6,w176,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 2) (nx := s37_x_3) (decHints s37_P 9 [0xbcbadabcbbbab52b,0x2]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 28 = s37_d_4.length := rfl
def s37_d_5 : List (List Nat) := [[w4,w6,w57,w29,w64],[w187,w4,w6,w5,w29,w64],[w94,w4,w6,w5,w29],[w0,w4,w5,w24,w29,w64],[w15,w0,w4,w5,w29,w64],[w4,w6,w18,w13,w29,w64],[w122,w4,w6,w18,w5,w29],[w4,w49,w18,w5,w29,w64],[w4,w6,w188,w5,w29,w64],[w4,w6,w19,w29,w64],[w4,w6,w189,w5,w29,w64],[w4,w6,w189,w5,w64],[w4,w6,w190,w5,w29],[w191,w4,w6,w5,w29,w64],[w4,w192,w6,w5,w29,w64],[w27,w4,w6,w13,w29,w64],[w27,w14,w4,w6,w29,w64],[w27,w122,w4,w6,w5,w29],[w27,w4,w49,w5,w29,w64],[w193,w27,w4,w5,w29,w64],[w122,w4,w6,w5,w13,w29],[w4,w28,w6,w5,w29,w64],[w4,w6,w5,w55,w64],[w159,w4,w6,w13,w29,w64],[w122,w4,w6,w13,w29],[w4,w28,w6,w13,w29,w64],[w173,w4,w6,w13,w29,w64],[w4,w49,w6,w13,w29,w64],[w193,w4,w6,w13,w29,w64],[w4,w6,w55,w13,w29,w64],[w4,w6,w55,w13,w64],[w172,w4,w6,w13,w64],[w4,w16,w6,w5,w29,w64],[w4,w6,w5,w105,w29],[w14,w122,w4,w6,w29],[w194,w4,w6,w5,w29,w64],[w4,w6,w195,w29,w64],[w196,w4,w6,w5,w29],[w197,w4,w6,w5,w29,w64],[w159,w122,w4,w6,w5,w29],[w159,w4,w49,w6,w5,w64],[w162,w122,w4,w6,w5,w29],[w198,w122,w4,w6,w5,w29],[w148,w122,w4,w6,w29],[w163,w122,w4,w6,w5,w29],[w163,w122,w4,w6,w29],[w149,w122,w4,w6,w5,w29],[w122,w4,w6,w5,w24,w29],[w15,w122,w4,w6,w5,w29],[w122,w4,w49,w6,w5,w29],[w193,w122,w4,w6,w5,w29],[w199,w4,w6,w5,w29,w64],[w4,w6,w5,w182,w64],[w4,w6,w5,w169,w29],[w4,w6,w174,w5,w29,w64],[w4,w200,w6,w5,w29,w64],[w4,w6,w184,w29,w64],[w4,w6,w176,w5,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 28) (nx := s37_x_4) (decHints s37_P 213 [0xb122884408002211,0xa32e23082211bd12,0x6bb4108822448838,0x7070dbcb7009db52,0x3b528525cdebcb07,0x50c54c02fb6b5b4b,0x7b076b03b6c0775c,0xb4bfc0700e708c7c,0x525850544200fc05,0x288440800221120e,0xb85851b2c1c3102,0xcac3e59c9582c1e5,0x2dc9cc88b9ab855b,0xdd70048b1153c9b8,0xd038b0d5032b07cc,0x9b410dcfb05053e,0x33a0c9b1d0a3cfda,0xeca]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 58 = s37_d_5.length := by decide +kernel
def s37_d_6 : List (List Nat) := [[w0,w4,w6,w5,w29,w64],[w4,w6,w18,w5,w29,w64],[w3,w4,w6,w5,w29,w64],[w27,w4,w6,w5,w29,w64],[w4,w6,w5,w13,w29,w64],[w4,w6,w13,w29,w64],[w2,w4,w6,w5,w29,w64],[w14,w4,w6,w29,w64],[w37,w4,w6,w5,w29,w64],[w159,w4,w6,w5,w29,w64],[w122,w4,w6,w5,w29],[w4,w6,w5,w24,w29,w64],[w15,w4,w6,w5,w29,w64],[w4,w49,w6,w5,w29,w64],[w193,w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 58) (nx := s37_x_5) (decHints s37_P 509 [0x6211202b0211b233,0x2332db820e422bb6,0x31b0e321e83beb2e,0x100136b335b1ca4b,0x3231ca3441c366fb,0x30e63311304c0313,0x2336c830e4335c0c,0x122338838a31e23,0x321b441b7c667b10,0x1bbcac9c1b2c8c32,0xc10018b52e10111b,0x700101010101300c,0xc24b2044506606dc,0xc820b529b2720e18,0x50b2d77ec1d000d3,0xb020f7010f00f0b5,0x117570b0b0500b0,0x40076600b1030f03,0x10122110140f500e,0x72722c2a25ce10b1,0x1e71e51e73d52552,0x2060f02150f33266,0x2270f920e4226211,0x7b0e6997670e20e6,0xb944962100180f33,0xe49765d4d90e6279,0xf8b0f58a0f890f0,0xc25b2899e0f5d0fc,0x54d2923d523c8b29,0xab5959d998d57d6d,0x116d5f0f002103eb,0x1f70010101370e10,0x440411f50066060,0x54407660101120a0,0x107711017d510a3b,0x7ecac6b7b221f201,0x49631001668d95d6,0x6997679930e67794,0x3041f031662331f3,0xc351f930e4336311,0x7390e63739d972db,0x9]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_x_6 := toC16 s37_d_6
theorem s37_n_6 : 15 = s37_d_6.length := rfl
def s37_d_7 : List (List Nat) := [[w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 15) (nx := s37_x_6) (decHints s37_P 33 [0x15b4b3b1ebdbbb2b,0x5c10c2e44c66fb6b,0x76611e47c667b16c,0x7e4]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 8 := lowSearch s37_B s37_l_7 (by decide +kernel)

def s38_T : Nat := 0x5cfc00005cfc0000
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,28,29),(1,16,18),(2,16,20),(3,21,29),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s38_B s15_B s15_L (by decide +kernel)
def s38_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[18,19,20,21,22,23,26,27,28,30],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,24,25,29,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x40000000]
def s38_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x1000000,0x2000000,0x20000000,0x80000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 1 [0x0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 0x77fe77aa77fe77aa
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,16,20),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s39_B s16_B s16_L (by decide +kernel)
def s39_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,3,5,7,8,9,10,12,13,14,17,18,19,20,21,22,23,24,25,26,28,29,30],[0,2,4,6,11,15,16,27,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x2,0x8,0x20,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s39_QM : List Nat := [0x1,0x4,0x10,0x40,0x800,0x8000,0x10000,0x8000000,0x80000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_6 : List (List Nat) := [[w4,w6,w5,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [0x22fe0]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def stop_T : Nat := 0x3b7afff82a2a8888
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,19,23),(3,32,40),(4,1,17),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xffffffff00000000,9,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xff00ff00000000,7,[0,1,2,4],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xffff000000000000,6,[0,1,2,3],false) := mkSlice (w := 48) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xcccccccc00000000,6,[0,2,3,4],false) := mkSlice (w := 34) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xf000f000f000f0,6,[0,1,4,5],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,6,[1,2,4,5],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[1,2,3,4],false) := mkSlice (w := 33) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0x5555555555555555,5,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xf000f000f000f00,5,[0,1,4,5],false) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xf000f000f000f000,5,[0,1,4,5],false) := mkSlice (w := 12) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,5,[1,2,4,5],false) := mkSlice (w := 9) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,5,[0,2,3,5],false) := mkSlice (w := 18) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[0,2,4,5],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xff000000ff0000,5,[0,1,2,5],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xaa00aa00000000,5,[1,2,4],false) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[0,1,3,5],false) := mkSlice (w := 20) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],false) := mkSlice (w := 6) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0x5555555500000000,4,[1,2,3,4],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0x4444444444444444,4,[2,3,4,5],false) := mkSlice (w := 2) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,4,[0,2,4,5],false) := mkSlice (w := 10) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0x5555000055550000,4,[1,2,3,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xff000000ff000000,4,[0,1,2,5],false) := mkSlice (w := 24) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xcccc000000000000,4,[0,2,3],false) := mkSlice (w := 50) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xf000f0,4,[0,1,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xa000a000a000a0,4,[1,4,5],false) := mkSlice (w := 5) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xcc00cc00000000,4,[0,2,4],false) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xcc000000cc0000,4,[0,2,5],false) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0xf000f000,4,[0,1,4],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0xaa00aa00,4,[1,2,4],false) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xaa00aa,4,[1,2,4],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xa000a000a000a000,4,[1,4,5],false) := mkSlice (w := 13) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0xff000000000000,4,[0,1,2],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0x5555000000000000,3,[1,2,3],false) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0xc000c000c000c0,3,[0,4,5],false) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0x4444444400000000,3,[2,3,4],false) := mkSlice (w := 34) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0xf0000000f00000,3,[0,1,5],false) := mkSlice (w := 20) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffffffff00000000,9,[0,1,2,3,4],false),(0xffff0000ffff0000,8,[0,1,2,3,5],false),(0xff00ff00ff00ff,8,[0,1,2,4,5],false),(0xcccccccccccccccc,8,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false),(0xff00ff00ff00ff00,7,[0,1,2,4,5],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false),(0xff00ff00000000,7,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false),(0xffff000000000000,6,[0,1,2,3],false),(0xcccccccc00000000,6,[0,2,3,4],false),(0xf000f000f000f0,6,[0,1,4,5],false),(0xaa00aa00aa00aa,6,[1,2,4,5],false),(0xaaaaaaaa00000000,6,[1,2,3,4],false),(0x5555555555555555,5,[1,2,3,4,5],false),(0xf000f000f000f00,5,[0,1,4,5],false),(0xf000f000f000f000,5,[0,1,4,5],false),(0xaa00aa00aa00aa00,5,[1,2,4,5],false),(0xcccc0000cccc0000,5,[0,2,3,5],false),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0xf0f0f0f00000000,5,[0,1,3,4],false),(0xff000000ff0000,5,[0,1,2,5],false),(0xaa00aa00000000,5,[1,2,4],false),(0xf0f00000f0f00000,4,[0,1,3,5],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],false),(0x5555555500000000,4,[1,2,3,4],false),(0x4444444444444444,4,[2,3,4,5],false),(0xcc00cc00cc00cc00,4,[0,2,4,5],false),(0x5555000055550000,4,[1,2,3,5],false),(0xff000000ff000000,4,[0,1,2,5],false),(0xcccc000000000000,4,[0,2,3],false),(0xf000f0,4,[0,1,4],false),(0xa000a000a000a0,4,[1,4,5],false),(0xcc00cc00000000,4,[0,2,4],false),(0xcc000000cc0000,4,[0,2,5],false),(0xf000f000,4,[0,1,4],false),(0xaa00aa00,4,[1,2,4],false),(0xaa00aa,4,[1,2,4],false),(0xa000a000a000a000,4,[1,4,5],false),(0xff000000000000,4,[0,1,2],false),(0x5555000000000000,3,[1,2,3],false),(0xc000c000c000c0,3,[0,4,5],false),(0x4444444400000000,3,[2,3,4],false),(0xf0000000f00000,3,[0,1,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(3,[(2,0,1)]),(3,[(3,0,1)]),(0,[(0,0,1),(2,5,2)]),(3,[(3,0,4),(3,0,1)]),(38,[(0,0,1)]),(24,[(0,0,1),(1,0,1)]),(3,[(0,0,1),(3,5,3)]),(3,[(0,0,1),(3,5,4)]),(3,[(0,0,1)]),(1,[(0,0,1),(3,5,2)]),(0,[(0,0,1),(1,5,2)]),(0,[(0,0,1),(1,5,2),(0,0,4)]),(3,[(1,0,1)]),(0,[(0,0,1),(1,5,2),(0,1,4)]),(0,[(0,0,1),(1,5,2),(0,2,4)]),(1,[(0,0,1)]),(4,[(0,0,1),(1,5,4)]),(34,[(1,0,2)]),(24,[(3,0,1)]),(3,[(3,0,1),(3,0,2)]),(1,[(3,0,2),(3,5,1)]),(1,[(3,0,1),(0,5,2)]),(3,[(3,0,1),(3,1,3)]),(6,[(0,0,3)]),(3,[(3,0,3),(1,0,2)]),(6,[(3,0,3)]),(7,[(0,0,3),(0,1,3),(0,0,1)]),(0,[(0,0,1),(1,5,3),(0,1,4)]),(3,[(1,0,2)]),(24,[(0,0,2)]),(3,[(1,0,2),(0,5,3)]),(1,[(0,0,1),(1,5,3)]),(40,[(1,0,2)]),(0,[(0,0,1),(1,5,3)]),(3,[(3,0,4),(1,0,2)]),(0,[(0,0,1),(1,5,3),(0,0,4)]),(24,[(2,0,2)]),(13,[(3,0,3),(1,0,2)]),(0,[(0,0,1),(1,5,3),(0,2,4)]),(3,[(3,0,2),(3,0,4)]),(3,[(3,0,2)]),(0,[(0,0,1),(0,5,4)]),(0,[(0,0,4),(3,5,1)]),(3,[(0,0,3)]),(0,[(0,0,1),(3,5,4)]),(3,[(3,0,3),(3,0,4)]),(12,[(3,0,2)]),(3,[(3,0,3)]),(3,[(3,0,3),(0,1,3)]),(0,[(0,0,1)]),(1,[(0,0,1),(3,5,4)]),(3,[(3,0,4)]),(36,[(3,0,2)]),(3,[(3,0,4),(0,1,3)]),(0,[(0,0,4),(0,0,1)]),(0,[(0,0,4),(1,5,2),(0,0,1)]),(1,[(1,0,3)]),(0,[(0,0,4),(1,5,3),(0,0,1)]),(24,[(3,0,2)]),(0,[(0,0,4),(0,1,4),(0,0,1)]),(0,[(0,1,4),(0,0,1)]),(3,[(3,1,3)]),(3,[(0,1,3)]),(3,[(1,1,2),(2,5,0)]),(3,[(1,1,2)]),(7,[(0,1,2),(0,0,1)]),(3,[(1,1,2),(0,5,3)]),(24,[(1,0,1)]),(3,[(1,1,2),(0,5,4)]),(3,[(2,1,2)]),(0,[(0,2,4),(0,0,1)]),(33,[(0,0,1)]),(0,[(3,2,4),(0,0,1)]),(1,[(3,0,1)]),(0,[(3,0,1),(0,2,4)]),(0,[(0,0,2),(3,5,1)]),(3,[(0,0,1),(1,5,2)]),(1,[(0,0,2),(1,5,3)]),(5,[(0,1,3)]),(0,[(0,0,2),(1,5,3),(0,1,4)]),(0,[(0,0,2),(1,5,3)]),(0,[(0,2,4),(3,5,0)]),(1,[(0,0,2),(3,5,1)]),(1,[(0,0,2),(3,5,4)]),(1,[(0,0,2)]),(0,[(0,0,2),(3,5,4)]),(0,[(0,0,2)]),(4,[(0,1,3)]),(0,[(0,1,4),(0,0,2)]),(1,[(0,0,2),(1,2,3)]),(1,[(1,2,3),(0,5,4),(0,0,2)]),(1,[(2,2,3),(0,0,2)]),(3,[(0,0,1),(1,1,2)]),(3,[(1,1,2),(0,5,4),(0,0,1)]),(3,[(2,1,2),(0,0,1)]),(1,[(1,0,2),(0,5,1)]),(1,[(1,0,2)]),(3,[(1,0,1),(0,5,3)]),(1,[(2,0,2),(3,5,1)]),(11,[(0,1,2)]),(0,[(2,0,2),(3,5,1)]),(1,[(2,0,2)]),(3,[(2,0,1),(3,5,3)]),(0,[(2,0,2),(3,5,4)]),(0,[(2,0,2)]),(0,[(0,1,4),(2,0,2)]),(3,[(3,0,1),(0,5,3)]),(3,[(3,0,1),(3,5,3)]),(1,[(3,0,2)]),(1,[(1,0,3),(0,5,1)]),(1,[(1,0,3),(0,5,2)]),(3,[(1,0,2),(0,5,1)]),(1,[(2,0,3)]),(3,[(2,0,2)]),(3,[(0,0,3),(3,5,1)]),(3,[(0,0,3),(1,5,2)]),(1,[(3,0,1),(1,0,3)]),(1,[(3,0,1),(3,0,4)]),(1,[(3,0,1),(0,1,2)]),(0,[(2,0,2),(0,5,4)]),(1,[(3,0,4),(3,0,2)]),(38,[(0,1,2)]),(24,[(0,1,2),(1,1,2)]),(40,[(1,1,2)]),(24,[(1,1,2)]),(0,[(0,0,4),(1,5,2)]),(0,[(0,0,4),(1,5,2),(0,1,2)]),(0,[(0,0,4),(1,5,2),(0,1,4)]),(24,[(2,1,2)]),(1,[(3,0,2),(3,0,3)]),(1,[(3,0,2),(2,1,2)]),(0,[(0,0,4),(1,5,3)]),(1,[(3,0,4),(1,0,3)]),(0,[(0,0,4),(1,5,3),(0,1,2)]),(0,[(0,0,4),(1,5,3),(0,1,4)]),(1,[(3,0,3)]),(0,[(0,0,4)]),(3,[(0,0,3),(3,5,4)]),(1,[(3,0,4)]),(1,[(3,0,4),(0,1,2)]),(0,[(0,1,2),(0,0,4)]),(1,[(0,1,2)]),(33,[(0,0,2)]),(1,[(2,1,2)]),(0,[(2,1,2),(0,0,4)]),(0,[(0,1,4),(0,0,4)]),(1,[(1,2,3),(2,5,0)]),(1,[(1,2,3),(0,5,1)]),(1,[(1,2,3)]),(7,[(0,2,3),(0,0,3)]),(1,[(1,2,3),(0,5,4)]),(1,[(2,2,3)]),(0,[(0,1,2),(3,5,0)]),(0,[(0,1,2)]),(0,[(0,1,2),(3,5,4)]),(0,[(0,1,2),(1,2,3)]),(1,[(1,2,3),(0,5,4),(0,1,2)]),(0,[(2,1,2),(3,5,0)]),(0,[(2,1,2),(3,5,4)]),(0,[(2,1,2)]),(32,[(1,0,2)]),(32,[(2,1,2)]),(1,[(3,0,1),(3,5,2)]),(0,[(0,1,4)]),(1,[(2,1,2),(1,5,3)]),(0,[(2,1,2),(0,5,4)]),(1,[(2,1,2),(3,5,4)]),(0,[(0,1,4),(1,2,3)]),(36,[(0,1,2)]),(0,[(0,2,4),(1,2,3)]),(0,[(0,2,4)]),(0,[(0,2,4),(3,5,1)]),(0,[(3,2,4),(3,5,0)]),(0,[(3,2,4),(3,5,1)]),(0,[(3,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,11,15,17,19,21,25,27,29,35,36,37,38,39,40,41,42,43,44,45,46,47,49,51,52,53,54,56,57,59,60,61],[0,1,2,4,5,6,8,9,10,12,13,14,16,18,20,22,23,24,26,28,30,31,32,33,34,48,50,55,58,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x8,0x80,0x800,0x8000,0x20000,0x80000,0x200000,0x2000000,0x8000000,0x20000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000000,0x4000000000000,0x80000000000000,0x400000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 221 221 2147483647 33 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,9007199258935296,36028797035741184,144115188142964736,576460752571858944,1073741824,4294967298]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[14,8,4,12,5,6,15,11,18,1,28,19,3,34,13,2],[27,24,30,17,36,22,20,0,25,26,33,9,10,21,38,7],[16,69,23,32,42,29,75,61,31,44,89,124,133,47,40,66],[82,108,102,114,46,37,187,54,39,43,74,45,233,145,107,196],[58,154,95,182,222,70,238,55,71,130,223,224,239,160,93,110],[147,221,225,232,237,56,35,119,132,50,226,235,241,242,76,96],[199,209,216,229,236,240,243,248,250,167,169,254,258,259,263,41],[295,297,305,306,307,310,183,189,100,142,194,230,234,244,245,246],[247,251,252,253,255,257,260,261,262,264,79,77,269,280,101,309],[316,122,331,332,177,87,88,115,127,186,200,217,104,227,231,249],[256,49,64,268,271,272,274,92,284,285,288,298,299,303,105,308],[311,314,317,321,328,335,153,155,161,346,347,348,349,350,357,360],[166,379,174,381,404,90,97,116,134,184,62,228,52,67,266,270],[275,276,277,279,281,283,286,287,291,293,98,296,300,301,312,313],[315,320,323,324,144,330,336,344,345,353,354,356,382,385,387,395],[411,431,214,433,106,191,197,265,267,282,94,289,290,294,302,304],[319,112,322,327,329,333,334,337,338,339,340]]
def stop_d_4 : List (List Nat) := [[w65,w56,w5,w29,w201],[w0,w56,w5,w29,w202],[w203,w204,w56,w5,w29],[w205,w204,w206,w5,w29],[w207,w204,w56,w5,w208]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 5 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w209,w4,w6,w29,w201,w64],[w65,w56,w5,w57,w29,w210],[w0,w65,w206,w5,w62,w211],[w65,w56,w5,w62,w210],[w212,w0,w65,w5,w62,w211],[w65,w6,w5,w70,w62,w210],[w73,w4,w5,w70,w62,w210],[w4,w6,w5,w29,w213,w64],[w94,w4,w6,w85,w29,w214],[w94,w4,w6,w85,w215,w216],[w0,w56,w5,w61,w29,w217],[w0,w74,w5,w58,w64,w217],[w0,w65,w206,w5,w58,w211],[w0,w56,w5,w58,w217],[w218,w0,w65,w5,w58,w211],[w0,w65,w56,w5,w117,w211],[w0,w65,w56,w5,w208,w29],[w0,w65,w219,w5,w29,w211],[w0,w65,w56,w5,w29,w214],[w65,w6,w5,w29,w201,w64],[w0,w6,w5,w29,w202,w64],[w4,w56,w5,w29,w201,w64],[w4,w6,w85,w29,w201,w64],[w4,w9,w6,w29,w201,w64],[w73,w4,w5,w29,w201,w64],[w203,w4,w56,w5,w29,w220],[w205,w4,w206,w5,w29,w220],[w205,w4,w206,w5,w29,w144],[w205,w4,w206,w5,w29,w221],[w107,w4,w9,w29,w214,w64],[w107,w4,w9,w215,w216,w64],[w222,w4,w6,w29,w202,w64],[w81,w4,w74,w5,w58,w217],[w4,w9,w6,w29,w202,w64],[w4,w56,w6,w5,w29,w202],[w81,w4,w6,w5,w29,w202],[w4,w6,w85,w29,w202,w64],[w4,w6,w223,w29,w214,w64],[w224,w4,w6,w29,w214,w64],[w4,w9,w225,w29,w214,w64],[w207,w4,w56,w5,w208,w220],[w4,w226,w6,w29,w214,w64],[w227,w4,w6,w29,w214,w64],[w4,w6,w85,w29,w214,w228]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 5) (nx := stop_x_4) (decHints stop_P 49 [0x1ea3cbcac330dffb,0x72bc5dac3e9c5dbc,0x16fbc1ea3cbcacbc,0x61f1edb16fac3e9c,0xf90fdddd61f6b90f,0x20e01ff0f330df61,0x8a0df90f8a0dffb7,0x71f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 44 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w229,w4,w6,w29,w64,w211],[w230,w209,w4,w6,w29,w64,w211],[w209,w0,w4,w6,w29,w214,w64],[w94,w4,w6,w85,w57,w29,w211],[w94,w4,w6,w5,w86,w29,w211],[w0,w65,w56,w5,w57,w29,w211],[w4,w6,w5,w86,w29,w64,w210],[w4,w6,w5,w88,w64,w210],[w89,w4,w6,w59,w29,w211],[w4,w6,w5,w59,w29,w210],[w89,w229,w4,w6,w29,w64,w211],[w231,w187,w4,w6,w5,w64,w211],[w231,w232,w4,w6,w5,w29,w64],[w187,w233,w4,w6,w5,w64,w211],[w94,w233,w4,w6,w5,w29,w211],[w232,w233,w4,w6,w5,w29,w64],[w89,w4,w6,w5,w62,w64,w210],[w89,w232,w4,w6,w5,w62,w64],[w89,w187,w232,w4,w6,w5,w64],[w89,w187,w4,w6,w85,w64,w211],[w107,w89,w4,w5,w29,w64,w211],[w89,w234,w4,w6,w5,w29,w64],[w89,w94,w4,w6,w85,w29,w211],[w89,w232,w4,w6,w5,w216,w64],[w235,w89,w232,w4,w6,w5,w64],[w89,w236,w232,w4,w6,w5,w64],[w237,w89,w232,w4,w6,w5,w64],[w89,w232,w4,w6,w85,w29,w64],[w66,w89,w232,w4,w6,w29,w64],[w89,w0,w65,w56,w5,w29,w211],[w89,w4,w6,w5,w238,w64,w211],[w239,w89,w4,w6,w5,w29,w64],[w94,w4,w6,w5,w29,w70,w211],[w0,w65,w56,w5,w29,w62,w211],[w0,w65,w6,w5,w29,w70,w211],[w131,w4,w31,w5,w62,w64,w211],[w94,w4,w31,w5,w62,w64,w211],[w94,w4,w6,w85,w5,w62,w211],[w94,w4,w6,w5,w70,w62,w211],[w0,w65,w31,w5,w62,w64,w211],[w0,w65,w56,w5,w62,w211],[w0,w65,w6,w5,w70,w62,w211],[w0,w4,w206,w5,w62,w64,w211],[w140,w0,w4,w5,w62,w64,w211],[w212,w0,w4,w5,w62,w64,w211],[w4,w6,w5,w95,w62,w64,w211],[w4,w6,w5,w70,w62,w64,w210],[w240,w187,w4,w6,w5,w64,w211],[w187,w94,w4,w6,w85,w5,w211],[w187,w0,w65,w56,w5,w211],[w240,w94,w4,w6,w5,w29,w211],[w240,w232,w4,w6,w5,w29,w64],[w4,w6,w5,w93,w64,w210],[w107,w240,w4,w5,w29,w64,w211],[w4,w6,w5,w92,w29,w64,w241],[w240,w242,w4,w6,w5,w64,w211],[w240,w234,w4,w6,w5,w29,w64],[w4,w6,w5,w93,w64,w241],[w243,w4,w6,w5,w29,w64,w211],[w131,w4,w6,w5,w29,w214,w64],[w94,w232,w4,w6,w85,w5,w29],[w94,w4,w6,w85,w5,w29,w210],[w109,w94,w4,w6,w5,w29,w211],[w244,w4,w6,w5,w29,w64,w211],[w94,w4,w6,w85,w29,w60,w211],[w94,w4,w6,w5,w29,w138,w211],[w94,w4,w6,w5,w29,w214,w64],[w67,w94,w4,w6,w85,w29,w211],[w94,w4,w6,w85,w215,w29,w211],[w245,w94,w4,w6,w85,w29,w211],[w94,w4,w6,w85,w5,w216,w211],[w235,w94,w4,w6,w85,w5,w211],[w232,w0,w65,w56,w5,w29],[w232,w4,w6,w5,w95,w29,w64],[w232,w75,w4,w6,w5,w29,w64],[w237,w232,w4,w56,w6,w5,w64],[w109,w232,w4,w6,w5,w29,w64],[w0,w65,w56,w5,w61,w29,w211],[w109,w0,w65,w56,w5,w29,w211],[w0,w65,w74,w5,w29,w64,w211]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 44) (nx := stop_x_5) (decHints stop_P 199 [0xb62beb2e1f4b5b5b,0xfdbcb22be1f61f2,0xb5c5c3e5ba7b7b09,0xb1e5bf30dff8f3e5,0xd05b4c0b6cb60e0c,0x840df9b2ccb6b3c2,0xbb6b9b6cac86c33,0xcaa0faaf0f6b3ac4,0xa01f9ca9ba3a9b32,0x71ff0f1ea32c9b3a,0xf0ff1fac9c9c3c3c,0x3350df3cf0fbcdc3,0x6f6bbcf1f71f5ddc,0xc9c0e9b330ea9b72,0xa37c7c32c7c2c7c2,0xe5b9b3caa32c2c3a,0x9f4c426cb0b4b4b7,0x4c62282f24b000b0,0xc704f7204f2282f4,0xca1c9c9c3b3b0ea8,0xc3baa3ba8c3b1ca1,0xc0b5b6b6baa3b1c1,0x6cac4d36fdb9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w0,w65,w56,w5,w29,w58,w211],[w0,w65,w74,w5,w58,w64,w211],[w0,w65,w56,w5,w58,w211],[w0,w65,w6,w5,w146,w58,w211],[w246,w0,w65,w56,w5,w211],[w239,w0,w65,w56,w5,w29],[w0,w65,w247,w56,w5,w29,w211],[w118,w0,w65,w56,w5,w29,w211],[w0,w65,w56,w5,w29,w60,w211],[w67,w0,w65,w56,w5,w29,w211],[w0,w65,w155,w5,w29,w64,w211],[w0,w65,w6,w5,w29,w138,w211],[w0,w65,w6,w5,w29,w214,w64],[w0,w4,w56,w5,w117,w64,w211],[w0,w4,w56,w5,w208,w29,w64],[w0,w4,w219,w5,w29,w64,w211],[w0,w4,w56,w5,w29,w214,w64],[w248,w4,w6,w5,w29,w64,w211],[w230,w4,w6,w85,w29,w64,w211],[w249,w0,w4,w5,w29,w64,w211],[w0,w4,w6,w85,w29,w214,w64],[w0,w4,w6,w5,w29,w201,w64],[w4,w6,w5,w29,w201,w64],[w4,w6,w5,w95,w29,w64,w210],[w235,w4,w6,w5,w95,w64,w211],[w75,w4,w6,w5,w29,w64,w210],[w250,w4,w56,w6,w5,w29,w64],[w1,w4,w56,w6,w29,w214,w64],[w4,w103,w6,w215,w29,w64,w211],[w235,w4,w103,w6,w5,w64,w211],[w139,w251,w4,w6,w5,w29,w211],[w252,w251,w4,w5,w29,w64,w211],[w251,w4,w6,w5,w253,w64,w211],[w203,w251,w4,w6,w5,w29,w64],[w139,w11,w4,w56,w5,w29,w211],[w252,w4,w254,w56,w5,w29,w211],[w203,w4,w56,w6,w5,w29,w64],[w205,w4,w206,w6,w5,w29,w64],[w205,w4,w206,w31,w5,w29,w64],[w205,w4,w206,w6,w5,w29,w146],[w246,w240,w4,w6,w5,w64,w211],[w239,w240,w4,w6,w5,w29,w64],[w4,w6,w5,w93,w64,w217],[w109,w234,w4,w6,w5,w29,w64],[w131,w4,w6,w5,w146,w58,w211],[w255,w246,w4,w6,w5,w64,w211],[w255,w239,w4,w6,w5,w29,w64],[w107,w4,w9,w61,w29,w64,w211],[w107,w4,w108,w5,w29,w64,w211],[w107,w256,w4,w5,w29,w64,w211],[w107,w109,w4,w9,w29,w64,w211],[w107,w4,w74,w5,w29,w64,w211],[w107,w4,w9,w5,w58,w64,w211],[w107,w4,w74,w5,w58,w64,w211],[w107,w4,w6,w5,w146,w58,w211],[w107,w246,w4,w9,w5,w64,w211],[w107,w239,w4,w9,w5,w29,w64],[w107,w4,w9,w5,w29,w64,w217],[w107,w4,w9,w29,w60,w64,w211],[w67,w107,w4,w9,w29,w64,w211],[w107,w4,w9,w215,w29,w64,w211],[w245,w107,w4,w9,w29,w64,w211],[w107,w4,w9,w5,w216,w64,w211],[w235,w107,w4,w9,w5,w64,w211],[w257,w4,w6,w5,w29,w64,w211],[w107,w4,w155,w5,w29,w64,w211],[w107,w4,w6,w5,w29,w214,w64],[w258,w4,w6,w29,w64,w211],[w259,w222,w4,w6,w29,w64,w211],[w222,w65,w4,w6,w29,w214,w64],[w4,w108,w6,w5,w29,w64,w217],[w109,w4,w63,w29,w64,w211],[w4,w63,w5,w29,w64,w217],[w4,w6,w5,w104,w64,w217],[w109,w258,w4,w6,w29,w64,w211],[w246,w256,w4,w6,w5,w64,w211],[w239,w256,w4,w6,w5,w29,w64],[w109,w4,w6,w5,w58,w64,w217],[w109,w239,w4,w6,w5,w58,w64],[w109,w246,w239,w4,w6,w5,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 44) (nx := stop_x_5) (decHints stop_P 277 [0xac86c33840df9b7c,0x9b3a7c7daa10f81f,0xca9ba3a9b31ea37c,0x3c3c02f10faa14f9,0x9baa10f6b3ac9c9c,0xc2c7c2c9c0e9b33a,0x2c2c3aa37c7c32c7,0x3b3ba8caa9b3caa3,0xc0c3ba0e0ca9c9c,0xb6baa3ba8c3baa3b,0xa6ca4deb6cdb6c86,0xf32c891f8c9b92f,0xf2c32c2b88c11f8b,0xb12fa2fdbb0f7cb0,0xbdb92fdb8b6b11f6,0xb22f8bb0fdb591fd,0x7c0bcb4b1b6b11fd,0x2fdbfbb2f76db6fb,0xd0bdd3cf8f61f2b8,0xf8f24f3ca2f1e3cd,0x3cdd34f22f0e3cdd,0xddf8fb2ff8f170df,0x80df672b6a3cdd3c,0xcbcb9c0bcb20f9c8,0xf1b90bbbcbbbbc4b,0xdbb3b54f0bbbcb44,0xe5b46fddbb3bc2fd,0xcb00cbcb2bb6b9b3,0x7264f22d2f200740,0xbd2f44c6224b764f,0x2b62bdb2e2f4b5b5,0x1e5b5c5c2be2f74f,0x5b0ea03e5bf2ff2f,0x3e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w109,w246,w4,w9,w6,w64,w211],[w109,w239,w4,w6,w5,w216,w64],[w235,w109,w239,w4,w6,w5,w64],[w109,w260,w239,w4,w6,w5,w64],[w261,w109,w239,w4,w6,w5,w64],[w109,w239,w4,w9,w6,w29,w64],[w15,w109,w239,w4,w6,w29,w64],[w109,w4,w6,w5,w262,w64,w211],[w4,w6,w112,w5,w58,w64,w211],[w4,w74,w6,w5,w58,w64,w217],[w65,w4,w206,w6,w5,w58,w211],[w218,w65,w4,w6,w5,w58,w211],[w263,w65,w4,w6,w5,w58,w211],[w239,w4,w6,w112,w5,w29,w64],[w239,w4,w84,w6,w5,w29,w64],[w261,w239,w4,w56,w6,w5,w64],[w4,w6,w112,w5,w29,w64,w217],[w235,w4,w6,w112,w5,w64,w211],[w259,w4,w9,w6,w29,w64,w211],[w65,w4,w9,w6,w29,w214,w64],[w4,w84,w6,w5,w29,w64,w217],[w65,w4,w56,w6,w5,w117,w211],[w65,w4,w56,w6,w5,w208,w29],[w65,w4,w219,w6,w5,w29,w211],[w65,w4,w56,w6,w5,w29,w214],[w264,w4,w6,w5,w29,w64,w211],[w265,w65,w4,w6,w5,w29,w211],[w65,w4,w6,w5,w29,w202,w64],[w4,w6,w5,w29,w202,w64],[w4,w6,w223,w29,w60,w64,w211],[w67,w4,w6,w223,w29,w64,w211],[w133,w4,w6,w29,w214,w64],[w115,w266,w4,w5,w29,w64,w211],[w224,w4,w6,w29,w60,w64,w211],[w67,w224,w4,w6,w29,w64,w211],[w115,w4,w6,w29,w214,w64,w211],[w115,w4,w6,w29,w214,w64],[w267,w4,w9,w6,w29,w214,w64],[w107,w4,w56,w5,w93,w64,w211],[w107,w94,w4,w56,w5,w29,w211],[w107,w234,w4,w56,w5,w29,w64],[w118,w240,w4,w6,w29,w64,w211],[w94,w4,w56,w6,w5,w93,w211],[w234,w4,w56,w6,w5,w93,w64],[w94,w234,w4,w56,w6,w5,w29],[w268,w234,w4,w56,w6,w5,w64],[w234,w4,w247,w6,w5,w29,w64],[w131,w4,w6,w5,w117,w64,w211],[w131,w4,w6,w5,w208,w29,w64],[w269,w162,w6,w5,w29,w64,w211],[w127,w115,w4,w56,w5,w29,w211],[w207,w4,w56,w6,w5,w208,w64],[w270,w4,w6,w5,w29,w214,w64],[w271,w4,w56,w5,w29,w214,w64],[w267,w4,w56,w6,w5,w29,w214],[w4,w226,w6,w29,w60,w64,w211],[w134,w4,w6,w29,w214,w64],[w227,w4,w6,w29,w60,w64,w211],[w127,w4,w6,w29,w214,w64,w211],[w127,w4,w6,w29,w214,w64],[w271,w4,w6,w85,w29,w214,w64],[w4,w6,w5,w29,w214,w228,w64],[w4,w225,w6,w5,w29,w214,w64],[w67,w4,w226,w6,w29,w64,w211],[w67,w227,w4,w6,w29,w64,w211],[w127,w4,w272,w6,w5,w29,w211]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 44) (nx := stop_x_5) (decHints stop_P 209 [0x6b3c05b4c0b6cb60,0xfbcac384f6bbc81f,0xb5d02f16fac33c10,0x2febeb6fb2c9c0b5,0x2feb8b2bfb03f76d,0x8bb0feb591febeb9,0xbcb94b6b11f94feb,0xfdd0bdd3cf2f74f0,0x3cddf2f03f2e3c12,0xfaa0df3cdd56f94f,0x3cdd3cddf2fa4ff2,0x3febeb6226613f0e,0x2b62b6eb2b6ebeb1,0x2223feb6ed23f4b6,0xdebeb6ebed0e6eb6,0x8a476b4feb6ed6e,0x403c9c0b5ba0aa4a,0x875c0b3bbbfc0df7,0xb0b4c4c4f0bfc0df,0x6d4fdb66d4feb0bd,0x2b62bdbdb2b622db,0xfdb600f33f4b6db6,0xf00f622db0e633,0xdb766db600fdbdb6,0xb4f44c44ce4fe4f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 226 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w4,w6,w5,w273,w64,w211],[w274,w0,w4,w6,w5,w29,w64],[w209,w4,w6,w57,w29,w64,w211],[w187,w209,w4,w6,w5,w64,w211],[w232,w209,w4,w6,w5,w29,w64],[w209,w0,w4,w6,w29,w60,w64,w211],[w67,w209,w0,w4,w6,w29,w64,w211],[w275,w4,w6,w5,w29,w64,w211],[w274,w4,w6,w5,w29,w64],[w131,w4,w6,w5,w57,w29,w64,w211],[w94,w4,w6,w5,w57,w29,w64,w211],[w232,w0,w4,w6,w5,w57,w29,w64],[w0,w65,w6,w5,w57,w29,w64,w211],[w0,w4,w56,w5,w57,w29,w64,w211],[w0,w4,w6,w85,w57,w29,w64,w211],[w0,w4,w6,w5,w86,w29,w64,w211],[w0,w4,w16,w5,w29,w64,w211],[w0,w4,w6,w5,w88,w64,w211],[w0,w4,w6,w5,w59,w29,w211],[w0,w4,w6,w5,w276,w29,w64],[w130,w89,w4,w6,w29,w64,w211],[w231,w0,w4,w6,w5,w29,w64,w211],[w0,w233,w4,w6,w5,w29,w64,w211],[w89,w0,w4,w6,w5,w62,w64,w211],[w89,w187,w0,w4,w6,w5,w64,w211],[w89,w187,w4,w6,w5,w64,w211],[w89,w131,w4,w6,w5,w29,w64,w211],[w89,w94,w4,w6,w5,w29,w64,w211],[w89,w277,w4,w6,w5,w29,w64,w211],[w89,w0,w4,w6,w5,w29,w64,w210],[w89,w232,w0,w4,w6,w5,w29,w64],[w89,w232,w4,w6,w5,w29,w64,w211],[w89,w232,w4,w6,w5,w29,w64],[w89,w0,w65,w6,w5,w29,w64,w211],[w122,w89,w0,w6,w5,w29,w64,w211],[w89,w0,w4,w56,w5,w29,w64,w211],[w89,w0,w4,w278,w5,w29,w64,w211],[w89,w0,w4,w6,w85,w29,w64,w211],[w66,w89,w0,w4,w6,w29,w64,w211],[w89,w0,w4,w6,w5,w216,w64,w211],[w235,w89,w0,w4,w6,w5,w64,w211],[w233,w4,w6,w5,w29,w64,w211],[w2,w89,w4,w6,w29,w64,w211],[w89,w65,w4,w6,w5,w29,w64,w211],[w66,w89,w4,w6,w29,w64,w211],[w131,w4,w6,w5,w29,w62,w64,w211],[w94,w4,w6,w5,w29,w62,w64,w211],[w0,w65,w6,w5,w29,w62,w64,w211],[w0,w4,w56,w5,w29,w62,w64,w211],[w0,w4,w6,w5,w29,w70,w64,w211],[w131,w4,w6,w5,w62,w64,w211],[w94,w4,w6,w5,w62,w64,w211],[w0,w4,w6,w5,w62,w64,w210],[w232,w0,w4,w6,w5,w62,w64],[w232,w4,w6,w5,w62,w64],[w0,w65,w6,w5,w62,w64,w211],[w122,w0,w6,w5,w62,w64,w211],[w0,w4,w31,w5,w62,w64,w211],[w0,w4,w56,w5,w62,w64,w211],[w0,w4,w6,w85,w5,w62,w64,w211],[w0,w4,w6,w5,w70,w62,w64,w211],[w65,w4,w6,w5,w62,w64,w211],[w0,w4,w6,w5,w29,w279,w64],[w187,w131,w4,w6,w5,w64,w211],[w187,w94,w4,w6,w5,w64,w211],[w187,w232,w0,w4,w6,w5,w64],[w187,w232,w4,w6,w5,w64],[w187,w0,w65,w6,w5,w64,w211],[w187,w0,w4,w56,w5,w64,w211],[w187,w0,w4,w6,w85,w5,w64,w211],[w107,w0,w4,w5,w29,w64,w211],[w240,w0,w4,w6,w5,w29,w64,w211],[w0,w4,w6,w5,w93,w64,w211],[w234,w0,w4,w6,w5,w29,w64],[w94,w131,w4,w6,w5,w29,w211],[w232,w131,w4,w6,w5,w29,w64],[w107,w131,w4,w5,w29,w64,w211],[w131,w4,w6,w5,w92,w29,w64,w211],[w240,w131,w4,w6,w5,w29,w64,w211],[w131,w4,w6,w5,w29,w93,w64,w211]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 226) (nx := stop_x_6) (decHints stop_P 1523 [0x30e430105c18b0e0,0xabab007b07b04b8b,0xe8b0e08b0bbbb00,0xcb1cab08b0e5ba7b,0x1a0e01e5b01c1c0b,0xb00b0b00660010fb,0x7ba3c7b0e0a07b07,0x7b0e061f2b0a0e0a,0xb2b5c02b1e5b6600,0x7c02b0a0e05b5b2,0xe5b0b0b00e4c007b,0xa0e01e5b030df00,0xb0b00bbbb0066f,0x2beb2e1fe1f7b07b,0xf2be1fab90f62b63,0xab2b62bed212b3f0,0x9917b992b0990e1f,0xbcbcb0b114b444b1,0xabab1e167b19f000,0xb61e11e0b00b0b06,0x1e1a0a01e0b1e60,0xf1e61e17b07b0606,0x201e65e1a7ba530d,0x917b2fba1f75cc0f,0x6f00a1f871f01f82,0xbf1f930dfdbfbad6,0x5c100f1fb30dfdbd,0xdb0fbc30df01fdb7,0xfb26f71fdb75c19,0xb0e02201b2cb21b0,0x337b01b0eb1b0e0d,0x1e5b2b2b5b5ba7b,0xb730e43762208b0e,0x9f5b007b0db04,0x7b0e8b0e08b0bbbb,0xe200a0e08b0e5ba,0x5c077b0db082f2b0,0xb0004f5b0077005c,0x2ba7b7b0e0eb0fb5,0xe01e5b2b2b5b5ba,0x1c0cb5b1c02b220a,0xb077005c5c071c0b,0x5b5b7b0e0eb07b0d,0x1f36f05b5ba7ba2b,0xc0082f7b2e0a0e06,0xfab81f6db1e5b5c5,0x2fc0f14f6292b010,0xf91f2b005c92fab0,0x2b4b11f76f0067b0,0x1f00377307704b8b,0xb4c4c0b14f7c7c8,0x2b140df0076f0e2b,0xb2b60112fdb2ba2f,0xf17b02f8298122fa,0xa1f66f2b6a1fb2,0xf00abfb66f76f91f,0xc1c0b2cb1c111fb0,0xb34f24f62b15b0b1,0xb1c3b3b1c0b1c1c0,0xbbbbb0b003b1c1c3,0xf5b5b92f7b7b10f0,0xc2f66f66f0054f44,0xd2fc0f2bd2f2d46f,0xb2fc0fa2f60102ab,0x46fab2b6200c2fab,0xfab2b64f5b61c3c7,0x34fab5b67676f24,0x199129f1b1b4d022,0xbcbcb0b114b444b,0x227b0a00e106ab11,0xd001db1b6abab116,0x7b74fab2b60112f2,0x991611440df2b001,0xbb6b7c34436abab1,0xfa0f3494b34436ca,0xf35336b32c884fd0,0xdfdc9b3894f3303,0x9309b486c3303f94,0x6c94fbbbc84fdc4b,0xb0605c0a1e032f1b,0xbb006b6b007b07c9,0xc303305b5ba56fbb,0x344365c5c632c2,0xa0fa4f00bb6b6bbb,0xc7b23f7b13f7ba0f,0xf0e40df06b0e09c9,0x6b07b07b04c6b0f4,0xba7b0e6b0e06b0bb,0xe05b6b5b6b6b04e6,0xb6b0b0f0ad06b0,0x6b3c7b0e0a07b07b,0xb0b6ebb0bbbb0a7b,0x6b06b02ebb0bbbb,0xb06b0bb0bb06b06b,0x50df3ebbaadaad6,0xad7b7bad1ebba7ba,0xb01e300a0f001ebb,0x2c0e0150df6b0e07,0x4f7ba3b4f00331e0,0x1e5b7bd4f5b5baac,0xb7b1e300e32c37b3,0xe6b7b7b337b1e6b7,0xe365c5c60e3ac8b0,0xe6bbba4fdcdc56f0,0x3b4f3ac33bbbb3c1,0x2b8b6b6be4f33f0e,0xb37b39b37b7b8b6b,0x9c0e7b05f7b7b9b7,0xa37b9b37b7b940df,0xaacbf33f7bac4f7b,0x5c6039f09c9c3c3c,0xad450df13f05f76,0xfbbdbf23fdc9b303,0xa02c03032f333fd4,0x37c8b00e400605c0,0x30bbbb006b6b003,0xb8b8baa3303300e3,0x5c08b0e06b6b8b6,0x6b1c00b8b00e4006,0x7b07b01c0b1c0cb,0xa7b6b6b0e8b0e08b,0x5b9b9b05f09b8b6b,0x7b086f770a0e05b,0x4b7b4b0b0b00e4c0,0x309c9b9b7b9b9b8b,0x7b7781f32c2c303,0xf7b9b000b4c4c0b0,0xe6bbb06b5b6b7b15,0xfb06b0e06b6b4c02,0xe06b07b07b011f0,0xb00b0b03e0ba7b6b,0x6b09e0b00b0b0be0,0xb6b06b06b06b06b0,0xfba7ba550dfafbaf,0x6b5e3003fb7b7b,0x2c2e07c033002c,0x1e6baa49f7ba0033,0x2c2c9c0e9b337b9b,0xe7b0e7c7b37c37c3,0x7ba49f7ba37b9b30,0x1f000f069b3c2c2c,0x8fb43f15f7ca2f78,0x53301b1b801bcb1b,0x7b2e012f0e05b5b5,0x60101295b5b7b0e0,0xe0a6fab96fc0f86f,0x8b30e430605c08b0,0x11df5b007b07b04b,0xe8b0e08b0bbbb001,0xb1c5b08b0e5ba7b0,0xa0e01e5b01c1c0bc,0xb00bbbb0022f0fb0,0x7b0e0a07b07b00b0,0xf0a0e0cb08a7ba3c,0x5b5b0c00e5b1e096,0xbbb00a6f0fb0a0e0,0xe0cb087b00b0b00b,0x5b5b007b0e0b6f0,0x1b6f2fb59f75c12,0x9b4079fab96f69f6,0xbbbc4b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w131,w4,w6,w5,w93,w64,w211],[w242,w131,w4,w6,w5,w64,w211],[w234,w131,w4,w6,w5,w29,w64],[w234,w4,w6,w5,w29,w64],[w131,w4,w6,w5,w29,w60,w64,w211],[w67,w131,w4,w6,w5,w29,w64,w211],[w94,w232,w4,w6,w5,w29,w64],[w94,w0,w65,w6,w5,w29,w211],[w94,w0,w4,w56,w5,w29,w211],[w94,w0,w4,w6,w85,w5,w29,w211],[w231,w94,w4,w6,w5,w29,w64,w211],[w87,w94,w4,w6,w5,w29,w64,w211],[w71,w94,w4,w6,w5,w29,w64,w211],[w94,w65,w4,w6,w5,w29,w211],[w94,w4,w6,w5,w29,w60,w64,w211],[w67,w94,w4,w6,w5,w29,w64,w211],[w94,w4,w6,w85,w5,w29,w211],[w236,w232,w0,w4,w6,w5,w64],[w237,w232,w0,w4,w6,w5,w64],[w232,w0,w65,w6,w5,w29,w64],[w122,w232,w0,w6,w5,w29,w64],[w232,w0,w4,w56,w5,w29,w64],[w232,w0,w4,w6,w85,w5,w29,w64],[w66,w232,w0,w4,w6,w5,w29,w64],[w236,w232,w4,w6,w5,w64],[w237,w232,w4,w6,w5,w64],[w232,w280,w4,w6,w5,w29,w64],[w232,w1,w4,w6,w5,w29,w64],[w232,w65,w4,w6,w5,w29,w64],[w232,w4,w6,w85,w5,w29,w64],[w0,w4,w6,w5,w76,w64,w211],[w109,w0,w4,w6,w5,w29,w64,w211],[w0,w4,w6,w5,w58,w64,w211],[w239,w0,w4,w6,w5,w29,w64],[w0,w65,w4,w56,w5,w29,w211],[w107,w0,w65,w5,w29,w64,w211],[w0,w65,w6,w5,w61,w29,w64,w211],[w109,w0,w65,w6,w5,w29,w64,w211],[w0,w65,w6,w5,w29,w58,w64,w211],[w0,w65,w6,w5,w58,w64,w211],[w246,w0,w65,w6,w5,w64,w211],[w239,w0,w65,w6,w5,w29,w64],[w0,w65,w56,w5,w29,w211],[w0,w65,w6,w5,w29,w60,w64,w211],[w67,w0,w65,w6,w5,w29,w64,w211],[w0,w4,w247,w56,w5,w29,w64,w211],[w118,w0,w4,w56,w5,w29,w64,w211],[w0,w4,w56,w5,w29,w60,w64,w211],[w67,w0,w4,w56,w5,w29,w64,w211],[w281,w4,w6,w5,w29,w64,w211],[w230,w0,w4,w6,w5,w29,w64,w211],[w230,w4,w6,w5,w29,w64,w211],[w0,w4,w155,w5,w29,w64,w211],[w0,w4,w6,w85,w29,w60,w64,w211],[w0,w4,w6,w5,w29,w138,w64,w211],[w0,w4,w6,w5,w29,w214,w64],[w67,w0,w4,w6,w85,w29,w64,w211],[w0,w4,w6,w5,w95,w29,w64,w211],[w4,w6,w5,w95,w29,w64,w211],[w282,w4,w6,w5,w29,w64,w211],[w0,w75,w4,w6,w5,w29,w64,w211],[w75,w4,w6,w5,w29,w64,w211],[w283,w4,w6,w5,w29,w64,w211],[w0,w4,w284,w5,w29,w64,w211],[w285,w4,w286,w6,w5,w29,w64,w211],[w27,w109,w65,w6,w5,w29,w64,w211],[w27,w65,w6,w5,w58,w64,w211],[w27,w239,w65,w6,w5,w29,w64],[w4,w6,w5,w287,w29,w64,w211],[w4,w288,w6,w5,w29,w64,w211],[w1,w4,w56,w6,w5,w76,w64,w211],[w65,w4,w6,w5,w76,w64,w211],[w4,w56,w6,w5,w76,w64,w211],[w289,w1,w4,w56,w6,w5,w64,w211],[w290,w4,w6,w5,w29,w64,w211],[w291,w4,w6,w5,w29,w64],[w292,w4,w6,w5,w29,w64,w211],[w239,w1,w4,w6,w5,w29,w64],[w293,w4,w56,w6,w5,w29,w64,w211],[w96,w4,w56,w6,w5,w29,w64,w211]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 226) (nx := stop_x_6) (decHints stop_P 1829 [0xb04b9b0605c0a0e0,0xbbbb00611df5b007,0x5b5b9b9b409b5b5b,0xc007b069f770a0e0,0xb5bcb05b0b0b00e4,0xbb0079f0fb0a0e05,0xb0b07b00b0b00bb,0xb0fb0a0a000fe0b0,0xafb7b07b00b00b0f,0xe0ba7ba8c1e0bafb,0x4211e0bfb7b7bfb1,0xb25f0b4c89f2204b,0xb0b4c4b42174745,0x3b1c3b3b1c0b1c1c,0xb7bfb7b10f3b1c1c,0xb5b9c9c000bbbbb0,0x87b99f7bb50df005,0x5b5b335a557b550,0x881e5bac6f7e0a0e,0xb1e80e1b7b1b1b89,0x1f0e099c9c881e7,0x299febf15f13fb2f,0x84b7b271f117b02f,0x809cb987b484fd0f,0xa2e05b5b3355099,0x44b125b5ba2e0a9f,0x9f8b9fe6f7b22d6f,0xe27bf6f1274748cc,0xfbffbf007b227b00,0x9f1cf0cff6fe6f88,0x4f5b6b5b6b421dfd,0xb5b3c6b6b4c5e6bf,0x5b44f5bfb5b0e6b5,0x5b6b5b6b6b9c5b9c,0x1e6b3c3e6b9c9c6b,0x4f5bfb5b6b6b0e5b,0xb5b3c6b9c5b9c5b5,0xb003b3b9c9c3c5b6,0xb3b1c01c01c2e5b3,0xe01c1c0e07b0e03,0xaae9f7ba6b6b3b3b,0x1c3b1c3b7b3b6b6b,0xb3b3b3c6b1e3b03b,0xc7b7b6b6b7b7b6b7,0xb1c1c9c9c3b3b1c1,0x42f1e7b3b7b3b8c3,0xf7ba3b7b8c3b7b7b,0xc1c1c6b6b7bae9,0xfbadc2ffb10f02cf,0xb0c0fb53f099f42f,0xfb12fe0bfbad46ff,0xff9f1efb9e6b1e0b,0x3fe0b1efbb1f9cb1,0xb5b6b5b6b5b6b5b1,0xaf1efb6b5b6b5b6,0xb5b0b1efbec9c9c,0x5b01c1c00b0b5b0e,0xbfb5bfb5bec1c1c,0x1c5b1c3e0bbb0bbb,0xc1c03b05b6b5b5b0,0xb00bbbb003b3ba1,0xb3b03b3b7b07b00b,0xc0c1c0c0c5b1c6b6,0xc03b00e5b6b03b00,0xbbb0063f0fb0a1c1,0xe3b03b3b0b0b00b,0xb0b5b0b6b6baa3b0,0x360df3b03b01efb5,0xb0b7b7b1c360df1c,0xfb7b7b2efb0bbbb,0xc8b00e40017710e3,0xb00abab007b07b02,0xa7b8b8b303033bbb,0xb601001eb98b0e6b,0xe3063faba9f4d2,0xc02c8b00e400605c,0xbbbb006b6b007b07,0x7b8b8b0330303033,0xc5b0c8b6b336b6ba,0xb5b03b00c1c0c1c1,0x4f0fb00e3b05b6b5,0xc00b0b00bbbb007,0x6b3b03b03b3b7b0c,0x95881b0e91ba7b6b,0xea50e1b5881ea50e,0xca6ca6ca56c58852,0x3c3c339ca8ca9ba6,0xb5a55a3308559c9c,0x5b7b5d007b8e05b5,0xc17f4d07f35fdb1e,0x5332af81af336b37,0xe07c0e033007d003,0x760df6b01e300a2,0xb5baa27f7baa3cf0,0x4e303301e5b34cf5,0x2e07c033002c006b,0xaa73f7ba0033002c,0x3b1e5b3b3b001e6b,0xc0e03b3b00e0c05b,0xb6b3b3b1e0a000c0,0xbaa6b6baa83f7ba6,0x6c98958a1b898991,0xc4f03fad2faf1fa5,0xf9ca37f8ca49f9ba,0x7fa56c1b81b58ae9,0xf9ba27f2afa17fa0,0x3f83f9ca37f8ca73,0x8c389b839b847f89,0xa3f45f9b3c88c83c,0x7f9b37f8c8c37f9b,0x32c37f840df8c8c3,0xb4af83af345f857f,0xdb6ca3f2c2b82b83,0x7b4d30f93f7b6c88,0x5af1c6d9b67f7b6c,0x855f345f7c347f88,0x3a3f7c32b81c77f,0xe404b14b4b18b0e,0xecb007b9904b4b0,0xc331b528b5b0b0b0,0xc76f2b8b2b90f1c3,0x151b1b51b221b2b3,0x4b4b2b190f0e4b2b,0xe31df99d6f4b48b4,0xbcbcb76fcb0b0b3c,0x8b2b2bd60df1e8b0,0xb2b8b2b2b5cf8b2b,0x448b2250e258b2c8,0x8b53cf60dfdbdb2b,0xf55f1b1b8b57f5eb,0x276db18b2b3c3c6a,0x7f2bfbabe6f7c5cf,0xfb9f7cd6f0db0748,0xb6cf1b55f3afbb43,0x6222b266f0f0e8be,0xf0b4c4c6b0e48b4c,0xf0b0b3c3c7af3c7c,0xbeb8b8bc9fdbdb25,0x6b2b8d8b4af3c3e8,0xd77f3c3c8b8b6b8b,0x6b8b6b2b87f8b6b8,0xf6f7c7600f13178b,0xcf8af00f39f1fbab,0xb51b5dbdb51b51b2,0x24b444b2929dbdb1,0xdf00f0bcbcb0b299,0x4b9902209a0e0541,0x22099024b4b00e40,0x1edb00b0b00ecb00,0x3d2b25b5bdb5b00f,0x1b221b53f641df2b,0x4b444b199151b1b5,0x2b2b0bcbcb0b1991,0xdfc0fc0f0e2bc0f,0xe03d0e2b570df57,0xb00e404b100e901a,0xb00ecb0019914b4,0xb5ba7ba2b7b0e00b,0xe458b81e5b2b2b5,0x53c5d0e9b448b665,0xb331b1b8b9b5ac8b,0xa3a128b9b9b8b3c9,0x1e6b1e3aa337c303,0xa3b6b6b8b6b330ea,0xb3b3b0c3b0c3b03b,0x3b3b6b0ea3b3b3c6,0xdbdb1b11b16b6baa,0xec2bdb29291b01ba,0xcb0b29924b444bdb,0xea1b01b03d2b0bcb,0xb444b11b1b119911,0x2baa0bcbcb0b2ba4,0xb1ecec3d1e2bec2b,0x771a0a030a2c2b12,0xb00337c8b00e4001,0xa300e30bbbb00aba,0x306b6b8b6b8b8ba,0xd17717b7baa7b7b3,0xabbababbbaa0d440,0xf0dd70dfa7b65f7b,0x101b1b0a2b12b165,0x92b4b444b11b1b0e,0xdf11000bcbcb0ba9,0xb0b06abab116a080,0xb1e60b61e11e0b00,0xb060601e1a0a01e0,0xa180df1e61e17b07,0xb7b09901e65e1a7b,0xb19914b444b19912,0xb2baa7b7b0bcbcb0,0xb9c2b2b9c9c7b7b2,0x5b5b00c5b0c3d2b2,0x3b3ba0a03b05b6b,0xc0c00b0b00bbbb0,0xf2b6b6b3b03b3b7b,0x8cf0c19f2c0d080d,0x19fa7b1a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w1,w4,w56,w6,w29,w60,w64,w211],[w67,w1,w4,w56,w6,w29,w64,w211],[w1,w4,w6,w29,w214,w64],[w4,w294,w28,w6,w5,w29,w64,w211],[w4,w294,w6,w5,w29,w64,w211],[w295,w4,w6,w5,w29,w64,w211],[w4,w28,w56,w5,w29,w64,w211],[w4,w294,w56,w6,w5,w29,w64,w211],[w4,w56,w6,w5,w178,w29,w211],[w4,w294,w6,w5,w178,w29,w64,w211],[w296,w4,w6,w5,w29,w64,w211],[w4,w103,w16,w6,w5,w29,w64,w211],[w4,w103,w6,w5,w29,w64,w211],[w297,w4,w6,w5,w29,w64,w211],[w65,w4,w6,w5,w105,w29,w211],[w4,w103,w6,w5,w105,w29,w64,w211],[w298,w4,w6,w5,w29,w64,w211],[w2,w109,w4,w6,w29,w64,w211],[w4,w103,w56,w6,w5,w29,w64,w211],[w251,w11,w4,w6,w5,w29,w64,w211],[w251,w4,w6,w5,w29,w64,w211],[w139,w11,w4,w6,w5,w29,w64,w211],[w139,w4,w6,w5,w29,w64,w211],[w11,w4,w56,w5,w29,w64,w211],[w251,w4,w254,w6,w5,w29,w64,w211],[w252,w4,w254,w6,w5,w29,w64,w211],[w252,w4,w6,w5,w29,w64,w211],[w4,w254,w56,w6,w5,w29,w211],[w251,w4,w56,w6,w5,w29,w64,w211],[w4,w206,w31,w6,w5,w29,w64,w211],[w4,w206,w6,w5,w29,w64,w211],[w140,w4,w6,w5,w29,w64,w211],[w4,w31,w56,w5,w29,w64,w211],[w4,w206,w31,w5,w29,w64,w211],[w140,w4,w31,w5,w29,w64,w211],[w4,w56,w6,w147,w5,w29,w64,w211],[w4,w56,w6,w5,w29,w146,w211],[w4,w206,w6,w5,w29,w146,w64,w211],[w263,w4,w6,w5,w29,w64,w211],[w4,w206,w6,w5,w29,w146,w211],[w263,w4,w6,w5,w29,w146,w211],[w240,w65,w4,w6,w5,w29,w64,w211],[w65,w4,w6,w5,w93,w64,w211],[w234,w65,w4,w6,w5,w29,w64],[w131,w4,w6,w5,w61,w29,w64,w211],[w109,w131,w4,w6,w5,w29,w64,w211],[w131,w4,w6,w5,w29,w58,w64,w211],[w131,w4,w6,w5,w58,w64,w211],[w246,w131,w4,w6,w5,w64,w211],[w239,w131,w4,w6,w5,w29,w64],[w255,w65,w4,w6,w5,w29,w64,w211],[w107,w4,w6,w5,w61,w29,w64,w211],[w107,w109,w4,w6,w5,w29,w64,w211],[w107,w4,w6,w5,w29,w58,w64,w211],[w107,w4,w6,w5,w58,w64,w211],[w107,w246,w4,w6,w5,w64,w211],[w107,w239,w4,w6,w5,w29,w64],[w107,w65,w4,w9,w5,w29,w64,w211],[w107,w65,w4,w56,w5,w29,w211],[w255,w107,w4,w6,w5,w29,w64,w211],[w106,w107,w4,w6,w5,w29,w64,w211],[w82,w107,w4,w6,w5,w29,w64,w211],[w107,w4,w9,w5,w29,w64,w211],[w107,w4,w6,w5,w29,w60,w64,w211],[w67,w107,w4,w6,w5,w29,w64,w211],[w65,w4,w6,w5,w299,w64,w211],[w291,w65,w4,w6,w5,w29,w64],[w222,w4,w6,w61,w29,w64,w211],[w246,w222,w4,w6,w5,w64,w211],[w239,w222,w4,w6,w5,w29,w64],[w222,w65,w4,w6,w29,w60,w64,w211],[w67,w222,w65,w4,w6,w29,w64,w211],[w65,w4,w6,w5,w61,w29,w64,w217],[w239,w65,w4,w6,w5,w61,w29,w64],[w65,w4,w9,w6,w61,w29,w64,w211],[w65,w4,w108,w6,w5,w29,w64,w211],[w65,w4,w56,w6,w5,w61,w29,w211],[w65,w4,w63,w5,w29,w64,w211],[w65,w4,w6,w5,w104,w64,w211],[w65,w4,w6,w5,w300,w29,w64]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 226) (nx := stop_x_6) (decHints stop_P 1603 [0xc97f780df672c2b1,0xe60e2980df762b12,0x8b2b6e60e76772b2,0x61e75e8b0e76771e,0x80df97ffb3c3cfb7,0x762e7b80df880df8,0xebdb93cfb3cfb62e,0x4b1221dbdb5050eb,0xbcbcb0bebeb4b44,0x1b29921b551bbcbc,0xb6ceb4b444b1b22,0xb16fed1eeb0bcbcb,0xeb20e926c6c551b1,0xbfbebeb7722eb0e9,0x5d80dfebdb2bcbcf,0x21b22dbdb996c6c5,0xbdb1bfbfb771b21b,0xbdbeb1bbcbc1bdb1,0x44b92296cdb9559d,0xb0bcbcb0b29924b4,0x10eebdb95d00f1ed,0x221dbdbaa7b7b515,0xbcb0bebeb4b444b1,0x1debdb9afdbeb0bc,0xb0aaf20f1d9cf20f,0x21b22eb99db201b1,0xb0b1deb4b444b1b2,0xdbebdbebeba0bcbc,0xeb00ecedebecedeb,0x9a2e092cb2902200,0x335b5b2b2baa90db,0x9900edbeb1b1e5b,0xb24b444b92291ddb,0xa0bcbcb0b22db99d,0xb9c00fdbdbeb0edb,0x227b0a00e109c9cd,0xbdbebdb26abab116,0xf4d3c3b365d99afe,0x122129f85f022075,0x5f4b4bbc0e4acf4b,0xbbcf0ecbbc0b4d7,0xf4d75f2d59bcbc0b,0xb1b159951b551ba7,0xb0b4d75f4b444b11,0xfc6f4d890df0bcbc,0xe94d50e951b1b16,0xd2d33114d6c55a7f,0xd0f361bbcbc3c3c2,0xf4d51b85fb7f3c3b,0xd85f9559bafb7f85,0xb59954b444b19914,0xd5d29f29f0bcbcb0,0xf50e1b56c6c55995,0x3114d4dbaf0e1bb7,0xc0d29f5bcbc3c3c3,0xdc94dccf0c890df2,0xcbcacac32fbb3b34,0xb6c9b6c4b04b0aca,0xe40d4b1221dcdc9,0xecbbc0bacac4b9b,0xdc32fdcac0b0bdcf,0x1b551bbc9b9b0dac,0x44b122144ac99ac4,0xf0bcbcb0b9bac4b4,0xac9b9bacdc1eacd0,0x6c9b6c59b56c1b1b,0xe9ac9bfd49dc994,0x39b449b365c5c6ac,0xb0dbb3b3bbb2c2c3,0xc9b6c59b56cbc9b9,0xd365c5c6dcdc6c6,0xbbcbbacac33bc0e4,0xacbc0dbbbbecf0e3,0xc0ebc0dacdcc7fdc,0x65c5c6acacd0f552,0xbb3b3bbb6cac3443,0x6fc6facdc3eacd0f,0xc90df7415c5c1acc,0xc999b6c59b56c65f,0x9b449b365c5c67c7,0xbbac1b41b41b6c33,0x1bdc1bdc1bbb3b3b,0x1b34bc9b9b7d9b0d,0x59bc0d1edcbb3bac,0xc4944912219bdc95,0xd0bcbcb0b44dc99a,0xb9bdcdcacacdcdc5,0xc9b0e6c59b56cdc9,0xc0e40d365c5c6dcd,0xf0e3bbcbbacac33b,0xcdc32fdcacbbbbfc,0xd557c0ebc0dbc0da,0xc344365c5c66cdc5,0xcdc5dbb3b3bbbaca,0xddcdc5ddcdcacacd,0x1b6f21f0121bdc5,0xe0651dfab551df6,0x8b30e430605c0a0a,0x751df5b008b04b,0x8baa008b08b0bbbb,0xb0c5b05b5b8b5b8b,0xa0e01e5b00c0c0bc,0xbbbb00caf0fb0a0,0xa007b0a07b00b0b0,0x35f75c21f207b3ca,0xafaba9f2b601ebfb,0x6c7bbb6b2c3443c,0x7b02c9b0605c0a0e,0xbdafbbbb006b6b00,0xb9b9bd7f09b5b5b7,0x551df770a0e05b5,0x5b0b0b00e4c007b,0xdf0fb0a0e05b5b1c,0xb0b00bbbb00651,0x1a2f7fabe7f6eb7b,0x1b281818f08f821b,0xb3443f51df28f81a,0x5d5d8061df341b4,0x3344365c5c60e033,0xf00bb6b6bbb37c7c,0x1dfa2a0dfafafaea,0x4b8ba4becec5d36,0x2c2c3a77e7f0e033,0xec1e9ba0b4c4c0b3,0xb0c0c0ba9ba0bf00,0xbaf7f000c3b3b0c0,0xc0c3b0bbbbb0baf,0xa38f00ecec5b5b3b,0xdf08f0e01ba3a0df,0x8f661df0bfeaff51,0xa1e80e9a9981b883,0xf11a28f2ecec881e,0xa45d8061df4ba218,0xdf8800a22a00e2a,0xf48f761df4a0df4a,0xdfb61dfa61df961d,0xa22d61df44b12c61,0xf61df8e61df761df,0xa0e048f1274748c,0x4b8b30e430105c1a,0xbbbb00abab008b0,0xb5b8b8baa008b08b,0xc0bcb0cab05b5b8,0xfb1a0a0e01e5b00c,0x7b00b0b00660010,0xa0e07b3caa007b0a,0x6007b0e0071df2b0,0x5b2b2b5c02b1e5b6,0x7b02b0a02c0e05b,0xf00e5b0b0b00e4c0,0xf0a0a0e01e5b5a0d,0xb00b0b00bbbb0058,0x2b62b3db2e2fe2f7,0x1df2be2fab171df6,0xb2b62b00f212b327,0xaa0dff2fab00e2fa,0xfbad58f0035ffb,0xfbca0df75c108feb,0xdf75c18feb11beb0,0x7fda0dfebebfb371,0x2b00e200a0eb0e00,0x77005c5c07471df,0xb5b00571df5b007b,0x5b2b2baa00db0a0f,0xeb0e01e5b7b2b5b,0xb04b730e4376220a,0xbbbb00671df5b008,0x5b8b8baa008b08b0,0x220a0eb0e05b5b8b,0xc0b0c0cb5b0c02b,0xa07b077005c5c07,0x7b2b1e5baa00db]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w132,w109,w4,w6,w29,w64,w211],[w256,w65,w4,w6,w5,w29,w64,w211],[w109,w65,w4,w6,w5,w58,w64,w211],[w109,w246,w65,w4,w6,w5,w64,w211],[w109,w246,w4,w6,w5,w64,w211],[w109,w301,w4,w6,w5,w29,w64,w211],[w109,w65,w4,w6,w5,w29,w64,w217],[w109,w239,w65,w4,w6,w5,w29,w64],[w109,w239,w4,w6,w5,w29,w64,w211],[w109,w239,w4,w6,w5,w29,w64],[w109,w65,w4,w9,w6,w29,w64,w211],[w15,w109,w65,w4,w6,w29,w64,w211],[w109,w65,w4,w56,w6,w5,w29,w211],[w109,w65,w4,w6,w5,w216,w64,w211],[w235,w109,w65,w4,w6,w5,w64,w211],[w109,w65,w4,w6,w5,w29,w302,w211],[w256,w4,w6,w5,w29,w64,w211],[w15,w109,w4,w6,w29,w64,w211],[w65,w4,w74,w6,w5,w29,w64,w211],[w65,w4,w56,w6,w5,w29,w58,w211],[w65,w4,w6,w5,w58,w64,w217],[w239,w65,w4,w6,w5,w58,w64],[w239,w4,w6,w5,w58,w64],[w65,w4,w9,w6,w5,w58,w64,w211],[w65,w4,w74,w6,w5,w58,w64,w211],[w65,w4,w56,w6,w5,w58,w211],[w65,w4,w6,w5,w146,w58,w211],[w65,w4,w6,w5,w29,w303,w64],[w246,w239,w65,w4,w6,w5,w64],[w246,w239,w4,w6,w5,w64],[w246,w65,w4,w9,w6,w5,w64,w211],[w246,w65,w4,w56,w6,w5,w211],[w260,w239,w65,w4,w6,w5,w64],[w261,w239,w65,w4,w6,w5,w64],[w239,w65,w4,w9,w6,w5,w29,w64],[w15,w239,w65,w4,w6,w5,w29,w64],[w239,w65,w4,w56,w6,w5,w29],[w239,w304,w4,w6,w5,w29,w64],[w260,w239,w4,w6,w5,w64],[w261,w239,w4,w6,w5,w64],[w239,w4,w9,w6,w5,w29,w64],[w65,w4,w6,w112,w5,w29,w64,w211],[w4,w6,w112,w5,w29,w64,w211],[w305,w4,w6,w5,w29,w64,w211],[w65,w4,w9,w6,w29,w60,w64,w211],[w67,w65,w4,w9,w6,w29,w64,w211],[w65,w4,w84,w6,w5,w29,w64,w211],[w4,w84,w6,w5,w29,w64,w211],[w306,w4,w6,w5,w29,w64,w211],[w65,w4,w6,w5,w29,w307,w211],[w65,w4,w247,w56,w6,w5,w29,w211],[w118,w65,w4,w56,w6,w5,w29,w211],[w65,w4,w56,w6,w5,w29,w60,w211],[w67,w65,w4,w56,w6,w5,w29,w211],[w308,w4,w6,w5,w29,w64,w211],[w259,w65,w4,w6,w5,w29,w64,w211],[w259,w4,w6,w5,w29,w64,w211],[w65,w4,w155,w6,w5,w29,w64,w211],[w65,w4,w6,w5,w29,w138,w211],[w65,w4,w6,w5,w29,w214,w64],[w309,w310,w4,w6,w5,w29,w64,w211],[w4,w6,w311,w5,w29,w64,w211],[w4,w9,w6,w312,w5,w29,w64,w211],[w4,w9,w6,w223,w5,w29,w64,w211],[w4,w6,w223,w5,w29,w64,w211],[w133,w4,w6,w29,w60,w64,w211],[w67,w133,w4,w6,w29,w64,w211],[w269,w4,w6,w5,w29,w64,w211],[w224,w4,w9,w6,w5,w29,w64,w211],[w115,w4,w313,w6,w5,w29,w64,w211],[w115,w224,w4,w6,w5,w29,w64,w211],[w224,w4,w6,w5,w29,w64,w211],[w115,w4,w6,w29,w60,w64,w211],[w67,w115,w4,w6,w29,w64,w211],[w4,w9,w6,w29,w214,w64],[w306,w4,w6,w5,w119,w29,w64,w211],[w314,w4,w6,w5,w29,w64,w211],[w315,w4,w6,w5,w29,w64,w211],[w107,w131,w4,w56,w5,w29,w64,w211],[w240,w4,w56,w6,w5,w29,w64,w211]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 226) (nx := stop_x_6) (decHints stop_P 1612 [0xfa2e0071df771df0,0xb5c5c007b0e0471d,0x628f21f1b22b01e5,0x5c971dfab871df,0x8f006768fa71df2b,0x704b8b2b4bc71df7,0x871df2c2ce7f07,0xe2b0b4c4c0b3773,0xbfa0df2b88f0078f,0xf0035f58f2b635f2,0xabfb58f78fa71d,0xb2cb0c1c71df68f,0xf1bf62b15b0b0c0c,0x3b0c0b0c0c0bf71d,0x971dfaaf7f0c3b,0x3b0c0c3b0bbbbb0b,0xdf002bf081df5b5b,0x10258f58f3bf281,0xdfab88f6f51df21f,0x2b3bfab2b6200281,0xdf5b60c3c717f21f,0x67678f1bfab2b481,0x10220abf71dfab5b,0x94d4b444b11b1b0e,0x6ab110bcbcb0b4d9,0xb1b0b0df2b11001a,0xc4b1b306abab1161,0x1afbbbc9b4061dfa,0xafbc9bac3c7f96c0,0xf2f0a0a0e086c332,0xb6b06b04c6b095f0,0x6e6baa006b06b0b,0xa0a0e05b6b5b6b6b,0x6b00b6b068f0ad0,0xbbb06b3caa007b0a,0xbb0bbbbb0b6ebb0b,0xb06b06b06b06b02e,0xaadaad6b06b0bb0b,0xebba7ba2b0df1ebb,0xdf03ebbad7b7bad1,0xf765ceafd7f60581,0xbfafac3030ad3b0d,0x781df3cfbb681df9,0x7faa3a39b3aac7f3,0xaa4b0dfeca9b0ead,0xfa7baa27faa3a9b3,0xcec3c3c881df781d,0x361dfacacdaf3dce,0xc1e6bbb2e365c5c6,0xdf3dc0e34cfbbbb3,0x6b332b8b981df781,0x605c0a0a0e08b0e,0xcb6b0c00b8b00e40,0x8b08b08b00c0b0c0,0x5b0e6b0e8b6baa00,0x6b6b4c02e6bbb06b,0xc71df0fb0a0a0e0,0x3e0baa006b06b06b,0xb0b0be0b00b0b0,0x6b06b06b06b09e0b,0xaf9fafbafb6b06b0,0xed06fb7b7bfba7b,0xbb1f88f70bf2ce7f,0x7c7cec0e9b33a9bf,0x30ea0e2ca32c32c3,0xc7c7caa73faa3a9b,0x6b95f5b6b5b6b9b3,0x6b5b6b6b5b3c4c5e,0xdf5bfb5bec5bec5b,0xb5b0e6b5b6b6b081,0xb1e6b3c3e6b9cec6,0xf5bfb5bec5bec1e5,0x5b3c6b3c5b6b6b2b,0xf0a81df01c9cec6b,0xd281dffb38fb3ff7,0xbffb1c0fb4bf0fba,0xcec3b3b0c0cfbad3,0xaa3ba3b8c3b0c0ce,0xfaa3ba8c3b1eab3f,0x5b0b6b6b0c0caa83,0xb00c0c01e0b5b0b,0xbbb0bfb5bfb5b0b,0xb9c0c0c5b1e0bbb,0xfb9e6b1e0bfb12fe,0xefbec43f43ff9f1e,0xb6b5b6b5b13fe0b1,0xb6b5b6b5b6b5b6b5,0xfbec9c9cc81df1ef,0xb01efb5b0b5b0b1e,0xbbbb0baafbfb3b03,0x9b0df0c0c9b0df0b,0x581df1fbfbafbfba,0xebeba81dfd81dfed,0x1bebeb1b21b25959,0xb59954b444b1b22,0x200e81dfed0bcbcb,0x1b02201b2201b1b0,0x7b04b4b00e404b1b,0x1eeb00b0b00ecb00,0xf2ceb15b5beb5bed,0xfbabf81df276761d,0xf2ced1317091df2b,0xf2b2b3d2fbab7648,0x2b21f29294bf191d,0x4b11b1b111b1b10e,0xbcbcb0b59954b44,0x3d0e2b21f21f2b2b,0xb1b100cb0dfcb0df,0xe404b100e1b0111,0xb00ecb007b04b4b0,0xb5b2b2baa00a00b0,0x9b9b8b81e5b7b2b5,0x16f50e459b448b66,0x8b335dc8b58b9b3c,0xeb6c3c9b8b9b999b,0x6ca6cc3f93fa6c88,0x91df0c9b291dfbda,0x98f345f2c347f883,0x3f2c32b80c591df8,0x14b4b1a1b1b0e03a,0x8b04b4b00e404b,0x3328b5b0b0b00ecb,0xb8b2b171df0c3c95,0x61df92292b3c78f2,0xe4b2b1691df1b1bd,0x8b44b4b2b1171df0,0xfcb0b0b3c59954b4,0x81df1e8b0bcbcb78,0xc0df8b2b8b2b2bf,0xdf0eb08b2b8b2b2b,0xbb1f74e61df2cd61,0xb7c1c0df998f57fb,0xe252b448b22ebeb8,0xb58b3af3c3c0df50,0x2b99791df98f5db8,0xbeb25f8bdb3c3c8b,0x2b266271dff61dfe,0x4c4c6b0e48b4c622,0x3c991df3c891df0b,0xe8b4af8b8b0b0b3c,0x91df8bdb8b8b3c3,0x6b40f591df8b6b2b,0xb6b8b8b6b2b40f8b,0xbeb7b123c3c8b8b6,0xb221b1b21b29191e,0xcb0b0997b4b444b1,0x3d2beb9c2beb0bcb,0x112db1bebeb09eb1,0x1490df7bebeb59eb,0xbeb1bdb1b1d00919,0xb0b004b444b1221e,0xe9c5bfa91df0bcbc,0xeb664beb64b22111,0xeb662b6ebeba91df,0x1dfe1f662b62b116,0xb2211ab162e166c9,0x16ab2bed5bfed4b4,0xb444b1221a1b1b01,0x1a00bcbcb07b9904,0xabab116ab07b0061,0x91df05eb0eb59816,0x1991a990e0eb058d,0xbcbcb019914b444b,0xf91dfe91dfaa7b00,0x64b22e91dfeb1e5b,0xeb6eb9b611664beb,0xa1df1e69b69b11eb,0xdab160e1661a1df0,0x9b114b4b22f91dfe,0xb8d6c91df2e6ab9b,0xf2bfb0e76772bebe,0xac0df2b091dffbe1,0x1df6e6761e70e22b,0xdeb8debfb761e71a,0xb62e762e7eb8deb8,0xdf22a1dffbac0dff,0xdbfb8c2b75c50b0,0x24b444b9229a991e,0xe00bcbcb0220990,0xb2bdb5b2bdbdbadb,0x221399300db0e5bd,0xbcbcb0499494491,0x1df88098b0e2c8b0,0x5a1df8c4a1df9b3a,0xc0f6a1df14d12508]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w131,w4,w56,w6,w5,w93,w64,w211],[w4,w56,w6,w5,w93,w64,w211],[w94,w131,w4,w56,w6,w5,w29,w211],[w234,w131,w4,w56,w6,w5,w29,w64],[w234,w4,w56,w6,w5,w29,w64],[w131,w4,w247,w6,w5,w29,w64,w211],[w118,w131,w4,w6,w5,w29,w64,w211],[w4,w316,w56,w6,w5,w29,w64,w211],[w162,w4,w247,w6,w5,w29,w64,w211],[w269,w4,w56,w6,w5,w29,w64,w211],[w127,w4,w247,w56,w5,w29,w64,w211],[w115,w4,w247,w56,w6,w5,w29,w211],[w317,w4,w56,w6,w5,w29,w64,w211],[w4,w56,w6,w5,w117,w64,w211],[w4,w56,w6,w5,w208,w29,w64],[w318,w4,w6,w5,w29,w64,w211],[w319,w4,w56,w6,w5,w29,w64,w211],[w4,w219,w6,w5,w29,w64,w211],[w4,w56,w6,w5,w29,w214,w64],[w281,w4,w155,w6,w5,w29,w64,w211],[w320,w4,w6,w5,w29,w64,w211],[w4,w219,w155,w6,w5,w29,w64,w211],[w249,w4,w6,w5,w29,w64,w211],[w134,w4,w6,w29,w60,w64,w211],[w127,w4,w6,w29,w60,w64,w211],[w4,w6,w85,w29,w214,w64],[w308,w4,w6,w5,w29,w138,w64,w211],[w321,w4,w6,w5,w29,w64,w211],[w4,w219,w6,w5,w29,w138,w64,w211],[w265,w4,w6,w5,w29,w64,w211],[w271,w4,w6,w5,w29,w214,w64],[w267,w4,w6,w5,w29,w214,w64],[w67,w134,w4,w6,w29,w64,w211],[w67,w127,w4,w6,w29,w64,w211],[w4,w322,w6,w85,w5,w29,w64,w211],[w4,w226,w6,w85,w5,w29,w64,w211],[w4,w226,w6,w5,w29,w64,w211],[w227,w4,w6,w85,w5,w29,w64,w211],[w127,w4,w323,w6,w5,w29,w64,w211],[w127,w227,w4,w6,w5,w29,w64,w211],[w227,w4,w6,w5,w29,w64,w211],[w283,w4,w116,w6,w5,w29,w64,w211],[w324,w4,w6,w5,w29,w64,w211],[w325,w4,w6,w5,w29,w64,w211]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 226) (nx := stop_x_6) (decHints stop_P 902 [0xdf7a1df2c3a1df8b,0x8b0a09b8a1dfec0,0xc5c67b7baa7b7b8b,0x5b5bbbaa9b440d65,0xec0dfa7b05f7babb,0x7a1df4a1df88090d,0xf3c0c089a1df8c9b,0xa1dff9f8a1df5a1d,0xf9f5b0b5b0ba08c9,0xa7b7b3c08c0aa1df,0x8cfb8cba1df7b7ba,0x42f7b0ea0bbbbb0b,0x11d4a0df526c1a7b,0x6cba1dfabfbf9b6,0xb9bca1df06c124d2,0xc75c6a1df2da1df5,0xf2b12c0d2b121fb8,0x1df511d121d50d0d,0xeb1bdb1d052fbfea,0xf8819aa7bea1df09,0x511886bf819186b,0xfaa7b2b09a1b7b2b,0xf9b67f8b9b8bca1d,0x476226dbdb9b291d,0xbfc0df9bbbebeb74,0xfebdb2d0dfdbebb,0xaf2b8c8cda1df0d2,0x1ddbdb8c391df8c5,0x70b3d0df8c0b8c22,0x4d0dfdb0eeb75c5c,0xb0110b1df20febdb,0x904b444b122181b1,0xab0ab110bcbcb089,0xf5050a65f8b08b06,0x4b1dbdb9b98f9b55,0xb0bebeb4b444b14b,0xebdb6cfdbeb0bcbc,0x7f8b7bf8b25f0d9b,0x1df20f0d1d97f8d7,0xd2667bfdbdb40f59,0x440d44c4c20f6221,0xebeb0b8bf7bf0b4c,0xb8ddbeb2b1df2e8d,0xd20f1d40f0d1debd,0xb53b1df40f0d20f0,0x1b20e08bbbb1f748,0x4b444b1b221b21b,0x5b8b00bcbcb07b99,0xdb205500eebdb98b,0x444b1b221b22eb99,0xaf0bcbcb0b9beb4b,0x1ac9bdbebdbebeb6,0x64bdb64b4b1dfdb1,0x162bdbdb662b6226,0x5b1dfe2f662b6db1,0xdb64b116b1dfdb66,0xdb0e69b9b622664b,0x7b1df669b6db11db,0xb7bf2b87f668b1df,0xe767765b1df1e62,0xdbdb40ffbe2f2bfb,0x761e768b1df1e62b,0xb40ffb9b1df7bffb,0xe21e6761e740fdbd,0xfdbdbfb62e762e70,0xe08bbb43f8b57440,0x9294499229a1b1b1,0x8b5b8b00bcbcb029,0x9bdb05500edbeb1b,0x2db99db294499229,0xdb791df0bcbcb0b2,0x8b8b3cdc9bdbeb0e,0xbb4c4c224c0b0b3c,0x8bf0beb4c4c0b0e4,0xbbbfb3cab1dfdbdb,0xb0beb0bbb0bfb8d0,0xb1dfbb0b8d2b1df0,0xc8b8b3cbb0e0bfb9,0x24cbb1dfebeb8bf3,0x4c4c0b0e4bb4c4c2,0xdf0bbbfb3c0e0bdb,0xf3b1dfbb0bfb2a1,0xbb0e0bfb40fbb0b4,0xb0e160e10b0bdb0b,0x24b4bcb1df00f11a,0xab160e16ab2b00f2,0x224b4b11db1df00f,0x9121b0db16ab9b9b,0xdbdb1b5db1dbdbeb,0x21009afa001b11b1,0xbeb991d4b444b12,0xf4b1dfdbdb0bcbcb,0xdb51b811eeccb1d,0xdb058eb1df05db,0x444b11b1b111b1b1,0xa00bcbcb07b9904b,0xe5bdb1df6b1dfa7b,0xb8c75c440df22b51,0xb2201b1b020e0ebf,0x7b9904b444b1b221,0xeb2beb0e00bcbcb0,0xeb5b2bebeb5beb7b,0x122141b1b4005b5b,0xbcbcb039934b444b,0x8b0e7c8b00]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 364 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w209,w0,w4,w6,w5,w29,w64,w211],[w209,w4,w6,w5,w29,w64,w211],[w0,w4,w6,w5,w57,w29,w64,w211],[w130,w0,w4,w6,w5,w29,w64,w211],[w89,w0,w4,w6,w5,w29,w64,w211],[w89,w4,w6,w5,w29,w64,w211],[w0,w4,w6,w5,w29,w62,w64,w211],[w0,w4,w6,w5,w62,w64,w211],[w4,w6,w5,w62,w64,w211],[w326,w0,w4,w6,w5,w29,w64,w211],[w187,w0,w4,w6,w5,w64,w211],[w131,w0,w4,w6,w5,w29,w64,w211],[w131,w4,w6,w5,w29,w64,w211],[w94,w0,w4,w6,w5,w29,w64,w211],[w94,w4,w6,w5,w29,w64,w211],[w232,w0,w4,w6,w5,w29,w64],[w232,w4,w6,w5,w29,w64],[w0,w1,w4,w6,w5,w29,w64,w211],[w2,w0,w4,w6,w5,w29,w64,w211],[w0,w65,w4,w6,w5,w29,w64,w211],[w0,w65,w6,w5,w29,w64,w211],[w122,w0,w6,w5,w29,w64,w211],[w0,w4,w56,w5,w29,w64,w211],[w0,w4,w6,w5,w29,w60,w64,w211],[w67,w0,w4,w6,w5,w29,w64,w211],[w0,w4,w6,w85,w5,w29,w64,w211],[w66,w0,w4,w6,w5,w29,w64,w211],[w327,w0,w4,w6,w5,w29,w64,w211],[w4,w21,w6,w5,w29,w64,w211],[w4,w286,w6,w5,w29,w64,w211],[w27,w65,w6,w5,w29,w64,w211],[w27,w4,w6,w85,w5,w29,w64,w211],[w97,w4,w6,w5,w29,w64,w211],[w1,w4,w6,w5,w76,w64,w211],[w4,w6,w5,w76,w64,w211],[w289,w1,w4,w6,w5,w64,w211],[w222,w4,w6,w5,w29,w64,w211],[w102,w4,w6,w5,w29,w64,w211],[w1,w65,w4,w6,w5,w29,w64,w211],[w1,w4,w56,w6,w5,w29,w64,w211],[w1,w4,w6,w29,w60,w64,w211],[w67,w1,w4,w6,w29,w64,w211],[w4,w28,w6,w5,w29,w64,w211],[w4,w56,w6,w5,w13,w29,w64,w211],[w4,w6,w5,w178,w29,w64,w211],[w4,w16,w6,w5,w29,w64,w211],[w4,w6,w5,w105,w29,w64,w211],[w2,w65,w4,w6,w5,w29,w64,w211],[w2,w4,w56,w6,w5,w29,w64,w211],[w11,w4,w6,w5,w29,w64,w211],[w4,w254,w6,w5,w29,w64,w211],[w14,w4,w56,w6,w5,w29,w64,w211],[w4,w31,w6,w5,w29,w64,w211],[w4,w31,w5,w29,w64,w211],[w4,w56,w6,w5,w29,w30,w64,w211],[w4,w6,w147,w5,w29,w64,w211],[w4,w6,w5,w29,w146,w64,w211],[w4,w6,w5,w29,w146,w211],[w165,w4,w56,w6,w5,w29,w64,w211],[w131,w65,w4,w6,w5,w29,w64,w211],[w107,w65,w4,w6,w5,w29,w64,w211],[w107,w4,w6,w5,w29,w64,w211],[w222,w65,w4,w6,w5,w29,w64,w211],[w65,w4,w6,w5,w61,w29,w64,w211],[w132,w65,w4,w6,w5,w29,w64,w211],[w109,w65,w4,w6,w5,w29,w64,w211],[w109,w4,w6,w5,w29,w64,w211],[w65,w4,w6,w5,w29,w58,w64,w211],[w65,w4,w6,w5,w58,w64,w211],[w4,w6,w5,w58,w64,w211],[w328,w65,w4,w6,w5,w29,w64,w211],[w246,w65,w4,w6,w5,w64,w211],[w239,w65,w4,w6,w5,w29,w64],[w239,w4,w6,w5,w29,w64],[w65,w4,w9,w6,w5,w29,w64,w211],[w15,w65,w4,w6,w5,w29,w64,w211],[w329,w65,w4,w6,w5,w29,w64,w211],[w65,w4,w56,w6,w5,w29,w211],[w65,w4,w6,w5,w29,w60,w64,w211],[w67,w65,w4,w6,w5,w29,w64,w211]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 364) (nx := stop_x_7) (decHints stop_P 6252 [0x32d02ba09d00200,0x7b080330061f8b,0xb0a0e090f5b00e1c,0x2b0066001100f0f2,0xabab007b07b001f,0xa2b7b0e0a071f5b0,0xe5b26ff1f5b5ba7b,0x114b1e12b119d111,0x9190e14b4b114144,0x11cb1cbcb1e109f1,0x60601e1a0a082f0b,0x61e1ab0ab07b07b0,0x16111eaba7bacd1e,0x1eab1e6ab2e6ab9e,0x20f0f2b02b2bebeb,0xb0e5c3d712b2d2b2,0xffb36fdbdb04f772,0xbeb2bfbfb81f1ea1,0x2b10f51b51b002be,0xf2b2b1b51b52b50f,0x2f00a1fa1f50f14,0xc2b8892f38b8b32b,0x1003d2b2b1c1c3,0xf8b032b091fa0cd,0x1f7b00cc8003300b,0xe0a2f5b00e1c001,0xc5c0712f2b02200a,0xf5b007b0db077005,0xe0eb0fb5b00030d,0x2b2b5b5ba7ba2b7b,0x51b551b22b2b1e5b,0x22f38b8b30051b1b,0xd2d3c1c1c3cb2f88,0x12f2b02b1102b2b2,0x44f2b34f0e624f2b,0xf46fc2fc0fc0f54f,0xb84f74f64f0eabd2,0xd94f03f002b2d2d2,0xda4f2d56f2b2b2d2,0x1b1c4fb4f23f13f2,0x11b11b1511b12121,0xe14b141414b1e15,0x1cb1cb0e1d4f1919,0x33f1e12b2d2b2d0b,0xab2bc0f2be4f1e61,0xb1e2d1e612d1e11e,0xb2e61e1cbf6e11ea,0x5c60e32c1eab1e6a,0x9f4b2e34400e365c,0x3c1e6bbbdbfdcdc3,0x1b51b2e32c33bbbb,0x350e38b8b1e386f5,0x6bfd15f1b31b51b5,0x2b8b8b3d38b8b36b,0x9f8b38b38b38b303,0xf08b1c1c6b8b88b4,0xc05c3d600e3a0fa0,0x7b96f04b0e3624f5,0xbbb0a6f7b05f005f,0x6f5b6b0f4f6bf4f6,0x3a0f0a0f3359fbbb,0x30369f0303030303,0xffda3dafd303079f,0xba89ffd0e38b611d,0xd3ca6b6b3c3cfda7,0x3d7b7b25f3d8b8b3,0xb7b8b99f3c6b6b3c,0xcf4f8b6b8bf4f3c8,0x363a0f3fd7b6b6b3,0xbb305f3ebf1e435c,0xffd3e465c5c636b3,0x4bb6b6bbba0ffda0,0xe45c65c65c65c61e,0x3bb6b6bbb1e4f4f2,0x3d02b00e32c304b3,0xe1c007b080fd30,0x3605c00e30a9f6b,0xb6b007b07b00e344,0xb0e303033bbbb006,0xe34fd338b36b6ba7,0xb01f01e32c36b07f,0x7bd6f044f34f7072,0xb6b0b0e6f7b7c07c,0xf0bb9f6b4c04c4c6,0x5e3f6f4e32c1e3c9,0xcf9b2c2b2c650df,0xc6b6b650df2c7b2c,0x2b7b7b1cf6b2c6b2,0xd9fa08009005e6b,0xe9f8b03421df02b,0xf5b00e1c007b0330,0x54f004f0a0e02c,0xc80d6f9b0096f39f,0xa5f5b0053f7b00c,0xabc7b0e0800af5b0,0x5f63fa8801e5ba7b,0x4b0117f20207f10b,0xb3cf9b40442af1af,0xf5b0b0cc53f7b4b4,0xb27f5bcb0cbcba5,0x6c06c06c0a0804cf,0xfc5b05b07b0809b0,0xb88c2e89b89b8fc8,0x88cc9b83f73f9b85,0x889ba5f5b5ba5fcc,0xa5fbc5b5ba5f9b9b,0xb51b1b890e85b88c,0xb1b7b1b557b1b557,0x8b8b37b2b7b22f51,0xf7b887b1c1c3c003,0x7b7bc2f7b36f7bd0,0xe6f9b7b7ba6fdbf,0x8c7b7bcc80853f7b,0x887b93f9c7b7ba8f,0x6fc6f7b047f7b07b,0xc9c7b7b45f7b31fc,0xb981b89c9c7ba3f9,0x7b98985d0f1b7b97,0xb17b23af27b157f5,0x7b4b7b44af47b4b9,0xb8ccb7b0b9ccc53f,0xf7bd0f887b0b7bc,0xb9b7bd0f7bd0f7bd,0x7b8c7b7bcc8867f7,0x89b89b831f831f9c,0xb88c88c8cc8831f8,0x8877fcc9b55f5af9,0x9ba8f8c8ca8fcccc,0xa8f8c8ca8f9b9b88,0xccb0e1c88c88ca8f,0x3c1c1c3b3b03b1c1,0x31df6b5b3c5b3c5b,0x7b5b3c6b5cf3c5be,0x1f71f00e3b0e1c5b,0xc0b084f64ffb0fb8,0x9f6bbb059fbbb6f3,0x42f7b0af0c9f0bb,0xe1c3b1c93f7b42f,0x3b03b03b03b03b3b,0xcb8f87f3b03b6af0,0x1c3c1c6b6b1cb8f1,0x8f1c7b1c7cfb8f6b,0x7b7b7af6b3c3c6bb,0xb1c1c3c6b7b6b8af,0xfb0b70f1c1c3b3c3,0xf0b0b541df0bfb0b,0x8cf0b42f0b0b641d,0xfb3b97f3b1c1c70f,0xf3b9cf3bbb3b0b3b,0xc0b1cfb1cb8f3b42,0xb1c42f1cb8f1cbb1,0xb42ffbaaf0bbbbb0,0xb21b110bb0bbb0bf,0x2010e501b11b2201,0x7b0773363071100e,0x5097f3b02e3b7b0,0x5f303552ba00e1b0,0xb1c1c3b7b0801e37,0xa7b3350500e50553,0x2023b33b3b333b3b,0x501011b1b21b1b0,0x1e35591fa00e1b0,0xe503b1c1c3b7b08,0x35c30733f100e201,0x3b02e3b7b0db0773,0x33b5500e505055fb,0xb33b3b333b3ba7b3,0xb01b990991bcc003,0xf303e4f02b00e501,0x67f7b00e9001e3eb,0x509cf3b00e0c3b3b,0xf02b0d9fa00e1b00,0xb3b551e3acf30385,0x500e5bcf3b00e1c3,0xe501e535350500e,0xaaa7f7ba3353b53b,0x91b000e3b0e33b3b,0x3f010f00e51b0909,0xc80f6f3069f86f30,0xbd3f3b047f7b909c,0xa1b01bfc806af5b3,0xfecf3dcf0ccf0baf,0xf3b00e5551df30fc,0xfc8fc651df5b3bd3,0x1dfccfc8339b8338,0x3bd3f8ccc8cc8875,0x8cc3dafcaf3fc83b,0x833d3f3b3bd3fcc8,0xd3f6b33bd3f39b33,0x5855cc83b3bd3f8c,0x4e5cc8e51b551b0e,0xe379f3394f7b2b7b,0x87f2e3b7b98987b0,0xe8cc83e382b831f,0xb2b88cc1e33e3bcc,0x7b0e1b2e3b6e31e3,0x7b14f7b56c989958,0xf9b7b89f15f7b56f,0x45f7b9899cc87b0c,0x7b7cf9c1c9bf1c7b,0x6c7b6c7b56c0e858,0xfcca7f7b9b7b6c7b,0x1c7bcc7bcc88751d,0x839b8f7f8e7f9c1c,0x1c1c3c8c0e1b389b,0x8cc9b18f08f9b3c8,0x89b9bf1c1c9bfcc8,0xbfbc1c1c9bf9b9b8,0xf1f0e32c81c1c8c9,0x30e48b4b1222b261,0x20228b28f8b04b4b,0x73f061df8bf51df2,0xc0e4c6b0b5af7c7c,0xf5353e32c33bb0b3,0x1f38b0e32b41f3ca,0x1b8b1b8b1beaf8b4,0xe38b336b6b41f08f,0xf8b38b38b32bfaf0,0xbf6b8b8b88b361d,0x2b74048b1c1c8b1c,0x8b8b355370748b47,0xb38b332b2b8b0e1b,0x2c6b1c1c8b2b8b88,0x4b1222b21126f0e3,0xc7c83f4b4b30e48b,0xb3c0e4c6b0b55f7,0xc5f3daf0e32c33bb,0xb36b6bc5f18f332b,0xb2b888b32b38f338,0x761dfdb661df1102,0x202f0e122f48fdb0,0xcf0e625f71113f0e,0xfcca3f0e9cccc771,0xfb7af0e0cc8ffb77,0xccc50502b882baaf,0xccc2b2b1b6d1b6dc,0x2b38b8b3886dc8fc,0x38ffaf3c1c1c3c2b,0x2b2021ec8f2b882b,0x2b22b2a61df961df,0x1b1b2b0550b61df0,0xbcc2b38b8b38830f,0x2b12b2b883c1c1c2,0x5c63d7cbf123f0e2,0xdffbcc99cc772b6,0x82bfbfb8af0e0c67,0xdfcccc0e2bcc2b8,0xdf82b80e2b30f57,0xc9b8b4043d2b2b67,0x8b35537c08b48b47,0xbc61df9b8b0e1b8b,0x1c8b0e38b9b8b2b8,0x8b4b67760e386b1c,0xb9b999b4b4b30e4,0x3833bb0b3c0e4c6b,0x38b6b6b9b9b0e39b,0x5251b5258b0e38b3,0x11b11b0e104fe51b,0x114144114b10e52b,0xe12b19190e14b4b,0xe312b1e13b1cb1cb,0xe13111e3bacdacd1,0x51b5952e3b6e33b9,0x9898cca06fe51b59,0xd61df2a22b1ab5fa,0x3b0e54b343434b31,0xb8fc3b3bcb3bcb0e,0xe3b8fc88fc81e382,0x31e3b2b88c1f1e31,0x8e5cc558554e3b8e,0xaa1b81b8a2e59559,0x3f61df33e61dfa2b,0xfc071df2e3b0e50e,0xb8fc88fc81e382b8,0xe3b2b88c1f1e31e3,0x15cc2b884e3b8e31,0xe1a5db5171dfdba5,0xbc1f992b76671220,0xa5a82b82bfb0c0cf,0x881b6d1b6d2bc1f5,0x1c1c3c2b2b38b8b3,0xb870df2b880e2b3c,0x12a1ba1ba2a3d2b2,0x4b2b511b2b1ba51e,0x92b9a2b2b4ba4646,0xabcbab0b2b271dfa,0x2b1a2baa2ba0bacb,0xaba2ba2ba2b66a1a,0xa662b112ba112bab,0xb61aababecacdacd,0x70df12b12b162b12,0x2b62b62b2bab1ab9,0xbab970df3d6ab62b,0xe12b0e1711970dfa,0xe12b0e14b72e12b0,0x30bb0e1ab0e12b0,0x30303077302e1313,0x7ba371df1e61e130,0x2e6ab9e16111eaba,0x65f375f1eab1e6ab,0xdf3471df1e417713,0xe417713ab3bb3b70,0x5fb70df65f571df1,0x71711e4bbababbb6,0xb1e4e70df2e47171,0x115e74171bbababb,0x2c0e171166e70e17,0x12b0e17c3e12b0e1,0x1711e30b14c14c0e,0x7ba671df1e15e32e,0xf111eab76e11eaba,0x771df11b11b0e1d5,0xb4b114144114b1e1,0x1cb1cbcb1e12b114,0x1e1a0a0871df0b1,0x1ab0ab07b07b0606,0x1eaba7bae0f1e61e,0x1e6ab2e6ab9e1611,0x27b97b97b27b1eab,0xdf7b1b2b1b7b2b2b,0xb2b5192b97b51971,0xb2b0e14b7b46464,0x2b7b0b7bcbabcbab,0x2b667b17b2b12b7b,0xab7b7b2b7b7b2b7b,0x2b662b12b2b12bab,0xb380df19f7b7be0f,0x1162b12b6119faba,0xb1ab380df12b117b,0xab62b2b67b62b2ba,0x921017babab9c3d6,0x355a080502029919,0xe9001e3471df30,0xa0503b0c0c3b2b7b,0x3363071100e201a0,0xa71df3b02e3b5577,0x3b33aa500e500e50,0x8f19d1d0e3b0e33b,0xc71df2b181882b16,0x2c2d6ccd1b1bcd2b,0xdf0d571df0d371df,0xfe0f99e0f9b2c671,0xb7b5050d8f0c0cd8,0x17b7baa6c1d1d6c7,0xb3b3bfbaa7667122,0xf1bf88fa7bcd7baf,0xb12b616610e21ed8,0x6612324b4b771674,0xe73771e361612b61,0x1e2761e75e352e20,0xdf780df780df88f,0x2e72126babab6ba8,0x2f71df6b3e262e76,0xb54b116babab6b2e,0x23e15150e14b1514,0xb12b2e10e276e10e,0xe31e12b2e14b2e14,0xdf1bf1e75e31e71,0x1eabc80df980df98,0x1b0e51b51eab66e7,0xe21b1e29e51e25e5,0x1df4b747474b71b2,0xeb9d80df9eb2bf08,0xbcb3bcb0e3b281df,0xb3bf50f3e73e23b3,0x9e23e3b50feb50fe,0xf6c56c56c2e3b6e7,0xe6c2d6c6c1d6c50,0xf6c481df1221dbdb,0x66786c8226c2282b,0x50ffb3b3bfbebeb7,0xb50f1b50f1b3bf6c,0x6c9debdb50fdbeb1,0x1dfe3f6c2cbc6c2c,0xc0c0cbc6c996c958,0xe5951e21e5bcbc6,0xb2bf681df1e2de59,0xbf80df781dfdb1bd,0xdbdb581dfe3f1e71,0x90e2921e3be3fe3f,0xe24b747474b7de2,0xe73b3bcb3bcb0e3b,0xa9deb1beb1a4e3b8,0x1e2a9debeb91fa1b,0x2fba2ba2ba2ba1e7,0x47474b71b2e21b1e,0x9eb981df881df4b7,0xb0bfba81dfeb99af,0xe73e20bebcbeccbe,0xfbeb9af9d9deb9d1,0xdf3e271e2ebeceb,0xcfb290df6e71e229,0x1e22b7b2b7bfbece,0xe797bd5fdb9db17b,0xb7b51fdbdb4bf7b1,0xfc81df1e2fb7b2b7,0xfd81dfdb1bdb981d,0x1fdb51f1e71b490d,0xc9cfb490df51fdb5,0x5e273e290e292fb9,0x747474b71e2590df,0xb9ccbdb0bfb0e24b,0xbfb590df6e70bdbc,0x1992990202db9cd,0xe9001e355a080501,0x3b0c0c3b4bf7b00,0x1df100e201a0eb05,0xe3b5577335c307e8,0xb5502e5050fb3b02,0xe3b0e33b3b33aa3,0xd282881d21d2cd1d,0xb1b9d981dff81df1,0x2c0d0d2c50f6c9d1,0xdf0c0c1d51f991d,0x6c6c1d7b7b505079,0x76671221dbdbaa1d,0xdbebfb3b3bfbebeb,0x790df20f1debdb9d,0x5251b5790df20f1d,0xb2b1b2b110e51b52,0x1df4b343434b3111,0x1df94d94d191df09,0xb3bcb0e3b391df29,0x2b2b1104fe53b3bc,0x3b1e2d98f2d3e311,0x13b12b12b131313e,0x59525952e3b6e33b,0x191df591df04fe52,0xf691df1bb7f1bb7f,0xb31192b92b11791d,0xb0e3b0e54b343434,0x312b2b13b3bcb3bc,0xf4d4d891df60f1e,0x2b1131311e3bb7f6,0xe3b8e33b13b12b11,0x85886c56c550f6c4,0xd2d191df991df6c5,0xcd6c98f2d6c0e1b2,0xc0e96c6c2c6cbc2c,0xc0c0c6c891df60f6,0xd0e6c2d6c56c56cb,0x66712212d4d6c6c1,0xe2dfb3b3bfb2d2d7,0x54b51b5bcbc2d4d0,0xe45e51e49e54b51b,0xe44b41625c25c160,0xb9ac5bfa91df4b34,0xbcb0e3bc91dfac99,0x4661e5c663b3bcb3,0xfd2cd91df9b3435e,0x2e45e3bfd2cc7f9b,0x432e41e3b5c65c63,0x65e51e45e51e3b1e,0x7fe91df32e465c5c,0x2e41e3bf91dfc7fc,0x432e41e3b5c65c63,0x9b6c59b56c1e3b1e,0x7c9b6c0e2c6c2c9b,0xb9b0e49b4b67767c,0x49b4485bf6c9b4b4,0xb4c4c0b2c2c89b84,0x9b1bd91df6c0e9b0,0x2c7cfd7c2c1b9b1b,0xb1d6c6c0a1df9b0d,0x1df9b6cbc0e9b6c9,0xc0c0cbc9b999b91a,0x3e54b5254b522e56,0xb15c11b0e15e51e4,0x90df0a1df1e41e11,0x41e3bd90dfc90dfc,0x9190e14b14e44b1e,0xe43b1cb1cb0e15c1,0x1e3b1e472e477e14,0x4b5954b5951e45e5,0xa1df1e465c5c69e5,0xb3a1dfdc1bdc5bf2,0xc32f7c1a1df9b1b9,0x32e41e3b32f9b7d7,0x5c5c6625c1625c16,0x92e4941e3b5c5c66,0xe3b4e430e4336e43,0xe45e57e3bcb3bcb0,0x1df1e465c5c65e51,0xe3b32f5a1df32f4a,0x41e3b5c65c632e41,0xc2c1e3b1e434431e,0xb39b348438349b42,0xcbc0dbc0d9b1b1b9,0xc0c0cbc9b999b9b6,0xc9b6c2c7b7b5050b,0xb444b67767c7caa2,0xc2c0b4c4c0b2c2c4,0xbc9b2c7ce90df7,0x6a1df02b0a08001b,0x7b033007a1df8b03,0xa1df5b00e0c0067f,0xdf063fa00fc80e08,0xba1df00aa1df09a1,0xb0da1df9b00ca1df,0xa1df5b00a5f5b007,0xe5b7bbcaa0080a0e,0xf00955a59981b881,0x955a38b8b3a2ba6b,0xfa088a0c0c3c599a,0xbfa0b1dfafc80863,0xbaa3b1df2b1dfaa8,0xb5f8caa5da4b1df9,0xa0bafa05b1dfecaa,0xdfc1faa6b1dfa88a,0x8981eec5d5daa7b1,0x1dfcc63fa9a1ba1b,0xb9b1a29b1df2a18b,0x855d4ba4ab1df4a4,0xcb8ccba0bec5a989,0xa5daafc88d9fa0ba,0x8ca5d88a9ba5da5d,0xfc8fc8bb1dffceca,0xcfc0e8c1f889b89b,0xb1dfcb1df9b88c88,0x8cb5fc1f88c1f9bd,0xb5f9b9b889bb5f8c,0x88c88cb5f5d8c8c,0x360f0a08051f0020,0xb7b03300eb1df8b0,0xfb1df5b00e0c002,0x1000c1df2b0a0a0e,0xb01c1df2b0066001,0x2c1df5b00abab007,0xdf3c1dfaa007b0a0,0xb1e5b7b2b5b5b4c1,0xb1dfebeb9a1dfdbd,0xf2b2200c1df2b00,0xb772b0e5c3d712b6,0xdf35fba0dffb2b2,0xcffbfb6c1df35fba,0xbdbdb2b5959002bc,0x2b88c1df2b7c1df2,0x2be3f00e3f9c1df8,0xc0c3c599538b8b3,0xe3fba0df3d1e2b,0xdfa00fc800e0f001,0xbc1df8b032b0ac1,0xe0c004bf7b0330,0xa0eb0e0cc1df5b,0x5c5c07dc1df2b022,0x5a0df5b007b07700,0xbaa00db0a0fb5b00,0xb1e5b7b2b5b5b2b2,0x1df886bf955922b2,0x3c599538b8b300ec,0xfaa1df4d4d3c0c0c,0x2b02b1108bf21f21,0xf0e6fc1df2bdc1df,0xf2b2b1d1df2b0d1d,0x1df0eab3d1df2d1d,0xfdcf6d1df5d1df4d,0xdf2b4d4d2b00e61d,0x60f9d1df8d1df7d1,0xbd1dfad1df2b2b0e,0x9121219160fcd1df,0xe1dd1df11b11b0e1,0x9191514b141414b1,0x85f0b1cb1cb0e151,0x1e81df1e12b21f2b,0x1eab2b4d2b60f1e6,0xd60f1e61ed1df1e1,0x60f6e11eab60f4d4,0xc1eab1e6ab2e61e1,0x2b1dfacacba1df37,0xb2e34400e365c5c6,0xfbbbb3c1e6bbb334,0xb337c3359592e3ec,0xdf88b8bfd1df38b8,0xb8b3d38b8b37d0e1,0x38b0e38b0e3032b8,0xc6b599395538b38b,0xf07d7d06b6b8b0c0,0x1dfad7f0d7faca1d,0xfc1df5c05c3d603b,0x5f6bbb00e34b0e36,0x2e1df5b6b095f6b9,0xdf303fcf03e1dfbb,0x7d0e30303030f61,0x3da4e1df3030337d,0x1df7da8b8b5e1dfa,0xda6b6b3ca7d7ba6e,0xc3d7b7b7d3d8b8b3,0x8b7e1df7d3c6b6b3,0x5f8b6b8b95f3c0e3,0xacf3c7b6b6b3c3c9,0x37d1e435c363d7f3,0x465c5c636b3bb37d,0xe4bb6b6bbb1e7d1e,0x4e45c65c65c65c61,0x33bb6b6bbb1e495f,0x3d02b0a0807c304b,0x6b00e0c000e37d30,0x605c0a0a0308e1df,0xb006b6b002e34403,0x8b0e3aa300e30bbb,0x6b07fe347d336b6b,0x2c02cada1df037c3,0x72b1c1df04b1dfa,0xb00e31d1df0d1df7,0xdf6b4c04c4c6b6b0,0x551df3ae1df0b9e1,0x2babe1df3e37c9e3,0xb0df7c7cce1df9ba,0xb7c7c5b0df1e6ba5,0xe0c6b7c6b7c3e6b2,0xba5b3c03b0c0ccb0,0xde1df6b5b3c5b3c5,0xc3b3b6bee1df3c5b,0xa1df00e0c5b3c0c0,0x5b1dfab3f0b3fae,0xffb0fb6c1df2c1df,0xdf3c0b06d1df4d1d,0xf6bbb03e1dfbb2e1,0xe3bae1df0b9e1d,0x71df3b03b651df,0xc3b0c3b03b03b03b,0x1dfafe1df3b3b0e0,0x1dfe8f6b3ca6ba0f,0x3c3c6bae8f0c0c1f,0x6b6be8f0c0ce8f6b,0x3c3b0c0c3c6b0c0c,0xfb0b2f1df0bb3f0b,0xf0b0b3f1df0bfb0b,0xf80f0c0c3b0b4f1d,0x3ba71df3bb3f3bbc,0xc80f3bbb3b0b3bfb,0x3ffbfb5f1df3b0c0,0xc0ce8f0bbbbb0bb,0xce8f0bbbbb0bb3f,0x1088bb0c0c0bfb0c,0xeb07f1dfeb6f1df1,0x1bfcfc116bf8f1df,0xf1bb1dffc6b1df0e,0xf7117d1df0e27c1d,0x2b77be1df0e64e1d,0xfe1df0e1ce5ffb2b,0xbfcfc50505f1dffb,0xd38b8b3880e2b882,0x2b83c0c0c3cbd99b,0xf1df9f1dffcfc82b,0x1ee5f2b2be5fe5fa,0x2cf1dfbf1df2b202,0xb0550df1df02b22b,0xf992b38b8b388fc2,0x1bfc883c0c0c2bc3,0x18d1df0e22b1fc1b,0x772b65c63d7ed1df,0xf0e1ceb0dffb2b2b,0x882b2bfcfbfb0f1d,0x2b2bfcfc2b882b2b,0xcb0df3d1e2beb0df,0xb42c9b8b404cb0df,0xb8b0e35532c08b48,0xb0e98b8b38b9b8b2,0x6b0c0c8bef1df9b8,0x4b67769b1b1b9b38,0x6b0b334b4b30e48b,0x80e39bbb0b3c0e4c,0xb1e38b9b9b338b33,0x81b1b58a0e96b6b8,0x1b81b1bfc8a56c1b,0x1dfa9c1dfa7b1dfa,0x9ba6e1df0e1dfa9d,0xfec0cabf0cace1df,0x7fa56c0e858a1f1d,0xafcafc88751dffca,0xc0ca9ba6ca6ca6c,0x2df8ff1df0e9ec,0xc0c3c8c389b839b8,0x89b89b8fc8fc3c80,0xdf102df9b80c0c8c,0xbabf0c0cabf9b202,0x37cabfbc0c0cabf9,0xc1dfcb1df2c2c73f,0xe48b4b1222b2613,0x28b302df8b04b4b3,0x502df8b402df2202,0xbb0b3c0e4c6b0b33,0xdf37c335353e3caf,0xb8b602df8b32b9f1,0xe38b33f3f102df88,0xb38b1e38b32bf3f0,0x998b9702dff3f8b8,0xc8b0c802df6b8b8b,0x72b74046b6b8b0c0,0x8b88b355370748b4,0x8b0e98b8b38b332b,0xf37c6b0c0c8b2b2b,0x4c1dfdb1df2c2c83,0x30e48b4b1222b211,0x3c0e4c6b0b334b4b,0x1df37c2e3dafbb0b,0x38b3bbf202df2baf,0x6b6b8b0e32bbbf3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w310,w4,w6,w5,w29,w64,w211],[w330,w4,w6,w5,w29,w64,w211],[w122,w4,w9,w6,w5,w29,w64,w211],[w4,w9,w6,w12,w5,w29,w64,w211],[w133,w4,w9,w6,w5,w29,w64,w211],[w133,w4,w6,w5,w29,w64,w211],[w4,w247,w6,w5,w29,w64,w211],[w115,w4,w9,w6,w5,w29,w64,w211],[w115,w4,w6,w5,w29,w64,w211],[w4,w9,w6,w29,w60,w64,w211],[w67,w4,w9,w6,w29,w64,w211],[w17,w4,w6,w5,w29,w64,w211],[w4,w6,w5,w119,w29,w64,w211],[w331,w4,w6,w5,w29,w64,w211],[w4,w6,w332,w5,w29,w64,w211],[w4,w6,w5,w29,w307,w64,w211],[w131,w4,w56,w6,w5,w29,w64,w211],[w333,w4,w6,w5,w29,w64,w211],[w162,w4,w56,w6,w5,w29,w64,w211],[w4,w247,w56,w6,w5,w29,w64,w211],[w118,w4,w56,w6,w5,w29,w64,w211],[w334,w4,w6,w5,w29,w64,w211],[w4,w56,w6,w5,w29,w60,w64,w211],[w67,w4,w56,w6,w5,w29,w64,w211],[w319,w4,w6,w5,w29,w64,w211],[w4,w155,w6,w5,w29,w64,w211],[w4,w6,w85,w29,w60,w64,w211],[w4,w6,w5,w29,w138,w64,w211],[w4,w6,w5,w29,w214,w64],[w67,w4,w6,w85,w29,w64,w211],[w4,w6,w85,w5,w335,w29,w64,w211],[w134,w4,w6,w85,w5,w29,w64,w211],[w134,w4,w6,w5,w29,w64,w211],[w127,w4,w6,w85,w5,w29,w64,w211],[w127,w4,w6,w5,w29,w64,w211],[w135,w4,w6,w5,w29,w64,w211],[w4,w116,w6,w5,w29,w64,w211],[w336,w4,w6,w5,w29,w64,w211],[w4,w284,w6,w5,w29,w64,w211],[w4,w6,w337,w5,w29,w64,w211]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 364) (nx := stop_x_7) (decHints stop_P 3059 [0x17b0e51b595951b5,0x34b31902df27b22b,0x7b9898cc7b4b3434,0x3b3bcb3bcb0e3bcc,0x83e382b831f06fe5,0xcc1e33e3bcc0e8cc,0x52e3b6e31e3b2b88,0x11b11b0e12595952,0x114144114b10e52b,0xe12b19190e14b4b,0x1e104fe53b1cb1cb,0xe3be0f7b7be0f1e3,0xe33b2e12b5e13111,0xdfeb7b515882e3b6,0xb1b2b117b5eb5a02,0xfc2b7667122131f1,0x1f57b57bfb1c1cfb,0x3882b2b82b82b2b3,0xc0c3cbd99bd38b8b,0xe1f2b2b82b2b83c0,0xeb515eb0e13d2b2b,0x60e19deb1eb2e1eb,0xb2ab13b1eb1eb131,0x71b221b0e1eb1b21,0x1cabeb88b02df766,0xeb116abab116ab1c,0x671b221b21b1b251,0xc1cabc02df88eb76,0x1ebeb0e1eb0e1ab1,0xeb1eb16160e1eb0e,0xab1160e1ebab1ab1,0xb1b01beb200e16ab,0x4b01b1202eb1b12e,0x7b8f1df04b2b4046,0xbab0b0d02df7b909,0xda0eb9d00b5bcb0c,0x7b02b060110eb119,0xb1ebeb15b0ab07b0,0xbeceb7beb9deb662,0x2df1e02df61ebaba,0xb6c0df1eb1eb16f0,0xb67b62b6c0dfab1a,0xc6c0df6ab66c0df2,0x12df150e17babab9,0xd1e61e16d886d510,0x1e16d111eabbd88b,0xe130f114b141414b,0x81e61e10b1cb1cb0,0xab9e16118ab8ab1e,0xeb8ab8ab1e6ab2e6,0xb1b2918112dfeb2b,0xab1176671b221b21,0x1eb11ebeb1ab1c1c,0xb1ab1e180e16160e,0xbab1e16ebeb0e18a,0xb5212df8f1dfeb6a,0x82eb412df312df5e,0xb19eb981b12eb989,0xe14b9b46464beb1,0xbf5fcbabcbab0beb,0xb1ebeb130f8830f0,0xabf5fbd88bd9b669,0x88669b1eb81f5fab,0x18ab88c830f8830f,0x8116612df1512df6,0xf5fab1abf5f1eb11,0x5f6ab6f5f9b6869b,0xe02df0e618ab88cf,0xe76772b2c2c41f1,0xfb2b9b2b9f1df1e2,0x1174b110e2fbabab,0x512df616612624b7,0xb221b22761e76161,0xcab2cfb2c9b2c9b1,0xf3e262e762e72122,0xabfb2e2712df9c0d,0x1b14b1b4b3e1fbab,0xe2111b11b0e14b1,0xc5f1f02df1e176e1,0x2baf1df1e72b2c2c,0xe14b10e21eab2b9b,0xe71e1612df2e14b2,0xcab2cab2c9b2c9b1,0xba100e21eab66e72,0x21b21b0e22ba1b01,0xf1df04b747474b72,0xb5b0b02b7b9097bd,0x2ba0acd00b5bcb0c,0x5b07b07b01e73e2,0xfba7bacd1e71e25b,0xc0df3e271e2a5b5b,0xb5b5bfb3d6e71e2b,0xf812df1e22b886d7,0x2b912dfdb5dbdf1d,0xb2b2b82b8c3f1e75,0xb9816d1e2fb8c8cf,0x86d886d81e7986dd,0x1b2921b29288c88c,0x71e2cc0df5e271e2,0xbfb0e24b747474b,0xf8e70bdbcb8ccbdb,0xe4fb88c8fb8ccc0d,0xc104b31b31b34b30,0x41b41b44b4162025,0xb08b8b9098b2c04b,0x32c38b8bcb0cb8b0,0xe465c5c65e33e45e,0x1e4bb2c2cbb1e2c3,0x32e45c65c65c65c6,0xc8b2cbb6b6bbb1e4,0x41e1515c150e18b2,0xab8bbb8b9b8b9b1e,0xe11b14b11b14b18b,0x2c2cbb1e2c1e4171,0x1b41b1b444b1e4bb,0xe15c19190e14b14,0xe46e14e45c1cb1cb,0xb2cbbababbb1e472,0xc2c1e465c5c68b88,0x9b58ba12df2c58b2,0x8bbb8b9b88bef1df,0xb2c1e465c5c68b8c,0x2c882c8984b2c984,0x5c162c2e482c8bb8,0xc65c665c6625c162,0xe41b4941b4945c65,0x2ccb2c0bbb4e42c4,0x6c0e88c8bb0bbbcb,0x1d68fc1f8b12df58,0x9bd12df2cc12df1d,0x2df9b2c9b9be12df,0xdf0e0c8c8c31f8f1,0x8800e8122df8c022,0xf8222df0e8a87b6c,0x88c0e89b89b8322d,0xc808c8c88cc0e85b,0x2810981b01b890c,0x1b04b840484b0182,0x8cb0cb8801b89098,0xb06c06c08808800b,0x5b05b08808809b09,0x5b5b8c1e81e9bde8,0xc8c5b5b8c8c1e88c,0x6ccc86ccc86c3e88,0xc9b9b2c422df6c1d,0x6c8c0c0c8cfc86c2,0xdf0e86c86c0e8585,0xc8838b8b382b8522,0xc8c8831f0e83b3b8,0x2df6c622df6c68f8,0x1df8e7f522df8822,0xc3f8722df281d8ff,0x8822df2c9b9b2c88,0x1d2e88c0c0c8c30f,0x8ab88c0e8669b118,0x1d1e8c9b9b886d0e,0x81d181d922df6c6c,0xba22df9b1d2c88bd,0x8c8c6d81d9b2c9b9,0x2dfb22df8c1d0e0c,0x8002df8f7f2b8832,0x75c5c70e82281d0e,0xb8830f0e88c88c88,0xdf15150e11e8c9b9,0x1e1911b11b191c22,0xb14b4b114144114b,0xcb1cb0e11b191911,0xb1e81e61e11e80b1,0xe15e81e6181e11ea,0x1e81e6ab2e61e186,0xd88f9b08f39b373f,0x6c0d6cd22df9b0d1,0x2619b7c7c9b102df,0x449b44b4b9b1229b,0x9b228e22df0d9b4b,0x4c4c0b2c2c89b822,0x7c2c1b9b1b2e9b0b,0xe2c0d2c9b2c7c41f,0x99b0d0e9b0d0e9b0,0xcf22df5d0df0d9b9,0xf6c6c0d0d0c0c0d0,0x79b748478749b420,0x9b0d2c2c9b1b1b9b,0xf20f0c0c0d9b999b,0xf1bf9b18f39b383,0x119b7c7c9b202df2,0xb9b0e49b4b1229b2,0xb0b4c4c0b2c2c4b4,0x2c2c7cc5f7c2c9b9,0xe20d0e9b2c9b0d,0xe28b8b1b01b8b28f,0xb74e44b4224b24b0,0x8b8b9098b302df04,0xe38b8bcb0cb8b0b0,0xe41e25e374e43e21,0x6b6bbba7bad22df1,0x6bbb1e472e49e2bb,0xb58b28f032dfbb6b,0xbeaf41f58b132dfe,0xdf1e41e28b41f2c8,0xb1f8bbb8b9b8b602,0x1b24b24b21b1e28b,0x2df232df4b2e44b4,0xb332dfeb99b9ebe2,0xbbbcbb1fcbeb0bb,0xf9b41f2c9b3e43e2,0x2bbb1f2cbb2c1c0d,0x1fb1fbb1e472e49e,0xe612b9b2bfafbbb,0xf1e20e76771432df,0xfbababfb2b7c7cf3,0x2761e71532df0e61,0xababfb9b7c7c9b1e,0xe2624b71174b11fb,0x62e762e721261611,0x2df7d0df0e292922,0x1df7cababfb2e263,0xdf1e41e28b9b8b36,0x2dfdb58b302df732,0xc8b702dff3f58b83,0xe28b3c8bbb8bf3f7,0xdbe22df932df1e41,0xc9b1b9ba32dfdb1b,0xf9bbb6cf9b7c6cf7,0x4b2924b292e2bb43,0x1e476e490e4947e2,0xcb43fcbdb0bbb0e2,0xbfbb43f7cbb0bbb,0x41e2f71df28b8d8b,0x2df8b3c8b0b4c2e,0xe2712df28b40f8b8,0xb32df8d0b1e44c41,0xe28d40f8df22df0b,0xc2e44c41e2632df8,0xc32df0b40f0b1e44,0x10e24b191994b7e1,0x9b2b38f74e19190e,0xbf1e71d32df1e12b,0xdf1e11eab2b7c7cb,0xb9b7c7c9b1e71e32,0xe10e24b2e14b11ea,0x15db0e11eab66e71,0xdf1dbdb1dbdb1e15,0x1d5fdb0e18db8f32,0x2929ab13b1db1316,0x927667ab0e1db116,0xb116abab0c0cab29,0x922951db042df88d,0xab0c0cab29927667,0xbdb1dbdb2e1db0e1,0xab1ab1db16161e1d,0xe16abab0e1db116,0x142dfa1b01ba48f0,0x40464b091202db91,0xb02db909db204b2b,0xa0a00b5bcb0cbab0,0x51f02b060110db11,0xb15b0ab051f7b0db,0xdbdb51fa662b1dbd,0x1432df61aababeca,0xd5f1db1db16d32df,0x2b6db62bd5fab1ab,0xabab9cd5f6ab6d5f,0x811242dfdb2bdbdb,0xb2992766792291b1,0x81e1dbdb1ab0c0ca,0xdb16160e1dbdb2e1,0xbab0e18116ab1ab1,0x5db5342df48fdb6a,0xb891e1542df442df,0xb46464bdb911bdb1,0xbdb2db98982db4b9,0x6d0b06fcbabcbab0,0x9b669b1dbdb16d88,0xfabab06fc3f88c3f,0xf88669b11db81106,0xf618ab88c6d0e8c3,0xdb1816e32df1532d,0x869b06fab1ab06f1,0x88c06f6ab606f9b6,0x1bab61df00e28ab,0x4b7229290e22ba1b,0x7b9097b104b74747,0xb5bcb0cb5b0b02b,0x7be0f01e73e2a0a0,0xe71e25b05b02b7b0,0x2a5b5bfba7bae0f1,0xe71e2ad0df3e271e,0x642df7b5b5bfb3d6,0xb742dfeb5ebb61df,0x1e22b2b82b830f52,0xb8c8cfb2b88bd1e7,0x4b71b292921b1e2f,0xeb98981bd4b74747,0xbcb8ccbeb0bfb30f,0xf0e8bd83e73e20be,0x71e2fb88c8fb8c30,0xdf6e71e2bd0df3e2,0xb7c00e488c88cbd0,0x25c108b8b1b01b8,0x4b34b494944b4162,0xb0cb8b0b04b39393,0xe37c33e45e38b8bc,0xbb1e7c1e465c5c65,0x65c65c61e4bb6b6b,0x7cbb1e434e45c65c,0x2df7c58b7c7cbb7c,0xb88bc61df9b58b84,0x8b7c1e465c5c68b9,0x160e48b8c8bbb8b8,0x494944b41625c25c,0xbb4b7c98984b2c4b,0x660bbbcb7ccb7c0b,0xc0e87c83e4665c5c,0x65c67c2e488c8bb7,0x1e47c2e45c65c65c,0xe18b9b8b9b87c8bb,0xb7c1e41e1515c150,0xe18bab8bbb8b7c8,0x7c1e41e11b15c11b,0x44b1e4bbababbb1e,0x91914b14b1494994,0xe45c1cb1cb0e14b1,0xb1e472e41e173e14,0xbbababb]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 120 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w0,w4,w6,w5,w29,w64,w211],[w27,w4,w6,w5,w29,w64,w211],[w1,w4,w6,w5,w29,w64,w211],[w4,w6,w5,w13,w29,w64,w211],[w2,w4,w6,w5,w29,w64,w211],[w14,w4,w6,w5,w29,w64,w211],[w4,w6,w5,w29,w30,w64,w211],[w165,w4,w6,w5,w29,w64,w211],[w65,w4,w6,w5,w29,w64,w211],[w122,w4,w6,w5,w29,w64,w211],[w4,w9,w6,w5,w29,w64,w211],[w15,w4,w6,w5,w29,w64,w211],[w329,w4,w6,w5,w29,w64,w211],[w4,w56,w6,w5,w29,w64,w211],[w4,w6,w5,w29,w60,w64,w211],[w67,w4,w6,w5,w29,w64,w211],[w4,w6,w85,w5,w29,w64,w211],[w66,w4,w6,w5,w29,w64,w211],[w327,w4,w6,w5,w29,w64,w211]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 120) (nx := stop_x_8) (decHints stop_P 1545 [0xf0f90f61f1b51e1b,0x6f4b3f1f71f201f2,0x36f3404f82f409f2,0x9cc9cc10f81f4b4b,0xf1c70f70f02f14f,0xf92f70fcb1ccbcb7,0x1f5b0f53e1b91f70,0x5cc512fa2f535351,0x1b32e1b51c53b22f,0x1e1b70f2e1bb2f2e,0xfcccc44f334f24f3,0x3cc370f1c1c70f54,0x70f6b1c1c70f3c2f,0x1b51e1bcc1c1c70f,0x5454b546f52520e5,0xe5d2f59590e54b54,0x2e1b51b3b5cb5cb0,0x1e3de1b5e564f6e5,0x1c1c3b2bc1f2b74f,0x1c3b3b31c1c3e33b,0x11b2b90f10e23b1c,0x3f64b10e584f2b1b,0x14b4b56f74194f40,0x1f113f2b9192ba4f,0xb0fd1fabcb1cb3bd,0xf5357550e2525cd5,0x22153b53b5e0f523,0xfcde0fcdb4f76671,0x4f1c4f21cd3b3bd1,0xd1f212d1f121212d,0xfd1f673bd1f76767,0xe2521e5e0f3b3bd1,0x21b233f2e29e5253,0xe3f50fe4f1e71b0e,0x40e24bde21e3b50f,0x3b0e29292cbf24b2,0x22e3b6e722cb2cb2,0x39f21b21b0e2d1f2,0x90e24b0e2424b1e2,0xf2cb2cb0e2dbf292,0x252e259d511f690d,0xb53b551f586f5757,0x51f9d15f1e71e253,0xe271e2fb3b3bfb9d,0x90df6e71e2690df3,0xb0e50e2fb3b3bfb6,0x4b5d1f5549f51b51,0x6f59590e54b54545,0x23e53b5cb5cb0e59,0xf733712219e5250e,0x1211e3b2d60f2da6,0x3373737212121212,0x4b41e4b5e52e3b37,0x4b44b4b67765e52e,0x41b4b6f4111df40e,0xfd7dfd59f1b41b0e,0x9f40e4b44b4b1e4c,0xb1e4c767620e4246,0xe45e4b44b4b44b4,0xe4994494611df79f,0xb1e4c44cb4cb44c0,0xe4341b41b0e40e4,0x9490e44b44b34242,0x3534c4cb4cb0e434,0x530e4b40e4b57535,0x1e4b677654c54c53,0xdfe90dfe90df89f,0x4c76761e4b1e4cf9,0x5f0e91e4c46e4b1e,0xf99f1bfc1bfc10f2,0x2e6f2d6fa4fa9feb,0x40cff6f4b3c9fb9f,0xb4b421df34d9f1cf,0xb80f0c80f80f9594,0x80fe9f80fcb0ccbc,0x64f5fc512fa2f2cf,0x53e95353586f523f,0xfc0affc53f50c53b,0xf1e907f9363ffc3,0x931af17f3fc0c0c8,0xe93980f0c0c80f1e,0xf980f6b0c0c80f31,0xaf51b51b0e54e980,0x454b53cf52520e52,0xcb5cb0e59594b545,0x52e9599e522f53b5,0x91e331f2b2b27f1e,0x1e91e33b0c0c3b1e,0xc0c331e93b0c0c3b,0xf54cf90f11e93b30,0x712211e1b5183f73,0x52f27fbdbd53f766,0xb11e1b21b52f1c1c,0x19bd93f14b741464,0x1cb1c52f145f47f9,0xbe1b21e1b52fabcb,0xf12121257f1a3f21,0x52f7676752f21252,0xd1c1c52f52f61c1c,0x1b21b3af0e250e2b,0x90e24b0e2424b21e,0xf2cb2cb0e24af292,0xaf1e71e21e1bdc0d,0xfb1c1cfb2bc3f2b0,0xdf3e271e2ee1b21b,0xdf71c1c3e71e2dc0,0x450e4fb1c1cfbdc0,0x42420e40e4b67f0e,0x49490e44b1b4b5af,0x1b4c4cb4cb0e455f,0x9b363f1e4b37761e,0xb1b0e4b1e1b1e4c3,0xe4b44b4b5e1b0e4,0xe4c46e4b1e4c7676,0xfe31df85810f77f1,0xfb4f1e1bb2f1b55c,0x89f59f9ba6f15fe4,0xc0c62f1e907f99b,0x7f2893f6af0e962f,0x849b484b9b7cf828,0xccb0c62f8c91b94b,0x1b4e95e1b62f8cb0,0xf1e99b8af7af9b2e,0x2f9b1e962f0c0c62,0x4f1e962f62f0c0c6,0xb4b1e2c4f2341f32,0x52e2541df20e4b44,0xa3f21e4c3f3f317f,0x641df24b41e4b1e2,0x3f41f7af1b0e21b2,0xe4b21e4b1e4c41ff,0xe4b24b4b5e28cf22,0x2929297f242e4b42,0xcbcb22cb29cf4c1e,0xe470e450e41e4c22,0x44b21e4b741b41b0,0x4cb4cb0e4749490e,0x22d4f13c5f334f4c,0x4c3bbf31af1e4b17,0xaf1e4b172257f11e,0x4b1e4cc5fbbfc5f8,0xc7212aaf10e4b20e,0x4f1e4c46e4b24c24,0x575fa4f174f6d6d4,0x7667122151acf85f,0x3f172f0c0c72f1e9,0x211b1a7fbcf1b6d9,0xc0c72f1e9766712,0x94b741464b10e96d,0xfabcb1cb0c72f192,0x23e92aaf18cf2172,0x2f71e972f21272f1,0x50e21e972f60c0c7,0xf21b21b0e2baf0e2,0x94b0e2424b20e9cc,0xcd0df2cb2cb0e292,0x1e71e22b30f2b54f,0xe71e2fb0c0cfb1e9,0x71e2fb0c0cfb1e91,0x91e2cd0df22e9292,0xe9cd0df70c0c771e,0x1b0e4dcf0e450e41,0xcf42420e4ecf41b4,0x4cb4cb0e494b1e9f,0xe4b377639b3c2f4c,0x1e4b67761e4c1e91,0xe4b44b4b1e4c1e9,0xe4b2e94b91e4c1e9,0x1e942]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 19 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w4,w6,w5,w29,w64,w211]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 19) (nx := stop_x_9) (decHints stop_P 48 [0x1ff0f90f1b1b61f,0x4b09f26f4bf1f71f,0xb36f1ecb04f9982f,0xf4b10f1b4b1b81f1,0xf02f4b1ecb1b9914,0x1ecbb0f9991f4b92,0x7ecb11f994b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xc4850007d5d57777
def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 40) (p2 := 58) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129091__k13

theorem PEqualNP.Outside.V_meta_129091__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14160724636988700535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14160724636988700535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129091__k13.upper, PEqualNP.Outside.V_meta_129091__k13.lower⟩
