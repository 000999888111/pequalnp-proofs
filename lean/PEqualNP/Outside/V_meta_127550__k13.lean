import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127550__k13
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
def w0 : Nat := 0xa0a00000a0a
def w1 : Nat := 0xf0000000f00
def w2 : Nat := 0xf0f00000a0a
def w3 : Nat := 0xaaaa0000aaaa
def w4 : Nat := 0xf0f05050f0f0
def w5 : Nat := 0xfcfc0000fcfc
def w6 : Nat := 0xff000000ff00
def w7 : Nat := 0xffff0000aaaa
def w8 : Nat := 0xa000a000a000a
def w9 : Nat := 0xa0a0a000a0a0a
def w10 : Nat := 0xf0f0f000a0a0a
def w11 : Nat := 0xaa00aa00aa00aa
def w12 : Nat := 0xaa0aaa00aa0aaa
def w13 : Nat := 0xaa22aa00aa22aa
def w14 : Nat := 0xaaaaaa00aaaaaa
def w15 : Nat := 0xf0f0f000f0f0f0
def w16 : Nat := 0xfafafa00fafafa
def w17 : Nat := 0xfc00fc00fc00fc
def w18 : Nat := 0xfcfcfc00fcfcfc
def w19 : Nat := 0xff000000ff0000
def w20 : Nat := 0xff0fff00aa0aaa
def w21 : Nat := 0xffffff00000000
def w22 : Nat := 0xffffff00aaaaaa
def w23 : Nat := 0xffffff00f0f0f0
def w24 : Nat := 0x202020202020202
def w25 : Nat := 0x2aa02aa02aa02aa
def w26 : Nat := 0x300030003000300
def w27 : Nat := 0x303000007070000
def w28 : Nat := 0x303000057570000
def w29 : Nat := 0x303030302020202
def w30 : Nat := 0x3ff000003ff0000
def w31 : Nat := 0x500050005000500
def w32 : Nat := 0x5000f0005000f00
def w33 : Nat := 0xa0000000a000000
def w34 : Nat := 0xa000a000a000a00
def w35 : Nat := 0xa000a0a0a000a0a
def w36 : Nat := 0xa000f000a000f00
def w37 : Nat := 0xa00aaaa0a00aaaa
def w38 : Nat := 0xa00ff000a00ff00
def w39 : Nat := 0xa0a00000a0a0000
def w40 : Nat := 0xa0a08080a0a0808
def w41 : Nat := 0xa0a0a0a0a0a0a0a
def w42 : Nat := 0xa0f00000a0f0000
def w43 : Nat := 0xaff00000aff0000
def w44 : Nat := 0xc000c0c0c000c0c
def w45 : Nat := 0xc00cccc0c00cccc
def w46 : Nat := 0xc0c0c0c08080808
def w47 : Nat := 0xc0c0c0c0c0c0c0c
def w48 : Nat := 0xf0000000f000000
def w49 : Nat := 0xf0005000f000500
def w50 : Nat := 0xf000a000f000a00
def w51 : Nat := 0xf000c000f000c00
def w52 : Nat := 0xf000f000f000f00
def w53 : Nat := 0xf0500000f050000
def w54 : Nat := 0xf0a0a0a0f0a0a0a
def w55 : Nat := 0xf0a0f0a0f0a0f0a
def w56 : Nat := 0xf0f00000a0a0000
def w57 : Nat := 0xf0f00000f0f0000
def w58 : Nat := 0xf0f0c0c0a0a0808
def w59 : Nat := 0xf0f0c0c0f0f0c0c
def w60 : Nat := 0xf0f0f0f0a000a00
def w61 : Nat := 0xf0f0f0f0a0a0000
def w62 : Nat := 0xf0f0f0f0a0a0808
def w63 : Nat := 0xf0f0f0f0a0a0a0a
def w64 : Nat := 0xf0f0f0f0f000000
def w65 : Nat := 0xfaa00aa0faa00aa
def w66 : Nat := 0x2222000022220000
def w67 : Nat := 0x2222222222222222
def w68 : Nat := 0x3030303030303030
def w69 : Nat := 0x3300000033000000
def w70 : Nat := 0x3300330033003300
def w71 : Nat := 0x3333000033330000
def w72 : Nat := 0x3333333322222222
def w73 : Nat := 0x4444444444444444
def w74 : Nat := 0x5050505050505050
def w75 : Nat := 0x5400540054005400
def w76 : Nat := 0x5454545454545454
def w77 : Nat := 0x5454fcfc5454fcfc
def w78 : Nat := 0x54fc54fc54fc54fc
def w79 : Nat := 0x5500440055004400
def w80 : Nat := 0x5500550055005500
def w81 : Nat := 0x55005f0055005f00
def w82 : Nat := 0x5500770055007700
def w83 : Nat := 0x5500ff005500ff00
def w84 : Nat := 0x5555000055550000
def w85 : Nat := 0x5555555500000000
def w86 : Nat := 0x5555555555000000
def w87 : Nat := 0x5555555555505050
def w88 : Nat := 0x5555ffff00000000
def w89 : Nat := 0x55ff000055ff0000
def w90 : Nat := 0x55ff55ff00aa00aa
def w91 : Nat := 0x5700570057005700
def w92 : Nat := 0x5703570357025702
def w93 : Nat := 0x5757000057570000
def w94 : Nat := 0x5f5500005f550000
def w95 : Nat := 0x8888888888888888
def w96 : Nat := 0x88aa88aa88aa88aa
def w97 : Nat := 0x88aaaaaa88aaaaaa
def w98 : Nat := 0x8a8a8a8a8a8a8a8a
def w99 : Nat := 0x8c8c8c8c8c8c8c8c
def w100 : Nat := 0xa0a0a0a0a0a0a0a0
def w101 : Nat := 0xa0aaa0aaa0aaa0aa
def w102 : Nat := 0xa0aaaaaaa0aaaaaa
def w103 : Nat := 0xa800a800a800a800
def w104 : Nat := 0xa800fc00a800fc00
def w105 : Nat := 0xa8a80000a8a80000
def w106 : Nat := 0xa8a8a8a8a8a8a8a8
def w107 : Nat := 0xa8a8fcfca8a8fcfc
def w108 : Nat := 0xa8aaa8aaa8aaa8aa
def w109 : Nat := 0xa8fc00fca8fc00fc
def w110 : Nat := 0xa8fca8fca8fca8fc
def w111 : Nat := 0xaa000000aa000000
def w112 : Nat := 0xaa000a00aa000a00
def w113 : Nat := 0xaa008800aa008800
def w114 : Nat := 0xaa00aa00aa00aa00
def w115 : Nat := 0xaa00aaaaaa00aaaa
def w116 : Nat := 0xaa00ff00aa00ff00
def w117 : Nat := 0xaa02aa02aa02aa02
def w118 : Nat := 0xaa888888aa888888
def w119 : Nat := 0xaa88aa88aa88aa88
def w120 : Nat := 0xaaa0aaa0aaa0aaa0
def w121 : Nat := 0xaaaa0000aaaa0000
def w122 : Nat := 0xaaaa00aaaaaa00aa
def w123 : Nat := 0xaaaa8888aaaa8888
def w124 : Nat := 0xaaaaa0a0aaaaa0a0
def w125 : Nat := 0xaaaaaa00aaaaaa00
def w126 : Nat := 0xaaaaaaaaaaaaaaaa
def w127 : Nat := 0xaaff0000aaff0000
def w128 : Nat := 0xaaff88ccaaff88cc
def w129 : Nat := 0xaaffffffaaaaaaaa
def w130 : Nat := 0xab00ab00ab00ab00
def w131 : Nat := 0xafaa0f00afaa0f00
def w132 : Nat := 0xafaaafaaafaaafaa
def w133 : Nat := 0xb0b0b0b0b0b0b0b0
def w134 : Nat := 0xc0c0c0c0c0c0c0c0
def w135 : Nat := 0xcccc8888cccc8888
def w136 : Nat := 0xcccccccc88888888
def w137 : Nat := 0xcccccccccccccccc
def w138 : Nat := 0xcccceecccccceecc
def w139 : Nat := 0xccffccccccffcccc
def w140 : Nat := 0xcececececececece
def w141 : Nat := 0xcfcccfcccfcccfcc
def w142 : Nat := 0xd0d0d0d0d0d0d0d0
def w143 : Nat := 0xdd00dd00dd00dd00
def w144 : Nat := 0xddddccccddddcccc
def w145 : Nat := 0xee00cc00ee00cc00
def w146 : Nat := 0xee00ee00ee00ee00
def w147 : Nat := 0xeeeecccceeeecccc
def w148 : Nat := 0xeeeeeeeeeeeeeeee
def w149 : Nat := 0xf000f000f000f000
def w150 : Nat := 0xf000ff00f000ff00
def w151 : Nat := 0xf0f00000f5f50000
def w152 : Nat := 0xf0f0f0f0f0f0f0f0
def w153 : Nat := 0xf0f0fafaf0f0fafa
def w154 : Nat := 0xf0f0fff0f0f0fff0
def w155 : Nat := 0xf0faf0faf0faf0fa
def w156 : Nat := 0xf0fafafaf0fafafa
def w157 : Nat := 0xf0ff0000f0ff0000
def w158 : Nat := 0xf0ffc0ccf0ffc0cc
def w159 : Nat := 0xf0fff0f0f0fff0f0
def w160 : Nat := 0xf0ffffffa0aaaaaa
def w161 : Nat := 0xf0fffffff0fafafa
def w162 : Nat := 0xf2f2f2f2f2f2f2f2
def w163 : Nat := 0xf3f3f3f3f2f2f2f2
def w164 : Nat := 0xf500f500f500f500
def w165 : Nat := 0xf500ff00f500ff00
def w166 : Nat := 0xf5f0f5f0f5f0f5f0
def w167 : Nat := 0xf5f0fff0f5f0fff0
def w168 : Nat := 0xf5f50000f5f50000
def w169 : Nat := 0xf5f5f0f0f5f5f0f0
def w170 : Nat := 0xf5f5f5f500000000
def w171 : Nat := 0xf5f5f5f5f0f0f0f0
def w172 : Nat := 0xf5f5f5f5f5f0f0f0
def w173 : Nat := 0xf5ff0000f5ff0000
def w174 : Nat := 0xf5fff5ffa0aaa0aa
def w175 : Nat := 0xf5fff5fff0faf0fa
def w176 : Nat := 0xfa00fa00fa00fa00
def w177 : Nat := 0xfaf0f0f0faf0f0f0
def w178 : Nat := 0xfaf0faf0faf0faf0
def w179 : Nat := 0xfafaf0f0fafaf0f0
def w180 : Nat := 0xfafaf0fafafaf0fa
def w181 : Nat := 0xfafaf8f8fafaf8f8
def w182 : Nat := 0xfafafafafafafafa
def w183 : Nat := 0xfc000000fc000000
def w184 : Nat := 0xfc00fc00fc00fc00
def w185 : Nat := 0xfc00fc00fd00fd00
def w186 : Nat := 0xfc00fcfcfc00fcfc
def w187 : Nat := 0xfc54fc54fc54fc54
def w188 : Nat := 0xfca8fca8fca8fca8
def w189 : Nat := 0xfcfc0000a8a80000
def w190 : Nat := 0xfcfc0000fcfc0000
def w191 : Nat := 0xfcfcfcfca8a8a8a8
def w192 : Nat := 0xfcfcfcfcf8f8f8f8
def w193 : Nat := 0xfcfcfcfcfcfcfcfc
def w194 : Nat := 0xfcffccccfcffcccc
def w195 : Nat := 0xfcfffcfcfcfffcfc
def w196 : Nat := 0xfd00fd00fd00fd00
def w197 : Nat := 0xfdfdccccfdfdcccc
def w198 : Nat := 0xfdffccccfdffcccc
def w199 : Nat := 0xff000000ff000000
def w200 : Nat := 0xff000300ff000300
def w201 : Nat := 0xff000a00ff000a00
def w202 : Nat := 0xff005500ff005500
def w203 : Nat := 0xff00aa00ff00aa00
def w204 : Nat := 0xff00cc00aa008800
def w205 : Nat := 0xff00cc00ff00cc00
def w206 : Nat := 0xff00f000ff00f000
def w207 : Nat := 0xff00ff00ff00ff00
def w208 : Nat := 0xff030000ff030000
def w209 : Nat := 0xff0a0000ff0a0000
def w210 : Nat := 0xff0a0a0aff0a0a0a
def w211 : Nat := 0xff0aff0aff0aff0a
def w212 : Nat := 0xff0f0f0fff0a0a0a
def w213 : Nat := 0xff550000ff550000
def w214 : Nat := 0xffaa0000ffaa0000
def w215 : Nat := 0xffaa00aaffaa00aa
def w216 : Nat := 0xffaaaaaaffaaaaaa
def w217 : Nat := 0xffaaff00ffaaff00
def w218 : Nat := 0xffaaffaaffaaffaa
def w219 : Nat := 0xffccccccffcccccc
def w220 : Nat := 0xffccffccffccffcc
def w221 : Nat := 0xfff00000fff00000
def w222 : Nat := 0xfff0f0f0fff0f0f0
def w223 : Nat := 0xfff0f5f0fff0f5f0
def w224 : Nat := 0xfff0fcf0fff0fcf0
def w225 : Nat := 0xfff0fff0fff0fff0
def w226 : Nat := 0xfff5f0f0fff5f0f0
def w227 : Nat := 0xfffafafafffafafa
def w228 : Nat := 0xffff0000aaaa0000
def w229 : Nat := 0xffff0000ffff0000
def w230 : Nat := 0xffff0303aaaa0202
def w231 : Nat := 0xffff0a00ffff0a00
def w232 : Nat := 0xffff0a0affff0a0a
def w233 : Nat := 0xffff0f00ffff0f00
def w234 : Nat := 0xffff55ffaaaa00aa
def w235 : Nat := 0xffff55ffffaa00aa
def w236 : Nat := 0xffffaaaaffffaaaa
def w237 : Nat := 0xffffcccc0a0a0808
def w238 : Nat := 0xffffccccaaaa8888
def w239 : Nat := 0xffffccccffffcccc
def w240 : Nat := 0xfffff0f0fafaf0f0
def w241 : Nat := 0xfffff0f0fffff0f0
def w242 : Nat := 0xfffffcfcfafaf8f8
def w243 : Nat := 0xffffff00ffffff00
def w244 : Nat := 0xffffffff00000000
def w245 : Nat := 0xffffffff00aa00aa
def w246 : Nat := 0xffffffff00aaaaaa
def w247 : Nat := 0xffffffff0a000a00
def w248 : Nat := 0xffffffff0a0a0000
def w249 : Nat := 0xffffffff0a0a0a0a
def w250 : Nat := 0xffffffff0f000000
def w251 : Nat := 0xffffffffa0aaa0aa
def w252 : Nat := 0xffffffffa8a8a8a8
def w253 : Nat := 0xffffffffaa008800
def w254 : Nat := 0xffffffffaa00aa00
def w255 : Nat := 0xffffffffaaaa0000
def w256 : Nat := 0xffffffffaaaa8888
def w257 : Nat := 0xffffffffaaaaaaaa
def w258 : Nat := 0xfffffffff0f0f0f0
def w259 : Nat := 0xfffffffffafaf0f0
def w260 : Nat := 0xfffffffffafafafa
def w261 : Nat := 0xffffffffff000000
def w262 : Nat := 0xffffffffff00f000
def w263 : Nat := 0xfffffffffff0f0f0

def s0_T : Nat := 18068717411758045888
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[6,7,9,11,12,13,14,15],[0,1,2,3,4,5,8,10])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 1 = s0_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7378697629483820646
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w126,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 8825501086245354106
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w126,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8246779703540740722
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w126,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 2025524839466146844
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s4_s_0
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4],[0,1,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w126,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [0x1e0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 2291804230535487438
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s5_s_0
  · exact s5_s_1
  · exact s5_s_2
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(2,[(1,0,1)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,6,7,8,9,10,11,12],[0,4,5,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 4 4 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[5,0,2,3,4,1,6]]
def s5_d_3 : List (List Nat) := [[w137,0xe0e0e0e0e0e0e0e0,w148,w207],[w148,w152,w207,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w70,w126,w137,w152,w207],[w126,w137,w152,w207,w220],[w137,w148,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 9 [0x342033110]) s5_cfg (s5_l_3) s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 13 [0x1e542021e58e1611]) s5_cfg (s5_l_4) s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 8970181431921507452
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s6_s_0
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w126,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x1e0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 9114861777597660798
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,6,11,7,4,9,8,1,10,5,2,13,14,12]]
def s7_d_2 : List (List Nat) := [[w95,w148,w152],[w98,w137,w152],[w99,w126,w152],[w100,w137,w182],[0xa2a2a2a2a2a2a2a2,w137,w152],[w126,w133,w137],[w126,w134,w193],[w126,0xc4c4c4c4c4c4c4c4,w152],[w126,w137,w142],[w126,w137,w162],[w126,w137,0xf4f4f4f4f4f4f4f4],[w126,w140,w152],[w126,0xdcdcdcdcdcdcdcdc,w152],[0xaeaeaeaeaeaeaeae,w137,w152],[0xbabababababababa,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 15 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w41,w126,w137,w152],[w47,w126,w137,w152],[w67,w126,w137,w152],[w68,w126,w137,w152],[w73,w126,w137,w152],[w74,w126,w137,w152],[w95,w126,w137,w152],[w100,w126,w137,w152],[w126,w134,w137,w152],[w126,w137,w148,w152],[w126,w137,w152,w182],[w126,w137,w152,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 15) (nx := s7_x_2) (decHints s7_P 18 [0xb3ba982b7651b43,0x210210]) s7_cfg (s7_l_2) s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 12 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w126,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 12) (nx := s7_x_3) (decHints s7_P 12 [0x1837a09450b62]) s7_cfg (s7_l_3) s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 1 = s7_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 9186920471163993982
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,8,9,10,11,12,13,14],[0,7,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 3 - 1) 13 3 (Nat.pow 2 3) (mkRep 3 13) (Nat.pow 2 39 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0xcfe0]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 1 = s8_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 9136817160793652940
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (11574427654092267680,3,[1,3],false) := mkSlice (w := 5) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(11574427654092267680,3,[1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,2,1)]),(0,[(0,1,2)]),(0,[(2,0,1)]),(0,[(0,0,1)]),(0,[(2,2,1),(2,0,3)]),(0,[(2,0,1),(2,2,3)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,6,7,9,10,11,12,13,14],[0,1,4,5,8,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 8 8 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,8,11,2,3,9,4,10,5,1,6,7,13,12]]
def s9_d_4 : List (List Nat) := [[w67,w95,w137,w152,w207],[w67,w126,w137,w142,w207],[w68,w98,w137,w152,w207],[w68,w126,w134,w137,w207],[w98,w137,w152,w207],[w126,w137,w142,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 6 [0x1e0b1ea3e0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 6 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w67,w126,w137,w152,w207],[w68,w126,w137,w152,w207],[w95,w126,w137,w152,w207],[w126,w134,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 6) (nx := s9_x_4) (decHints s9_P 60 [0x62e011e61b055e01,0x1e302002b072e01e,0xe84e01330e023300,0x443e01e80e01001,0x4420e01e4020]) s9_cfg (s9_l_4) s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 4 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 4) (nx := s9_x_5) (decHints s9_P 13 [0x7e950023e92e0107]) s9_cfg (s9_l_5) s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 1 = s9_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 9208874754848358092
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s10_s_0
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,6,7,9,10,11,12,13,14,18,19,22,23,24,25,26,27,28,29,30],[0,1,4,5,8,15,16,17,20,21,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 11 - 1) 21 11 (Nat.pow 2 11) (mkRep 11 21) (Nat.pow 2 231 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_7 : List (List Nat) := [[w126,w137,w152,w207,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x22fe0]) s10_cfg (LevelN_nil true s10_T 6) rfl rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
theorem s10_n_7 : 1 = s10_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 8536140394893047414
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s11_s_0
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w126,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x1e0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 7089336938131513954
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s12_s_0
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w126,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x1e0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 8602569503024510818
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s11_B s11_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,5,6,8,9,10,12,13,14],[0,2,3,4,7,11,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 6655295901103053916
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_2 : List (List Nat) := [[w126,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 6727354594669387100
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,6,8,10,11,12,14],[0,1,5,7,9,13,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 6799976246779207262
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s16_s_0
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w126,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1e0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 6831501925214478030
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(0,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,6,7,9,10,11,12,14],[0,4,5,8,13,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,4,2,5,0,3,6]]
def s17_d_3 : List (List Nat) := [[w100,w126,w137,w149],[w126,w149,w152,0xfcccfcccfcccfccc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w74,w126,w137,w152,w207],[w100,w126,w137,w152,w207],[w126,w137,w149,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 8 [0xe53211]) s17_cfg (s17_l_3) s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 3 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 14 [0x605e41e012231e4,0x1e]) s17_cfg (s17_l_4) s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 6908344593874378446
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s18_s_0
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,6,7,9,10,11,12,14,16,17,18,19,20,22,23,24,25,26,27,28,30],[0,4,5,8,13,15,21,29,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 (Nat.pow 2 9 - 1) 23 9 (Nat.pow 2 9) (mkRep 9 23) (Nat.pow 2 207 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_6 : List (List Nat) := [[w126,w137,w152,w207,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x1cfe0]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 1 = s18_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 8391460049216894068
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_2 : List (List Nat) := [[w126,w137,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 1 = s19_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 3 := lowSearch s19_B s19_l_2 (by decide +kernel)

def s20_T : Nat := 9185794554077020026
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s20_B s11_B s11_L (by decide +kernel)
def s20_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s20_s_0
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,8,9,10,11,12,13,14],[0,2,7,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x5e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 8793412449266596360
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s21_s_0
  · exact s21_s_1
  · exact s21_s_2
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(2,[(0,0,1)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,9,11,12,13,14],[0,1,2,4,5,6,7,8,10,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 4 4 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,4,2,3,5,1,6]]
def s21_d_3 : List (List Nat) := [[w41,w95,w152,w207],[0x7700770077007700,w95,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w41,w126,w137,w152,w207],[w95,w126,w152,w207],[w100,w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 9 [0x331243001]) s21_cfg (s21_l_3) s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 14 [0x55e01e521261e040,0x1e]) s21_cfg (s21_l_4) s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 1 = s21_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 9172840717960903176
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s22_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (187647121205930,3,[1,2,3],false) := mkSlice (w := 1) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s22_B s19_B s19_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,6,[0,1,2,3],false),(187647121205930,3,[1,2,3],false),(12297641735351828480,3,[1,2,3],false),(57421771435671756,3,[0,2,4],false),(14699973487531969536,4,[0,2,4],false),(17361376567555522560,3,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s22_s_0
  · exact s22_s_1
  · exact s22_s_2
  · exact s22_s_3
  · exact s22_s_4
  · exact s22_s_5
  · exact s22_s_6
  · exact s22_s_7
  · exact s22_s_8
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(4,[]),(7,[]),(0,[]),(6,[]),(3,[(0,0,1)]),(2,[]),(7,[(1,0,2)]),(3,[]),(1,[(1,0,3)]),(1,[]),(5,[]),(3,[(0,1,2)]),(3,[(0,2,3)]),(3,[(0,0,2)]),(3,[(2,3,2)]),(3,[(2,1,2)]),(3,[(2,3,2),(2,1,4)]),(3,[(2,1,2),(2,3,4)]),(3,[(2,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,9,11,12,13,14,18,19,22,24,25,26,27,28,29,30],[0,1,2,4,5,6,7,8,10,15,16,17,20,21,23,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 20 20 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,3,1,4,2,7,5,6,27,11,9,23,24,25,28,10],[30,26,22,21,20,8,29,32,12,31,33,37,36,41,40,47],[13,19,17,18,43,50,48,16,42,15,39,35,34,38,51,52],[14,53,54,44,45,46,49]]
def s22_d_4 : List (List Nat) := [[0xfff0aaa0fff0aaa,w126,w137,w152,w207],[0x3300770033007700,w126,w135,w152,w236],[0x3300770033007700,w126,w137,w152,w236],[0x4c4c4c4c4c4c4c4c,w137,w152,w207,w236],[w74,w134,w137,w207,w236],[0x7070707070707070,w137,w152,w207,w236],[w99,w137,w152,w207,w236],[w100,w137,w149,w207,w236],[w126,w135,w152,w203,w207],[w126,w135,w152,0xffccff88ffccff88,w236],[w133,w137,w152,w207,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x50]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 11 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w41,w73,w137,w152,w207,w229],[w41,w126,w137,w149,w207,w229],[w47,w74,w126,w137,w207,w229],[w52,w100,w126,w137,w207,w229],[0x3333222233332222,w126,w152,w207,w236],[w73,w137,w152,w207,w236],[0x4c4c4c4c4c4c4c4c,w126,w137,w152,w207,w229],[w74,w126,w134,w137,w207,w229],[w74,w137,w152,w207,w236],[0x50f050f050f050f0,w126,w137,w152,w207,w229],[0x7070707070707070,w126,w137,w152,w207,w229],[0x7700770077007700,w126,w137,w152,w229],[w95,w137,w152,w182,w207,w229],[w95,w137,w152,w207,w236],[0x88cc88cc88cc88cc,w126,w152,w207,w229],[w99,w126,w137,w152,w207,w229],[w100,w126,w137,w149,w207,w229],[w100,w137,w152,w207,w236],[0xa0f0a0f0a0f0a0f0,w126,w137,w152,w207,w229],[w126,w133,w137,w152,w207,w229],[w126,w134,w137,w152,w207,w236],[w126,w134,w137,w182,w207,w229],[w126,0xc0ccc0ccc0ccc0cc,w152,w207,w229],[w126,0xc4c4c4c4c4c4c4c4,w137,w152,w207,w229],[w126,0xc8c8c8c8c8c8c8c8,w137,w152,w207,w229],[w126,w135,w137,w152,w207,w236],[w126,w135,w152,w207,w236],[w126,w137,w149,w152,w207,w236],[w126,w137,w152,0xf300f300f300f300,w229],[w126,w137,w152,w203,w207,w236],[w126,w137,w152,w207,w232],[w126,w137,w152,w207,0xffff8888ffff8888],[w126,w137,w152,w207,0xffffa0a0ffffa0a0],[w126,w137,w152,w207,0xffffaa00ffffaa00],[w126,w137,w152,w207,0xfffff000fffff000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 11) (nx := s22_x_4) (decHints s22_P 115 [0xb211220e02ea0e09,0xe026b21b10b1e25,0xb12211332b12e01b,0x372233a6556c0e12,0x80e01010b198226b,0x67c01b21205b20e0,0xbbb22006657b520e,0xb8c09b0803b00aa8,0x10e5111e610e0913,0x1e31e9]) s22_cfg (s22_l_4) s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
set_option maxHeartbeats 0 in
theorem s22_n_5 : 35 = s22_d_5.length := by decide +kernel
def s22_d_6 : List (List Nat) := [[w41,w126,w137,w152,w207,w229],[w47,w126,w137,w152,w207,w229],[w52,w126,w137,w152,w207,w229],[w73,w126,w137,w152,w207,w229],[w74,w126,w137,w152,w207,w229],[w80,w126,w137,w152,w207,w229],[w95,w126,w137,w152,w207,w229],[w100,w126,w137,w152,w207,w229],[w114,w126,w137,w152,w207,w229],[w126,w134,w137,w152,w207,w229],[w126,w137,w149,w152,w207,w229],[w126,w137,w152,w182,w207,w229],[w126,w137,w152,w207,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 35) (nx := s22_x_5) (decHints s22_P 315 [0xe03770e09c330e1,0xb1000e19b160e0ac,0xbc305e4012210e08,0x1001e400cc07b2e0,0x33003dc332e4122,0xe2771e3ec000b0e,0x9b234e21e4fc0021,0x2110d332e22b2233,0x7b8223b2204e2377,0x20e32d0031d334e4,0x120e13322771e30e,0x3d011eb312e45b00,0x61311cb10e4b0e60,0x26b330e1224466fb,0x10e5d04d01137712,0x4990b1c100c01100,0x6106d01e3bb0013e,0xb3c82c2121e12e46,0x404b4b1edb3e400d,0x4c8b1c2121dbdb2e,0xe5c07d01e37e45c,0x2c1e20e022cb00e7,0xb12e0773113008d0,0x513b2000c12b2aaf,0xad9d2e5003c66225,0xbd2e0554c1ba05,0x5]) s22_cfg (s22_l_5) s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 13 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w126,w137,w152,w207,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 13) (nx := s22_x_6) (decHints s22_P 31 [0xb1b9beb80b4b4b6b,0xb0eabcbabab2b773,0x5b1eab1e44b8b4bb,0x5eab7b77]) s22_cfg (s22_l_6) s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 1 = s22_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 6337787282576398324
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s23_B s19_B s19_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s23_s_0
  · exact s23_s_1
  · exact s23_s_2
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,4,5,6,7,8,9,10,12,14],[0,1,3,11,13,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[5,1,2,3,4,0,6]]
def s23_d_3 : List (List Nat) := [[w106,w152,w193,w207],[w126,w193,w207,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w52,w126,w137,w152,w207],[w126,w137,w152,w207,w225],[w126,w152,w193,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 9 [0x201134330]) s23_cfg (s23_l_3) s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 3 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 3) (nx := s23_x_4) (decHints s23_P 11 [0x42024e16119e5]) s23_cfg (s23_l_4) s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 1 = s23_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 6339476158206859258
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s24_s_0
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,8,9,10,12,14],[0,2,11,13,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0xcfe0]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 1 = s24_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 6340883533090740218
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,8,9,10,12,14,16,17,18,19,20,21,22,23,24,25,26,28,30],[0,2,11,13,15,27,29,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 8 - 1) 24 8 (Nat.pow 2 8) (mkRep 8 24) (Nat.pow 2 192 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w126,w137,w152,w207,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x22fe0]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 1 = s25_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 6339644374896013560
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (3689292520605548544,5,[0,2,3],false) := mkSlice (w := 16) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,7,[0,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(2459565876494606882,4,[2,3,4],false),(723401728380766730,3,[1,3,4],false),(12249977906276641280,4,[1,2,4],false),(3689292520605548544,5,[0,2,3],false),(1085086035472220160,4,[0,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s26_s_0
  · exact s26_s_1
  · exact s26_s_2
  · exact s26_s_3
  · exact s26_s_4
  · exact s26_s_5
  · exact s26_s_6
  · exact s26_s_7
  · exact s26_s_8
  · exact s26_s_9
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(9,[]),(6,[]),(7,[(1,0,1)]),(3,[]),(2,[]),(5,[]),(0,[]),(4,[]),(1,[(0,2,3)]),(1,[]),(8,[(1,0,1)]),(4,[(2,0,3)]),(1,[(2,2,1)]),(1,[(0,0,3)]),(2,[(0,2,3)]),(3,[(0,0,1)]),(1,[(2,3,2)]),(1,[(2,3,1)]),(3,[(2,0,2)]),(1,[(0,0,2)]),(8,[(2,2,0)]),(3,[(0,0,2)]),(0,[(2,3,1)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(9,[(2,0,1)]),(1,[(1,1,2)]),(1,[(2,0,1)]),(3,[(2,0,1)]),(1,[(2,2,1),(2,0,4)]),(0,[(1,1,3)]),(2,[(2,3,2)]),(2,[(0,2,3),(1,1,4)]),(2,[(0,0,3)]),(2,[(2,0,2)]),(4,[(2,0,1)]),(4,[(1,0,3)]),(1,[(2,2,1),(2,3,4)]),(1,[(2,0,2),(2,3,4)]),(1,[(2,3,2),(1,1,4)]),(1,[(0,0,2),(0,3,4)]),(1,[(0,2,3),(2,0,4)]),(1,[(0,0,3),(2,4,1)]),(1,[(0,0,2),(2,4,1)]),(1,[(1,1,2),(0,3,4)]),(4,[(1,1,2),(0,0,4)]),(1,[(2,0,1),(2,3,4)]),(1,[(2,0,1),(2,2,4)]),(3,[(0,0,3),(0,0,1)]),(2,[(0,0,3),(1,1,4)]),(1,[(0,2,3),(2,4,1)]),(1,[(0,2,3),(1,1,4)]),(1,[(0,0,3),(0,2,3)]),(2,[(2,2,1)]),(1,[(2,0,2),(1,1,4)]),(4,[(0,0,3)]),(1,[(1,1,2),(0,2,3)]),(2,[(0,0,2)]),(1,[(0,0,3),(2,0,1)]),(4,[(2,0,3),(1,2,4)]),(8,[(2,2,1),(2,0,3)]),(3,[(0,0,1),(2,0,2)]),(1,[(2,0,2),(0,2,3)]),(1,[(0,0,2),(0,2,3)]),(1,[(0,0,3),(2,3,1)]),(2,[(2,0,1)]),(7,[(2,0,1)]),(3,[(2,3,2),(2,1,4)]),(2,[(2,0,2),(1,1,4)]),(2,[(2,2,1),(0,2,3)]),(4,[(0,0,3),(1,0,3)]),(1,[(2,3,1),(0,2,3)]),(1,[(2,2,1),(0,2,3)]),(1,[(0,0,3),(2,2,1)]),(1,[(0,0,3),(2,0,2)]),(8,[(0,0,2)]),(1,[(0,0,2),(2,0,1)]),(1,[(0,0,3),(2,2,1),(0,2,3)]),(1,[(0,0,3),(0,2,3),(2,5,1)]),(1,[(0,0,3),(0,2,3),(1,1,5)]),(1,[(0,0,3),(2,0,2),(0,2,3)]),(8,[(2,2,1),(1,0,3)]),(0,[(1,0,1),(1,1,3)]),(2,[(2,0,3)]),(4,[(1,0,2),(1,1,2),(0,0,5)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,6,7,12,13,14,15,17,19,20,21,22,23,24,25,26,28,30],[0,1,2,8,9,10,11,16,18,27,29,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 86 86 (Nat.pow 2 12 - 1) 20 12 (Nat.pow 2 12) (mkRep 12 20) (Nat.pow 2 240 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,3,5,6,4,10,12,86,11,7,87,90,8,110],[88,19,9,92,89,91,24,111,94,21,101,26,93,95,107,22],[23,109,98,112,108,15,126,102,97,96,103,99,113,116,115,118],[127,128,13,131,33,100,104,119,124,125,29,139,141,37,49,106],[61,35,46,105,138,144,16,30,117,120,137,129,130,132,142,36],[34,148,163,18,14,50,60,134,41,42,32,44,43,121,122,176],[155,135,133,136,143,140,56,166,169,38,114,25,17,28,20,62],[70,67,171,174,189,188,66,31,59,51,54,146,164,156,157,145],[186,147,149,151,161,162,165,170,182,53,168,190,55,40,123,191],[52,192,85,71,81,79,78,84,80,82,68,69,83,75,63,175],[187,179,177,77,158,172,74,73,65,72,150,178,154,159,152,160],[153,76,181,64,58,173,184,185,48,47,180,57,39,183,45,167],[27]]
def s26_d_3 : List (List Nat) := [[w11,w106,w222,w229],[w11,w121,w193,w222],[0x57aa57aa57aa57aa,w106,w152,w229],[w103,w106,w152,w214],[w106,w121,w207,w222],[w106,w179,w199,w207],[w121,w155,w193,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 7 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w11,w48,w121,w137,w152],[w11,w91,w106,w152,w229],[w11,w106,w152,w199,w229],[w11,w121,w137,w152,w222],[w11,w121,w152,w193,w199],[w11,w126,w193,w222,w229],[w14,w106,w152,w207,w229],[w41,w114,w137,w222,w229],[w41,w121,w137,w207,w222],[w52,w126,w137,w179,w199],[w93,w106,w121,w152,w207],[w101,w121,w137,w152,w199],[w103,w106,w152,w218,w229],[w106,w121,w152,w199,w207],[w106,w121,w179,w207,w229],[w106,w126,w207,w222,w229],[w106,w152,w207,w213,w229],[w106,w179,w207,w229],[0xa8aa8888a8aa8888,w152,w157,w207,w229],[0xa8aaa8a8a8aaa8a8,w152,w159,w207,w229],[w109,w126,w152,w207,w229],[w114,w126,w193,w222,w229],[w121,w126,w193,w207,w222],[w121,w137,w152,w155,w199],[w121,w155,w193,w207,w229],[w126,w155,w193,w199,w229],[w126,w177,w193,w207,w229],[w126,w179,w193,w199,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 7) (nx := s26_x_3) (decHints s26_P 21 [0x9b5b1b91b8b1b95b,0xb2b75fab2b92b2ab,0xab0e8b1]) s26_cfg (s26_l_3) s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 28 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w9,w126,w137,w152,w207,w229],[w11,w48,w126,w137,w152,w229],[w11,w52,w121,w137,w152,w229],[w11,w57,w121,w137,w152,w207],[w11,w57,w126,w137,w152,w199],[w11,w83,w121,w137,w152,w229],[w11,w106,w152,w207,w229],[w11,w111,w137,w152,w199,w229],[w11,w121,w137,w152,w199],[w11,w121,w152,w193,w207,w229],[w11,w126,w137,w152,w157,w229],[w11,w126,w137,w152,w222,w229],[w11,w126,w152,w193,w199,w229],[w14,w52,w126,w137,w152,w229],[w14,w57,w126,w137,w152,w207],[w14,w111,w137,w152,w207,w229],[w14,w114,w137,w152,w199,w229],[w14,w121,w137,w152,w199,w207],[w14,w126,w152,w193,w207,w229],[w24,w34,w126,w152,w207,w229],[w24,w39,w126,w152,w207,w229],[w24,w41,w114,w152,w207,w229],[w24,w41,w121,w152,w207,w229],[w32,w126,w137,w152,w207,w229],[w33,w126,w137,w152,w207,w229],[w34,w101,w137,w152,w207,w229],[w34,w126,w137,w152,w199,w229],[w37,w126,w137,w152,w207,w229],[w38,w126,w137,w152,w207,w229],[w39,w126,w137,w152,w199,w207],[w39,w126,w137,w179,w207,w229],[w41,w83,w137,w152,w207,w229],[w41,w111,w137,w152,w207,w229],[w41,w114,w137,w152,w199,w229],[w41,w121,w137,w152,w199,w207],[w41,w121,w137,w179,w207,w229],[w41,w126,w137,w207,w222,w229],[w43,w126,w137,w152,w207,w229],[w48,w67,w126,w152,w207,w229],[w48,w114,w126,w137,w152,w229],[w48,w121,w126,w137,w152,w207],[w48,w126,w137,w152,w157,w207],[w48,w126,w137,w207,w222,w229],[w52,w67,w126,w152,w199,w229],[w52,w101,w114,w137,w152,w229],[w52,w111,w126,w137,w152,w229],[w52,w121,w126,w137,w152,w199],[w52,w126,w137,w152,w157,w199],[w52,w126,w137,w152,w213,w229],[w52,w126,w137,w179,w207,w229],[w52,w126,w137,w199,w222,w229],[w52,w126,w137,w207,w222,w229],[w53,w126,w137,w152,w207,w229],[w57,w67,w126,w152,w199,w207],[w57,w83,w126,w137,w152,w207],[w57,w111,w126,w137,w152,w207],[w57,w114,w126,w137,w152,w199],[w57,w121,w126,w137,w179,w207],[w57,w126,w137,w152,w207,w213],[w57,w126,w137,w199,w207,w222],[w67,w126,w152,w157,w207,w229],[w67,w126,w152,w207,w222,w229],[w83,w111,w126,w137,w152,w229],[w83,w121,w126,w137,w152,w199],[w83,w126,0xddccffccddccffcc,w152,w207,w229],[w83,w126,w152,w193,w207,w229],[w91,w106,w126,w152,w207,w229],[w93,w106,w126,w152,w207,w229],[w94,w126,w137,w152,w207,w229],[0xa0aa0000a0aa0000,w126,w137,w152,w207,w229],[w101,w121,w137,w152,w207,w229],[w101,w126,w137,w152,w199,w229],[w102,w126,w137,w152,w207,w229],[w103,w106,w126,w152,w207,w229],[w105,w106,w126,w152,w207,w229],[w106,w121,w152,w207,w229],[w106,w126,w152,w199,w207,w229],[w111,w126,w152,w193,w207,w229],[w114,w126,w137,w152,w157,w229],[w114,w126,w137,w152,w222,w229],[w114,w126,w152,w193,w199,w229],[0xaaa0a0a0aaa0a0a0,w126,w137,w152,w207,w229],[w121,w126,w137,w152,w207,w222],[w121,w126,w152,w193,w199,w207],[w121,w126,w179,w193,w207,w229],[w121,w137,w152,w155,w207,w229],[w126,w131,w137,w152,w207,w229],[w126,w137,w152,0xf0fa0000f0fa0000,w207,w229],[w126,w137,w152,w155,w199,w229],[w126,w137,w152,w156,w207,w229],[w126,w137,w152,w157,w199,w207],[w126,w137,w152,w165,w207,w229],[w126,w137,w152,w167,w207,w229],[w126,w137,w152,w173,w207,w229],[w126,w137,w152,0xfa00f000fa00f000,w207,w229],[w126,w137,w152,w177,w207,w229],[w126,w137,w152,w179,w199,w207],[w126,w137,w152,w207,w226,w229],[w126,w152,w157,w194,w207,w229],[w126,w152,w159,w195,w207,w229],[w126,w152,w162,w199,w207,w229],[w126,w152,w186,w207,w229],[w126,w152,w193,w207,w213,w229],[w126,w155,w193,w207,w229],[w126,w179,w193,w207,w229],[w126,w193,w199,w207,w222,w229],[w126,w193,w207,w222,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 28) (nx := s26_x_4) (decHints s26_P 224 [0xe30e43f34409199,0xf85f35b43f31b3cc,0xb0020f006c1ea085,0xab9b2b4b199b95f2,0x30f8b0e0ab2b5bcb,0x471074125525a1f,0xb1c09ddb0a1c210e,0x2cdc12009a5f0e0d,0xa0e1002c053fb5f,0x4240f412eeb09d45,0x150f07450fec241b,0xf7c60f50fdc50fdc,0xfadec70faa4425c5,0x30f1e330f30ffc30,0xb0d5b8b270f0d30f,0x5f3c223c01c18c2f,0x9c2b0d21d9c9bdbd,0x422e5f6cb1f4bad1,0x474acacb1fcb6c07,0xf80f7bd2c1d8c747,0x3cc0ef5f0e363f63,0xf3cb7334b330e06f,0x111d1ea1ffca1f16,0x1e9d19cab3c9dfb]) s26_cfg (s26_l_4) s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5 : 107 = s26_d_5.length := by decide +kernel
def s26_d_6 : List (List Nat) := [[w11,w52,w126,w137,w152,w229],[w11,w57,w126,w137,w152,w207,w229],[w11,w121,w137,w152,w207,w229],[w11,w126,w137,w152,w199,w229],[w11,w126,w152,w193,w207,w229],[w14,w126,w137,w152,w199,w207,w229],[w14,w126,w137,w152,w207,w229],[w19,w52,w126,w137,w152,w229],[w19,w126,w152,w193,w207,w229],[w24,w41,w126,w152,w207,w229],[w34,w41,w126,w137,w152,w207,w229],[w34,w52,w126,w137,w152,w207,w229],[w34,w126,w137,w152,w207,w229],[w39,w41,w126,w137,w152,w207,w229],[w39,w121,w126,w137,w152,w207,w229],[w39,w126,w137,w152,w207,w229],[w41,w114,w137,w152,w207,w229],[w41,w121,w137,w152,w207,w229],[w41,w126,w137,w152,w199,w207,w229],[w48,w52,w126,w137,w152,w207,w229],[w48,w126,w137,w152,w199,w207,w229],[w48,w126,w137,w152,w207,w229],[w52,w67,w126,w152,w207,w229],[w52,w101,w126,w137,w152,w207,w229],[w52,w114,w126,w137,w152,w229],[w52,w121,w126,w137,w152,w207,w229],[w52,w126,w137,w152,w157,w207,w229],[w52,w126,w137,w152,w199,w207,w229],[w52,w126,w137,w152,w199,w229],[w57,w67,w126,w152,w207,w229],[w57,w114,w126,w137,w152,w207,w229],[w57,w121,w126,w137,w152,w207],[w57,w126,w137,w152,w199,w207],[w67,w126,w152,w199,w207,w229],[w83,w121,w126,w137,w152,w207,w229],[w83,w126,w137,w152,w207,w229],[w101,w126,w137,w152,w207,w229],[w106,w126,w152,w207,w229],[w111,w121,w126,w137,w152,w207,w229],[w111,w126,w137,w152,w199,w207,w229],[w111,w126,w137,w152,w207,w229],[w114,w126,w137,w152,w199,w229],[w114,w126,w152,w193,w207,w229],[w121,w126,w137,w152,w179,w207,w229],[w121,w126,w137,w152,w199,w207],[w121,w126,w152,w193,w207,w229],[w126,w137,w152,w155,w207,w229],[w126,w137,w152,w157,w207,w229],[w126,w137,w152,w159,w207,w229],[w126,w137,w152,w164,w207,w229],[w126,w137,w152,w168,w207,w229],[w126,w137,w152,w179,w207,w229],[w126,w137,w152,w199,w207,w222,w229],[w126,w137,w152,w199,w225,w229],[w126,w137,w152,w207,w213,w229],[w126,w137,w152,w207,w221,w229],[w126,w137,w152,w207,w222,w229],[w126,w152,w162,w207,w229],[w126,w152,w193,w199,w207,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 107) (nx := s26_x_5) (decHints s26_P 1020 [0xc1b1e0c1f010e022,0x90f1106b6b05b00e,0x1e82b9b01ba0f1,0xe0ab0e0111e073f5,0xdb809b85b026f2c0,0x20f0083f7b0e088,0xc88db81e01c000e8,0x3002b81bdc0e36f7,0x1e60f1e6b93f6b1e,0xf8b60f3a3f110e3,0x6b6b5532c1e360f6,0xc0fb0e020f20f37c,0xee1fd1fd1ffbfcc,0x1fbd888e011946f1,0x1012e011ad80d0e,0xe12e311001100aa0,0xe356ff1f32ef1f0,0xe3f1ff1f11aa1e31,0xe5b0fb0fb3f0e510,0x23280f1e2b3fb3f0,0xb29c23c2e20c240f,0x2002280f02f06b6,0xe02fc0fc0fcbcb,0x4c4c0066f114b220,0x2240f12fc3f1108c,0x1e12f1112f12d211,0x5c5c2276f004b12d,0xe03c86f11e013d11,0xcd1e4c04d2e0222,0x1e0d3f9c0ed3f2e1,0xd0f4d1122f220e1,0x924bac7b1e0f1e10,0xfe0fcd04d13d08c2,0x42f115d11f0f1132,0xd1ee3f96f004b16d,0x1beddde3f15d0e16,0xd223e01ef3f0e1bc,0xfdfd7d7d04f0c0cd,0x6b0cb0001f0e0200,0xf0e011e011fc0f6b,0xd0e010014fed0011,0xf6ca6f4b0e4c1e08,0x8d162f1bc24f052,0xdf3f15d121f5bb6f,0x1f0f42f2e172f117,0xe1007b7b34f8c0e0,0x1f0d8d01fc6f72f5,0x1e182f153f1e12,0xcdd0c0c1e5c4554,0xc5c5cfdfdaa0e0c0,0xed1004b0c00f1e0,0x100e11e5c31f110f,0xf10f1192f1e1bc0e,0x9b5c10e5c0ed6fa2,0xe102e1ac113d11,0xb31fad10f00fe6f1,0x7b7b3e144f1aa112,0xd264f25e06eac54f,0x1f41f00f41f01f0d,0x551f0e20f00c1e04,0x1e074fabeb061f05,0x10eeb44ebf6f1eeb,0xd0f5e061f16c07f,0xebeba2febeb84f1e,0x5e00ec0f02f02fcb,0xe00ec0f17f1152f,0x34f6b6b024f006b,0x37f3327f3eb0f0e4,0xeb0f57f70f70f47f,0xbb94fbbbb8b1ebb3,0x70f70fa4f5eb0f1e,0xebeb67f61f00883,0xd1fe1fe1ffb1cfb0,0xd3e061f14b77f10e,0xfb2f8d0d1f71f004,0x10e08c07b7b0010,0xe0cc0e0cd1e010e,0xb2fedb4f0e87fc2f,0x1e97f1e4c330031f,0x553e34c331171f22,0x22fa12d13c2f4c4c,0xacac110a92fc4faa,0xfe4f074f5e03dd4f,0xb2e0fc00e0f0e0e4,0xf0bcf4f0ee4fd2fd,0xf1e105f1c4f2e121,0x113384f3371f1e51,0xbb51f51f94f51fbb,0x1d2f110e51bbbb2c,0xb93f6b15f073f7e0,0x1fb1f1e01e15f6b6,0x83f90f11a7f1e0b,0x14f01d052f04fe2f,0x2f4b7fe2fe2f11ec,0x7e0142f15d7e11ee,0xe25f4c7f25f25f11,0xf4248e2007e11e01,0xe235f11204e23ed7,0x2f004e23ee7f4248,0xa1105f1a5ec3f12f,0xf7f1162f12d11e,0x6d145f1d4f0e106c,0x8f116e01e144f82f,0xe011e01e100e11e0,0x8f1c1f04e18fa3f6,0x1ce00e8a0f890f12,0xf55f0e08e13e38f1,0x9048fdcb4f32f164,0x55f1165f19d1f4f0,0x3fe57e16d1f0f11e,0xc0c54f5e55efd440,0x2bd271faca4f63f0,0x5f117b11d2f7cc2f,0xe3115eac5e165f4,0x311]) s26_cfg (s26_l_5) s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6 : 59 = s26_d_6.length := by decide +kernel
def s26_d_7 : List (List Nat) := [[w11,w126,w137,w152,w207,w229],[w19,w126,w137,w152,w207,w229],[w41,w126,w137,w152,w207,w229],[w52,w126,w137,w152,w207,w229],[w57,w126,w137,w152,w207,w229],[w67,w126,w152,w207,w229],[w114,w126,w137,w152,w207,w229],[w121,w126,w137,w152,w207,w229],[w126,w137,w152,w199,w207,w229],[w126,w137,w152,w207,w225,w229],[w126,w152,w193,w207,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 59) (nx := s26_x_6) (decHints s26_P 403 [0xe021f0e02e03f3e0,0xfe0a2f00e83e010,0x3f2b03f03f1e05b0,0x9b01b886b92e08e0,0xc1f0e03e13f44de0,0xf02fe07b001e10e0,0xc2e0ae13fdb13f13,0x4e23f1e12e02e3b1,0x1e07cec2e5423f2c,0x82f20e12fb0d62f2,0x2e0bcc2e0b664e0b,0xe65e23f3e61e0bfc,0xf6c1e07cdc011bd5,0xc80f0e10e05e7d32,0xd9c1e7d72f8c1e13,0x10cb09004b01e67,0xd3e6000e65e7d3e6,0xe1fb11c011f2f1,0xe13c1e14e81f0e1,0xe181f3d1e81f2e10,0x7e1d0f15c1b5c2d1,0xe71e14d9e15e81f,0xfd9e0b8e492f44,0x1fcd3d41f41ffd9c,0x4c4c4e33f2e041f4,0xe010e0bc3e07c0e0,0x3f6d33f33f9e0cc9,0xb2fb2f4c4b2e08e3,0x3e91f2ea1e05d02d,0xdd11fbadf0f01f11,0x1f0e022fe0f1e0bc,0xb5b2e0bfc4e0b3e9,0x1f8d91f553b3b2e0,0xbd0f2e3bcb0018e9,0x7bcd1e7b1e3b11f3,0x8bab00bced0bd01,0x3b11f3b09b005d0e,0x105fe7ba0f7b7b1e,0x13c40f1131f90f1,0xb4d2e3bf2f1d000f,0x60bfe01e3b1e01e3,0xe106003e6de58f3e,0x10e010f2e000f04,0xbbb6d1e435f41e60,0x5e60e7bb1bb8dbb2,0xdb11a0f5e4]) s26_cfg (s26_l_6) s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 11 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w126,w137,w152,w207,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 11) (nx := s26_x_7) (decHints s26_P 33 [0xb8b0b5b0b67ab1e7,0xec770b3b0b1c0b90,0x2b3b3b69b62c68e7,0x1b3b3bdb]) s26_cfg (s26_l_7) s26_n_7 rfl (by decide +kernel)
def s26_x_8 := toC16 s26_d_8
theorem s26_n_8 : 1 = s26_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def stop_T : Nat := 6341056165005947128
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,8,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,7,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,9,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (361700864190383365,4,[1,3,4,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (12297829379609722880,6,[1,2,3,4],false) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14699973487531969536,4,[0,2,4,5],false) := mkSlice (w := 10) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689292520605548544,6,[0,2,3,5],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18374966855136706560,6,[0,1,2,4],false) := mkSlice (w := 40) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (2449995581255328256,3,[2,4],false) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (2459565875921944576,4,[2,3,4],false) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (723401728212336640,3,[1,3,4],false) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12249977903424471040,4,[1,2,4],false) := mkSlice (w := 41) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (13245679143948,3,[0,3,5],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (868068828377776128,4,[0,3,5],false) := mkSlice (w := 18) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3674993371027341312,4,[0,2,4],false) := mkSlice (w := 40) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (858980352,5,[0,2,3],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (1080880403243335680,3,[0,1,4],false) := mkSlice (w := 40) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (252641280,4,[0,1,3],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,8,[0,2,3,4,5],false),(14757395258967641292,7,[0,2,3,4,5],false),(1085102592571150095,8,[0,1,3,4,5],false),(18446462603027742720,7,[0,1,2,3,5],false),(4294967295,9,[0,1,2,3,4],false),(361700864190383365,4,[1,3,4,5],false),(2863311530,6,[1,2,3,4],false),(12297829379609722880,6,[1,2,3,4],false),(14699973487531969536,4,[0,2,4,5],false),(3689292520605548544,6,[0,2,3,5],false),(858993459,7,[0,2,3,4],false),(3435973836,6,[0,2,3,4],false),(252645135,6,[0,1,3,4],false),(18374966855136706560,6,[0,1,2,4],false),(4294901760,6,[0,1,2,3],false),(2449995581255328256,3,[2,4],false),(572662306,4,[2,3,4],false),(2459565875921944576,4,[2,3,4],false),(168430090,3,[1,3,4],false),(723401728212336640,3,[1,3,4],false),(2852170240,4,[1,2,4],false),(12249977903424471040,4,[1,2,4],false),(13245679143948,3,[0,3,5],false),(868068828377776128,4,[0,3,5],false),(202116108,4,[0,3,4],false),(855651072,4,[0,2,4],false),(3674993371027341312,4,[0,2,4],false),(3422604288,3,[0,2,4],false),(858980352,5,[0,2,3],false),(1080880403243335680,3,[0,1,4],false),(252641280,4,[0,1,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
  · exact stop_s_30
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(23,[]),(20,[]),(22,[]),(5,[]),(15,[]),(13,[]),(16,[]),(14,[]),(11,[]),(25,[]),(6,[]),(18,[]),(13,[(1,1,2)]),(23,[(1,0,2)]),(9,[]),(29,[]),(30,[]),(7,[]),(6,[(1,0,1)]),(9,[(1,0,3)]),(8,[]),(13,[(2,3,2)]),(13,[(1,2,3)]),(17,[]),(24,[]),(21,[]),(2,[(0,2,3)]),(2,[(0,0,2)]),(2,[(0,0,3)]),(7,[(2,3,1)]),(9,[(0,0,2)]),(2,[(1,0,4)]),(26,[]),(14,[(0,0,3)]),(2,[]),(2,[(0,0,2),(0,2,3)]),(7,[(1,1,3)]),(9,[(2,2,0)]),(2,[(0,0,3),(2,2,5)]),(2,[(2,2,0)]),(2,[(2,0,2)]),(7,[(1,0,1)]),(20,[(1,0,1)]),(2,[(2,3,2)]),(2,[(2,3,0)]),(9,[(1,0,2)]),(27,[]),(0,[]),(14,[(2,3,0)]),(13,[(1,2,3),(1,1,2)]),(11,[(0,2,3)]),(2,[(1,0,2)]),(2,[(0,2,3),(2,0,2)]),(1,[(0,0,2)]),(14,[(2,0,3)]),(1,[(2,2,0)]),(2,[(1,0,4),(0,2,3)]),(2,[(0,0,2),(1,0,4)]),(0,[(0,0,2)]),(2,[(1,0,4),(2,5,1)]),(9,[(1,0,3),(2,4,1)]),(0,[(1,0,4)]),(2,[(1,0,4),(0,3,5)]),(7,[(1,0,1),(0,2,4)]),(13,[(1,1,2),(0,0,4)]),(1,[(0,2,3)]),(12,[]),(11,[(0,0,2)]),(2,[(0,2,3),(1,4,5)]),(2,[(1,0,4),(0,1,5)]),(2,[(0,1,2)]),(6,[(1,0,3),(0,2,4)]),(13,[(1,1,3),(0,0,4)]),(3,[(2,0,3)]),(0,[(1,0,4),(2,5,1)]),(2,[(2,2,0),(1,0,4)]),(2,[(0,0,2),(1,4,5)]),(2,[(0,2,3),(0,0,2),(1,0,4)]),(2,[(0,0,2),(2,3,2)]),(9,[(2,0,2)]),(2,[(2,0,2),(1,4,5)]),(14,[(1,0,3)]),(2,[(2,3,0),(2,2,5)]),(2,[(0,0,3),(1,4,5)]),(2,[(0,0,1)]),(1,[(1,0,4),(2,2,0)]),(9,[(2,2,1)]),(4,[(0,3,4),(2,0,5)]),(4,[(0,0,4),(2,5,2)]),(1,[(0,2,3),(0,0,2)]),(4,[(0,0,3),(0,4,5)]),(9,[(0,0,2),(1,0,3)]),(11,[(2,0,2)]),(20,[(2,0,1)]),(2,[(1,0,4),(0,0,1)]),(4,[(0,0,4),(2,3,5)]),(0,[(0,0,1)]),(19,[]),(4,[(1,1,2),(0,0,4),(1,2,6)]),(0,[(2,2,1)]),(11,[(0,0,3)]),(1,[(0,0,2),(0,2,3),(1,0,4)]),(4,[(0,3,4),(2,5,2)]),(4,[(1,1,2),(0,0,4)]),(0,[(2,0,1),(2,2,5)]),(0,[(0,0,1),(1,0,4)]),(4,[(0,0,3)]),(0,[(2,0,1)]),(2,[(2,1,2)]),(2,[(2,3,0),(2,1,5)]),(6,[(1,0,1),(1,1,3)]),(9,[(1,2,3)]),(4,[(0,3,4),(2,3,2)]),(4,[(0,0,3),(2,5,2)]),(9,[(1,1,2)]),(4,[(0,3,4),(1,2,5)]),(0,[(2,2,1),(2,0,5)]),(2,[(2,1,0)]),(4,[(2,0,2),(2,4,5)]),(9,[(2,2,0),(1,0,3)]),(4,[(2,4,2)]),(4,[(2,0,2)]),(4,[(0,0,4),(1,2,5)]),(2,[(2,3,2),(2,1,5)]),(11,[(0,2,3),(1,1,4)]),(4,[]),(9,[(2,2,0),(1,1,4)]),(9,[(1,0,1),(1,3,4)]),(4,[(0,0,4)]),(4,[(2,3,2),(2,0,5)]),(0,[(0,1,2)]),(11,[(2,2,0)]),(3,[(2,0,3),(1,2,5)]),(2,[(2,1,2),(2,3,5)]),(9,[(2,0,1)]),(4,[(2,3,2),(2,4,5)]),(4,[(0,3,4),(1,2,5),(1,1,2)]),(2,[(0,1,2),(1,0,4)]),(4,[(2,3,2)]),(4,[(0,3,4),(0,0,3)]),(9,[(1,1,3)]),(4,[(0,0,4),(2,0,2)]),(7,[(1,0,3),(0,2,4)]),(2,[(0,1,2),(2,2,0)]),(4,[(2,4,2),(0,0,4)]),(0,[(1,0,1)]),(0,[(1,2,4)]),(4,[(1,1,2),(0,0,3)]),(4,[(0,0,3),(2,0,2)]),(9,[(0,0,2),(1,3,4)]),(2,[(2,1,0),(1,0,4)]),(4,[(2,1,2)]),(4,[(0,3,4),(2,4,2)]),(0,[(0,0,2),(2,5,1)]),(4,[(2,1,2),(0,0,4)]),(4,[(0,0,3),(0,3,4),(2,0,6)]),(2,[(2,0,2),(2,1,5)]),(2,[(0,0,1),(2,2,5)]),(0,[(1,1,4)]),(4,[(0,0,3),(2,1,2)]),(4,[(1,1,2)]),(9,[(1,0,1)]),(4,[(2,0,2),(2,3,5)]),(9,[(2,0,2),(1,3,4)]),(3,[(0,0,3),(1,0,3),(1,4,6)]),(4,[(2,3,2),(0,0,4)]),(10,[(2,0,1),(2,2,4)]),(9,[(1,0,3),(2,4,2)]),(16,[(0,0,1)]),(2,[(0,0,1),(1,0,2)]),(12,[(2,3,2),(2,1,4)]),(4,[(0,3,4),(2,0,2)]),(4,[(0,3,4),(1,1,2)]),(9,[(2,2,1),(2,0,4)]),(4,[(0,3,4)]),(4,[(0,3,4),(2,0,3)]),(4,[(1,2,3),(0,4,5)]),(9,[(2,0,1),(2,2,4)]),(2,[(0,1,2),(1,0,2)]),(2,[(2,2,0),(2,1,5)]),(2,[(0,0,2),(2,1,5)]),(2,[(2,1,0),(2,2,5)]),(0,[(0,0,2),(2,2,1)]),(0,[(2,0,1),(2,3,5)]),(4,[(0,3,4),(1,2,5),(2,3,2)]),(14,[(2,0,3),(1,2,4)]),(2,[(2,1,0),(2,0,2)]),(4,[(2,3,2),(2,4,3)]),(0,[(0,0,2),(2,0,1)]),(4,[(0,3,4),(0,0,3),(2,6,2)]),(4,[(0,3,4),(2,5,2),(2,0,3)]),(4,[(1,1,2),(0,0,5)]),(4,[(1,1,2),(0,0,4),(2,3,6)]),(21,[(1,0,1)]),(4,[(0,3,4),(1,2,5),(1,1,2),(0,0,3)]),(2,[(1,0,4),(0,1,5),(0,0,1)]),(4,[(0,3,4),(2,1,2)]),(9,[(2,0,1),(1,2,4)]),(25,[(0,0,2)]),(4,[(0,0,4),(2,3,5),(2,1,2)]),(4,[(0,3,4),(1,2,5),(0,0,3),(2,0,2)]),(28,[(2,0,1),(1,2,3)]),(2,[(0,1,2),(2,2,0),(1,0,4)]),(2,[(2,2,0),(2,1,5),(1,0,4)]),(2,[(0,0,1),(2,2,5),(1,0,4)]),(4,[(2,4,2),(0,0,3)]),(4,[(2,0,3),(1,2,5)]),(11,[(0,2,3),(2,2,1)]),(4,[(0,3,4),(2,3,2),(2,0,6)]),(4,[(0,0,3),(0,3,4),(2,6,2)]),(4,[(0,3,4),(1,2,5),(2,0,3)]),(4,[(0,3,4),(1,2,5),(0,0,3)]),(4,[(0,3,4),(1,2,5),(2,0,2)]),(4,[(0,3,4),(0,0,3),(2,0,2)]),(2,[(2,1,2),(2,2,0)]),(11,[(2,3,0)]),(4,[(0,3,4),(1,2,5),(1,1,2),(2,0,3)]),(4,[(0,0,4),(1,1,2),(0,0,6)]),(9,[(0,0,1),(1,0,3)]),(4,[(0,0,4),(1,2,5),(1,1,2),(0,0,7)]),(4,[(2,0,3)]),(0,[(0,0,3),(2,5,1)]),(0,[(0,0,2),(1,1,5)]),(9,[(2,0,2),(1,2,3)]),(4,[(0,3,4),(1,2,5),(2,4,2)]),(4,[(0,3,4),(2,4,2),(2,0,3)]),(4,[(0,3,4),(2,4,2),(0,0,3)]),(4,[(0,3,4),(1,1,2),(2,0,3)]),(4,[(0,3,4),(1,1,2),(0,0,3)]),(4,[(0,3,4),(2,0,3),(1,2,6)]),(4,[(0,0,4),(1,2,5),(2,3,2)]),(9,[(2,0,2),(1,1,4)]),(10,[(0,0,1),(2,2,4)]),(4,[(0,0,4),(2,3,5),(2,0,2)]),(14,[(1,0,3),(0,0,3)]),(4,[(0,3,4),(1,1,2),(2,0,3),(1,2,7)]),(2,[(0,0,2),(2,1,5),(1,0,4)]),(2,[(2,1,0),(2,2,5),(1,0,4)]),(4,[(2,4,3)]),(4,[(1,2,3),(0,3,4)]),(4,[(2,4,2),(2,0,3)]),(4,[(2,3,2),(2,0,3)]),(4,[(2,3,2),(0,0,3)]),(0,[(2,2,1),(1,0,5)]),(4,[(1,1,2),(2,0,3)]),(4,[(0,0,4),(2,0,3)]),(4,[(2,0,3),(2,4,5)]),(4,[(0,3,4),(2,3,2),(2,4,6)]),(4,[(0,3,4),(0,0,3),(2,4,1)]),(0,[(0,2,3),(2,1,5)]),(4,[(0,0,4),(2,3,5),(2,4,2)]),(9,[(2,2,1),(1,0,4)]),(4,[(2,3,2),(2,4,5),(2,0,3)]),(4,[(2,3,2),(2,4,5),(0,0,3)]),(4,[(2,0,2),(2,4,5),(2,4,1)]),(4,[(1,1,2),(2,0,3),(1,2,6)]),(0,[(0,0,1),(2,0,2)]),(4,[(1,2,4),(0,3,4),(2,0,3),(1,2,7)]),(4,[(1,2,3)]),(4,[(1,1,2),(2,4,3)]),(4,[(2,4,3),(1,2,5)]),(0,[(2,4,0)]),(4,[(2,4,2),(0,3,4),(2,0,6)]),(4,[(2,3,2),(0,3,4),(2,0,6)]),(4,[(0,0,3),(2,1,2),(0,3,4)]),(4,[(2,1,2),(0,3,4),(2,0,6)]),(4,[(1,1,2),(0,3,4),(2,0,6)]),(12,[(0,0,2)]),(4,[(2,0,3),(2,4,5),(2,4,2)]),(4,[(2,0,3),(2,4,5),(2,3,2)]),(10,[(2,2,1),(2,3,4)]),(4,[(2,0,3),(2,4,5),(1,1,2)]),(0,[(2,4,1)]),(0,[(0,1,2),(2,0,5)]),(0,[(0,0,1),(0,2,5)]),(10,[(0,0,3),(2,1,4)]),(10,[(0,0,1),(2,3,4)]),(9,[(2,3,0)]),(14,[(1,1,2),(2,0,4)]),(9,[(1,0,1),(1,3,4),(0,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,5,6,7,12,13,14,15,17,19,20,21,22,23,24,25,26,28,30,34,35,36,37,38,39,42,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,60,62],[0,1,2,8,9,10,11,16,18,27,29,31,32,33,40,41,43,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 280 280 (Nat.pow 2 20 - 1) 44 20 (Nat.pow 2 20) (mkRep 20 44) (Nat.pow 2 880 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0,3,2,4,5,6,11,9,8,7,12,13,15,10,20],[21,22,25,18,23,16,14,19,17,30,32,33,26,35,37,29],[38,27,28,24,36,49,42,31,60,55,53,52,54,67,50,39],[34,64,45,40,73,72,85,48,71,56,63,62,46,90,41,47],[89,78,66,43,97,77,79,65,44,74,86,87,82,61,101,104],[57,58,51,280,59,95,107,99,296,286,292,297,299,305,110,116],[69,318,289,307,315,302,303,127,522,75,76,106,294,287,308,319],[314,91,325,155,516,523,281,283,288,313,300,298,291,317,326,328],[444,427,496,506,565,88,153,68,80,310,282,309,293,285,301,290],[306,312,304,490,322,344,349,376,353,513,142,404,93,515,429,435],[450,449,509,521,566,126,114,295,284,311,316,562,559,364,320,327],[519,341,340,346,354,359,361,348,367,377,379,393,390,399,400,413],[409,552,563,441,544,425,443,574,571,497,495,520,537,567,568,132],[83,81,164,541,573,504,528,321,323,330,569,342,345,350,351,352],[362,368,357,378,391,398,546,547,408,410,554,412,422,514,428,505],[436,439,442,445,451,453,452,461,463,485,494,548,508,564,524,529],[92,538,540,556,572,100,98,477,363,369,370]]
def stop_d_3 : List (List Nat) := [[w114,w193,w229,0xfffff5fffffaf0fa]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w9,w114,w193,w229,w263],[w10,w114,w193,w222,w229],[w22,w57,w114,w137,w222],[w22,w114,w193,w222,w229],[w29,w63,w114,w222,w229],[0xa000a000f000f00,w114,w175,w193,w229],[w46,w56,w114,w152,w199],[w46,w63,w114,w222,w229],[w52,w114,w137,w229,w242],[w52,w126,w137,w199,w242],[w57,w114,w137,w152,w235],[0xf0f050f0f0a000a,w114,w137,w152,w229],[w58,w114,w137,w152,w199],[w63,w92,w152,w185,w229],[w63,w103,w163,w185,w229],[w63,0xa8a8aaaaa8a8aaaa,w192,w207,w229],[w63,0xab03ab03aa02aa02,w152,w185,w229],[w71,w114,w137,w152,w212],[0x3333113333220022,w114,w152,w229,w235],[w78,w193,w222,w229,w257],[w90,w114,w193,w222,w229],[0x5fff55ff0faa00aa,w114,w137,w152,w229],[w103,w137,w222,w229,w257],[w103,w193,w222,w229,w257],[w106,w192,w207,w229,w240],[w114,w137,w152,w199,w242],[w114,w137,w152,w212,w239],[w114,w137,w152,w229,0xfffff5fffffaf0fa],[w114,w137,w160,w222,w229],[w114,w137,w161,w199,w241],[w114,w137,w161,w222,w229],[w114,w137,w174,w222,w229],[w114,w137,w175,w199,w241],[w114,w137,w175,w222,w229],[w114,w152,w193,w229,w235],[w114,w175,w193,w199,w229],[w126,w152,w191,0xff00fc00ff00a800,w228],[w126,0xfcfccccca8a88888,w207,w229,w240],[w126,w192,0xff000f00af000f00,w228,w229],[w130,w193,w222,w229,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 8 [0x81f481f81f481f44]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 40 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w2,w63,w114,w137,w152,w199],[0x330055007700,w114,w137,w152,w229,w238],[0xaa005500ff00,w114,w137,w152,w229,w234],[w4,w57,w126,w136,w207,w228],[w4,w126,w191,w207,w228,w229],[w4,w126,w192,w207,w228,w229],[w5,w80,w152,w184,w229,w257],[w5,w91,w152,w207,w229,w257],[w5,w93,w106,w152,w207,w257],[w5,w103,w152,w207,w229,w257],[w5,w106,w152,w207,w229,w245],[w5,w106,w155,w207,w229,w244],[w5,w110,w152,w207,w229,w257],[0xfcfc5454fcfc,w106,w152,w207,w229,w257],[w9,w86,w137,w152,w207,w229],[w9,w87,w137,w152,w207,w229],[w9,w114,w137,w152,w229,w261],[w9,w114,w137,w152,w229,w263],[w9,w114,w193,w222,w229,w244],[w9,w126,w193,w207,w229,w263],[w9,0xaaafafafaaaaaaaa,w137,w152,w207,w229],[w9,w129,w137,w152,w207,w229],[w10,w29,w126,w152,w207,w229],[w10,w46,w126,w152,w207,w229],[w10,w47,w126,w152,w207,w229],[w10,w114,w137,w152,w199,w229],[w10,w114,w137,w152,w222,w229],[w10,w126,w137,w161,w207,w229],[w10,w126,w152,w193,w207,w229],[w10,w126,w193,w207,w222,w229],[0x5f5f5f000a0a0a,w126,w137,w152,w207,w229],[0xa8aaaa00a8aaaa,w126,w193,w207,0xfff3f0f0fff3f0f0,w244],[w11,w76,w193,w222,w229,w244],[w11,w106,w137,w222,w229,w244],[w11,w106,w193,w222,w229,w244],[w11,w111,w137,w152,0xff555555ff000000,w229],[w12,0x5555555555005000,w137,w152,w207,w229],[w12,w114,w137,w152,w229,w262],[w14,w47,w114,w152,w229,w261],[w14,w57,w114,w137,w152,w261],[w14,w57,w114,w137,w222,w244],[w14,w64,w114,w137,w152,w229],[w14,w71,w114,w137,w152,w261],[w14,w86,w152,w193,w207,w229],[w14,0x55ffffff55aaaaaa,w137,w152,w207,w229],[w14,w114,w137,w152,w239,w261],[w14,w114,w137,w152,w241,w261],[w14,w114,w152,w193,w229,w261],[w14,w114,w193,w222,w229,w244],[0xcfcfcf008a8a8a,w126,w137,w152,w207,w229],[w15,w22,w126,w193,w207,w229],[w15,w126,w137,w160,w207,w229],[w15,w126,w137,w161,w207,w229],[w18,w106,w152,w207,w229,w257],[w20,w52,w126,w137,w152,w229],[w20,w114,w137,w152,w206,w229],[w20,w126,w152,w193,w207,w229],[0xfff5ff000a000a,w126,w137,w152,w201,w229],[0xfffcff00aaa8aa,w126,w152,w193,w207,w229],[w22,w47,w52,w126,w152,w229],[w22,w47,w57,w126,w152,w207],[w22,w47,w114,w152,w199,w229],[w22,w48,w114,w137,w152,w229],[w22,w52,w57,w126,w137,w152],[w22,w52,w126,w137,w152,w241],[w22,w52,w126,w137,w222,w229],[w22,w52,w126,w152,w193,w229],[w22,0xf00ff000f00af00,w126,w137,w152,w229],[w22,0xf00ff000f00ff00,w126,w137,w152,w229],[w22,w57,w114,w137,w152,w199],[w22,w57,w126,w137,w207,w222],[w22,w57,w126,w152,w193,w207],[w22,w71,w114,w137,w152,w199],[w22,w76,w152,w193,w207,w229],[w22,w83,w126,w137,w152,w229],[w22,0x5f005f005f005f00,w126,w137,w152,w229],[w22,0x5f5f00005f5f0000,w126,w137,w152,w207],[w22,w106,w137,w152,w207,w229],[w22,w106,w152,w193,w207,w229],[w22,w114,w137,w152,w199,w239],[w22,w114,w137,w152,w199,w241],[w22,w114,w137,w152,w222,w229],[w22,w114,w152,w193,w199,w229],[w22,0xaa0a0a0aaa0a0a0a,w137,w152,w207,w229],[w22,w118,w137,w152,w207,w229],[w22,w126,w137,0xcf00cf00cf00cf00,w152,w229],[w22,w126,w137,0xcfcf0000cfcf0000,w152,w207],[w22,w126,w137,0xf0000000f0505050,w207,w241],[w22,w126,w137,w161,w207,w241],[w22,w126,0xccfcfcfcccececec,w152,w207,w229],[w22,w126,0xccfcfcfcccfcfcfc,w152,w207,w229],[w22,w126,0xecececececececec,w152,w207,w229],[w22,w126,w152,0xfcccccccfccccccc,w207,w229],[w22,w126,w152,0xfcccccccfcdcdcdc,w207,w229],[w22,w126,w152,0xfcfcccccfcfccccc,w207,w229],[w22,w126,w152,w193,w207,w241],[w22,w126,w193,w207,w222,w229],[w25,w126,w137,w222,w229,w244],[w25,w126,w193,w222,w229,w244],[w27,w63,w126,w192,w207,w229],[w27,w126,w152,w192,w207,w228],[w28,w126,w152,w191,w207,w228],[w29,w63,0x5400540055005500,w152,w185,w229],[w29,w63,w80,w152,w185,w229],[w29,w63,w91,w152,w207,w229],[w29,w63,w92,w152,w207,w229],[w29,w63,w103,w152,w185,w229],[w29,w63,w103,w152,w207,w229],[w29,w63,w106,0xf8f8f8f8f8f8f8f8,w207,w229],[w29,w63,w114,w152,w185,w229],[w29,w63,w114,w152,w199,w229],[w29,w63,w126,w179,w207,w229],[w29,w63,w126,w207,w222,w229],[w29,w63,w126,w207,w229,w240],[w29,w63,0xab00ab00aa00aa00,w152,w207,w229],[w29,w63,0xab03ab03aa02aa02,w152,w207,w229],[0x3ffffff02aaaaaa,w126,w137,w152,w207,w229],[0x3ffffff02aaaaaa,w126,w152,w193,w207,w229],[w32,w126,w193,w207,w229,w259],[w34,w114,w137,w222,w229,w257],[w34,w126,w152,w194,w199,w244],[w34,w126,w152,w198,w199,w244],[0xa000a000f000f00,w114,w137,w152,w175,w229],[0xa000a005f005f00,w114,w137,w152,w174,w229],[w41,w86,w137,w207,w222,w229],[w41,w87,w137,w207,w222,w229],[w41,w112,w137,0xfff0faf0fff0faf0,w229,w244],[w41,w114,w137,w222,w229,w249],[w41,w114,w137,w222,w229,w254],[w41,w114,w137,w222,w229,w257],[w41,w114,w137,w222,w229,w261],[w41,w114,w137,w222,w229,w263],[w41,w126,w137,w207,w229,w242],[w43,w114,w137,w152,w229,w249],[w43,w114,w137,w152,w229,w257],[w46,w56,w80,w152,w207,w229],[w46,w56,w114,w152,w207,w229],[w46,w56,w126,w152,w199,w207],[w46,w56,w126,w207,w229,w240],[w46,w63,w114,w152,w199,w229],[w46,w63,w126,w179,w207,w229],[w46,w63,w126,w207,w222,w229],[w46,w63,w126,w207,w229,w240],[w47,w126,w152,w160,w207,w229],[w47,w126,w152,w161,w207,w229],[w48,w90,w114,w137,w152,w229],[w48,w114,w137,w152,w160,w229],[w48,w114,w137,w222,w229,w257],[w51,w113,w137,w152,w229,w257],[w51,w114,w137,w152,w229,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 40) (nx := stop_x_4) (decHints stop_P 89 [0xacac62fcbac0475b,0xc81fab81fac81f05,0x79fab3fb3f0e4f7a,0xf4ff4f7470ac4740,0x4f4fc3f0e4f05f44,0x5fcbc6f4c3facc3f,0x3fd1f15f1e415f41,0xd6fd6f744d1f0e41,0xe025f0e6f0d1f0e4,0xe1f70b7e1f4e1f40,0x3f033f35f723f23f,0x3]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w52,w114,w137,w152,w160,w229],[w52,w114,w137,w152,0xfcfffcffa8aaa8aa,w229],[w52,w114,w137,w152,w229,w238],[w52,w126,w137,w152,w199,w238],[w52,w126,w137,w207,w229,w242],[w54,w114,w137,w222,w229,w244],[w56,w63,w114,w137,w152,w199],[w56,w63,w126,w163,w207,w229],[w56,w63,w126,w192,w207,w229],[w56,w126,w136,w207,w229,w240],[w56,w126,w152,w191,w207,w229],[w56,w126,w152,w192,w207,w229],[w57,w90,w114,w137,w152,w199],[w57,w114,w137,w199,w222,w257],[w57,w114,w137,w222,w229,w257],[w57,w126,w136,w207,w228,w240],[w57,w126,w152,w191,w207,w228],[w57,w126,w152,w192,w207,w228],[0xf0f0c0c0a000800,w126,w137,w152,w207,w229],[w58,w80,w137,w152,w207,w229],[w58,w114,w137,w152,w207,w229],[w58,w126,w137,w151,w152,w207],[w58,w126,w137,w152,w199,w207],[w58,w126,w137,w207,w229,w242],[w59,w114,w137,w152,w199,w257],[0xf0f0f0f0a000800,w126,w137,w152,w205,w229],[w60,w114,w126,w137,w222,w229],[w60,w126,w137,w152,w185,w229],[w60,w126,w137,w152,w205,w229],[w62,w82,w137,w152,w207,w229],[w63,0xfff00000aff0000,w114,w137,w152,w229],[w63,w71,w114,w137,w152,w199],[w63,0x5400540055005500,w137,w152,w185,w229],[w63,w79,w137,w152,w205,w229],[w63,w80,w137,w152,w185,w229],[w63,w80,w137,w152,w205,w229],[w63,w82,w137,w152,w207,w229],[w63,w92,w137,w152,w207,w229],[w63,w103,w137,w152,w185,w229],[w63,w106,w163,w207,w229],[w63,w106,w192,w207,w229],[w63,w113,w137,w152,w205,w229],[w63,w114,w126,w137,w222,w229],[w63,w114,w137,0xf000ff00f500ff00,w152,w229],[w63,w114,w137,w152,w185,w229],[w63,w114,w137,w152,w199,w239],[w63,w114,w137,w152,w205,w229],[w63,w114,w137,w152,0xff00f000ff00f500,w229],[w63,w114,w137,w199,w222,w229],[w63,w114,w137,w222,w229],[w63,w126,w137,w207,w229,w242],[w63,w126,w152,w185,w191,w229],[w63,w126,w163,w185,w229],[w63,w126,0xfcfc0000f8f80000,w192,w207,w229],[w63,w128,w137,w152,w207,w229],[w64,w114,w126,w137,w222,w229],[0x30ffffff30bababa,w126,w137,w152,w207,w229],[w71,w114,w137,w152,w210,w244],[w71,w126,w137,w152,w207,w212],[0x3333113322220022,w114,w152,w207,w229,w234],[w76,w155,w193,w199,w229,w244],[w76,w193,w207,w222,w229,w257],[w78,w126,w193,w222,w229,w244],[w78,w152,w190,w207,w229,w257],[w78,w152,w193,w199,w229,w257],[w80,w137,w152,w204,w229,w238],[w80,w137,w152,w207,w229,w242],[w80,w180,w193,w207,w229,w244],[0x5555555505000000,w102,w137,w152,w207,w229],[w86,w101,w137,w152,w199,w229],[w86,w102,w137,w152,w207,w229],[w86,w126,w193,w207,w222,w229],[w86,w137,w152,w156,w207,w229],[w87,w126,w193,w207,w222,w229],[w90,w111,w137,w152,w199,w229],[w90,w114,w137,w152,w157,w229],[w90,w114,w137,w152,w199,w241],[w90,w114,w137,w152,w206,w229],[w90,w114,w137,w152,w222,w229],[w90,w114,w152,w193,w199,w229],[0x55ffffff00aaaaaa,0xaa000000ff005500,w114,w137,w152,w229],[0x5f5555550f000000,w126,w137,w207,w222,w229],[w97,w114,w137,w152,w229,w261],[w101,w114,w137,w222,w229,w244],[w102,w114,w137,w152,w229,w250],[w102,w114,w137,w152,w229,w261],[w102,w114,w137,w222,w229,w244],[w102,w129,w137,w152,w207,w229],[w102,w137,w152,0xfaffffffaaaaaaaa,w207,w229],[0xa0ffffffa0aaaaaa,w126,w137,w152,w207,w229],[w103,w126,w137,w222,w229,w244],[w103,w126,w193,w222,w229,w244],[w103,w137,w152,w199,w229,w257],[w103,w152,w193,w199,w229,w257],[w106,w137,w207,w222,w229,w257],[w106,w137,w207,w229,w240,w257],[w106,w152,w192,w207,w228,w229],[w106,w152,w207,w229,w230,w257],[w106,w155,w193,w199,w229,w244],[w106,w193,w207,w222,w229,w257],[w106,w193,w207,w229,w240,w257],[0xa8a8aaaaa8a8aaaa,w152,w192,w207,w229,w257],[w112,w137,w152,w201,w229,w249],[w113,w128,w137,w152,w229,w257],[w113,w137,w152,w205,w229,w249],[w113,w137,w152,w205,w229,w260],[w113,w137,w152,w224,w229,w257],[w114,w126,w193,w222,w229,w254],[w114,w126,w193,w222,w229,w257],[w114,w126,w193,w222,w229,w261],[w114,w126,w193,w222,w229,w263],[w114,0xafaaa0aaafaaa0aa,w137,w152,w229,w244],[w114,w137,0xccffffff88aaaaaa,w152,w199,w229],[w114,w137,w152,w156,w229,w261],[w114,w137,w152,w160,w199,w229],[w114,w137,w152,w161,w199,w229],[w114,w137,w152,w173,w199,w257],[w114,w137,w152,w174,w199,w229],[w114,w137,w152,w175,w199,w229],[w114,w137,w152,w199,w212,w229],[w114,w137,w152,w199,w229,w235],[w114,w137,w152,w199,w238],[w114,w137,w152,w201,w229,w249],[w114,w137,w152,w207,w229,w242],[w114,w137,w152,w210,w239,w244],[w114,w137,w152,w212,w229],[w114,w137,w152,w224,w229,w257],[w114,w137,w152,w229,w235],[w114,w137,w156,w199,w241,w244],[w114,w137,w156,w222,w229,w244],[w114,w137,w175,w207,w229,w241],[w114,w137,w193,w222,w229,w257],[w114,w152,w193,w200,w229,w257],[w114,w152,w197,w207,w229,w249],[w114,w175,w193,w207,w229],[w114,w193,w199,w222,w229,w257],[w114,w193,w216,w222,w229,w244],[w114,w193,w222,w227,w229,w244],[w114,w193,w222,w229,w257],[w117,w126,w193,w222,w229,w244],[0xaaa0a8a0aaa0a8a0,w137,w152,w205,w229,w257],[w126,w130,w193,w222,w229,w244],[w126,w136,0xf0f00000a0a00000,w207,w229,w240],[w126,w136,w152,0xff000f00af000f00,w228,w229],[w126,w137,w151,w152,w207,w238],[w126,w137,w152,w168,w207,w237],[w126,w137,w152,w168,w207,w238],[w126,w137,w152,0xf5ffc4ccf5ffc4cc,w199,w244],[w126,w137,w152,w199,w204,w238],[w126,w137,w152,w199,w207,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 40) (nx := stop_x_4) (decHints stop_P 189 [0xb6b72fd3f72f4d3f,0xcbf4f45facace1f6,0xf31ff1fdcf1f4f1f,0xf06d6d1e41b1e402,0xb1e0d6f23f0f1f55,0x12f43f02f47413f0,0x79facabab431f12f,0x2fe3f79f079f65f0,0xe0f3f453f92ff3f8,0x2f4a2f31fb2fa2f0,0x5f711dfa2ffd31fb,0xdfb2f4b1bad0df7,0xfac8d0dfac7c6fbd,0x4f033f0031f5ac81,0x79fe6f031f005fe,0x79f082f65fe3f92f,0xf4431f400c0c4400,0xf544f1f22f31f431,0x2f55f2e707722fd3,0xf79f0079f79f3e70,0x79f04f1e453f0079,0xf65f20014f82f45f,0x2f25f4420e4244a2,0x2fb2facacc3fac49,0xf0eacb3f1eacf3f1,0x2f63f63f62f24f43,0x72fc2f2]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w126,w137,w152,w207,w212,w239],[w126,w137,w152,w207,w229,0xfffffcfcfaf0f8f0],[w126,w137,w160,w207,w222,w229],[w126,w137,w161,w199,w207,w241],[w126,w137,w161,w207,w222,w229],[w126,w137,w171,w207,w226,w229],[w126,w137,0xf5f5f5f5f5000000,w207,w222,w229],[w126,w137,w172,w199,w207,w241],[w126,w137,w172,w207,w222,w229],[w126,w137,w184,w222,w229,w257],[w126,w137,w187,w222,w229,w244],[w126,w137,w191,w207,w229,w240],[w126,0xccccfcfcd8d8f8f8,w152,w207,w228,w229],[w126,w152,w160,w193,w207,w229],[w126,w152,w161,w193,w207,w229],[w126,w152,0xfcfccccca8a88888,w207,w228,w229],[w126,w152,w191,0xff00fc00ff00a800,w229,w257],[w126,w152,w191,w207,w228,w241],[w126,w152,w191,w207,w228,0xfffffcfcffffa8a8],[w126,w152,w191,w207,w229,w230],[w126,w152,w191,w207,w229,w240],[w126,w152,w192,w207,w229,w240],[w126,w152,w192,w207,w229,w242],[w126,w152,w198,w207,w229,w247],[w126,w155,w193,w200,w229,w244],[w126,w159,w171,w195,w207,w229],[w126,w171,w186,w207,w229],[w126,w172,w193,w199,w207,w229],[w126,w184,w193,w222,w229,w257],[w126,w187,w193,w222,w229,w244],[w126,w191,w193,w207,w229,w240],[w126,w191,w207,w228,w229,w240],[w126,w191,w207,w229,w240],[w126,w192,w207,w228,w229,w240],[w126,w192,w207,w229,w240],[w126,w193,w199,0xfffaf0fafffaf0fa,w229,w244],[w129,w137,w152,w156,w207,w229],[w130,w152,w193,w199,w229,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 40) (nx := stop_x_4) (decHints stop_P 33 [0xf05f33f49c0df55f,0x6f4cbf6f24fa2fe4,0xbabaa0df4dc1bacf,0xd0df32fbd0dfb2fa,0xf75fcb1eacbd0dfb,0x443f1eac32]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 338 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w1,w52,w114,w137,w152,w229,w257],[w1,w114,w132,w137,w152,w229,w244],[w1,w126,w137,w152,w173,w207,w244],[w1,w126,w137,w152,0xfaff0000faff0000,w207,w244],[0xf0f00000a00,w60,w126,w137,w152,w207,w229],[w2,w63,w80,w137,w152,w207,w229],[w2,w63,w114,w137,w152,w207,w229],[w2,w63,w126,w137,w152,w199,w207],[0x330055007700,w126,w137,w152,w207,w229,w238],[w4,w126,w136,w152,w207,w228,w229],[0xfcfc0000a8a8,w126,w152,w191,w207,w229,w257],[w5,w11,w106,w152,w207,w229,w244],[w5,w25,w126,w152,w207,w229,w244],[w5,w80,w126,w152,w184,w229,w244],[w5,w80,w152,w193,w207,w229,w257],[w5,w91,w126,w152,w207,w229,w244],[w5,w93,w106,w126,w152,w207,w244],[w5,w103,w126,w152,w207,w229,w244],[w5,w106,w126,w152,w207,w229,w252],[w5,w106,w126,w152,w207,w229,w257],[w5,w106,w152,w207,w218,w229,w244],[w5,w106,w152,w207,w229,w257],[w5,w110,w126,w152,w207,w229,w244],[w5,w114,w152,w193,w207,w229,w257],[w5,w126,w152,w184,w207,w229,w257],[w5,w126,w152,w184,w218,w229,w244],[w5,w126,w152,w187,w207,w229,w244],[w5,w126,w152,w188,w207,w229,w244],[w5,w126,w152,w191,w207,w229,w257],[w5,w126,w152,w193,w207,w229,w245],[w5,w126,w152,w193,w207,w229,w254],[w5,w126,w155,w193,w207,w229,w244],[0xfcfc5454fcfc,w126,w137,w152,w207,w229,w257],[0xfcfc5454fcfc,w126,w152,w193,w207,w229,w257],[w6,w41,w127,w137,w152,w207,w244],[w6,w42,w126,w137,w152,w207,w244],[w6,w43,w126,w137,w152,w207,w244],[w6,w56,w63,w126,w137,w152,w207],[w6,w126,w127,w152,w193,w207,w244],[w6,w126,w137,w152,w173,w207,w244],[w6,w126,w137,w152,0xfafff0f0fafff0f0,w207,w244],[w8,w43,w126,w137,w152,w229,w244],[w8,w126,w137,w152,w201,w229,w244],[w9,0xf0f0f00000000,w126,w137,w152,w207,w229],[w9,w21,w126,w137,w152,w207,w229],[w9,w80,w137,w152,w207,w229,w244],[w9,w114,w137,w152,w199,w229,w244],[w9,w114,w137,w152,w222,w229,w244],[w9,w126,w137,w152,w207,w229,w261],[w9,w126,w137,w152,w207,w229,w263],[w9,w126,w193,w207,w222,w229,w244],[0xaaaaa000aaaaa,w114,w137,w152,w221,w229,w244],[w10,w22,w126,w137,w152,w207,w229],[w10,w63,w126,w137,w152,w207,w229],[w10,w126,w137,w152,w199,w207,w229],[w10,w126,w137,w152,w207,w222,w229],[w10,w126,w137,w152,w207,w229],[0x33333300222222,w22,w126,w137,w152,w207,w229],[0xa8aaaa00a8aaaa,w126,w152,w193,w207,w208,w244],[w11,w41,w126,w137,w222,w229,w244],[w11,w43,w126,w137,w152,w229,w244],[w11,w48,w126,w137,w222,w229,w244],[w11,w51,w126,w137,w152,w229,w244],[w11,w57,w126,w137,w199,w222,w244],[w11,w57,w126,w137,w222,w229,w244],[w11,w59,w126,w137,w152,w199,w244],[w11,w76,w152,w193,w199,w229,w244],[w11,w85,w111,w137,w152,w199,w229],[w11,w106,w137,w152,w199,w229,w244],[w11,w106,w152,w193,w199,w229,w244],[w11,w118,w137,w152,w199,w229,w244],[w11,w126,w137,w193,w222,w229,w244],[w11,w126,w152,w193,w200,w229,w244],[w11,w126,w193,w199,w222,w229,w244],[w11,w126,w193,w222,w229,w244],[w12,w80,w137,w152,w207,w229,w244],[w12,w114,w137,w152,w206,w229,w244],[w12,w126,w137,w152,w207,w229,w262],[0xaa0faa00aa0faa,w52,w126,w137,w152,w229,w244],[w13,w51,w126,w137,w152,w229,w244],[w13,w126,w137,w152,w205,w229,w257],[w13,w126,w137,w152,w205,w229,w258],[w14,w23,w126,w137,w152,w207,w229],[w14,w47,w80,w152,w207,w229,w244],[w14,w47,w114,w152,w199,w229,w244],[w14,w47,w126,w152,w207,w229,w261],[w14,w48,w114,w137,w152,w229,w244],[w14,w52,w126,w137,w152,w229,w261],[w14,w52,w126,w137,w222,w229,w244],[w14,w57,w80,w137,w152,w207,w244],[w14,w57,w114,w137,w152,w199,w244],[w14,w57,w126,w137,w152,w207,w261],[w14,w57,w126,w137,w207,w222,w244],[w14,w64,w126,w137,w152,w207,w229],[w14,w71,w114,w137,w152,w199,w244],[w14,w71,w126,w137,w152,w207,w261],[w14,w76,w152,w193,w207,w229,w244],[w14,w80,w137,w152,w207,w241,w244],[w14,w80,w152,w193,w207,w229,w244],[w14,w83,w137,w152,w207,w229,w244],[w14,w86,w137,w152,w199,w207,w229],[w14,w86,w137,w152,w207,w229],[w14,0x55aaaaaa55aaaaaa,w137,w152,w207,w229,w244],[w14,0x55aaffaa55aaffaa,w137,w152,w207,w229,w244],[w14,0x55ffaaaa55ffaaaa,w137,w152,w207,w229,w244],[w14,w114,w137,w152,w199,w229,w246],[w14,w114,w137,w152,w199,w229,w254],[w14,w114,w137,w152,w199,w229,w257],[w14,w114,w137,w152,w199,w229,w258],[w14,w114,w137,w152,w199,w229,w261],[w14,w114,w137,w152,w199,w239,w244],[w14,w114,w137,w152,w199,w241,w244],[w14,w114,w137,w152,w222,w229,w244],[w14,w114,w137,w152,w229,w261],[w14,w114,w152,w193,w199,w229,w244],[w14,w120,w137,w152,w199,w229,w244],[w14,w126,w137,w152,w207,w239,w261],[w14,w126,w137,w152,w207,w241,w261],[w14,w126,w137,w152,w215,w229,w244],[w14,w126,w152,w193,w207,w229,w261],[w14,w126,w193,w207,w222,w229,w244],[0xaaafaa00aaafaa,w52,w126,w137,w152,w229,w244],[0xf0f0f000a0a0a0,w22,w126,w137,w152,w207,w229],[w15,w22,w126,w137,w152,w207,w229],[w16,w114,w137,w152,w199,w229,w244],[w17,w83,w126,w152,w193,w229,w244],[w17,w126,w179,w193,w207,w229,w244],[w17,w126,w193,w222,w229,w244],[w18,w106,w126,w152,w207,w229,w244],[w18,w126,w137,w152,w207,w229,w257],[w18,w126,w152,w184,w207,w229,w244],[w18,w126,w152,w193,w207,w229,w257],[w19,w103,w126,w137,w152,w229,w244],[w19,w103,w126,w152,w193,w229,w244],[0xff0f0000ff0f00,w52,w126,w137,w152,w199,w244],[w20,w126,w137,w152,w206,w207,w229],[w20,w126,w137,w152,w207,w229],[0xff33ff00aa22aa,w126,w137,w152,w205,w229,w257],[0xfff0f000fff0f0,w114,w126,w137,w152,w199,w244],[w21,w102,w126,w137,w152,w207,w229],[w21,w126,w137,w152,w156,w207,w229],[0xffffff000a0a0a,w41,w126,w137,w152,w207,w229],[w22,w41,w126,w137,w152,w207,w229],[w22,w47,w126,w152,w199,w207,w229],[w22,w47,w126,w152,w207,w229],[w22,w48,w126,w137,w152,w207,w229],[w22,w52,w126,w137,w152,w199,w229],[w22,w52,w126,w137,w152,w229],[w22,w57,w126,w137,w152,w199,w207],[w22,w57,w126,w137,w152,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 338) (nx := stop_x_5) (decHints stop_P 407 [0x6bccf1e5b89f5b5b,0xf499481f6b75b81f,0x99f0cb052dfcb0b3,0xb752dfc3f25f0e6b,0xf1fe1f1145f14f11,0xb72f33d3f23f1e1f,0x2df2e1b8b8b94498,0xb99d3f1b23f72ff0,0xf472f07f4f1f31e1,0xf9752df4433e1f72,0x5f42214fc52df845,0xf3f06b790f1dc6b1,0xb017fd1f57535f05,0x13fd1f0502f04f6,0xfabac12fc6f02fab,0x2f5b82f7b5012f04,0x5f0842df22f7a2fb,0xf6b6b5b82f0005f5,0xf80b1d027f075f33,0xb65f85f4bcb02ce6,0x4b092fae0dfaa9f9,0x30f4b53fb9f9be3f,0x8c52dfe3fe42dfad,0xac8d0dfac762df0b,0x53f1eac162dfac2c,0xd0dfac8d0dfac65f,0x6f24fa5524f6b058,0xb62b0e08cfb0c0cf,0x5b7462f42b2b62ff,0xfa43f37f5bab2b7b,0xeb0dfeb0df737f43,0xb9b95f495ffbc9f,0x13f6f1df0441df00,0x5e07b007b4d9f1e0,0xe22df73f0fb007b5,0x7f44f6b017f34f6b,0xe0d1ff12df007b3,0x73f62f47f1e083f5,0xb6c9f7b43f34f95f,0xdf73f47b547f44f0,0x47fab0b0b34fafd0,0xf06b44fabacacd9f,0x6b001d1d44ecfdc,0x1df01d1d44fcfdcf,0x9fac3137b50e9fc4,0x1e3c70dfac311acf,0xd41df442102d41df,0x6b5b00f41df016d4,0xdf6b7a0df051df0e,0xb50f7a0df40c4e41,0xb862df502df057f2,0x1df4467f40e71e05,0x351df0e40b475f8a,0xaf1d0af777f7a0df,0xdfa5f351df87f001,0x5b1d1d2afb5f0751,0x751df5b77f3af5b]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w22,w57,w126,w137,w152,w207,w229],[w22,w68,w126,w137,w152,w207,w229],[w22,w69,w126,w137,w152,w207,w229],[w22,w71,w126,w137,w152,w199,w207],[w22,w100,w126,w137,w152,w207,w229],[w22,w111,w126,w137,w152,w207,w229],[w22,w114,w126,w137,w152,w199,w229],[w22,w114,w137,w152,w199,w229],[w22,w121,w126,w137,w152,w207,w229],[w22,w126,w137,0xccffffffcceeeeee,w152,w207,w229],[w22,w126,w137,0xf0000000f0000000,w152,w207,w229],[w22,w126,w137,0xf0000000f0505050,w152,w207,w229],[w22,w126,w137,0xf0f00000f0f00000,w152,w207,w229],[w22,w126,w137,w152,w161,w207,w229],[w22,w126,w137,w152,w193,w207,w229],[w22,w126,w137,w152,w199,w207,w239],[w22,w126,w137,w152,w199,w207,w241],[w22,w126,w137,w152,w207,w219,w229],[w22,w126,w137,w152,w207,w222,w229],[w22,w126,w137,w152,w207,w241],[w22,w126,w152,w193,w199,w207,w229],[w22,w126,w152,w193,w207,w229],[w23,w114,w126,w137,w152,w199,w229],[w25,w126,w137,w152,w199,w229,w244],[w25,w126,w152,w193,w199,w229,w244],[w26,w52,w114,w137,w152,w229,w257],[w27,w126,w152,w192,w207,w229,w257],[w28,w126,w137,w152,w207,w229,w257],[w28,w126,w152,w191,w207,w229,w257],[w28,w126,w152,w193,w207,w229,w257],[0x303030302000200,w60,w126,w137,w152,w207,w229],[w29,w56,w63,w126,w152,w207,w229],[w29,w56,w126,w152,w207,w229,w257],[w29,w63,w80,w137,w152,w207,w229],[w29,w63,w80,w152,w207,w229],[w29,w63,w106,w126,w152,w207,w229],[w29,w63,w106,w152,w207,w229],[w29,w63,w106,w152,w207,w229,w257],[w29,w63,w114,w126,w152,w207,w229],[w29,w63,w114,w137,w152,w207,w229],[w29,w63,w114,w152,w207,w229],[w29,w63,w121,w126,w152,w207,w229],[w29,w63,w126,w152,w185,w207,w229],[w29,w63,w126,w152,w185,w229],[w29,w63,w126,w152,w185,w229,w257],[w29,w63,w126,w152,w191,w207,w229],[w29,w63,w126,w152,w199,w207,w229],[w29,w63,w126,w152,w207,w228,w229],[w29,w63,w126,w152,0xff03ff03ff02ff02,w229],[w29,w63,w126,w163,w207,w229],[w29,w63,0xababababaaaaaaaa,w152,w207,w229],[w29,w126,w152,w192,w207,w229],[0x3aa03aa03aa03aa,w52,w126,w137,w152,w229,w244],[w30,w126,w137,w152,w207,w229,w257],[w30,w126,w152,w193,w207,w229,w257],[w31,w102,w137,w152,w207,w229,w244],[w31,w108,w137,w152,w207,w229,w244],[w31,0xaaaaa0aaaaaaa0aa,w137,w152,w207,w229,w244],[w31,w126,w152,w194,w207,w229,w244],[0x500070005000700,w123,w137,w152,w207,w229,w244],[0x500070005000700,w126,w137,w152,w207,w229,w244],[w32,0x5050f0f00000000,w126,w137,w152,w207,w229],[w32,w85,w126,w137,w152,w207,w229],[w32,w88,w126,w137,w152,w207,w229],[w32,w126,w137,w152,w207,w229,w255],[w32,w126,w137,w152,w207,w229,w257],[w32,w126,w137,w152,w207,w229,w259],[w32,w126,w137,w167,w207,w229,w244],[w32,w126,w179,w193,w207,w229,w244],[0x500370005003700,w126,w137,w152,w207,w229,w244],[0x8080c0c08080c0c,w36,w126,w152,w207,w229,w244],[0x808cccc0808cccc,w38,w126,w152,w207,w229,w244],[0xa0008000a000800,w126,w137,w152,w205,w229,w244],[w34,w43,w126,w137,w152,w229,w244],[w34,0xaff0a000aff0a00,w126,w137,w152,w229,w244],[w34,w71,w126,w137,w152,w199,w244],[w34,w101,w137,w152,w199,w229,w244],[w34,0xa5aaa5aaa5aaa5aa,w137,w152,w207,w229,w244],[w34,w114,w126,w137,w222,w229,w244],[w34,w114,w137,w152,w199,w229,w257],[w34,w126,w137,w152,w157,w199,w244],[w34,w126,w137,w152,w173,w199,w244],[w34,w126,w137,w152,w199,w229,w247],[w34,w126,w137,w152,w199,w229,w249],[w34,w126,w137,w152,w199,w229,w254],[w34,w126,w137,w152,w199,w229,w257],[w34,w126,w137,w152,w199,w229,w261],[w34,w126,w137,w152,w199,w231,w244],[w34,w126,w137,w152,w199,w239,w244],[w34,w126,w137,w152,w201,w229,w244],[w34,w126,w137,w152,w205,w229,w244],[w34,w126,w137,w152,w209,w229,w244],[w34,w126,w137,w199,w222,w229,w244],[w34,w126,w137,w207,w222,w229,w244],[w34,w126,w152,w194,w207,w229,w244],[w34,w126,w152,w197,w207,w229,w244],[w34,w126,w152,w198,w207,w229,w244],[w35,w44,w126,w152,w207,w229,w244],[w35,w126,w152,w195,w207,w229,w244],[w36,w126,w152,0xfdfdfcfcfdfdfcfc,w207,w229,w244],[0xa003b000a003b00,w126,w137,w152,w207,w229,w244],[w37,w45,w126,w152,w207,w229,w244],[w37,w126,w152,w194,w207,w229,w244],[w38,w71,w126,w137,w152,w207,w244],[w38,w85,w126,w137,w152,w207,w229],[w38,w126,w137,w152,w170,w207,w229],[w38,w126,w137,w152,w207,w229,w249],[w38,w126,w137,w152,w207,w229,w257],[w38,w126,w137,w152,w207,w239,w244],[w38,w126,w152,w197,w207,w229,w244],[0xa0a000a0a0a000a,w80,w137,w152,w207,w229,w244],[w40,w80,w137,w152,w207,w229,w244],[w40,w82,w137,w152,w207,w229,w244],[w41,w43,w114,w137,w152,w229,w244],[w41,w71,w114,w137,w152,w199,w244],[w41,w79,w137,w152,w205,w229,w244],[w41,w80,w137,w152,w196,w229,w244],[w41,w80,w137,w152,w205,w229,w244],[w41,w80,w137,w207,w222,w229,w244],[w41,0x55005f0a55005f0a,w137,w152,w207,w229,w244],[w41,w82,w137,w152,w207,w229,w244],[w41,w83,w137,w152,w207,w229,w249],[w41,w83,w137,w152,w207,w229,w255],[w41,w83,w137,w152,w207,w229,w257],[w41,w83,w137,w179,w207,w229,w244],[w41,0x5500ff0a5500ff0a,w137,w152,w207,w229,w244],[w41,w86,w137,w152,w199,w207,w229],[w41,0x5702570257025702,w137,w152,w207,w229,w244],[w41,0x5f0a55005f0a5500,w137,w152,w207,w229,w244],[w41,0x5f550a005f550a00,w137,w152,w207,w229,w244],[w41,w112,w137,w152,w201,w229,w244],[w41,w113,w137,w152,w205,w229,w244],[w41,w114,w126,w137,w222,w229,w244],[w41,w114,w137,w152,w199,w229,w249],[w41,w114,w137,w152,w199,w229,w254],[w41,w114,w137,w152,w199,w229,w257],[w41,w114,w137,w152,w199,w229,w261],[w41,w114,w137,w152,w199,w239,w244],[w41,w114,w137,w152,w201,w229,w244],[w41,w114,w137,w152,w205,w229,w244],[w41,w114,w137,w152,w209,w229,w244],[w41,w114,w137,w199,w222,w229,w244],[w41,w114,w137,w207,w222,w229,w244],[w41,w114,w137,w222,w229,w244],[w41,w114,w152,w197,w207,w229,w244],[w41,w126,w137,w152,w205,w229,w249],[w41,w126,w137,w152,w205,w229,w257],[w41,w126,w137,w152,w207,w229,w237],[w41,w126,w137,w152,w207,w229,w238],[w41,w126,w137,w155,w199,w229,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 338) (nx := stop_x_5) (decHints stop_P 504 [0xb0b941df6e1df1d,0xaf04e61df1dd61df,0xdf44371dfe4f57f4,0xe097f0461df1d361,0x1e051e022f122df6,0xfb7f4afa7f67f5af,0x97f2e0b5f861df0a,0xf5b5bc7f4471df5b,0x7f5b4b51df44571d,0xbc7f44671df5b5bd,0xa7f4407af6af82f5,0x861df742df07a0df,0x7f6b0842df1d027f,0xaf6b6b2af1afc5fb,0xdf771df6b6bd7f6,0xf5af41d5ba5f6b7a,0xf33f252df44e9fc5,0xf0b440b0bd5f661d,0xb0e7b03af771df87,0x4b8af1a0dffde7f4,0x12df4fa1df4420fd,0xc71dff7fcb41bcb3,0x424d71df4994020,0xf5b1dfdc9c1df442,0x403d1dfac8b1df08,0x47181df0e40d1df4,0xb70b0bf71df0b0e,0x773c0df1b4e8b447,0x8b92e1b5d1df1b1b,0xdf381df8b481df8b,0x74e48b3c0df44081,0x1df0e4ad1df44207,0x81df0b0e4381dfb8,0x8f2b2b7744771e45,0x8b79af611df742b1,0xdf581df7381df0b4,0xdf1e1b6a0df1bf71,0xf2efd0e1b0b1b2e1,0x1e1df44e71df281d,0x1e1df0b43c0df70b,0xdf18fa2f740b1b44,0xe1b0e408f7447881,0x41e0b2e42b2b1b41,0xe41e1b5d1df41b4e,0x1e42e1b2e1df41b0,0x1e8c0e471b2e40e7,0xe1b1e8b7a81df1e4,0x8c8b1e1b1e0b0e40,0x1b1b0b0b440b0b1e,0xaaf1aaf221424020,0xe5f02bcbcb9fb311,0xcafbaf0c70c28f0,0x790f191df38f028f,0xdfcbcba0d0df70c0,0x92b09fb31790f142,0x1df9b52df790f38f,0xdf1c0df90b62b19,0x5560092b62b0511c,0xdf5ffb7e1df48fad,0xf013f0e7ad32cfbf,0x91df412df719b706,0xf58f00612df190f6,0x90f7791df778c0d,0xd1f90f758f770daf,0xf710fbfaf90feaf5,0xaf9c9c57fb1db068,0xdf791df008c0dfe,0x91df8c0dfdaf008c,0xb9b8c978f18c0dfb,0xb40bf01bf32df1b1,0xbf71b042df1b1]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w41,w126,w137,w201,0xfff0faf0fff0faf0,w229,w244],[w41,w126,w137,w207,w222,w229,w249],[w41,w126,w137,w207,w222,w229,w257],[w41,w126,w137,w207,w222,w229,w261],[w41,w126,w137,w207,w222,w229,w263],[w41,w128,w137,w152,w207,w229,w244],[0xa0aff0a0a0aff0a,w114,w137,w152,w207,w229,w244],[0xa0f080c0a0f080c,w126,w137,w152,w207,w229,w244],[0xaaa00aa0aaa00aa,w80,w137,w152,w207,w229,w244],[w43,w85,w126,w137,w152,w207,w229],[w43,w114,w126,w137,w152,w229,w244],[w43,w126,w137,w152,w170,w207,w229],[w43,w126,w137,w152,w207,w229,w249],[w43,w126,w137,w152,w207,w229,w257],[0xaff08cc0aff08cc,w126,w137,w152,w207,w229,w244],[0xaff0a000aff0a00,w52,w126,w137,w152,w229,w244],[w44,w114,w126,w152,w159,w229,w244],[w45,w114,w126,w152,w157,w229,w244],[w46,w56,w63,w126,w152,w207,w229],[w46,w56,w126,w152,w207,w229],[w46,w56,w126,w152,w207,w229,w257],[w46,w63,w80,w152,w207,w229],[w46,w63,w114,w152,w207,w229],[w46,w63,w121,w126,w152,w207,w229],[w46,w63,w126,w152,w199,w207,w229],[w46,w63,w126,w152,w207,w228,w229],[w46,w126,w151,w152,w207,w229],[w47,w83,w126,w152,w207,w229,w255],[w47,w114,w126,w152,w199,w229,w261],[w47,w114,w152,w199,w216,w229,w244],[w47,w114,w152,w199,w229,w257],[0xf0000000a000000,w63,w126,w137,w152,w207,w229],[w48,w52,w114,w137,w152,w229,w257],[w48,w57,w114,w137,w152,w229,w257],[w48,w65,w126,w137,w152,w229,w244],[w48,w85,w126,w137,w152,w157,w207],[w48,w85,w126,w137,w207,w222,w229],[w48,0x5555555505000000,w126,w137,w152,w207,w229],[w48,w86,w126,w137,w152,w207,w229],[w48,w101,w114,w137,w152,w229,w244],[w48,w102,w114,w137,w152,w229,w244],[w48,w114,w126,w137,w152,w157,w244],[w48,w114,w126,w137,w152,w229,w250],[w48,w114,w126,w137,w152,w229,w254],[w48,w114,w126,w137,w152,w229,w257],[w48,w114,w126,w137,w152,w229,w261],[w48,w114,w126,w137,w222,w229,w244],[w48,w114,0xafaaaaaaafaaaaaa,w137,w152,w229,w244],[w48,w114,w137,w152,w199,w229,w257],[w48,w114,w137,w152,w216,w229,w244],[w48,w114,w137,w152,w229,w257],[w48,w126,w137,w152,0xf0ff0f00f0ff0f00,w207,w244],[w48,w126,w137,w152,w160,w207,w229],[w48,w126,w137,w207,w222,w229,w257],[w48,w126,w137,w207,w222,w233,w244],[w49,w126,w137,w152,w207,w229,w257],[w49,w126,w137,w207,w223,w229,w244],[w51,w113,w126,w137,w152,w229,w244],[w51,w114,w126,w137,w152,w229,w244],[w51,w126,w137,w152,w205,w229,w257],[w51,w126,w137,w152,w207,w229,w257],[0xf000f000a000a00,w63,w126,w137,w152,w199,w229],[w52,w65,w126,w137,w152,w229,w244],[w52,w71,w114,w137,w152,w229,w257],[w52,w71,w126,w137,w152,w199,w257],[w52,w86,w126,w137,w152,w199,w229],[w52,w90,w114,w137,w152,w229],[w52,0x5f5555550f000000,w126,w137,w152,w207,w229],[w52,w108,w137,w152,w207,w229,0xffffffffa8aaa8aa],[w52,w108,w137,w152,w207,w229,w257],[w52,w114,w126,w137,w154,w229,w244],[w52,w114,w126,w137,w222,w229,w244],[w52,w114,w126,w152,w194,w229,w244],[w52,w114,w137,w152,w229,w239,w257],[w52,w123,w137,w152,w207,w229,w256],[w52,w123,w137,w152,w207,w229,w257],[w52,w123,w137,w181,w207,w229,w244],[w52,w126,w137,w152,w160,w207,w229],[w52,w126,w137,w152,0xfcfffcffa8aaa8aa,w207,w229],[w52,w126,w137,w152,w199,w239,w257],[w52,w126,w137,w152,w202,w229,w257],[w52,w126,w137,w152,w205,w229,w257],[w52,w126,w137,w152,w207,w229,w238],[w52,w126,w137,w152,0xff55cc44ff55cc44,w229,w244],[w52,w126,w137,w166,w199,w229,w244],[w52,w126,w137,w167,w207,w229,w244],[w52,w126,w137,w177,w207,w229,w244],[w52,w126,w137,w179,w207,w229,w255],[w52,w126,w137,w179,w207,w229,w257],[w52,w126,w137,w179,w207,w229,w259],[w52,w126,w137,w181,w207,w229,w244],[w52,w126,w137,w199,w222,w229,w257],[w52,w126,w137,w199,w222,w233,w244],[w52,w126,w137,w202,w223,w229,w244],[w52,w126,w137,w207,w223,w229,w244],[w52,w126,w152,w194,w199,w244],[w53,0xf050f0500000000,w126,w137,w152,w207,w229],[w53,w85,w126,w137,w152,w207,w229],[w53,w126,w155,w193,w207,w229,w244],[0xf050c040f050c04,w126,w137,w152,w207,w229,w244],[0xf0a000a0f0a000a,w126,w137,w152,w199,w229,w244],[w54,w114,w137,w152,w199,w229,w244],[w54,w126,w137,w207,w222,w229,w244],[0xf0a0c080f0a0c08,w126,w137,w152,w207,w229,w244],[0xf0a0e0a0f0a0e0a,w126,w137,w152,w205,w229,w244],[0xf0a0f000f0a0f00,w126,w137,w179,w207,w229,w244],[0xf0a0f080f0a0f08,w123,w137,w152,w207,w229,w244],[w55,w123,w137,w152,w207,w229,w244],[w55,w126,w137,w152,w205,w229,w244],[0xf0f00000a000000,w60,w126,w137,w152,w207,w229],[w56,w57,w126,w136,w152,w207,w229],[w56,w63,w72,w126,w152,w207,w229],[w56,w63,w80,w137,w152,w207,w229],[w56,w63,w114,w137,w152,w207,w229],[w56,w63,w126,w136,w152,w207,w229],[w56,w63,w126,w137,w152,w199,w207],[w56,w63,w126,w137,w207,w229,w240],[w56,w126,w136,w152,w207,w228,w229],[w56,w126,w136,w152,w207,w229],[w56,w126,w137,w207,w229,w240,w257],[w57,w80,w122,w137,w152,w207,w244],[w57,w83,w126,w137,w152,w207,w255],[w57,w83,w126,w137,w152,w207,w257],[w57,w83,w126,w137,w179,w207,w244],[w57,w86,w126,w137,w152,w199,w207],[w57,w90,w114,w137,w152,w207,w229],[w57,w114,w126,w137,w152,w199,w254],[w57,w114,w126,w137,w152,w199,w257],[w57,w114,w126,w137,w152,w199,w261],[w57,w114,w126,w137,w159,w229,w244],[w57,w114,w126,w137,w199,w222,w244],[w57,w114,w126,w137,w222,w229,w244],[w57,w114,w137,w152,w199,w216,w244],[w57,w114,w137,w152,w199,w229,w257],[w57,w114,w137,w152,w199,w257],[w57,w126,w136,w152,w207,w228],[w57,w126,w137,w152,w160,w207,w229],[w57,w126,w137,w152,w199,w215,w244],[w57,w126,w137,w152,w202,w207,w257],[w57,w126,w137,w179,w207,w229,w257],[w57,w126,w137,w199,w207,w222,w257],[w57,w126,w137,w207,w222,w229,w257],[w57,w126,w137,w207,w228,w240,w257],[w57,w126,w137,w207,w229,w240,w257],[0xf0f000f0a0a000a,w63,w126,w137,w152,w207,w229],[0xf0f05050a0a0000,w63,w126,w137,w152,w207,w229],[w58,w63,w126,w137,w152,w207,w229],[w58,w126,w137,w152,w207,w229],[w58,w126,w137,w152,w207,w229,w238],[w58,w126,w137,w152,w207,w229,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 338) (nx := stop_x_5) (decHints stop_P 445 [0xfab0791df0691df7,0xf306feafa42df058,0x9b591dfb91dfc42d,0x91df048f0e91df51,0xfb416f0b1b0df11e,0xf0edc71bf6b1df2b,0xc2f2a1df44dcdc88,0xdff91df0a1df1e2b,0xf5e40b0b474dc1a1,0x40b0b40b4477f91d,0xf2b2e42b0a1df79e,0xdf9c0df78b2b3a1d,0xb2f70b474a1df9c0,0x5a1df3a1df1a1df4,0xc1b1b1bf7dcdc0b7,0xdcdc4e2b44dcdc7d,0xb4469b462f9b9b7,0x4467f3e43ea0f7e4,0xb54f02bea1df1e6b,0xf0abab0ff1df05b2,0x9f4f1df0abab2f1d,0xb2bf93f05b2be5f8,0xb0e05b2bfdbdb2b5,0x5b26f00eb0df1e05,0x8f02b5b0db64f93f,0x5b0db0af5b64f9,0x1df1e5b2b2b6b64f,0xe5ba0fa0f5ba8faa,0x42dfab2b5b5ba0f0,0x64f642df0aa1df06,0x36f3bf36f13bf112,0x8f3e0ab73f1df770,0xf5b1e202e2004bfa,0xdf022b36f2b16be5,0x2b2bea1df1e200b1,0xe21b1df2b4fa1df,0xb1df2b1df0b1df94,0x8f11af2032001171,0xffc0df2b3e10e2b3,0x46f574b506e3fc0d,0xb7c2f06b146f10db,0xbf91df6b5b1dfdc6,0x5bf0a1df9d1df6b6,0xdf6b6b6b1df7dc6b,0xbf72a1df775bf1a1,0x5b770e6b6bf99006,0xbf1b05b5bdc88f5b,0x5b7bf20a8f5ba026,0x37f5b5b43f01e0df,0xc54f0e5b054fb8f,0xc0c31f31f005b,0xba0fa0f5b7bf5b5b,0xb5f5b0ea0fb8f5b5,0xbfb1df3e5b1ecb00,0x2afb8f02c3f8bfc,0x2fc2f1b01b8bf54f,0xe1df41bdc9cdc6bc,0xf1bdc009bf1bdc40,0x56f1bdc9bf1b1bab,0xbbf0e1bdc1b1b66f,0x1bdc1bc8f1b1b41b,0x1bdc44abf]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w59,w80,w137,w152,w207,w229,w257],[w59,w114,w126,w137,w152,w199,w244],[w59,w114,w137,w152,w207,w229,w257],[w59,w126,w137,w152,w199,w207,w257],[w59,w126,w137,w152,w207,w229,w245],[w59,w126,w137,w152,w207,w229,w254],[w60,w71,w126,w137,w152,w207,w229],[w60,w114,w126,w137,w152,w199,w229],[w60,w126,w137,w152,w207,w229,w239],[w61,w83,w126,w137,w152,w207,w229],[w61,w126,w137,w179,w207,w229],[w62,w123,w137,w152,w207,w229],[w62,w123,w137,w152,w207,w229,w256],[w63,0xfff00000aff0000,w126,w137,w152,w207,w229],[w63,w71,w80,w137,w152,w207,w229],[w63,w71,w114,w137,w152,w207,w229],[w63,w71,w126,w137,w151,w152,w207],[w63,w71,w126,w137,w152,w199,w207],[w63,0x3333030333330202,w126,w152,w207,w229],[w63,w80,w137,w152,w207,w229,w239],[w63,w83,w126,w137,w152,w207,w229],[w63,w114,w126,w137,w152,w199,w229],[w63,w114,w137,0xf000f000f500f500,w152,w229],[w63,w114,w137,w152,w199,w229],[w63,w114,w137,w152,w207,w229,w239],[w63,w123,w137,w152,w207,w229],[w63,w123,w137,w152,w207,w229,w257],[w63,w126,w137,0xf000ff00f500ff00,w152,w207,w229],[w63,w126,w137,w151,w152,w207,w239],[w63,w126,w137,w152,w185,w207,w229],[w63,w126,w137,w152,w185,w229],[w63,w126,w137,w152,w185,w229,w257],[w63,w126,w137,w152,w199,w207,w239],[w63,w126,w137,w152,0xff000f00ff000a00,w229],[w63,w126,w137,w152,w202,w207,w229],[w63,w126,w137,w152,w205,w207,w229],[w63,w126,w137,w152,w205,w229],[w63,w126,w137,w152,w205,w229,w257],[w63,w126,w137,w152,0xff00f000ff00f500,w207,w229],[w63,w126,w137,w152,w207,w229,w238],[w63,w126,w137,w153,w207,w229],[w63,w126,w137,0xf0f0fffff0f0fafa,w207,w229],[w63,w126,w137,w179,w207,w229],[w63,w126,w137,w199,w207,w222,w229],[w63,w126,w137,w207,w222,w229],[w63,w126,w137,w207,w228,w229,w240],[w63,w126,w137,w207,w229,w240],[w63,w126,w152,0xfcccfcccfdccfdcc,w207,w229],[w63,w126,w152,0xfcfcccccfdfdcccc,w207,w229],[w63,w126,w163,w207,w229],[w63,w126,w192,w207,w229],[w64,w114,w126,w137,w152,w199,w229],[w64,w126,w137,w207,w222,w229],[w65,w126,w137,w152,w199,w229,w244],[w69,w114,w126,w137,w152,w229,w261],[w69,w114,w137,w152,w199,w229,w257],[w69,w114,w137,w152,w216,w229,w244],[w71,w101,w126,w137,w152,w199,w244],[w71,w114,w126,w137,w152,w199,w258],[w71,w114,w126,w137,w152,w199,w261],[w71,w114,w126,w137,w152,w221,w244],[w71,w114,w137,w152,w182,w199,w244],[w71,w114,w137,w152,w199,w216,w244],[w71,w114,w137,w152,w199,w257],[w71,w120,w126,w137,w152,w199,w244],[w71,w126,w137,w151,w152,w207,w257],[w71,w126,w137,w152,w155,w199,w244],[w71,w126,w137,w152,w168,w207,w249],[w71,w126,w137,w152,w168,w207,w257],[w71,w126,w137,w152,w176,w199,w244],[w71,w126,w137,w152,w178,w199,w244],[w71,w126,w137,w152,w207,w210,w244],[w75,w152,w184,w193,w207,w229,w257],[0x5400fc005400fc00,w126,w137,w152,w207,w229,w244],[0x5400fc005400fc00,w126,w152,w193,w207,w229,w244],[0x5400ff005400ff00,w126,w152,w193,w207,w229,w244],[w76,w126,w193,w207,w222,w229,w244],[w76,w152,w193,w199,w207,w229,w257],[w76,w155,w193,w207,w229,w244],[w76,w179,w193,w207,w229,w244],[w77,w126,w137,w152,w207,w229,w257],[w77,w126,w152,w184,w207,w229,w244],[w77,w126,w152,w193,w207,w229,w257],[w78,w126,w152,w190,w207,w229,w244],[w78,w126,w152,w193,w199,w229,w244],[w78,w152,w193,w207,w229,w257],[w79,w137,w152,w205,w229,w257],[w80,w102,w137,w152,w207,w229,w244],[w80,w122,w152,w193,w207,w229,w244],[w80,w126,w193,w207,w222,w229,w244],[w80,w137,w152,w156,w207,w229,w244],[w80,w137,w152,w180,w207,w229,w244],[w80,w137,w152,w181,w207,w229,w244],[w80,w137,w152,w184,w229,w257],[w80,w137,w152,w190,w207,w229,w257],[w80,w137,w152,w205,w229,w257],[w80,w137,w152,w207,w229,w238],[w80,w152,w184,w193,w229,w257],[w80,w152,w190,w193,w207,w229,w257],[w81,w126,w137,w152,w207,w229,0xffffffffaaaaa0a0],[w81,w126,w137,w152,w207,w229,w257],[w82,w123,w137,w152,w207,w229,w256],[w82,w123,w137,w152,w207,w229,w257],[w82,w123,w137,w152,w207,w229,w258],[w82,w126,w137,w152,w207,w229,w256],[w82,w126,w137,w152,w207,w229,w258],[w82,w137,w152,w181,w207,w229,w244],[w82,w137,w152,w182,w207,w229,w244],[w82,w137,w152,w207,w229,w256],[w82,w137,w152,w207,w229,w257],[0x5500fd005500fd00,w126,w152,w193,w207,w229,w244],[w83,0x5555ffff5050f0f0,w126,w137,w152,w207,w229],[w83,0x55aaff0055aaff00,w126,w137,w152,w229,w244],[w83,0x55aaffaa55aaffaa,w126,w137,w152,w229,w244],[w83,0x55ffff0055ffff00,w126,w137,w152,w229,w244],[w83,w114,w137,w152,w229,w257],[w83,w126,w137,w145,w152,w229,w244],[w83,w126,w137,w152,w184,w229,w244],[w83,w126,w137,w152,w199,w229,w257],[w83,w126,w137,w152,w207,w241,w255],[w83,w126,w137,w152,w207,w241,w257],[w83,w126,w137,w167,w207,w241,w244],[w83,w126,w152,w184,w193,w229,w244],[w83,w126,w152,w193,w207,w229,w255],[w83,w126,w152,w193,w207,w229,w257],[w83,w126,w179,w193,w207,w229,w244],[0x5550777055507770,w123,w137,w152,w207,w229,w244],[0x5550777055507770,w126,w137,w152,w207,w229,w244],[w85,w94,w126,w137,w152,w207,w229],[w85,w126,w131,w137,w152,w207,w229],[w85,w126,w137,w152,w165,w207,w229],[w85,w126,w137,w152,w167,w207,w229],[w85,w126,w137,w152,w173,w207,w229],[w85,w126,w137,w152,w207,w226,w229],[w85,w126,w152,w157,w194,w207,w229],[w85,w126,w152,w159,w195,w207,w229],[w85,w126,w152,w186,w207,w229],[w86,w126,w137,w152,w199,w207,w241],[w86,w126,w137,w152,w207,w222,w229],[w86,w126,w152,w193,w199,w207,w229],[0x5555555555005000,w126,w137,w152,w206,w207,w229],[w87,w126,w137,w152,w207,w222,w229],[w88,w126,w131,w137,w152,w207,w229],[w88,w126,w137,w152,w165,w207,w229],[w88,w126,w137,w152,w167,w207,w229],[0x55aaaaaa55aaaaaa,w137,w152,w207,w229,w244],[0x55aaff0055aaff00,w126,w137,w152,w229,w244],[0x55ff55ff00000000,w126,w137,w152,w173,w207,w229],[w90,w111,w137,w152,w207,w229],[w90,w114,w137,w152,w199,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 338) (nx := stop_x_5) (decHints stop_P 644 [0xf6c1dfcb0bd466f4,0x1df2d056f036f250,0x2cb3d6c1dfbbf06c,0xc02d00c1df24b50,0x22b0c1df8c1df0e0,0xb1bdc22550ac1df0,0x9cb22bc1df0e29b9,0xdccbfcc1df9b1bdc,0x2b7e7cbf08e1dfdc,0xd1df4e1df7766f2b,0x8d1df2e070020e01,0xcc1df4e71e03e700,0x2df70018f3a1df00,0x1f5bf722fb22df52,0xfbd1dfa0fa0f3e08,0xffd1dfed1dfa0fcb,0x1df022b56f001ea0,0x441bdc220cd1dfbd,0x1bdc94222d1df0e2,0xd1df0249bf9d1df4,0xa0df440b0b0d1dfa,0xec1df4d1df1e41b6,0xa0df941b1b0b0e1b,0xd1dfbbf442df41b6,0xe2b770e2b4e70dcb,0x1df02201e2b1b1b1,0x1e41bdc441d1dfcd,0xdc941b1bdbf7d1df,0xe1bc8f94ccf6b41b,0xc21e01bdc0e1df00,0xe5b1e7001bdc1b24,0xf9c21e09af4a1df1,0x881df5a1df2ed1d,0xb6bfd1df6b8d1df0,0x6b6b1e708f1bf006,0xe2b1b1b5e76b6b00,0x1b770e1b2e71b1b1,0x1df9e41b1b1e2b1b,0x41e708fe471b1b5b,0x8b7dc76b1df3e0b4,0xe8b2e0b2e8b6d1df,0x7fdcdc3e1df1e0b1,0xbfc9fdbdb001e0bf,0x4002df006bebf55e,0xb40db431fe12df0e,0x4044fb95ffb0fbf,0x431f5e431f0e63f0,0x4484af4cbf1e431f,0x1df88224b7e0dfdc,0x31d8fac12d6d217e,0x1df962dfbe1df65f,0xe1c0df22d5f77be,0x732203322bc85fbc,0xffbfbc1de1df1247,0xe4221c0df50fce1d,0xdde1df440ece0df4,0x4bd0e0c3e4fbf442,0x12c0be8f544dbf1e,0xdf1e4515e8f5ac3,0x4ac0df1e4bd40eac,0xdf1e4bd0e0c2e474,0x70df1e4bd94e41d1,0x4466f74fbd770df7,0xc0df0b441efd4f8f,0x200b0be1fbd1e0ba,0x241ad1414225ad0e,0xd770df770dfbd992,0x4422adadbc1dfada,0x2200442d1df1e4bd,0x97f0111e200225e0,0xdf492411ad124132,0xa0df2e4d52df4942,0x2df5eaa0dfe52dfa,0x6fababc42df6bab4,0xbf52df5f1df13f00,0xa75f1df0bd9f4aba,0xababc42df6bf6f0a,0x7f1dfc6f06b591df,0xe20493e21e307b3,0xf0e0a9f3e20e0200,0xe0d22df622df000c,0x76f1e0a9f0e0a9f1,0x47bf84fa8f1cf0e4,0x4]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w90,w114,w137,w152,w207,w229,w241],[w90,w114,w152,w193,w207,w229],[0x55ffffff00aaaaaa,w114,w137,w152,w207,w229],[w91,w106,w137,w152,w207,w229,w257],[w91,w106,w152,w193,w207,w229,w257],[w91,w126,w137,w152,w207,w229,w252],[w91,w126,w152,w193,w207,w229,w252],[w91,w126,w152,w193,w207,w229,w257],[w91,w137,w152,w207,w229,w257],[w91,w152,w193,w207,w229,w257],[0x5700ff005700ff00,w126,w137,w152,w207,w229,w244],[0x5700ff005700ff00,w126,w152,w193,w207,w229,w244],[w93,w106,w137,w152,w207,w229,w257],[w93,w106,w152,w193,w207,w229,w257],[w93,w126,w137,w152,w207,w229,w252],[w93,w126,w137,w152,w207,w229,w257],[w93,w126,w152,w193,w207,w229,w252],[w93,w126,w152,w193,w207,w229,w257],[0x5f0055005f005500,w126,w137,w152,w207,w229,w257],[w94,0x5f555f5500000000,w126,w137,w152,w207,w229],[w94,w126,w137,w152,w207,w229,w251],[w94,w126,w137,w152,w207,w229,w257],[0x5f554c445f554c44,w126,w137,w152,w207,w229,w244],[w97,w114,w137,w152,w199,w229,w244],[w97,w126,w137,w152,w207,w229,w261],[w101,w114,w137,w152,w199,w229,w244],[w101,w126,w137,w152,w199,w229,w251],[w101,w126,w137,w152,w199,w229,w257],[w101,w126,w137,w152,w199,w229,w261],[w101,w126,w137,w152,w199,w239,w244],[w101,w126,w137,w152,w205,w229,w244],[w101,w126,w137,w199,w222,w229,w244],[w101,w126,w137,w207,w222,w229,w244],[0xa0aaa2aaa0aaa2aa,w126,w137,w152,w205,w229,w244],[w102,w114,w137,w152,w199,w229,w244],[w102,w126,w137,w152,0xf0ffffff00000000,w207,w229],[w102,w126,w137,w152,w207,w229,w250],[w102,w126,w137,w152,w207,w229,w261],[w102,w126,w137,w207,w222,w229,w244],[0xa0aaafaaa0aaafaa,w126,w137,w152,w207,w229,w244],[0xa0aaffaaa0aaffaa,w126,w137,w152,w207,w229,w244],[0xa5aaa5aaa5aaa5aa,w137,w152,w207,w229,w244],[w103,w126,w137,w152,w199,w229,w244],[w103,w126,w152,w193,w199,w229,w244],[w103,w137,w152,w184,w207,w229,w257],[w103,w137,w152,w207,w229,w257],[w103,w152,w184,w193,w207,w229,w257],[w103,w152,w193,w207,w229,w257],[0xa800a8a8a800a8a8,w126,w152,w186,w207,w229,w244],[w104,w107,w126,w152,w207,w229,w244],[w104,w126,w137,w152,w207,w229,w244],[w104,w126,w152,w193,w207,w229,w244],[0xa800fcfca800fcfc,w126,w152,w207,w229,w244],[0xa800ff00a800ff00,w126,w137,w152,w207,w229,w244],[0xa800ff00a800ff00,w126,w152,w193,w207,w229,w244],[w106,w126,w137,w207,w222,w229,w244],[w106,w126,w152,w186,w207,w229,w244],[w106,w126,w193,w207,w222,w229,w244],[w106,w137,w152,w199,w207,w229,w257],[w106,w137,w152,w207,w228,w229,w257],[w106,w137,w152,w207,w229,w245],[w106,w137,w152,w207,w229,w255],[w106,w137,w179,w207,w229,w244],[w106,w152,w192,w207,w229,w257],[w106,w152,w193,w199,w207,w229,w257],[w106,w152,w193,w207,w228,w229,w257],[w106,w152,w193,w207,w229,w245],[w106,w152,w193,w207,w229,w255],[w106,w155,w193,w207,w229,w244],[w106,w179,w193,w207,w229,w244],[w107,w126,w152,w184,w207,w229,w244],[w108,w132,w137,w152,w207,w229,w244],[w109,w126,w137,w152,w207,w229,w244],[w109,w126,w152,w193,w207,w229,w244],[w110,w126,w152,w184,w207,w229,w244],[w110,w137,w152,w207,w229,w257],[w110,w152,w193,w207,w229,w257],[0xa8ffa8a8a8ffa8a8,w126,w137,w152,w207,w229,w244],[0xa8ffa8a8a8ffa8a8,w126,w152,w193,w207,w229,w244],[w111,w114,w137,w152,w199,w229,w257],[w111,w126,w137,w152,w207,0xff555555ff000000,w229],[w111,w126,w137,w152,w215,w229,w244],[w111,w137,w152,w202,w207,w229,w257],[w113,w126,w128,w137,w152,w229,w244],[w113,w126,w137,w152,w205,w229,w253],[w113,w126,w137,w152,w205,w229,w257],[w113,w126,w137,w152,w205,w229,w258],[w113,w126,w137,w152,w224,w229,w244],[w113,w137,w152,w182,w205,w229,w244],[w113,w137,w152,w205,w207,w229,w257],[w113,w137,w152,w205,w229,w257],[w113,w137,w152,w207,w229,w256],[w113,w137,w152,w207,w229,w257],[w114,w121,w137,w152,w199,w229,w257],[w114,w126,w137,0xddff0000ddff0000,w152,w199,w244],[w114,w126,w137,w152,w157,w199,w244],[w114,w126,w137,w152,w157,w229,w254],[w114,w126,w137,w152,w157,w229,w257],[w114,w126,w137,w152,w158,w229,w244],[w114,w126,w137,w152,w173,w199,w244],[w114,w126,w137,w152,w199,w239,w258],[w114,w126,w137,w152,w199,w239,w261],[w114,w126,w137,w152,w199,w241,w254],[w114,w126,w137,w152,w199,w241,w257],[w114,w126,w137,w152,w199,w241,w261],[w114,w126,w137,w152,w205,w229,w258],[w114,w126,w137,w152,w206,w229,w254],[w114,w126,w137,w152,w206,w229,w257],[w114,w126,w137,w152,w206,w229,w262],[w114,w126,w137,w152,w219,w229,w261],[w114,w126,w137,w152,w221,w239,w244],[w114,w126,w137,w152,0xfff0ccc0fff0ccc0,w229,w244],[w114,w126,w137,w152,w222,w229,w254],[w114,w126,w137,w152,w222,w229,w257],[w114,w126,w137,w152,w222,w229,w261],[w114,w126,w137,w152,w222,w229,w263],[w114,w126,w137,w152,w224,w229,w244],[w114,w126,w137,w193,w222,w229,w244],[w114,w126,w152,w157,w194,w229,w244],[w114,w126,w152,w159,w195,w229,w244],[w114,w126,w152,w193,w199,w229,w254],[w114,w126,w152,w193,w199,w229,w257],[w114,w126,w152,w193,w199,w229,w261],[w114,w126,w152,w193,w200,w229,w244],[w114,w126,w193,w199,w222,w229,w244],[w114,w126,w193,w207,w222,w229,w244],[w114,w126,w193,w222,w229,w244],[w114,w137,w140,w152,w207,w229,w249],[w114,w137,w152,w156,w199,w229,w244],[w114,w137,w152,w157,w229,w257],[w114,w137,w152,w164,w229,w249],[w114,w137,w152,w164,w229,w257],[w114,w137,w152,w168,w207,w229,w249],[w114,w137,w152,w168,w207,w229,w257],[w114,w137,w152,0xf5f5c4c4f5f5c4c4,w207,w229,w244],[w114,w137,w152,w173,w207,w229,w257],[w114,w137,w152,w174,w207,w229],[w114,w137,w152,w175,w207,w229],[w114,w137,w152,w182,w199,w239,w244],[w114,w137,w152,w182,w205,w229,w244],[w114,w137,w152,w190,w207,w229,w257],[w114,w137,w152,w193,w199,w229,w257],[w114,w137,w152,w199,w210,w229,w244],[w114,w137,w152,w199,w216,w239,w244],[w114,w137,w152,w199,w216,w241,w244],[w114,w137,w152,w199,w219,w229,w257],[w114,w137,w152,w199,w222,w229,w257],[w114,w137,w152,w199,w239,w257],[w114,w137,w152,w199,w241,w257],[w114,w137,w152,w202,w229,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 338) (nx := stop_x_5) (decHints stop_P 709 [0xbf1df84f022032df,0xe4244222cf20e40,0xdf02200476f21e42,0x2bd083f3e21e0ef1,0xc0df441e246d240e,0xcc0df1e4bdcc0dfc,0xcc0df4499228b0e4,0x1e6d23f0ebdcc0df,0x428b026d3f8b949,0xdf50f50da0df5012,0xe0df4002df400002,0xdf2bdb0df2be5f5a,0xbe5f9fbda0df83f1,0x2df05b26f93f509f,0x2f1df2bfab5560,0xe2b93f4f1df26fab,0x1fd09f50fd2ffd11,0xbd0fd50f86fa3ffd,0xe21e42d224241e2,0x6d26d242bd2e4d2f,0x3f6d6d72f2d1e242,0x441e316d80b0e6da,0xb33cfe3f09f11e3,0xf53fabacac86f6d8,0xaf423cf3d49d2f4c,0x1e2d02dfad0df497,0x4e21e9b4b0e26d6d,0xf32f113e230e9b33,0x44960df960df3332,0xdf6d6d448c8c6d6d,0xb0e3c0dfad0dfad0,0x1b8b8b1b1b6d1df8,0xa3f6de02df6d6d1b,0xdf8b3dd41df924cf,0xdf15f92212df661,0x4b224b0e20e4b29d,0xf2e30e232bcbc45f,0xf4b1e20e4b230f30,0x2f113e2124bb9f14,0x8b8b6d6d2e1332f3,0xd44bc0dfbc0df1e4,0xe6d244bc0df1e4b,0x6d6dbc0dfbc0df44,0xe140e18b8bf1fbd,0xcdcd0a9f083f006d,0xdf1cd0ae0df092f0,0xf8cfb445cf0c9512,0xd0712df812df712d,0x3f63f2d10f10f44b,0x712df3bf812df2d6,0xd2ad2440c0c7d1df,0xad0c0c0e20ead22a,0xc0e20e4224242ad,0xb04eb0e01d00440c,0x2b100cf0df2b50f2,0x73f0fb40fb50fbaf,0xe416b34f1d6b4,0x4fdbdb0e01d06b6b,0xf6b0daf44040c6b2,0xf2d0df6b8c1df19,0xf08d1df6cf0058fa,0xebfb12df6bd1f0ea,0xcf6b02fdbb91df6b,0xb132df09f8cfebf7,0xb19f0b440b80bbc2,0xb9b46cf443e0df40,0x6190fb12df0b47f9,0x94f44f96f10b807f,0xacabac2c0dfb12df,0xdf19fce1df86f1e,0x2c0df6cf04f29f2c,0x7cf2c0df2c0df39f,0xf50e22df17f2c0df,0xe5bbe2b4bf00f12d,0x73e07748f6e73e00,0x779b78f77e91df6e,0xbaf0742d517742d,0xcaf391df03e2023e,0x2000e22cf24024e0,0xcf291df02032df,0xf31f31f40d2f2440,0x5790f431f31f132d,0x94f0e431f00c6b40,0x6bed1dfb8f64fa0f,0xc0c4422f0e6bb7f,0xc440e31f4431f2e4,0xf0e4bd1df46c1df0,0x4f0044722df40ca7,0x6b0e63fa0fa0f6b8,0x6b2b2ba0fa0f0c5b,0x223e06b6b861df,0x1e03e2]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w114,w137,w152,w205,w229,w257],[w114,w137,w152,w206,0xffaafaaaffaafaaa,w229,w244],[w114,w137,w152,w206,w229,w257],[w114,w137,w152,w207,w210,w229,w244],[w114,w137,w152,w207,w229,w232,w249],[w114,w137,w152,w207,w229,w234],[w114,w137,w152,w207,w229,w238],[w114,w137,w152,w210,w229,w244],[w114,w137,w152,w216,w219,w229,w244],[w114,w137,w152,w216,w222,w229,w244],[w114,w137,w152,w222,w227,w229,w244],[w114,w137,w152,w222,w229,w257],[w114,w138,w152,w207,w229,w257],[w114,w152,w190,w193,w207,w229,w257],[w114,w152,w193,w199,w216,w229,w244],[w114,w152,w193,w199,w229,w257],[w117,w126,w152,w193,w199,w229,w244],[w118,w126,w137,w152,w207,w229,w261],[w118,w137,w152,w199,w207,w229,w257],[w118,w137,w152,w207,w216,w229,w244],[0xaaa0a8a0aaa0a8a0,w126,w137,w152,w205,w229,w244],[w120,w126,w137,w152,w199,w239,w244],[w120,w126,w137,w152,w205,w229,w244],[w121,w126,w137,w167,w207,w241,w244],[w121,w137,w152,w164,w207,w229,w249],[w121,w137,w152,w164,w207,w229,w257],[w122,w137,w152,w164,w207,w229,w244],[w122,w137,w152,w166,w207,w229,w244],[w123,0xafaa8f88afaa8f88,w137,w152,w207,w229,w244],[w123,w137,w152,w164,w207,w229,w244],[w123,w137,w152,0xf500f700f500f700,w207,w229,w244],[w123,w137,w152,w166,w207,w229,w244],[w123,w137,w152,0xf5f0f7f0f5f0f7f0,w207,w229,w244],[w123,w137,w152,w168,w207,w244],[w123,w137,w152,w207,w213,w244],[w123,w137,w152,w207,w229,0xffffffff00aa0088],[w123,w137,w152,w207,w229,w245],[w123,w137,w152,w207,w229,0xffffffff0a0a0808],[w123,w137,w152,w207,w229,w249],[w123,w137,w152,w207,w229,w253],[w123,w137,w152,w207,w229,w254],[w123,w137,w152,w207,w229,0xfffffffffafaf8f8],[w123,w137,w152,w207,w229,w260],[w123,w137,0xf0faf0f8f0faf0f8,w207,w229,w244],[w126,0xaafe00fcaafe00fc,w152,w193,w207,w229,w244],[w126,w127,w137,w150,w152,w207,w244],[w126,w127,w137,w152,w154,w207,w244],[w126,w128,w137,w152,w199,w207,w244],[w126,w130,w152,w193,w199,w229,w244],[w126,0xafaaa0aaafaaa0aa,w137,w152,w207,w229,w244],[w126,w136,0xf0f00000a0a00000,w152,w207,w228,w229],[w126,w136,w151,w152,w207,w229],[w126,w136,w152,w207,w228,w229,w240],[w126,w136,w152,w207,w229,w240],[w126,w137,0xcceeeeeecceeeeee,w152,w207,w229,w246],[w126,w137,0xccffffff88aaaaaa,w152,w199,w207,w229],[w126,w137,0xce00ce00ce00ce00,w152,w207,w229,w249],[w126,w137,0xcecccecccecccecc,w152,w207,w229,w247],[w126,w137,0xdd00ff00dd00ff00,w152,w207,w229,w255],[w126,w137,0xeceeeceeeceeecee,w152,w207,w229,w251],[w126,w137,w145,w152,w207,w229,w255],[w126,w137,w151,w152,w207,w239,w257],[w126,w137,0xf0f0c0c0f5f5c4c4,w152,w207,w229],[w126,w137,w152,w155,w199,w239,w244],[w126,w137,w152,w155,w205,w229,w244],[w126,w137,w152,0xf0faf2faf0faf2fa,w205,w229,w244],[w126,w137,w152,w156,w207,w229,w261],[w126,w137,w152,0xf0ff0f00f0ff0f00,w207,w244],[w126,w137,w152,w158,w199,w244],[w126,w137,w152,w160,w199,w207,w229],[w126,w137,w152,w160,w207,w229],[w126,w137,w152,w161,w199,w207,w229],[w126,w137,w152,w161,w207,w229],[w126,w137,w152,0xf500c400f500c400,w205,w229,w244],[w126,w137,w152,w164,w205,w229,w244],[w126,w137,w152,0xf500f700f500f700,w207,w229,w244],[w126,w137,w152,w165,w170,w207,w229],[w126,w137,w152,w165,0xf5f5ffff00000000,w207,w229],[w126,w137,w152,w165,w207,w229,w248],[w126,w137,w152,w165,w207,w229,w249],[w126,w137,w152,w165,w207,w229,w255],[w126,w137,w152,w165,w207,w229,w257],[w126,w137,w152,0xf500ff0af500ff0a,w207,w229,w244],[w126,w137,w152,0xf500ffaaf500ffaa,w207,w229,w244],[w126,w137,w152,0xf50af50af50af50a,w229,w244],[w126,w137,w152,0xf5f0f4f0f5f0f4f0,w205,w229,w244],[w126,w137,w152,w166,w196,w229,w244],[w126,w137,w152,w166,w205,w229,w244],[w126,w137,w152,0xf5f0f7f0f5f0f7f0,w207,w229,w244],[w126,w137,w152,w167,w207,w229,w255],[w126,w137,w152,w167,w207,w229,w257],[w126,w137,w152,w168,w207,w239,w249],[w126,w137,w152,w168,w207,w239,w257],[w126,w137,w152,0xf5f50a0af5f50a0a,w207,w244],[w126,w137,w152,w170,w173,w207,w229],[w126,w137,w152,0xf5f5f5f5f5000000,w199,w207,w229],[w126,w137,w152,w172,w199,w207,w229],[w126,w137,w152,w173,0xf5fff5ff00000000,w207,w229],[w126,w137,w152,w173,w207,w229,w247],[w126,w137,w152,w173,w207,w229,w249],[w126,w137,w152,w173,w207,w229,w254],[w126,w137,w152,w173,w207,w229,w257],[w126,w137,w152,0xf5ff000af5ff000a,w207,w229,w244],[w126,w137,w152,0xf5ff00aaf5ff00aa,w207,w229,w244],[w126,w137,w152,0xf5ff0500f5ff0500,w207,w229,w244],[w126,w137,w152,0xf5ff5500f5ff5500,w207,w229,w244],[w126,w137,w152,0xf5ffc4ccf5ffc4cc,w207,w229,w244],[w126,w137,w152,0xfa00c800fa00c800,w205,w229,w244],[w126,w137,w152,w176,w199,w239,w244],[w126,w137,w152,w176,w205,w229,w244],[w126,w137,w152,0xfaf0f8f0faf0f8f0,w205,w229,w244],[w126,w137,w152,w178,w199,w239,w244],[w126,w137,w152,w178,w205,w229,w244],[w126,w137,w152,0xfaff0a00faff0a00,w207,w229,w244],[w126,w137,w152,0xfafff8fcfafff8fc,w207,w229,w244],[w126,w137,w152,w183,w207,w229,w257],[w126,w137,w152,w184,w199,w229,w257],[w126,w137,w152,w184,w229,w261],[w126,w137,w152,0xfc545454fc545454,w207,w229,w244],[w126,w137,w152,w187,w199,w229,w244],[w126,w137,w152,w189,w207,w229,w257],[w126,w137,w152,w190,w207,w229,w245],[w126,w137,w152,w190,w207,w229,w254],[w126,w137,w152,w191,w207,w228,w229],[w126,w137,w152,0xfcfffcfff8faf8fa,w207,w229],[w126,w137,w152,w196,w207,w229,w249],[w126,w137,w152,w196,w229,w249],[w126,w137,w152,w199,w207,w212,w229],[w126,w137,w152,w199,w207,0xff555555aa000000,w229],[w126,w137,w152,w199,w207,0xff555555ff505050,w229],[w126,w137,w152,w199,w207,w238],[w126,w137,w152,w199,0xfffaf0fafffaf0fa,w229,w244],[w126,w137,w152,w201,w207,w229,w249],[w126,w137,w152,w201,w229,w249],[w126,w137,w152,w204,w205,w229,w257],[w126,w137,w152,w204,w207,w229,w238],[w126,w137,w152,w205,w224,w229,w257],[w126,w137,w152,w205,w229,w245],[w126,w137,w152,w205,w229,0xffffffff00aa22aa],[w126,w137,w152,w205,w229,w249],[w126,w137,w152,w205,w229,w253],[w126,w137,w152,w205,w229,w254],[w126,w137,w152,w205,w229,w260],[w126,w137,w152,0xff00f500ff00f500,w207,w229,w249],[w126,w137,w152,w207,w210,w239,w244],[w126,w137,w152,w207,0xff0af500ff0af500,w229,w244],[w126,w137,w152,w207,w212,w229],[w126,w137,w152,w207,0xff555555ff505050,w229],[w126,w137,w152,w207,0xffa8a8a8ffa8a8a8,w229,w244],[w126,w137,w152,w207,w223,w229,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 338) (nx := stop_x_5) (decHints stop_P 642 [0x8cf0e42d0e400c0c,0xb0db1e4cd1df436f,0xa0fa0f6bbf1df006,0xdf1e6b01ea0f0e6b,0x20e068f256b6bf41,0x49e1df42200e200e,0xc1e4f4f00c0c2e2,0xd63f63f1e42d400c,0x456f922df0b1df42,0x7b3f40c0c722df0c,0xe1dffaf0e790f707,0x46f96f4dd7555e77,0xb0db46f29f0db6b0,0xdf6b1cf0028fa0f6,0xba0fa0f39fa0f132,0xf54fa0f64f5b6b6,0x5f3e6bfd1df6b0ea,0xe20e4221e46b6b5,0xb796fde1df440c0c,0x76f1e4fbfa3f0b69,0xa0f39f94fa0f440b,0xb5af5e0b31f31f3e,0xf5f0bf9f0bbc10b0,0xdd27f40cadad0f5f,0x731e408a32df9fb4,0xd6e20e311e21a6f7,0xdad3e2adad3e2ada,0xe2adad220e9b0e2a,0x42e20e9b2e20e9b0,0x29b9b0e8c2ad220e,0xdad242442242429b,0x63c14149f49f2e2a,0x589f9bd8f6962df,0xb009cf5b5b4352df,0xe00edc1e71b1b2b2,0xf9cf562df7dcdc70,0xb6b9c9c6b6b8bf6b,0x662df952dfc2f006,0xbc2fc2f6b6b1ec2f,0xd49e12df3e6b6bf5,0x4b5e2b00c8f42003,0x2df9fb4b9fb4b4b8,0xeab2bab006f1dff1,0xf5e30e2b10eab2b2,0xb1e0b41df642df98,0xb5b7a1df152df5b5,0xc41df842df122df6,0x52df5b5b1e0742df,0x9b0df82f6b8a1df2,0xe2020cbcb819b0df,0xdf62208f5f81a6f4,0xf693e2042df42f32,0x42dff52df007a42d,0x2df69ababb42df7c,0x2e14942d61b9bb5,0xfb441089fb142df5,0xfc81df4421144089,0x2efd43dd42df3dd2,0xbe42df4b11e30b33,0xe8c9f42df9022420,0xe1b0e2b41b1b441,0x21efd2fd2021b1b4,0x6b522df20efd1b1b,0x44722df1e4abab00,0x440ecb3d3d443daa,0xbbf342df1b1df43d,0x2762df4242df44aa,0x4eab7412df07768f,0xc0c77151df4e71b,0xf242df94f8f0c0c4,0x444b4b4a32df812d,0xfb4b444b4b8fb84b,0xb0ef5f612df10ffb,0xbfb2d441b0efb1b1,0xc1df442d447c1dff,0xb441b1b0e4712dfa,0xc0df5c0dffaf2041,0xe701e2bb22df2b75,0x2df779c0df9c0df0,0xbab1e07e78e1df44,0x20516eab2e4a]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w126,w137,w152,w207,w224,w229,w257],[w126,w137,w152,w207,0xfff50a00fff50a00,w229,w244],[w126,w137,w152,w207,w229,w231,w247],[w126,w137,w152,w207,w229,0xffffa0aaffffa0aa,w251],[w126,w137,w152,w207,w229,w237],[w126,w137,w152,w207,w229,0xffffccccaa008800],[w126,w137,w152,w207,w229,w238,w242],[w126,w137,w152,w207,w229,0xffffccccfafac8c8],[w126,w137,w152,w207,w229,w242],[w126,w137,w152,w207,w229,w242,w257],[w126,w137,w155,w193,w199,w229,w244],[w126,w137,w155,w199,w222,w229,w244],[w126,w137,w155,w199,w241,w244],[w126,w137,w156,w199,w207,w241,w244],[w126,w137,w156,w207,w222,w229,w244],[w126,w137,w164,w179,w207,w229,w244],[w126,w137,w164,w207,w222,w229,w244],[w126,w137,w165,w179,w207,w229,w244],[w126,w137,w166,w199,w207,w241,w244],[w126,w137,w166,w206,w207,w229,w244],[w126,w137,w166,w207,w222,w229,w244],[w126,w137,w167,w179,w207,w229,w244],[w126,w137,w179,w184,w207,w229,w244],[w126,w137,w179,w193,w207,w229,w257],[w126,w137,w184,w207,w222,w229,w244],[w126,w137,w184,w222,w229,w244],[w126,w137,w193,w207,w222,w229,w257],[w126,w137,w193,w207,w229,w240,w257],[w126,w138,w152,w207,w229,w254],[w126,w152,0xfaffaaaafaffaaaa,w194,w207,w229,w244],[w126,w152,w183,w193,w207,w229,w257],[w126,w152,w184,w193,w199,w229,w257],[w126,w152,w184,w193,w229,w261],[w126,w152,0xfc545454fc545454,w193,w207,w229,w244],[w126,w152,w187,w193,w199,w229,w244],[w126,w152,w189,w191,w207,w229,w257],[w126,w152,w189,w193,w207,w229,w257],[w126,w152,0xfcfc0000f8f80000,w192,w207,w229,w257],[w126,w152,w190,w191,w207,w229,w257],[w126,w152,w190,w193,w207,w229,w245],[w126,w152,w190,w193,w207,w229,w254],[w126,w152,w191,w193,w207,w228,w229],[w126,w152,w191,w207,w228,w229],[w126,w152,w191,w207,w229,0xfffffcfcffffa8a8,w257],[w126,w152,w192,w207,w228,w229],[w126,w152,w193,w199,w215,w229,w244],[w126,w152,w193,w200,w207,w229,w257],[w126,w152,w193,w202,w207,w229,w257],[w126,w152,w193,w207,0xff545454ff545454,w229,w244],[w126,w152,w193,w207,0xffa8a8a8ffa8a8a8,w229,w244],[w126,w152,w193,w207,w229,w230,w257],[w126,w152,w193,w207,w229,w240,w257],[w126,w152,w197,w207,w229,w249],[w126,w155,w190,w193,w207,w229,w244],[w126,w155,w193,w199,w229,w244],[w126,w155,w193,w207,w229,0xfffff0fafffff0fa,w244],[w126,w177,w193,w207,w229,w244],[w126,w179,w184,w193,w207,w229,w244],[w126,w179,w193,w207,w217,w229,w244],[w126,w179,w193,w207,0xfffafff0fffafff0,w229,w244],[w126,w179,w193,w207,w229,w255],[w126,w179,w193,w207,w229,w257],[w126,w179,w193,w207,w229,w259],[w126,w180,w193,w207,w229,w244],[w126,w184,w193,w207,w222,w229,w244],[w126,w184,w193,w222,w229,w244],[w126,w193,w199,w207,w222,w229,w257],[w126,w193,w207,w208,0xfff3f0f0fff3f0f0,w244],[w126,w193,w207,w216,w222,w229,w244],[w126,w193,w207,w222,w227,w229,w244],[w126,w193,w207,w222,w229,w257],[w126,w193,w207,w222,w229,w261],[w126,w193,w207,w222,w229,w263],[w126,w193,w207,0xfffaf0f0fffaf0f0,w229,w244],[w126,w193,w207,w228,w229,w240,w257],[w126,w193,w207,w229,w240,w257],[w128,w137,w152,w207,w229,w257],[w130,w152,w193,w207,w229,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 338) (nx := stop_x_5) (decHints stop_P 418 [0xb9b9b090f19028cf,0xb1b0efb1b1b00fbf,0xf42d1e4fbfb0e1b9,0xc2f0e8c0c1df542d,0xe8c1e4abf1b1b41b,0xc2f440e1b41b0e43,0xb74f922df0bf1b1b,0xf0e1bc2f0e8c01b1,0xabf1b2b1df1b1bc2,0xb1bc2f0021b342df,0x4b4b81b1b0e1df1,0x9b0df9b0df6b6b4b,0xf6b2b2b101df6b4b,0x10117fe22df3101d,0x2dfe7f09fac14421,0xe3acc70dfc70dfd4,0x4d42df4132df3cf3,0x2df4c2fc2f4d02df,0x3fd81df42413e2f4,0x31efd0b3d9062dfa,0x4b162df8330b0b1e,0xe1df0ecb241b740b,0xdf8b9d0df1b41b43,0xb9d0df9d0df99262,0xf852dfcbcb1e40b0,0xb1dfd6f462df362d,0x2df99eb1df552df8,0xf491b3e0bd71df65,0x8b8b49652df4452d,0xb3e40b0b8be02df,0x62df562df952df0b,0xfb1df1ecb88f25f6,0xbc71dfcb1ba52df,0x1df42407f762df3e,0x424f02df60b12425,0x8f1b1b1e00f752df,0xfb9f77660e1b4e77,0x2dfcbcbbe0df0b85,0xb1e4bbe0df0b0d76,0xe30e280dacbe0df0,0xe32f232f20e30e22,0x230e232f32f22420,0xf211ab0e3aaf330e,0xf86fac112210e2e8,0xacacc70df062df8a,0xe6f3c5fac294f3e3,0x196f0e13ec70dfac,0xabacac129fabacac,0x39fac6cfbe1df4cf,0x4ac062dfababacac,0x12dfacac05f2eac4,0x7cf3e35f1dfacacb,0x2e37f1dfac12f3ac,0xdf3e31e32f332eab,0xac32f212df1b2362,0xfac262df44ababac,0xdf1bac1b2eac462d,0x4e1df3e4bd2e4512,0x2d0ede0df7e421e4,0xe4962df442d]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ (stop_d_6_3 ++ (stop_d_6_4 ++ (stop_d_6_5 ++ stop_d_6_6))))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 (LevelN_append stop_l_6_5 stop_l_6_6))))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 978 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w41,w80,w137,w152,w207,w229,w244],[w0,w126,w137,w152,w164,w207,w229,w244],[w0,w126,w137,w152,w168,w207,w244],[w0,w126,w137,w152,w207,w211,w229,w244],[w0,w126,w137,w152,w207,w229,w249],[w1,w11,w52,w126,w137,w152,w229,w244],[w1,w31,w126,w137,w152,w207,w229,w244],[w1,w34,w126,w137,w152,w207,w229,w244],[w1,w52,w114,w126,w137,w152,w229,w244],[w1,w52,w126,w137,w152,w207,w229,w257],[w1,w101,w126,w137,w152,w207,w229,w244],[w1,w126,w132,w137,w152,w207,w229,w244],[w1,w126,w137,w152,w157,w207,w244],[0xf0a00000f0a,w55,w126,w137,w152,w207,w229,w244],[w2,w63,w126,w137,w152,w207,w229],[w2,w63,w126,w137,w152,w207,w229,w257],[0xaa000000aa00,w114,w137,w152,w207,w229,w257],[0xaa000000aa00,w126,w137,w152,w207,w229,w254],[w3,w52,w126,w137,w152,w207,w229,w257],[w3,w57,w126,w137,w152,w207,w257],[w3,w63,w126,w137,w152,w207,w229],[w3,w114,w137,w152,w207,w229,w257],[w3,w126,w137,w152,w164,w207,w229,w244],[w3,w126,w137,w152,w168,w207,w244],[w3,w126,w137,w152,w207,w213,w244],[w3,w126,w152,w193,w207,w229,w257],[w5,w11,w126,w152,w193,w207,w229,w244],[w5,w80,w126,w152,w193,w207,w229,w244],[w5,w106,w126,w152,w207,w229,w244],[w5,w114,w126,w152,w193,w207,w229,w244],[w5,w126,w152,w184,w207,w229,w244],[w5,w126,w152,w193,w207,w218,w229,w244],[w5,w126,w152,w193,w207,w229,w257],[w6,w34,w126,w137,w152,w207,w229,w244],[w6,w41,w80,w137,w152,w207,w229,w244],[w6,w41,w114,w137,w152,w207,w229,w244],[w6,w41,w126,w137,w152,w207,w229,w249],[w6,w41,w126,w137,w152,w207,w229,w257],[w6,w52,w114,w126,w137,w152,w229,w244],[w6,w57,w80,w126,w137,w152,w207,w244],[w6,w57,w114,w126,w137,w152,w207,w244],[w6,w57,w126,w137,w152,w207,w257],[w6,w63,w126,w137,w152,w207,w229],[w6,w80,w126,w152,w193,w207,w229,w244],[w6,w101,w126,w137,w152,w207,w229,w244],[w6,w114,w126,w152,w193,w207,w229,w244],[w6,w126,w127,w137,w152,w207,w244],[w6,w126,w137,w152,w157,w207,w244],[w6,w126,w137,w152,w164,w207,w229,w244],[w6,w126,w137,w152,w166,w207,w229,w244],[w6,w126,w152,w193,w207,w229,w257],[w7,w57,w126,w137,w152,w207,w257],[w7,w63,w126,w137,w152,w207,w229],[w7,w126,w152,w193,w207,w229,w257],[w8,w41,w126,w137,w152,w199,w229,w244],[w8,w126,w137,w152,w164,w229,w244],[w8,w126,w137,w152,w168,w207,w229,w244],[w8,w126,w137,w152,w207,w229,w232,w244],[w9,w126,w137,w152,w199,w207,w229,w244],[w9,w126,w137,w152,w207,w222,w229,w244],[w9,w126,w137,w152,w207,w229,w244],[0xaaaaa000aaaaa,w126,w137,w152,w207,w221,w229,w244],[0xaaaaa000aaaaa,w126,w137,w152,w207,w229,w244],[0xf0000000f0000,w57,w114,w126,w137,w152,w229,w244],[0xaa000000aa0000,w83,w126,w137,w152,w229,w244],[0xaa008800aa0088,w123,w137,w152,w207,w229,w244],[w11,w14,w126,w137,w152,w199,w229,w244],[w11,w26,w52,w126,w137,w152,w229,w244],[w11,w41,w126,w137,w152,w199,w229,w244],[w11,w47,w126,w152,w199,w229,w244],[w11,w48,w52,w126,w137,w152,w229,w244],[w11,w48,w57,w126,w137,w152,w229,w244],[w11,w48,w126,w137,w152,w199,w229,w244],[w11,w48,w126,w137,w152,w229,w244],[w11,w52,w71,w126,w137,w152,w229,w244],[w11,w52,w126,w137,w152,w229,w239,w244],[w11,w57,w126,w137,w152,w199,w229,w244],[w11,w57,w126,w137,w152,w199,w244],[w11,w59,w126,w137,w152,w207,w229,w244],[w11,w67,w126,w137,w152,w199,w229,w244],[w11,w69,w126,w137,w152,w199,w229,w244],[w11,w71,w126,w137,w152,w199,w244],[w11,w76,w152,w193,w207,w229,w244],[w11,w83,w126,w137,w152,w229,w244],[w11,w106,w137,w152,w207,w229,w244],[w11,w106,w152,w193,w207,w229,w244],[w11,w111,w126,w137,w152,w199,w229,w244],[w11,w121,w126,w137,w152,w199,w229,w244],[w11,w123,w137,w152,w207,w229,w244],[w11,w126,w137,w152,w157,w229,w244],[w11,w126,w137,w152,w164,w229,w244],[w11,w126,w137,w152,w168,w207,w229,w244],[w11,w126,w137,w152,w190,w207,w229,w244],[w11,w126,w137,w152,w193,w199,w229,w244],[w11,w126,w137,w152,w199,w219,w229,w244],[w11,w126,w137,w152,w199,w222,w229,w244],[w11,w126,w137,w152,w199,w239,w244],[w11,w126,w137,w152,w199,w241,w244],[w11,w126,w137,w152,w202,w229,w244],[w11,w126,w137,w152,w205,w229,w244],[w11,w126,w137,w152,w206,w229,w244],[w11,w126,w137,w152,w222,w229,w244],[w11,w126,w152,w190,w193,w207,w229,w244],[w11,w126,w152,w193,w199,w229,w244],[w12,w126,w137,w152,w206,w207,w229,w244],[w12,w126,w137,w152,w207,w229,w244],[w13,w126,w137,w152,w205,w229,w244],[w13,w126,w137,w152,w207,w229,w244],[w14,w47,w126,w152,w199,w207,w229,w244],[w14,w47,w126,w152,w207,w229,w244],[w14,w48,w126,w137,w152,w207,w229,w244],[w14,w52,w126,w137,w152,w199,w229,w244],[w14,w52,w126,w137,w152,w207,w229,w244],[w14,w52,w126,w137,w152,w229,w244],[w14,w57,w126,w137,w152,w199,w207,w244],[w14,w57,w126,w137,w152,w207,w229,w244],[w14,w57,w126,w137,w152,w207,w244],[w14,w69,w126,w137,w152,w207,w229,w244],[w14,w70,w126,w137,w152,w207,w229,w244],[w14,w71,w126,w137,w152,w199,w207,w244],[w14,0x5500000055000000,w137,w152,w207,w229,w244],[w14,w80,w137,w152,w199,w207,w229,w244],[w14,w80,w137,w152,w207,w229,w244],[w14,w84,w137,w152,w207,w229,w244],[w14,w111,w137,w152,w207,w229,w244],[w14,w114,w126,w137,w152,w199,w229,w244],[w14,w114,w137,w152,w199,w207,w229,w244],[w14,w114,w137,w152,w199,w229,w244],[w14,w114,w137,w152,w207,w229,w244],[w14,w121,w137,w152,w207,w229,w244],[w14,w126,w137,0xcceeeeeecceeeeee,w152,w207,w229,w244],[w14,w126,w137,w152,w193,w207,w229,w244],[w14,w126,w137,w152,w199,w207,w229,w246],[w14,w126,w137,w152,w199,w207,w229,w257],[w14,w126,w137,w152,w199,w207,w229,w258],[w14,w126,w137,w152,w199,w207,w229,w261],[w14,w126,w137,w152,w199,w207,w239,w244],[w14,w126,w137,w152,w199,w207,w241,w244],[w14,w126,w137,w152,w199,w225,w229,w244],[w14,w126,w137,w152,w202,w207,w229,w244],[w14,w126,w137,w152,w207,w213,w229,w244],[w14,w126,w137,w152,w207,w219,w229,w244],[w14,w126,w137,w152,w207,w222,w229,w244],[w14,w126,w137,w152,w207,w229,w246],[w14,w126,w137,w152,w207,w229,w257],[w14,w126,w137,w152,w207,w229,w258],[w14,w126,w137,w152,w207,w229,w261],[w14,w126,w137,w152,w207,w241,w244],[w14,w126,w137,w152,w225,w229,w244],[w14,w126,w152,w193,w199,w207,w229,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 978) (nx := stop_x_6) (decHints stop_P 2133 [0x54df9c04c4c522df,0x64df70e10e3107b8,0x205794df0e713e23,0x1b2594df003e1b2e,0x9c3eab9c2a4f9c1b,0x15c15b5b661df20e,0xc3fa6fa6f7e1df00,0xca6bf4f12c203001,0x1fb3f1a82df20302,0xdf81f2b2bed5b5b8,0xb3f734dfa6b0d793,0xab2b31944df2b1e1,0xf1b715b30e2b10e,0x1b303df3e1b20020,0xb1bdc1eab003df00,0x1f9c9c1b71b1b1e6,0xb5b1b23f1b1b25fe,0xb1bdc71b1bcb00f5,0x2e21e4214df41e26,0xb04df0200504df0,0xc2e20e0220e00e20,0xe48b4df41e2000c0,0xc5e220f020e02e21,0xf2bb72df2b2b20c0,0x21b1b225a0df492d,0xdf090df2ec2df1e,0xe4c220e4c2aa0009,0x4f5d2df20ecc0e20,0xe1b203df3e1b0e2a,0xdc1e0cf2df002cc0,0x2e1b0e23b21e01b,0x20e03e20e40e22e,0xe00e20e0200504df,0x1000c0c2e20e0220,0xe10e3107b71954df,0xe0221e32e715e270,0xc4df441e1b03fe21,0xb2760df760df244b,0xb2e1b1eab0e28b21,0x11e6f4af831318b8,0xf3313114f905f55f,0x6110e8b115f13fa2,0x1c6f02f110e93e16,0x4ff3f11904f1d1f1,0x32e19935f912f111,0xe4f102fbe3df0b31,0x188110e0b0e1b2f9,0x5f15f22ff1f02f0e,0x3131990e14b9e197,0xb22442382f22ff3f,0x440e1bac4df443e1,0x2f9935f912fec4df,0xe1b75f3e1b9913fb,0x2c203111f11b33f2,0x3f505c7cf70543f1,0x205012c302a42df5,0x2ab202772023b277,0x5c501a82df20302c,0xc2215b92f1cb2df1,0xe20e1b5b5ba5b012,0xb1e5b02e1b0e5ba0,0x2df771b1b0e5b1ea,0xc000e56e1b20024d,0x1b55001b24f001bd,0x1233df6315c1505e,0x50d21893df10b62f,0xbbc12c28b38b8b10,0xc434df1e00b0bab0,0xf37f110053f003c3,0xb0e107b3c62f1192,0x5e2b0e10eab2b312,0xf6f1315c1024df0,0x6f315c0ea6f124df,0x5e1b2244292fa6fa,0xeab0b0b1b1b4e0b,0x1e0b1b1b0b0b4e1b,0xe4ca5b5b0e20e1b,0xb5b5b00e1b5b5baa,0xb1b5b5b1b0e5b1ea,0x1b1e3b00f1b0ecc1,0xe5001e1b303df4e,0x1b71b1b1e01bdc00,0x2442551e1b005500,0xb1b0b1b2e0b5e1b2,0xe0b3e1b1e8b0b0b1,0x7342df2c2c40e1b3,0x54df722041f1e057,0x90fc64dfc9f75e2a,0xfd94df49f7784b7,0x4f3305017095f279,0xb0aa4df441df44f3,0x941dfe9f3347fab6,0x1000e26110e2d9f,0x273f20020e520011,0x7b33b41df0503e23,0x5025e02e26110e20,0x5c2df2c5e2332e05,0x63dfa43df05b112c,0xb620e17e22e34e0c,0x4b210e2134df221c,0x9b22824df320e10e,0xdad0e29929b924df,0xaaf83f11e1d4e2a,0xc0058202e1df7b05,0x51df0577342df2c2,0xe7d80d0d2c0e8db3,0x3e0d4466880b0e80,0xb06b6b282df83efb,0xf03df5b2ba5f0112,0x5beb0df5b67f052b,0xf005b5b2c5b662df,0xb0df1e5b2b2b6b67,0xf0331e0deb0df5be,0x1e150022b0af792d,0xc5b115b9da5f5b5b,0xdc2df5b0d0dcbcb2,0x5b009d9d4b4b5b5b,0xd751df0d0d1e0df,0xa2df1101e0df5b0e,0xaf29ed2df3cbcb17,0x4660ecb1af4b5000,0x4bfb4b0587ddb4b4,0xb7d88c13df0eeb0e,0xb84b44004bb0f1e4,0xb0df0ebc8fb8fb84,0xab0dfab0df823dfa,0x28b8b1e30f336611,0x87f1eab0df664b4b,0xe030e0b43df00ebc,0x23e4b115e23e0221,0x29bca3df9b23361e,0x1df4b0e26d6d3e,0xdc7f0e24b4b001df,0x24b3df0e211220e6,0xf30f234b4b22110e,0x6d20e4b2230f2b3d,0x14f4b0e24b4b226d,0xc3df10e6db5f8b8b,0xe17bb51df005001,0xe2110e2db1d00500,0x110e4b2e2cb62111,0xa24df9b22824df32,0xd4e2adad0e29929b,0x2b003e2b60f2b1e1,0xe00e5b8e2bcf0df,0x7777f79e270e241f,0x764b790f10d64df1,0xcbcb29f74df31107,0x80c7fd74df06a4df,0xecb0b4b4b3af4b4b,0x7a4df0efb4b02af0,0xdf67f0dd5f0984df,0x800e6b2d0df6b751,0x88544dfcb0e8ebeb,0x84b440e4b81e4b7d,0x8fb0e8fb1af1e4b8,0x4df0d6b0eeb6b4b8,0xe6b0e7d6b0d0d8a,0xd9d5b4b4b0d0d1d,0x2cb0e01d6b2b2b0d,0xbeb81e0be20e7d0e,0xe4b18644df8811e,0xb90e8f84df0e8311,0xaf4b84b444b04b4,0xb0d0d0eeb6b2e8fb,0xd1d6b006b6b0e7d6,0x6b2c6b1d1e6b04e0,0xdf6b00351df0d3e,0x7f0e0d97f0d3af2d,0xf1e6b00e0da5f0d6,0xdf311311d4df2d0d,0xd4df0d0b2c0b93c4,0xdf0beb4df0b0d0d2,0x687fb5f0b0b119c4,0xfd5f0d883e0df0b6,0xdf1e0b1e4b3e0d97,0x61df33a6b6b103e0,0x1e288110e21d7af4,0x20020e5200110100,0xebeb4b5e232361df,0x4b14b744df4b4b11,0xf094df0e10f3110e,0x1df4bdd4b4b90e10,0xa7f4bb0f5cf5cf86,0x3e20110e22e1db7f,0xe20020e525e1d00,0x38fb8161e1d5e24b,0x12901dfd61df27f3,0x9b2231131664e261,0x232dcf22b0f6620e,0x61df07bab5b5b75e,0xfd7f6af22ab59d1e,0x2051012b2b1701d,0x5e23300223e32b2b,0x471dffcf30a5b5b1,0x313110601df371df,0x9d2212e2119d3a5b,0x7b9fb65e2ecf29d,0xdf08fb8144051661,0xdf0e71df771df671,0x504e35e07b33b63,0xdf0f71df07b383f3,0x31e01e7b0073f433,0xf07becfe7fdcf8af,0x4e33e07b4e3081d,0x50018e32f7f2e20e,0xe07b83f381df1e0,0x4f0f3df1e07b0e35,0x83f0e5181df0e03,0xfa81df83f281df1e,0xf881df671df18f27,0xf481dffcf9afe61d,0x7b08f7b581df0083,0x55022001e21e083f,0x83f5e20e00e20e0,0xe32f7f4e2003e33e,0x1261129c34df6228,0xd0b0f0260bc74df1,0x1f7b181df7b2051,0x381df02684df0a0,0x481df33ab551001f,0x81df33a55a05af7b,0xeb0f11d1dc71df5,0xf0c81dfb0f18f8fb,0xf9af3a6b6b119a4d,0xb81df305011dd81d,0x50e020307b01007b,0xd029fb0118810e30,0x6b1200d0d1aa4df9,0xf6af38f33881dfab,0x34df0e207b20471d,0xe02e7b002e29b2c,0xe20e48e20e7b27b2,0x20e020020f024e02,0xe7b2e26115e20e02,0x3306e2337b28c729,0x1d344f844df38338,0xf7b7b0e01fbe7b1d,0x71df1e7b337b7b08,0xdffd0dfd61df28fd,0xf7b771dfc81dffd0,0xdf7b371dfd81dfd7,0xe23314e21d7b571,0xe04e29d4e232e7f,0xb161e202e23300e2,0x238fa81df33ab0b0,0xa01df28f]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w14,w126,w152,w193,w207,w229,w244],[0xeeeeee00eeeeee,w126,w137,w152,w207,w229,w244],[w16,w126,w137,w152,w199,w207,w229,w244],[w16,w126,w137,w152,w207,w229,w244],[w17,w80,w126,w152,w193,w229,w244],[w17,w121,w126,w152,w193,w207,w229,w244],[w17,w126,w152,w193,w199,w229,w244],[w18,w126,w137,w152,w207,w229,w244],[w18,w126,w152,w193,w207,w229,w244],[w19,w34,w41,w126,w137,w152,w229,w244],[w19,w34,w52,w126,w137,w152,w229,w244],[w19,w34,w126,w137,w152,w229,w244],[w19,w41,w114,w137,w152,w229,w244],[w19,w47,w114,w126,w152,w229,w244],[w19,w57,w114,w126,w137,w152,w229,w244],[w19,w83,w126,w137,w152,w229,w244],[w19,w101,w126,w137,w152,w229,w244],[w19,w106,w126,w137,w152,w207,w229,w244],[w19,w106,w126,w152,w193,w207,w229,w244],[w19,w114,w126,w137,w152,w193,w229,w244],[w19,w114,w126,w152,w193,w229,w244],[w19,w126,w137,w143,w152,w229,w244],[w19,w126,w137,w152,w184,w229,w244],[w19,w126,w152,w184,w193,w229,w244],[0xff000a00ff000a,w41,w126,w137,w152,w229,w244],[0xff00aa00ff00aa,w126,w152,w193,w229,w244],[0xff00cc00ff00cc,w41,w126,w137,w152,w229,w244],[0xfff0f000fff0f0,w126,w137,w152,w199,w207,w244],[w22,w126,w137,w152,w199,w207,w229],[w22,w126,w137,w152,w207,w229],[w23,w126,w137,w152,w199,w207,w229],[w24,w41,w80,w137,w152,w207,w229,w244],[w24,w126,w137,w152,w164,w207,w229,w244],[w24,w126,w137,w152,w207,w229,w249],[w25,w126,w137,w152,w207,w229,w244],[w25,w126,w152,w193,w207,w229,w244],[w26,w31,w126,w137,w152,w207,w229,w244],[w26,w34,w126,w137,w152,w207,w229,w244],[w26,w52,w114,w126,w137,w152,w229,w244],[w26,w52,w126,w137,w152,w207,w229,w257],[w26,w101,w126,w137,w152,w207,w229,w244],[w26,w126,w132,w137,w152,w207,w229,w244],[0x302030203020302,w55,w126,w137,w152,w207,w229,w244],[w29,w63,w126,w137,w152,w207,w229],[w29,w63,w126,w137,w152,w207,w229,w257],[w29,w63,w126,w152,w207,w229],[w29,w63,w126,w152,w207,w229,w257],[w29,w126,w152,w207,w229,w257],[w30,w126,w137,w152,w207,w229,w244],[w30,w126,w152,w193,w207,w229,w244],[w31,w48,w126,w137,w152,w207,w229,w244],[w31,w52,w126,w137,w152,w199,w229,w244],[w31,w101,w137,w152,w207,w229,w244],[w31,w126,w137,w141,w152,w207,w229,w244],[w31,w126,w137,w152,w157,w207,w229,w244],[w31,w126,w137,w152,w207,w229,w233,w244],[w32,w52,w126,w137,w152,w207,w229,w244],[w32,w83,w126,w137,w152,w207,w229,w244],[w32,w121,w126,w137,w152,w207,w229,w244],[w32,w126,w137,w152,w179,w207,w229,w244],[w32,w126,w137,w152,w207,w229,w244],[0x500ff000500ff00,w126,w137,w152,0xfafa0000fafa0000,w207,w229,w244],[0x500ff000500ff00,w126,w137,w152,w207,w229,w244],[0x8080c0c08080c0c,w126,w152,w169,w207,w229,w244],[0x808cccc0808cccc,w126,w152,w168,w207,w229,w244],[w33,w52,w126,w137,w152,w207,w229,w244],[w33,w126,w137,w152,w207,w229,w244],[w34,w41,w80,w137,w152,w207,w229,w244],[w34,w41,w84,w137,w152,w207,w229,w244],[w34,w41,w126,w137,w152,w199,w229,w244],[w34,w48,w126,w137,w152,w207,w229,w244],[w34,w52,w85,w126,w137,w152,w207,w229],[w34,w52,w126,w137,w152,w164,w229,w244],[w34,w52,w126,w137,w152,0xf5fff5ff00000000,w207,w229],[w34,w52,w126,w137,w152,w199,w229,w244],[w34,w52,w126,w137,w152,w207,w229,w247],[w34,w52,w126,w137,w152,w207,w229,w257],[w34,w70,w126,w137,w152,w207,w229,w244],[w34,w71,w126,w137,w152,w207,w229,w244],[w34,w101,w137,w152,w207,w229,w244],[w34,w114,w126,w137,w152,w199,w229,w244],[w34,w114,w137,w152,w207,w229,w257],[w34,w126,w137,0xcecccecccecccecc,w152,w207,w229,w244],[w34,w126,w137,w140,w152,w207,w229,w244],[w34,w126,w137,w141,w152,w207,w229,w244],[w34,w126,w137,w152,w157,w207,w229,w244],[w34,w126,w137,w152,w164,w207,w229,w244],[w34,w126,w137,w152,w164,w229,w244],[w34,w126,w137,w152,w166,w207,w229,w244],[w34,w126,w137,w152,w168,w207,w229,w244],[w34,w126,w137,w152,w173,w207,w229,w244],[w34,w126,w137,w152,w199,w207,w229,w244],[w34,w126,w137,w152,w199,w229,w244],[w34,w126,w137,w152,w207,w229,w231,w244],[w34,w126,w137,w152,w207,w229,w232,w244],[w34,w126,w137,w152,w207,w229,w233,w244],[w34,w126,w137,w152,w207,w229,w239,w244],[w34,w126,w137,w152,w207,w229,w247],[w34,w126,w137,w152,w207,w229,w249],[w34,w126,w137,w152,w207,w229,w254],[w34,w126,w137,w152,w207,w229,w257],[w34,w126,w137,w152,w211,w229,w244],[w34,w132,w137,w152,w207,w229,w244],[w35,w126,w137,w152,w159,w207,w229,w244],[w35,w126,w137,w152,w207,w229,w244],[w36,w52,w126,w137,w152,w207,w229,w244],[w36,w126,w137,w152,w169,w207,w229,w244],[w36,w126,w137,w152,w207,w229,w244],[w37,w52,w126,w137,w152,w207,w229,w244],[w37,w126,w137,w152,w157,w207,w229,w244],[w37,w126,w137,w152,w207,w229,w244],[w38,w41,w126,w137,w152,w207,w229,w244],[w38,w126,w137,w152,w168,w207,w229,w244],[w38,w126,w137,w152,w207,w229,w244],[0xa080a080a080a08,w126,w137,w152,w207,w229,w244],[w39,w41,w80,w137,w152,w207,w229,w244],[w39,w57,w126,w137,w152,w207,w229,w257],[w39,w83,w126,w137,w152,w207,w229,w244],[w39,w126,w137,w152,w164,w207,w229,w244],[w39,w126,w137,w152,w165,w207,w229,w244],[w39,w126,w137,w152,w168,w207,w244],[w39,w126,w137,w152,w207,0xff0aff00ff0aff00,w229,w244],[w39,w126,w137,w152,w207,w211,w229,w244],[w39,w126,w137,w152,w207,w217,w229,w244],[w39,w126,w137,w152,w207,w229,w248],[w39,w126,w137,w152,w207,w229,w249],[w39,w126,w137,w152,w207,w229,w255],[w39,w126,w137,w152,w207,w229,w257],[w39,w126,w137,w152,w207,w232,w244],[w39,w126,w137,w179,w207,w229,w244],[0xa0a000a0a0a000a,w126,w137,w152,w207,w229,w244],[w40,w123,w137,w152,w207,w229,w244],[w40,w126,w137,w152,w207,w229,w244],[0xa0a0a000a0a0a00,w126,w137,w152,w207,w229,w244],[w41,w43,w126,w137,w152,w207,w229,w244],[w41,w70,w80,w137,w152,w207,w229,w244],[w41,w70,w114,w137,w152,w207,w229,w244],[w41,w70,w126,w137,w152,w207,w229,w249],[w41,w71,w80,w137,w152,w207,w229,w244],[w41,w71,w114,w137,w152,w207,w229,w244],[w41,w71,w126,w137,w152,w168,w207,w244],[w41,w71,w126,w137,w152,w199,w207,w244],[w41,w71,w126,w137,w152,w207,w229,w249],[w41,w71,w126,w137,w152,w207,w229,w257],[w41,w80,w137,w152,w199,w207,w229,w244],[w41,w80,w137,w152,w207,w229,w239,w244],[w41,w83,w121,w137,w152,w207,w229,w244],[w41,w83,w126,w137,w152,w207,w229,w244],[w41,w83,w137,w152,w207,w229,w244],[w41,w89,w137,w152,w207,w229,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 978) (nx := stop_x_6) (decHints stop_P 2028 [0x131881db4df114e2,0x2c5f29920e0b2231,0xe03e2b0f0e2328af,0x3050108e15e0de11,0x26110e23e07b06f3,0xe2334e055025e02e,0x6d0df1e0bec2ebc7,0xdf0b0b33116d0df,0xb8841e0b6d0df6d,0x91df3138234df3bc,0x4df0b90b591df816,0xbbcbc34e10b1161,0xbae3791df30e13d,0xe13e3111e300230e,0x3d58f19f0df4e3d5,0xe36328e19f0df13d,0x4e3d5e1331633110,0xf5e13db91df3ddaf,0xdf07b02b0772e1ea,0xc0e0a9f02b050352,0xe07b1100882b2b2,0x60f60f1e0771e60f,0x60f2e01e7b3e02c0,0x2c860f60f3e16f1e,0x41160f60f880b2e8,0xf60f41efb60f60f4,0x5b112c5c2df2c060,0x5e31132e0c43df0,0x11e802b0d4e01e30,0xda0dfda0df2b2b1,0xdb3df01e2b02b2b,0x6d6d0500bf161322,0x8a3df13223eb3df3,0xbf886d6d80b0b48f,0xb60f60f1ebc8400,0x8f60f60f1e0b2c0e,0xb60f60f441bcbc4,0xe10e0bc0b8841e,0xfdfd7e13e0100e10,0x4b0bf883311e31e1,0xfdfd4e14b4b2e144,0xb4b48f0b0b0e35e1,0xe10e4b2e110f10f0,0xe7b01e1003e13e00,0xb1e100110e010e01,0x7fe13e8b9e102fe0,0xe7b01e1003e17e00,0x31e100110e010e01,0x1df3013e3c0fc0f3,0xf003318e3a2b2b2a,0xe51d0e0e41dfd44d,0x1df55bf001f046f0,0x1df47a1df56f555b,0xdf7a0df0b1df4fb,0xf8b1df1b1df8bf7a,0x1df5a8f391df0c1d,0xe01d1d3bfeb1dfaa,0xbf446f2e01f01d50,0xfb8f291df4151df6,0x8f051dfc41dfe44d,0x1bf42b1df1e45e58,0xf401d06b1df2e544,0xfa1df8a1df49bf54,0x64f2e50e7a0df2e4,0xfea1df1d66f1d7bf,0xaf730e533001e536,0x332e501fe35bbf75,0x89b0dbbaf06d22df,0x1be50df2207b41f0,0x484df384df25503e,0x21e30f0e2661e1b2,0x200111e20e9b1b1b,0xe5203113112002e,0x1df4b1e24b0e2002,0x2e20e10fabf1e211,0x22311317e4b10e26,0xe24b0e22e5cf0e0b,0x1dff1f4b0e24b4b0,0x1df00181fd4b4b6c,0xb202001810fdfd6e,0xf1058202090b8107,0x80df4982df447c1d,0x7c1df2b2b292df09,0xf7b3df090b02b206,0x89a0df6610fdfd42,0x1b24461052b0df8,0x1e1be50df21b3b3b,0xf7f2df1b5501b1b4,0x770ee0f42e1b8f2d,0xdf0e8b1b1be0f0e4,0xb0be0f1e1bdbf5d1,0xdf44e50df442e1b0,0x1b77e0f77452f9f2,0xf70e1df71b0ee0f4,0xfd1df1b2d1df1d1d,0xd1df0b1bb03df91f,0xe1b9d1df8d1df0be,0xe2b0b0b770e8b771,0xb778b0e71b2bcbf1,0x70b8b6d1df4d1df8,0xf771b77d1df0d1df,0x40b1b1bcd1df4e91,0x1df0b0e43d1df70e,0xb3e752f0bbd1dfad,0xb2e71b1bec1df1e0,0xb0bccf4e0b2e70b0,0xb3e8b9e945e91b0,0x39e0bbe91f4e8b2e,0xe34e100331e1200,0xe110f10f3e1df055,0x10b334e122663134,0xf4e1df60b0b0e31e,0x312c3110137e110,0x131892df2c0dbebf,0xb042f0993df2b073,0xfe64dfb4f3e2b002,0x774dfa6f68e1df60,0x35ce8f313992df37,0xb4dfde1dffbf332b,0xe1df74f332f1df01,0xe35ce8f61161001b,0x1dff8f2205500110,0x2e07b330331e5cce,0xc8e00e30e5c16116,0x6fbe60e18b1e33e5,0xf88330e9b0e316f1,0xe311e30e62e34f1d,0xe70e35f1df88de70,0x30e2055ca92df5c0,0x3e20030e51e35c3e,0xb017f7b02b0db010,0xdfe5f77100d07b0d,0xf20ab5b310113db0,0x2b20702b007ba3,0x310207500227790f,0xef1df284fab531,0x180df7002b2b090f,0xcb14405611661220,0xe04bf69b31611cb,0x4f4e22b2b20042f2,0x3dfeb7eb983df2b8,0xf0db0df2bf2e053d,0xf022e40e27b1cf76,0x27f3df0c0c23f3d,0x220e0202e28f3df,0xdf6220e076f0e20e,0x74df92b669b89f34,0xf1df0b4f3cfab2b7,0x2e041f0e207b02be,0xdb002b7f1df75e2,0xfd02df790fd94df2,0x64df864df22177b4,0xff1df07b4fe02df7,0x7b2a3f05313113,0x70e157f00880d84f,0x2dfff1df11502df,0x2cdb0df26fdb0df0,0xe2cd2f4bf602df2c,0xdf322db0df93f002,0x4df057f502dfae94,0xe64df057f2790fc6,0x74df112311602a2b,0x9f602df0269b0,0x2009b2f34df0e27b,0x2864df2e94df27b,0xb0e27b002df1e21e,0x4df1b1b2720061b1,0x20e7b27b0e20e096,0xe40e27be5f20e7b2,0xc02a64df0c0c2022,0x22e40e202bf3e28,0x2180df02b64dfaa2,0x26f20e0220e0200e,0xe2a54df020080e20,0xbf1df086f1e20e00,0xe02b770066993df0,0xdfb9f3305001e2b0,0x133e06110e27bf02,0x3e2332e05502031,0x37b4f1df4cf0e030,0x3110e30061161e03,0x1f11f0011f11f3e0,0x2b2b05700110331,0x312df412df33ab2b,0x31137112e26110e2,0x1105e2330020e520,0x712df812df77200,0x2112335f1dfb12df,0x503110e310016116,0x11f11f612df19f05,0x1331e11f512df6cf,0xe0550201e13e03e,0xc09c9ce22df3e211,0x7b2b0eab7fc2df04,0xdf07b794dfba4df0,0x354df454df330da4,0x55c3e33e211e31e1,0xe2055c105854df0,0xa4f0e3454df553e3,0xe261b1b0e21e31e,0xc2abab272554df00,0x3e31e20e4c220e4,0x6e2abab0e3654df0,0x272754df000e2499,0x20e4c220e4c2abab,0x70e2364df10e21e1,0xe21e3da4df34e16e,0xe15c5c000e23e11,0x13e27cf20020e520,0xe1424df4b4b0e25e,0x24df9b22724df122,0x12e12df2e29929bb,0x154df000e23e13e2,0xf22e8c0e520122e1,0x1e13e03e13e21289,0xdf0104e12e055020,0x2df052df77c9f7f1,0xe844588f12df17f4,0xfb19b44072724450,0xef0dfd13df12198f,0xf08fb84bf3123df2,0x26d13df1b1b27298,0x78ce13df1b1bcbcb,0xdb70cf32c30573f,0xcaf942df9b9b789f,0xdf68f3faf3cdb00,0x2df201007b71719e,0x722df00779e0df92,0x11333e5c3e39e0df,0x5e30e011e07b00]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w41,w111,w137,w152,w207,w229,w244],[w41,w114,w126,w137,w152,w199,w229,w244],[w41,w114,w137,w140,w152,w207,w229,w244],[w41,w114,w137,w152,w164,w207,w229,w244],[w41,w114,w137,w152,w164,w229,w244],[w41,w114,w137,w152,w168,w207,w229,w244],[w41,w114,w137,w152,w199,w207,w229,w244],[w41,w114,w137,w152,w199,w229,w244],[w41,w114,w137,w152,w207,w229,w232,w244],[w41,w114,w137,w152,w207,w229,w239,w244],[w41,w114,w137,w152,w207,w229,w249],[w41,w114,w137,w152,w207,w229,w254],[w41,w114,w137,w152,w207,w229,w257],[w41,w114,w137,w152,w211,w229,w244],[w41,w115,w137,w152,w207,w229,w244],[w41,w116,w137,w152,w207,w229,w244],[w41,w119,w137,w152,w207,w229,w244],[w41,w121,w137,w152,w164,w207,w229,w244],[w41,w121,w137,w152,w168,w207,w244],[w41,w121,w137,w152,w207,w211,w229,w244],[w41,w121,w137,w152,w207,w217,w229,w244],[w41,w121,w137,w152,w207,w229,w249],[w41,w121,w137,w152,w207,w229,w255],[w41,w121,w137,w152,w207,w229,w257],[w41,w121,w137,w152,w207,w232,w244],[w41,w121,w137,w179,w207,w229,w244],[w41,w122,w137,w152,w207,w229,w244],[w41,w123,w137,w152,w207,w229,w244],[w41,w125,w137,w152,w207,w229,w244],[w41,w126,0xcc00cc00cc00cc00,w137,w152,w211,w229,w244],[w41,w126,w137,0xce00ce00ce00ce00,w152,w207,w229,w244],[w41,w126,w137,w152,w165,w207,w229,w244],[w41,w126,w137,w152,w168,w207,w239,w244],[w41,w126,w137,w152,w173,w207,w229,w244],[w41,w126,w137,w152,w196,w207,w229,w244],[w41,w126,w137,w152,w196,w229,w244],[w41,w126,w137,w152,w199,w207,w229,w249],[w41,w126,w137,w152,w199,w207,w229,w257],[w41,w126,w137,w152,w199,w207,w229,w261],[w41,w126,w137,w152,w199,w207,w239,w244],[w41,w126,w137,w152,w201,w207,w229,w244],[w41,w126,w137,w152,w201,w229,w244],[w41,w126,w137,w152,w202,w207,w229,w244],[w41,w126,w137,w152,w205,w207,w229,w244],[w41,w126,w137,w152,w205,w229,w244],[w41,w126,w137,w152,0xff00f500ff00f500,w207,w229,w244],[w41,w126,w137,w152,w207,w209,w229,w244],[w41,w126,w137,w152,w207,w213,w229,w244],[w41,w126,w137,w152,w207,0xfff50000fff50000,w229,w244],[w41,w126,w137,w152,w207,w229,w239,w249],[w41,w126,w137,w152,w207,w229,w239,w257],[w41,w126,w137,w152,0xff02ff02ff02ff02,w229,w244],[w41,w126,w137,w153,w207,w229,w244],[w41,w126,w137,w155,w207,w229,w244],[w41,w126,w137,w179,w207,w229,w244],[w41,w126,w137,w199,w207,w222,w229,w244],[w41,w126,w137,w207,w222,w229,w244],[w41,w126,w139,w152,w207,w229,w244],[w41,w126,w152,w197,w207,w229,w244],[w41,w127,w137,w152,w207,w229,w244],[0xa0aff0a0a0aff0a,w126,w137,w152,w207,w229,w244],[w42,w126,w137,w152,w166,w207,w229,w244],[w42,w126,w137,w152,w207,w229,w244],[0xaaa00aa0aaa00aa,w126,w137,w152,w207,w229,w244],[w43,w126,w137,w152,w164,w207,w229,w244],[w43,w126,w137,w152,w207,w229,w244],[0xaff0a0a0aff0a0a,w126,w137,w152,w207,w229,w244],[w44,w126,w152,w159,w207,w229,w244],[w45,w126,w152,w157,w207,w229,w244],[w46,w63,w126,w152,w207,w229],[w46,w63,w126,w152,w207,w229,w257],[w47,w80,w126,w152,w199,w207,w229,w244],[w47,w80,w152,w207,w229,w257],[w47,w83,w121,w126,w152,w207,w229,w244],[w47,w83,w126,w152,w207,w229,w244],[w47,w89,w126,w152,w207,w229,w244],[w47,w111,w126,w152,w207,w229,w244],[w47,w114,w126,w152,w199,w207,w229,w244],[w47,w114,w126,w152,w199,w229,w244],[w47,w114,w152,w207,w229,w257],[w47,w115,w126,w152,w207,w229,w244],[w47,w116,w126,w152,w207,w229,w244],[w47,w121,w126,w152,w207,w217,w229,w244],[w47,w121,w126,w152,w207,w229,w255],[w47,w121,w126,w152,w207,w229,w257],[w47,w126,w127,w152,w207,w229,w244],[w47,w126,w152,w199,w207,w216,w229,w244],[w47,w126,w152,w199,w207,w229,w257],[w47,w126,w152,w199,w207,w229,w261],[w47,w126,w152,w207,w213,w229,w244],[w47,w126,w152,w207,w214,w229,w244],[w47,w126,w152,w207,w228,w229,w257],[w47,w126,w152,w207,w229,w245],[w47,w126,w152,w207,w229,w254],[w47,w126,w152,w207,w229,w255],[w47,w126,w152,w207,w229,w261],[0xc0f0c0c0c0f0c0c,w126,w152,w207,w229,w244],[0xcff0c0c0cff0c0c,w126,w152,w207,w229,w244],[0xd000d000d000d00,w52,w126,w137,w152,w207,w229,w244],[0xd0d0c0c0d0d0c0c,w126,w152,w207,w229,w244],[0xe000e000e000e00,w52,w126,w137,w152,w207,w229,w244],[0xe000e000e000e00,w126,w137,w152,w207,w229,w244],[w48,w52,w85,w126,w137,w152,w207,w229],[w48,w52,w114,w126,w137,w152,w229,w244],[w48,w52,w126,w137,w152,0xf0ffffff00000000,w207,w229],[w48,w52,w126,w137,w152,w207,w229,w250],[w48,w52,w126,w137,w152,w207,w229,w257],[w48,w52,w126,w137,w207,w222,w229,w244],[w48,w57,w114,w126,w137,w152,w229,w244],[w48,w57,w126,w137,w152,w207,w229,w257],[w48,w80,w126,w137,w152,w207,w229,w244],[w48,w101,w126,w137,w152,w207,w229,w244],[w48,w102,w126,w137,w152,w207,w229,w244],[w48,w114,w126,w137,w152,w199,w229,w244],[w48,w114,w126,w137,w152,w207,w229,w244],[w48,w114,w126,w137,w152,w229,w244],[w48,w126,0xafaaaaaaafaaaaaa,w137,w152,w207,w229,w244],[w48,w126,w132,w137,w152,w207,w229,w244],[w48,w126,w137,w152,w157,w207,w244],[w48,w126,w137,w152,w199,w207,w229,w257],[w48,w126,w137,w152,w207,w216,w229,w244],[w48,w126,w137,w152,w207,w229,w250],[w48,w126,w137,w152,w207,w229,w257],[w48,w126,w137,w152,w207,w229,w261],[w48,w126,w137,w152,w207,w233,w244],[w48,w126,w137,w207,w222,w229,w244],[w49,w52,w126,w137,w152,w207,w229,w244],[w49,w126,w137,w152,w202,w207,w229,w244],[w49,w126,w137,w152,w207,w229,w244],[w50,w52,w126,w137,w152,w207,w229,w244],[w50,w126,w137,w152,w203,w229,w244],[w50,w126,w137,w152,w207,w229,w244],[w51,w52,w126,w137,w152,w207,w229,w244],[w51,w126,w137,w152,w205,w207,w229,w244],[w51,w126,w137,w152,w205,w229,w244],[w51,w126,w137,w152,w207,w229,w244],[0xf000f000a000a00,w63,w126,w137,w152,w207,w229],[w52,w70,w114,w126,w137,w152,w229,w244],[w52,w71,w114,w126,w137,w152,w229,w244],[w52,w71,w126,w137,w152,w199,w207,w244],[w52,w71,w126,w137,w152,w199,w244],[w52,w71,w126,w137,w152,w207,w229,w257],[w52,w80,w126,w137,w152,w199,w229,w244],[w52,w83,w126,w137,w152,w207,w229,w244],[w52,0x5555444455554444,w137,w152,w207,w229,w244],[w52,w89,w126,w137,w152,w229,w244],[w52,w94,w126,w137,w152,w207,w229,w244],[w52,0x8a888a888a888a88,w126,w137,w152,w207,w229,w244],[w52,w101,w114,w137,w152,w229,w244],[w52,w101,w126,w137,w152,w199,w229,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 978) (nx := stop_x_6) (decHints stop_P 2117 [0x7702c9e35c8e2131,0xb07f5d0df94f3e05,0x4e017b1e0fe3df1d,0x2df79e2772f3df72,0xfc8f114f3df177f1,0x3502904df177cb0d,0xf3df73e0db29cf0e,0xe578f734fd04dfe,0x5d0df2cf3e05d0df,0xfd8f2c98f29f2c2c,0xf0edb96f003e2c99,0x39f02a04df715d0d,0xf29f02fb6f3df210,0xdf0e2550e2db00f9,0x7b2550220e9b2fe3,0xf3df2a04df22f3df,0xb220e7b23b2e2024,0x1e00e7b78f0e20e7,0x203e20e022001e2,0xe40e25e02cf3e20e,0x3df0c0c23f3df027,0xe0220e0202e2025f,0x223e722e094f0e20,0xe0a32df3e24e0550,0x303e25502331e014,0x3e30db70e0115e23,0x11e04e100333e11f,0xf73e21103e255021,0x7be33e71e377e14d,0xcc225c32bb22df10,0x1b2e14df20e9b0e2,0xb2722df2e23b221b,0x3aa3e2dbdb0e2dbd,0x3268f4e20e30e20e,0x20e422aa223e33b3,0xf2e23b22aa2f14df,0x23b3b223b202922d,0x115e210e23e7111e,0x2004e14e32faf8e2,0xc2e2a022011024df,0xb4b0e2ae15e215c5,0x724df121e1324df4,0xe29929bc24df9b22,0xe04e13e212622df2,0x3e21103e25502111,0xf0e70600541f2211,0x554df2201019e34d,0x2117b0df202254df,0x22101062ab164df2,0x261312464df964df,0x384df41f4b4b2020,0xb4b0e23e1baf2029,0x484df8c221e141f4,0x11e212baf1e22e8c,0x8f3b205e5f72721e,0x2725a1df72542df7,0x42df94f02ab026f7,0x90f44f90f31bf026,0xf96f33564df5593f,0x4df180c4f742df8c,0xf29f8fb8602df369,0x95f757f30700680d,0xb10739f02aa84df7,0x1795f757f773e10d,0x71a0e7b84df0e71e,0xf111e7117032df0e,0x27273790f2e1442d,0x9f74b4b220307b2,0xff9f029fb054df88,0x4b6f1dfdddd3e1ca,0xf32df91e1f44df4b,0x1dddd2e8c194df8c,0x42df11122df132df,0x594df2202032e8c0,0x5773171086f203a,0x130db19c001a32df,0x5221211e3052212,0xb2164df1b1b9b0e3,0xf7bf32df3b2671b1,0x264df1b1b47b142d,0xdf0042df028c7992,0x201e13e03e10242,0xe13e21102e20e055,0x3e2114c5e22e1000,0xe249f49f24e00e4b,0xe10342df220e0204,0x230e2ba4df211e21,0xe3d2f331e2339c4e,0x14d0df742df1d8f0,0x303003ca4dfa3f1e,0xcf07f4d0df542df3,0x30030cf351df99f9,0x42df4d0df642df0e,0x1e13e03e14d0df8,0x100112e010e01e7b,0xd02df1e17711005e,0xd4df0e71e174b4b,0x117c8f110e7190e7,0x3bdb7700771e13e7,0x1f9e153f6e35c311,0x42df05500e133001,0x1739c9c3e12e7a,0x34e4c0e35c114e31,0x15c5c0037e192f4e,0xc42df20020e5200e,0x1737f1df0e15e2,0xdf0550e35c116e31,0xd42df152df77fe42,0x3e71161e0f6f6e3,0xdf7700336e71133e,0xb330e701b0df1b0,0xf02df6316f16f0e1,0xe32e82b2b452df6,0x32e833113e2b0efb,0x552df6312df6311e,0xb33ae2be01df2b2b,0xf1e491fe0fe0f2e2,0xe0fc03df52fe0fe0,0x42b2b44770e4777e,0xdc7752df652df70e,0x2df4477477e52df7,0x4b52df952df0e4a5,0xc4c52df4e52f77dc,0xf1e40b0b40b0b44d,0xe7cbcb852df7e491,0x4d52df4e40e71e42,0xdcf63ebeb3113dc4,0x2f11fe40b3e469b4,0xdff52df338be47ee,0x5c116615c2e3c7c0,0xc1e7c0df3110e30e,0x312e31e5c44225c5,0x11e322111e30eeb3,0x3442331e16f0e361,0xb1e33c3e24e3eb2e,0x43131137e26630e9,0xeb2ceb1e80efb264,0xeeb61eeb2c2c88eb,0x162df62c2c4416f0,0x4fb262dffb4627f6,0xf0e9b062df883e2c,0x1f0ffe40b3e4801d,0x22e8be4262df48e5,0x20e9b2231136115e,0x2e20efb233882266,0xe30e11f13e68b2e6,0x1f1e611f3e16f110,0xe382b3c3366331e1,0xe3f52df2b2b3e26,0x424e43e20e30e266,0xe40e2ab422e44e24,0x631e64e31e240e20,0xc2e33e63c112e33e,0xe48169b2162df333,0xed1e4262dfde40b0,0xf47a1df4e41b1b7e,0x9b8e32e41b448a1d,0xfbfb062df9bd61df,0x19e30e830efb8e34,0x65e38e88e3442212,0xb0b42e69efb6e37e,0xcb5e45e00f8e45ec,0xe8ee9b0b3e81b41e,0x3e49e8bed4f7e9b2,0xb9e47ef2f10fe40b,0xbe59f0cfe9b0b3ec,0x10fe9b0b3e9b9efb,0xe807fe18efbcec4f,0x1be8ce8c2efb1e11,0x8c2efb1e11e80cfe,0xbe609fe14b1be8ee,0xe11e01015e600fe1,0x2dfa3e13e03e1001,0x62dfabab8b0df078,0x2df105b82df20117,0xdfa462dfd62dfb6,0xabab6b6b3abab58b,0x192df01b6b6b2b2b,0xf6b2b11462df2b2b,0xf4c103a72df18b0d,0x562df114c60f7c2d,0xbcc2df5b2b1d2df0,0x3df01310562df1b5,0xf734df5b312c0513,0x2dfab5b5b02b093d,0xf493df693df330b6,0xc62dfab5b5b1393d,0x105fc3df293df011,0xf472dfe61df572df,0x131d0df172df272d,0x15b5bab5b052010,0xc62df0e0372df10e,0xf60fd62df2c272df,0x5b5b1d0df0e5e62d,0xdf2c2c1d0dff62df,0xd0df5b672df5b072,0x372df0db2331e2c1,0x102b793dfab5b5b1,0xbd62df330e11e35b,0xb1b23e2b762df2b2,0x72df472dfb44df02,0x72df0db2a8f5bed9,0x3dfdbdb3ab5b5b15,0xdfabab0e35b4e349,0x21e3962df5b5be62,0x1b6b972df4994200,0xb872df2e5b2b2b1b,0x2df5b072dfc44df5,0x5bededabab5b5b67,0x593df0031e5bed0e,0x72dfabab0e35b4e3,0x2df1e3a62df5b5b1,0x944df1772df0e1a7,0x693df34eab2bab2b,0x7f272df1e31e10e3,0xdf133862df972df6,0x20031c72df0e12a2,0x205504e1c72df1e1,0x1051012eabb72df2,0x1e7b03e1001e11e0,0x13e01e10e00e14e0,0x14e01e7b03e1001e,0x6f1df4b4b1e14b6e,0x4b4b1e1193dfdddd,0xfa7fd72df1e8c3e1,0x23e14b1e8cf72d,0xf05503e14b4b1e12,0x6eab082df0afe72d,0x771e41b1b4200200,0x2b02b2b1b1b362df,0x22b182df1e2b005e,0x2b382df10e4820e0,0x13df4bf10ef0f82e,0xf482df333e188113,0xbcb96e3fc0dffc0d,0x72c1482df382df9c,0x335c5c53131892df,0x1001e11e031992df,0xe03e10e00e17e03e,0x2b01011e30e03e34,0xe05102b2b208010e,0xe52e20e2bb62df4,0xab50e2b284f6e2]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w52,w102,w126,w137,w152,w207,w229,w244],[w52,w108,w126,w137,w152,w207,w229,w244],[w52,w108,w137,w152,w207,w229,w244],[w52,w111,w126,w137,w152,w207,w229,w244],[w52,w111,w126,w137,w152,w229,w244],[w52,w114,w126,w137,w141,w152,w229,w244],[w52,w114,w126,w137,w152,w157,w229,w244],[w52,w114,w126,w137,w152,w199,w229,w244],[w52,w114,w126,w137,w152,w229,w233,w244],[w52,w114,w126,w137,w152,w229,w239,w244],[w52,w114,w126,w137,w152,w229,w254],[w52,w114,w126,w137,w152,w229,w257],[w52,w114,w132,w137,w152,w229,w244],[w52,w114,w137,w152,w229,w257],[w52,w115,w126,w137,w152,w229,w244],[w52,w116,w126,w137,w152,w229,w244],[w52,w121,w126,w137,w152,w207,w229,w255],[w52,w121,w126,w137,w152,w207,w229,w257],[w52,w121,w126,w137,w179,w207,w229,w244],[w52,w122,w126,w137,w152,w207,w229,w244],[w52,0xaaaa0a00aaaa0a00,w126,w137,w152,w207,w229,w244],[w52,w123,w126,w137,w152,w207,w229,w244],[w52,w123,w137,w152,w207,w229,w244],[w52,0xaaaaa0aaaaaaa0aa,w126,w137,w152,w207,w229,w244],[w52,w126,w127,w137,w152,w207,w229,w244],[w52,w126,0xafaa0000afaa0000,w137,w152,w207,w229,w244],[w52,w126,w132,w137,w152,w199,w229,w244],[w52,w126,w137,w143,w152,w207,w229,w244],[w52,w126,w137,w146,w152,w229,w244],[w52,w126,w137,w152,w157,w199,w244],[w52,w126,w137,w152,w173,w207,w229,w244],[w52,w126,w137,w152,0xfaff0000faff0000,w207,w229,w244],[w52,w126,w137,w152,w199,w207,w239,w244],[w52,w126,w137,w152,w199,w216,w229,w244],[w52,w126,w137,w152,w199,w229,w257],[w52,w126,w137,w152,w199,w229,w261],[w52,w126,w137,w152,w199,w233,w244],[w52,w126,w137,w152,w199,w239,w244],[w52,w126,w137,w152,w202,w207,w229,w244],[w52,w126,w137,w152,w202,w229,w244],[w52,w126,w137,w152,w203,w229,w244],[w52,w126,w137,w152,w205,w207,w229,w244],[w52,w126,w137,w152,w205,w229,w244],[w52,w126,w137,w152,w207,w229,w239,w257],[w52,w126,w137,w152,w213,w229,w244],[w52,w126,w137,w154,w207,w229,w244],[w52,w126,w137,w166,w207,w229,w244],[w52,w126,w137,w179,w207,w229,w244],[w52,w126,w137,w199,w207,w222,w229,w244],[w52,w126,w137,w199,w222,w229,w244],[w52,w126,w137,w207,w222,w229,w244],[w52,w126,w144,w152,w207,w229,w244],[w52,w126,w152,w194,w207,w229,w244],[w52,0xabaaabaaabaaabaa,w137,w152,w207,w229,w244],[0xf00afaa0f00afaa,w126,w137,w152,w207,w229,w244],[w53,w126,w137,w152,w155,w207,w229,w244],[w53,w126,w137,w152,w207,w229,w244],[0xf0a00000f0a0000,w55,w126,w137,w152,w207,w229,w244],[0xf0a00000f0a0000,w126,w137,w152,w207,w229,w244],[w54,w126,w137,w152,w199,w207,w229,w244],[0xf0a0f000f0a0f00,w121,w126,w137,w152,w207,w229,w244],[w55,w71,w126,w137,w152,w207,w229,w244],[w55,w126,w137,w152,w207,w229,w239,w244],[w56,w57,w126,w137,w152,w207,w229,w257],[w56,w63,w126,w137,w152,w207,w229],[w56,w63,w126,w137,w152,w207,w229,w257],[w56,w126,w137,w152,w207,w228,w229,w257],[w56,w126,w137,w152,w207,w229,w257],[w57,w72,w126,w152,w207,w229,w257],[w57,w80,w126,w137,w152,w199,w207,w244],[w57,w80,w137,w152,w207,w229,w257],[w57,w83,w121,w126,w137,w152,w207,w244],[w57,w83,w126,w137,w152,w207,w229,w244],[w57,w83,w126,w137,w152,w207,w244],[w57,w102,w126,w137,w152,w207,w229,w244],[w57,w111,w126,w137,w152,w207,w244],[w57,w114,w126,w137,w152,w199,w207,w244],[w57,w114,w126,w137,w152,w199,w229,w244],[w57,w114,w126,w137,w152,w199,w244],[w57,w114,w126,w137,w152,w207,w229,w254],[w57,w114,w126,w137,w152,w207,w229,w257],[w57,w114,w137,w152,w207,w229,w257],[w57,w115,w126,w137,w152,w207,w229,w244],[w57,w116,w126,w137,w152,w207,w229,w244],[w57,0xaaa0aaaaaaa0aaaa,w126,w137,w152,w207,w229,w244],[w57,w121,w126,w137,w152,w207,w217,w244],[w57,w121,w126,w137,w152,w207,w229,w257],[w57,w121,w126,w137,w152,w207,w255],[w57,w121,w126,w137,w152,w207,w257],[w57,w121,w126,w137,w179,w207,w244],[w57,w122,w126,w137,w152,w207,w244],[w57,w126,w127,w137,w152,w207,w244],[w57,w126,w136,w152,w207,w229,w257],[w57,w126,w137,w152,w165,w207,w229,w244],[w57,w126,w137,w152,0xfa00ff00fa00ff00,w207,w229,w244],[w57,w126,w137,w152,w199,w207,w216,w244],[w57,w126,w137,w152,w199,w207,w229,w257],[w57,w126,w137,w152,w199,w207,w257],[w57,w126,w137,w152,w199,w207,w261],[w57,w126,w137,w152,w202,w207,w244],[w57,w126,w137,w152,w207,w213,w244],[w57,w126,w137,w152,w207,w214,w244],[w57,w126,w137,w152,w207,w228,w229,w257],[w57,w126,w137,w152,w207,w228,w257],[w57,w126,w137,w152,w207,w229,w245],[w57,w126,w137,w152,w207,w229,w248],[w57,w126,w137,w152,w207,w229,w250],[w57,w126,w137,w152,w207,w229,w254],[w57,w126,w137,w152,w207,w229,w255],[w57,w126,w137,w152,w207,w229,w261],[w57,w126,w137,w159,w207,w229,w244],[w57,w126,w137,w169,w207,w229,w244],[w57,w126,w137,w179,w207,w229,w244],[w57,w126,w137,w199,w207,w222,w244],[w57,w126,w137,w207,w222,w229,w244],[w59,w80,w126,w137,w152,w207,w229,w244],[w59,w114,w126,w137,w152,w207,w229,w244],[w59,w126,w137,w152,w199,w207,w244],[w59,w126,w137,w152,w207,w218,w229,w244],[w59,w126,w137,w152,w207,w229,w257],[0xf0f0f0f000a000a,w126,w137,w152,w207,w229],[w60,w114,w126,w137,w152,w207,w229],[w60,w126,w137,w152,w207,w229],[w61,w121,w126,w137,w152,w207,w229],[w61,w126,w137,w152,w207,w229],[w63,w67,w126,w137,w152,w207,w229],[w63,w70,w126,w137,w152,w207,w229],[w63,w71,w126,w137,w152,w207,w229],[w63,w71,w126,w137,w152,w207,w229,w257],[w63,w72,w126,w137,w152,w207,w229],[w63,w72,w126,w152,w207,w229],[w63,w80,w137,w152,w207,w229],[w63,w114,w126,w137,w152,w207,w229],[w63,w114,w137,w152,w207,w229],[w63,w121,w126,w137,w152,w207,w229],[w63,w126,w136,w152,w207,w229],[w63,w126,w137,0xcfcfcfcfcececece,w152,w207,w229],[w63,w126,w137,0xf000f000f500f500,w152,w207,w229],[w63,w126,w137,w151,w152,w207,w229],[w63,w126,w137,w152,w199,w207,w229],[w63,w126,w137,w152,w207,w228,w229],[w63,w126,w137,w152,w207,w229,0xffff0f0fffff0a0a],[w63,w126,w137,w152,w207,w229,w239],[w63,w126,w137,w152,w207,w229,w239,w257],[w64,w126,w137,w152,w199,w207,w229],[w64,w126,w137,w152,w207,w229],[0x1100330011003300,w83,w126,w137,w152,w207,w229,w244],[0x2200220022002200,w114,w126,w137,w152,w199,w229,w244],[w66,w83,w126,w137,w152,w207,w229,w244],[w66,w126,w137,w152,w207,w229,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 978) (nx := stop_x_6) (decHints stop_P 2715 [0x80220522ebf20101,0x50e26e1df7b3df20,0x7b3df28c982df220,0x1e8c3e14b4b3e42f,0x14b111e8c882df22,0x55ca92df5c5c133e,0x22e34e2003313100,0xe2bd62df2b12b15e,0xf2c2c6b0dfc82df0,0x130fc3df2c2c983d,0x105b82df520ab501,0x72df12b060f60f2b,0xd82df02022d3dfe,0xf62df0020e021e05,0x221e02e21e00d3df,0x23e0221e02e2550,0xe21e01d3df072df0,0x2e21e41f0df0e02,0x66220020e0220e02,0x2b4e02b2bb3f2b00,0xb7c1df2b421e024e,0xb672df462df002b2,0x2b2b1f3df2b81f2,0x2020220221e450e,0x2df43e51f5682df0,0xe51f2e54382df4d8,0x33111e020111e57,0x11e02e2550e0220e,0xf0330e011e0331e0,0xbfbf2b31e11f0011,0x8f2b20332bb92df2,0xab222bc92df022bf,0xe0dfb92df3310e32,0xab205220225c736,0xb20522102b2b302b,0x2df26622b85f2b22,0x8cf82df2205221e9,0xb1e129e1df224df2,0xc092df1e8c3e14b4,0xe14b1e8ce82df228,0x5227e1df205c033,0xb10e33c315c13ab2,0xd0050116b2b2b312,0x4b4b2e1191df170,0xe00e13e011004e10,0xe2b332bef1df1e10,0xa2df1e37f0df2b12,0xe381f4f310109e33,0xb1180e3c3f315c11,0xb5230d170e81f0f2,0xeed1e4b83df26fa,0xab22552baa2b1b1b,0x482df392dfededab,0x5002eed2f92df255,0xf93f5564f5aa1df5,0xb330ec4f5533c83d,0xce3582df5d7f1e32,0xf11eab2b3310e2b5,0xb2b1e91df2e10a2d,0xef0fd83df602dfa,0xfa44df12b1e18811,0xe30eab392df0e1f0,0x1122012a2df1e1d,0xf1eab492df224e10,0xe01e11e05eab1a2d,0x1e10e00e15e03e14,0xdddd09f0e4b2e100,0xe8c8e1881e1e83df,0xe14b1e8c592df221,0x82df2b99082df943,0x92df392df0f82dfd,0xe21e2b0e0692df05,0x4e10019e3d01df51,0xabab5b5ba82df2b,0xa6f772e02b0e01e1,0x892df1e4d1e0a6f,0xf223311030031122,0x2df03036e0dfc92d,0xdf6b13e36e0dfd9,0xcf83dfd2f6b6b08b,0x2df6af330a2df1e1,0x3dfa3f9e38b0dff9,0xdf32b2b3e1c1e109,0x10038b0df6b6bb82,0x1e11e08b0df6b33,0x2e11e0111e03e10,0xb8e1df2b3cf1e10e,0xbc82df3e8c7e10e2,0x2b1e12e2b1e8c2b2,0x1e11e0113a2df1,0x21e10e00e15e03e1,0xab2b220550de1300,0xf5b226a2df6b6b4e,0xe31004e321134a2d,0x3e35a2df5b220550,0x4e310017706b6b1,0x31e4c0030e51e310,0xa2df33050122711e,0xc5c2b10db7aa2df9,0xbcb105332bda2df5,0xa2df711ba2df161c,0x3d2df05000b2df7f,0x20e1b2b2df1b1b7,0xf8b2df41b1b420,0xf2df00362df803df,0xdfdc652df4c4c775,0xb1b75b5bdccbf752,0x4b2df5b2df4c4c71,0x6b24f7b2df00f00f,0x77ec1df852df1b6b,0x1b725b3b2df6b2df,0x21b00fbb2df9b2df,0x5b6bbb2df4994200,0x4c4c5b5b1b1b771e,0xbab2df5bdc00f00f,0x4c2e1b0e5b00f0e5,0x1e5b771e5b1b1b1e,0x3e1b1e4c0e5b0e1b,0x5becf2c310311e5b,0xbcdcd4bdbd40e4c0,0xf1e4c5b2e4c771e5,0xee2fcd75b5be2fe2,0xb2df3fb2df03e5b1,0x133c311310af0dfd,0x225c5c330e10e3c1,0x1e5caf0dfeb2df,0x310e013a5b10e313,0x21e09e25c312e20e,0xe102c115b5b2a5b2,0xceb7c2df9c2df4c0,0xebeb50f50f10014,0xf112c2ccbcb5b5b0,0x2df2c2c2e0df2c2d,0xc2df5b3c2dffcf8c,0xc2df2c2c2e0df5ba,0x22e0df4c2df0e2c6,0xdf5ba220f62df200,0x72df200220022c2,0xdf224c4c0f0df220,0xc0c42d2d420023c2,0xe5b672df5b562df0,0x2df224c4c1e5b222,0x1f0e5b51f51f5b1c,0xdf5b0e51f20c51f5,0x10133e5bac2df9c2,0xe310135b3a5b10e3,0xb3a5b10e31013310,0x2df2020025c32b05,0x333b3b33a1eabfc,0xe3a2db2df3e21e30,0xea20e4c21e4c3e21,0xc4c2aa2eb2df2e21,0xe120e4c220e4c224,0x7e11e23e3fb2df37,0x2cb2df20e10e25c3,0xe310e01003eab0e,0x2e31e4c3313334df,0xe5b3ecb1e4c1e35c,0xbab2df5b2b2df771,0xb1b52f52f1e4c4e5,0x1e5b52f52f0ecb71,0x3005b5bbc2df5bcb,0x310e31013310e31,0x5ba5b5b1278c2df3,0x1d2df9c2df1b020e,0xd3da5bea1df5ba1b,0x5b1b0e5b21e5baa3,0xac2df5b3c2df225b,0x5bcbcbededaa5b5b,0xbaa2eed20d2df25b,0x35b5b36f5b3bf5b5,0xf371df330033553e,0xae30c2df5b5b4c2d,0xabec2df1e23e10ea,0xe01001e3227e10e,0x18e3c01df5b221,0xe35e4c10e01001e3,0xdfcb1b020e5b3316,0x3e5baa000ea1b3d2,0xfaa225b5b1b0e5b2,0x5bbc2df5bcb00f00,0x5b0e00f22d2df25b,0x1d64b4b62002aa5b,0xa222e5b0221e5b1d,0x5b0ed4f21d0ed4fa,0xe1b554e30e4c35b,0xe30e4c31b6e35e4c,0x5b6e37e4c0eab554,0x5b0c0c42d2d42002,0x20c0ef2f5e4c221e,0x4e1b0031e5b0ef2f,0x5b6e35e4c0e1b003,0xeab004e34c0030e,0xe10e00e5b6e37e4c,0xb135b5c2df311e33,0xe3113e30e14e3ab5,0xe314e34c4c13310,0x2df220e1311e30e1,0x471df6e314e3abfc,0xf0d2df751df6c2df,0xe14e30e10e30e0d,0xf7c2df0e11e310e3,0xdf0e0df1d2df13a5,0xf1b42df103e310e0,0xecad2dfcb1566089,0xb500e72df2021012,0xffccd2df9fd2df1c,0xdf1bb11008e3bd2d,0x11e3ddd2df1afbd2,0xf63315e30ebb0e31,0x131cb4b50166ba2d,0x82df2e91ecb2002,0x7d2df9d2df3e1b00,0xcd2df9cb1b001b1b,0xe1b0ecb2e9ad2df,0x9e01bdd2df2e1bcb,0x9e83ed4f04fe02e5,0x4e170df1e00ed4f2,0xe23e490f0e021e02,0x22002020e00e200,0x43edb01e2df1e20e,0xdf3e52b2bcc1df2b,0x2fdedb2bd6f2b1b2,0xe2df42e2df2e43ef,0xe24ea4f1e55ef2f0,0x4e2df3e30e2dbdb0,0xe33e2df55359f0e3,0xe9b339b3edb4e323,0x33dedb31b1b31e51,0x4e59f2e31e51e59f,0x3e41b40e23e421e5,0xe43e1b2e40e240e2,0xb40e8c3e40e1b223,0x5001e1b52e1b5e41,0xe8cdc70e1b02e1b5,0x1bae2df1b441bdc0,0xf440edc004e1b200,0x2df3e1b8e2df9e2d,0xf1b1b47cbcb91bbe,0xf41bdcdc001bb13d,0xe41b1b0e40023ee0,0x1e1b5001e1b0e427,0x1f0e1b2e40e1b6e4,0xe00e7e0fe0f41e9,0x1b1b3b2df1e51e3b,0x3df91f41b1b1e47,0xb002e1b1e51e91fb,0x55e91f1e3b2e51e3,0xbf7952df40e3b01e,0x4b2df3e5770d1dfd,0xe3b056e3b7725f7,0xdf4de2df2e43ee2f,0x23e021e55ee2f8e2,0x470e44d1df422e02,0x42020e00e200e23e,0x3b005501e200e22e,0xe020fe2df1e20202,0xf5d1df2ba52df421,0xf2df4e52b2b6d1d,0x21e42be1f2b5b2df,0x1f02023b3b002202,0xe2df42f2df2e43e5,0x21e51f2df57e51f9,0x2df3b3b221eaba27,0x1b0e23b3b7d1dfb5,0xcc0e2403df0e241b,0x21e3b200ee2df002,0xe0f3e3b3e20e3b0e,0xb2df3e51e4991f2e,0xb934df7dc7ab2df6,0xfe0f41e3b2e58e3,0xf1e52fc03df52fe,0x1b0e71e55e52f5ee,0x91f1b1b2b2b7e70e,0x54e708e71e1b7e2b,0x903df71b4550f2df,0xdf6a0df0e7e0f74,0x57e2df1b1b4e2b6a,0xeab6e7e52dfdc1e7,0xa03df71b0e2b1e70,0x2df6f2df0e7e0f74,0x7700f2b2b002e7ae,0xdf00cd1dfc52df00,0xdf894df584df7362,0xdf7051dfe41dfd41,0x20023f7b2df5182,0xd551f2df5fe2df02,0x2dfdcdc1b41b4ede,0xf503dfed2be2dfaf,0x50e01b1b5eed603d,0xccfcb4d52df0e01b,0xaa70e1b1e00f00cb,0x400f00f3e3b55007,0xf703df00f1b1b41b,0xb4e75e52e00f803d,0x722b2b1e70e1b2b2,0xbe0f3e1b3b7020cc,0x2b2b3e1bce2df1e1,0x441b1b51e2bbf2df,0x2df6f2df1b441bdc,0x1b71b1b7d2df1b6d,0x2f2df441bdc444df,0xb1b3f2df1b2de2df,0x8e1bdc1b1b3b1b01,0xdf1bdf2df1baf2df,0x1b0e451b01b1bef2,0x1b1b9d2df344df1b,0xf2df41bdc74f2df7,0xf55001b44103df4f,0xb571dfdb334e660d,0x3e03dfae35d03dfd,0x3edb332e533ec4f3,0xabab31e51e9b339b,0xe51ec4f3300fedb3,0x3c060e55ec4f2e31,0xb66883c107be43df,0xb50f40e044ec3dfe,0x4df003e30e207b89,0x1e31e233660e304]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w67,w83,w126,w137,w152,w207,w229,w244],[w67,w114,w126,w137,w152,w199,w229,w244],[w67,w126,w137,w152,w164,w207,w229,w244],[0x22ff000022ff0000,w126,w137,w152,w207,w229,w244],[w69,w114,w126,w137,w152,w199,w229,w244],[w69,w126,w137,w152,w199,w207,w229,w257],[w69,w126,w137,w152,w207,w216,w229,w244],[w69,w126,w137,w152,w207,w229,w261],[w70,w83,w126,w137,w152,w207,w229,w244],[w70,w101,w126,w137,w152,w207,w229,w244],[w70,w114,w126,w137,w152,w199,w229,w244],[w70,w126,w137,w152,w164,w207,w229,w244],[w70,w126,w137,w152,w166,w207,w229,w244],[0x3333000022220000,w126,w137,w152,w207,w228,w229,w257],[w71,w80,w126,w137,w152,w199,w207,w244],[w71,w80,w137,w152,w207,w229,w257],[w71,w101,w126,w137,w152,w207,w229,w244],[w71,w114,w126,w137,w152,w199,w207,w244],[w71,w114,w126,w137,w152,w199,w244],[w71,w114,w126,w137,w152,w207,w229,w258],[w71,w114,w126,w137,w152,w225,w229,w244],[w71,w114,w137,w152,w182,w207,w229,w244],[w71,w114,w137,w152,w207,w229,w257],[w71,w120,w126,w137,w152,w207,w229,w244],[w71,w126,w137,w152,w155,w207,w229,w244],[w71,w126,w137,w152,w164,w207,w229,w244],[w71,w126,w137,w152,w166,w207,w229,w244],[w71,w126,w137,w152,w168,w207,w244],[w71,w126,w137,w152,w176,w207,w229,w244],[w71,w126,w137,w152,w178,w207,w229,w244],[w71,w126,w137,w152,w182,w199,w207,w244],[w71,w126,w137,w152,w199,w207,w216,w244],[w71,w126,w137,w152,w199,w207,w257],[w71,w126,w137,w152,w199,w207,w258],[w71,w126,w137,w152,w199,w207,w261],[w71,w126,w137,w152,w199,w225,w244],[w71,w126,w137,w152,w207,w213,w244],[w71,w126,w137,w152,w207,w214,w244],[w71,w126,w137,w152,w207,w221,w244],[w71,w126,w137,w152,w207,w229,w245],[w71,w126,w137,w152,w207,w229,w249],[w71,w126,w137,w152,w207,w229,w254],[w71,w126,w137,w152,w207,w229,w260],[w72,w126,w152,w207,w229,w241,w257],[w75,w126,w137,w152,w184,w207,w229,w244],[w75,w126,w152,w184,w193,w207,w229,w244],[w76,w121,w152,w193,w207,w229,w244],[w76,w126,w152,w193,w199,w207,w229,w244],[w76,w152,w193,w207,w229,w257],[w77,w126,w137,w152,w207,w229,w244],[w77,w126,w152,w193,w207,w229,w244],[w78,w126,w152,w193,w207,w229,w244],[w79,w126,w137,w152,w205,w207,w229,w244],[w79,w126,w137,w152,w205,w229,w244],[w80,w101,w137,w152,w207,w229,w244],[w80,w122,w137,w152,w207,w229,w244],[w80,w123,w137,w152,w207,w229,w244],[w80,w126,w137,w150,w152,w207,w229,w244],[w80,w126,w137,w152,w154,w207,w229,w244],[w80,w126,w137,w152,w157,w207,w229,w244],[w80,w126,w137,w152,w184,w207,w229,w244],[w80,w126,w137,w152,w184,w229,w244],[w80,w126,w137,w152,w190,w207,w229,w244],[w80,w126,w137,w152,w199,w207,w239,w244],[w80,w126,w137,w152,w199,w207,w241,w244],[w80,w126,w137,w152,w205,w207,w229,w244],[w80,w126,w137,w152,w205,w229,w244],[w80,w126,w137,w152,w206,w207,w229,w244],[w80,w126,w137,w152,w207,w222,w229,w244],[w80,w126,w152,w184,w193,w207,w229,w244],[w80,w126,w152,w184,w193,w229,w244],[w80,w126,w152,w190,w193,w207,w229,w244],[w80,w126,w152,w193,w199,w207,w229,w244],[w80,w137,w152,w193,w207,w229,w257],[w80,w137,w152,w207,w229,w239,w257],[w80,w137,w152,w207,w229,w241,w257],[w80,w152,w193,w207,w229,w257],[w81,w124,w126,w137,w152,w207,w229,w244],[w81,w126,w137,w152,w207,w229,w244],[w82,w123,w126,w137,w152,w207,w229,w244],[w82,w123,w137,w152,w207,w229,w244],[w82,w126,w137,w152,w207,w229,w244],[w83,w111,w126,w137,w152,w207,w229,w244],[w83,w111,w126,w137,w152,w229,w244],[w83,w114,w126,w137,w152,w229,w244],[w83,w121,w126,w137,w152,w207,w229,w255],[w83,w121,w126,w137,w152,w207,w229,w257],[w83,w121,w126,w137,w152,w207,w229,w258],[w83,w121,w126,w137,w152,w207,w241,w244],[w83,w121,w126,w152,w193,w207,w229,w244],[w83,w121,w137,w152,w182,w207,w229,w244],[w83,w122,w126,w137,w152,w207,w229,w244],[w83,w126,w127,w137,w152,w207,w229,w244],[w83,w126,w137,0xddccffccddccffcc,w152,w207,w229,w244],[w83,w126,w137,w147,w152,w207,w229,w244],[w83,w126,w137,w152,w167,w207,w229,w244],[w83,w126,w137,w152,w179,w207,w229,w244],[w83,w126,w137,w152,w193,w207,w229,w244],[w83,w126,w137,w152,w199,w207,w229,w244],[w83,w126,w137,w152,w199,w229,w244],[w83,w126,w137,w152,w207,w229,w255],[w83,w126,w137,w152,w207,w229,w257],[w83,w126,w137,w152,w207,w229,w258],[w83,w126,w137,w152,w207,w241,w244],[w83,w126,w152,w193,w207,w229,w244],[w83,w137,w152,w182,w207,w229,w244],[0x5544ffcc5544ffcc,w126,w137,w152,w207,w229,w244],[0x5550fff05550fff0,w121,w126,w137,w152,w207,w229,w244],[0x5550fff05550fff0,w126,w137,w152,w207,w229,w244],[w84,w96,w137,w152,w207,w229,w244],[w84,w106,w137,w152,w207,w229,w244],[w84,w106,w152,w193,w207,w229,w244],[w84,w126,w137,w152,w184,w207,w229,w244],[w84,w126,w152,w184,w193,w207,w229,w244],[w85,w111,w126,w137,w152,w199,w207,w229],[0x5555555550505050,w126,w137,w152,w199,w207,w229],[w86,w126,w137,w152,w199,w207,w229],[0x5555f0f05555f0f0,w121,w126,w137,w152,w207,w244],[0x5555ffff5050f0f0,w121,w126,w137,w152,w207,w229],[w89,w126,w152,w193,w207,w229,w244],[w90,w114,w137,w152,w207,w229],[w91,w106,w126,w137,w152,w207,w229,w244],[w91,w106,w126,w152,w193,w207,w229,w244],[w91,w126,w137,w152,w207,w229,w244],[w91,w126,w152,w193,w207,w229,w244],[w93,w106,w126,w137,w152,w207,w229,w244],[w93,w106,w126,w152,w193,w207,w229,w244],[w93,w126,w137,w152,w207,w229,w244],[w93,w126,w152,w193,w207,w229,w244],[0x5d5d0c0c5d5d0c0c,w126,w152,w207,w229,w244],[0x5f0055005f005500,w126,w137,w152,w207,w229,w244],[w94,w101,w126,w137,w152,w207,w229,w244],[w94,w126,w137,w152,w207,w229,w244],[0x5f550f005f550f00,w126,w137,w152,w207,w229,w244],[0x7755000077550000,w126,w137,w152,w207,w229,w244],[w96,w121,w137,w152,w207,w229,w244],[w97,w126,w137,w152,w199,w207,w229,w244],[0xa0a0aaaaa0a0aaaa,w126,w137,w152,w207,w229,w257],[0xa0aa0000a0aa0000,w126,w137,w152,w207,w229,w244],[0xa0aaa0a0a0aaa0a0,w126,w137,w152,w207,w229,w244],[w101,w114,w137,w152,w207,w229,w244],[w101,w126,w137,0xeceeeceeeceeecee,w152,w207,w229,w244],[w101,w126,w137,w152,w199,w207,w229,w244],[w101,w126,w137,w152,w199,w229,w244],[w101,w126,w137,w152,w207,w229,0xffffa0aaffffa0aa,w244],[w101,w126,w137,w152,w207,w229,w239,w244],[w101,w126,w137,w152,w207,w229,w251],[w101,w126,w137,w152,w207,w229,w257],[w102,w126,w137,w152,w199,w207,w229,w244],[w102,w126,w137,w152,w207,w229,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 978) (nx := stop_x_6) (decHints stop_P 2252 [0x40e0446680446161,0x48a0df06161db50f,0x7e65e10330e12e64,0x58783df0cb0133e1,0xf113df213dfcbcb0,0x34df44cb4013df50,0xb1df43d49113dfd,0x3441213df0dbb0f,0x8830efb4e3883df0,0xeb15e34fbfb013df,0x216161446c0df00e,0x50e0442e80054420,0x1614441f6161550f,0xbcb49cb446144718,0xdf0ebd0e404eb01c,0x770dfbdbe47bd770,0x1cb11e48e2df443e,0x811e0313df69b202,0x50f1eeb0ebeb4844,0x23df0eeb50f0e800,0xf713df44ebeb4bf0,0xffb4671df813df98,0xb50feb50f4fb913d,0x513df8f0df413dfe,0x449b9b120018f0df,0x13df4613df4413df,0xe422d63f0e2d1e47,0x4382df443e63f2dd,0x3f913df63f49e2df,0xf0e46120014463f6,0xb17e0df7e0dfa13d,0xcb1c13df69b4b21c,0xa6fa6f130e1b0df1,0x11632e1211371cb1,0x2df6e3ef0dfe13df,0x1f13df4461200151,0x3df0023df4461200,0x813df0448f13df71,0xd4e43d3d0ecb4481,0x3d1e4913df0e43d3,0xf4482df3e43d3d44,0xe1441b1df4aabe2d,0x4fbfb413df14efb2,0xf333efb5e30ea8e3,0xe34fbfb513df771d,0x3df1001001e10eac,0x22331e184e3448a1,0x18e34430033001e3,0x316e31e66e81e300,0x613df10e01001e13,0xe4b20023316e3448,0x4b449e824b3a0df0,0x20e89b9b3e3a0df,0x9b3e8c9efb4e1b20,0xf0e2d1e4fbfb1b1e,0x90df2d9e422d590d,0x4e1b3e40e2df42e5,0x1b0e41b443e1bae4,0x6b5e1b5e9c0e6b4e,0x4b0fc2813e6b773e,0xe4bfcab3df2744b,0xdf3311221e1223df,0xe30f31ebc1e3923,0x34df0b36cc4df5e3,0xf723df87fc5f6316,0xe8b93e8b69b1623d,0xdf0e47e8b9e4df2,0x723df2e8b6e9be69,0x3e36e11e8b2e41b4,0x2205302e303323df,0xdf1acfacfa23df11,0x23df331633ce1311,0xf22111eacf2e3834,0x1b23df3e1acfc23d,0xc220e4b0df2ebc0e,0xc4b0df2ebc3112eb,0xc16fbcbcf23df5eb,0x23dfbcbc1e4b0dff,0xeeb10ebce23dffcd,0x3c0e11edd40e4b00,0xdebdd1ddb54df10e,0x4b0edd122dfdd5ec,0x3cecdddd033dfdd4,0x2b2b42f02b0ddf5f,0xe7d01e2b01e7b3e0,0x3df00110e0124df0,0x33df01e7b007cf53,0x7d607bcb2df3c3c2,0xd2216524df66117d,0xb020289f633df5ec,0x1105c169b6ec61e9,0x5c15bc42df0334df,0xf15b7cf0434df110,0x816ec2b60f10f64d,0xdf0e0b4b4b02110,0xecf80dff80df3e8a,0xdff80df0b0b3321e,0x3df0b44bfdfd2f80,0xec0b0ef80df40b73,0xf80dff80df8a0df,0xdf0eeb17833df311,0xb311ea4df03c4534,0xb21e3c16be7f3ebe,0x3c0eec0e840e4b0e,0x22e3c1ddd54df10e,0xb0eddcafdd5ecdeb,0x3cec4fb933dffb44,0xb31101fa4dfddf5f,0xf06b6b361df03ebe,0xcf3131102c10b4d,0x1606b333df6b73f0,0x1e0b0e4bab3df121,0xc21eecf80dff80df,0x80df0b0b3fdfd0ee,0xdfd4bfdfd2f80dff,0xf8a0dffdfdb33dff,0xbf80dff80df8a0d,0xc33df311315fec0b,0xdf0b8af6312c3113,0xb3dfbd7e460b7333,0x4bd4bd2e40e76e4b,0x2e4733df4bde2f4e,0xbdde4bdcdcd833df,0x70df3e4bd448e4df,0xf4ad2dfbdbd741e7,0xbd933dfbd0e4de2d,0x2e4a33df4bd4e4bd,0xe2fe2f5e9c6b0e9c,0xcd0ee2f6b2e770df,0x775e6be2fe2fcd5b,0xb8bcb3df6e8b3e6b,0xbbee2f0e47e8b0b8,0xdc33df1e0bb33df0,0xf33002fe0bbd13fb,0xc11e3c1001cdd33d,0xc5c05500110e30e5,0x331e5ccde33df225,0x22cd243df2216610,0x110e6c0dfcd043df,0xd2219e1df624df16,0x4b2e12df443df5ec,0xd643dfadf33df4b2,0x3df3c380df380dfa,0xdf15e3c4b4b1cd14,0x3df5ecd22185fe54,0xad44b24b2622df54,0x43df3cec4ad743df,0x32e21e07b0f7fcd3,0xe20e031e05e22e,0xd43df0221e00e23e,0xcd020033cd03e200,0xf943df7b3302cd22,0xdf8cd153df31d14d,0xc0df553df335c753,0xcd207b2201007b30,0x11661613c0e30e0,0x35ce8f5c0e43df3c,0xc5c0111b4df353df,0xfb2df753df5cfaf5,0x323df611607b3c33,0xe0f43df3c8b3df11,0xe01e3110e07bf7f4,0xd053df323e300310,0x4df3633620029e3c,0x70df4e7b1e3fbff5,0xd0e7b68f7b770df7,0x3dff52df553df00c,0x333e2df7bdb2df15,0x64df26e4cdcd7b7b,0x2df0e45e00e2f8f0,0xecd0e4d43df4492,0x2df253df0e4653df,0xe4053dfee2df4eb,0xe30e5c161161001,0x2e5c00225c3e7b11,0x35c5c353df0e1330,0xccd253df225c5c1e,0x11661335c5c3c0e5,0x9b3df11423df0e5c,0xc5c1e0c0df3110e3,0xc3c0c0df653df225,0x3591df453df1e5c3,0x1e5c00e5c1e31e13,0x11001ae09e1331e0,0x162e07b33001e100,0xe05c5e00e36e5c61,0x33e1331e5c00e5c1,0xe39e109b4e1001e,0x69b0e14e8b334b4b,0xb334b4b37e1661e1,0x3e18b30f116610e8,0xe32a3df4b4b08166,0xb3df4b3a3df4b4b1,0xd000c3df684df336,0xf1eab00b51df200c,0x3e05eab994df784d,0xab1e07eab5e4abab,0x4e0aa0e0664df0e0,0xd71dfc71df2e08cf,0x3df76e4563df52e0,0xdf582df0a62df746,0xd1e0cdcd0c2df363,0xe25e30e14e31e10c,0xf7b7b5e32e22edb3,0x15e321e37b7b943d,0x34a3df33113e3221,0x42331ebc33bcbc11,0xe09f3df6e0bc4e34,0x3df421e0e63df07f,0x73df2682dfde417,0x62e0f63df01c2df2,0x2380df573df22ec1,0x73df2214b4b373df,0xb4b1473df2380df6,0x31132218815eec4,0x4b2d90dfd90df055,0xdf46d873df6d44b2,0xf8e0dfecd90dfd90,0xec4b4b1d90dfd90d,0x221eec0ed90df11e,0xd90df1e380df3113,0x773df4b24b2d90df,0xdf380df6d973df6d,0xdfd90df8e0df8e0,0x22161e1c6f0eecd9,0xc73df3411dfe73df,0xd0df083df228b1e1,0x335e1d1fd73df37,0x50e35a3df0030e10,0x7d0dff73df221105,0x8b33ae134e17d0df,0x60b0b0e36a3df883,0xe17d0df183df2211,0x600fe1be60ffe137,0x222eab0be120035e,0x83df2212eab283df,0x1006e32113383df4,0xf583df22e30550e3,0xe2b1161e01e3a53d,0xdfda0df2e2b1136,0xe1333e2b02b2b0da,0xe144227e81e10335,0xe36c0df3e31e200f,0xdf3305b0fb0f300a,0x9883dfc0fb0f1783,0x1b283df005e1b0e2,0xb4c21e1ba4fa4f2e,0x6330e12e20e4c3ea,0x30e50e34e2b00331,0x66330e19e21e300,0x7e2330e05503e37e,0xe20e020556e2b1e0,0x20e0983df3e20e00,0x127d10229144df62,0xb2093df983df0510,0x9d7d55882c84f002,0xa0df0d0dfa83df0e,0xfb83df0d0dda0dfd,0x3dfd83df0d0d0d0d,0x3df002e0df83df31,0xaf94df3220d0dfc8,0x69b683df1126100d,0xe83dfd83df0242f,0x9b9b2144df0e22b0,0x483df2bf94df5e2b,0xe7b227b7b202b2b,0x8e40e22ba83df1e2,0x4170df02583dfaa2,0xb83df3e2b0e0220e,0x93df33050110012b,0xa1df593df2693df2,0x131001e266110e23,0xda0df20020e52031,0x3e232133df0e2]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w103,w126,w137,w152,w184,w207,w229,w244],[w103,w126,w137,w152,w207,w229,w244],[w103,w126,w152,w184,w193,w207,w229,w244],[w103,w126,w152,w193,w207,w229,w244],[w105,w126,w137,w152,w207,w229,w244],[w105,w126,w152,w193,w207,w229,w244],[w106,w121,w137,w152,w207,w229,w244],[w106,w121,w152,w193,w207,w229,w244],[w106,w126,w137,w152,w199,w207,w229,w244],[w106,w126,w137,w152,w207,0xffa8ffa8ffa8ffa8,w229,w244],[w106,w126,w137,w152,w207,w229,w252],[w106,w126,w137,w152,w207,w229,w257],[w106,w126,w152,w193,w199,w207,w229,w244],[w106,w126,w152,w193,w207,0xffa8ffa8ffa8ffa8,w229,w244],[w106,w126,w152,w193,w207,w229,w252],[w106,w126,w152,w193,w207,w229,w257],[w106,w137,w152,w207,w218,w229,w244],[w106,w137,w152,w207,w229,w257],[w106,w152,w193,w207,w218,w229,w244],[w106,w152,w193,w207,w229,w257],[w107,w126,w137,w152,w207,w229,w244],[w107,w126,w152,w193,w207,w229,w244],[w107,w126,w152,w207,w229,w244],[w110,w126,w137,w152,w207,w229,w244],[w110,w126,w152,w193,w207,w229,w244],[w111,w114,w126,w137,w152,w199,w229,w244],[w111,w114,w137,w152,w207,w229,w257],[w111,w126,w137,w152,w199,w207,w229,w257],[w111,w126,w137,w152,w202,w207,w229,w244],[w111,w126,w137,w152,w207,w229,0xffffffffaa000000],[w111,w126,w137,w152,w207,w229,w254],[w111,w126,w137,w152,w207,w229,w255],[w111,w126,w137,w152,w207,w229,w257],[w111,w126,w137,w152,w207,w229,w258],[w111,w126,w137,w152,w207,w229,w261],[w111,w126,w137,w152,w207,w241,w244],[w111,w126,w137,w152,w217,w229,w244],[w111,w126,w137,w152,w225,w229,w244],[w111,w126,w152,w193,w207,w229,w244],[w111,w137,w152,w182,w207,w229,w244],[w111,w137,w152,w207,w216,w229,w244],[w113,w123,w137,w152,w207,w229,w244],[w113,w126,w137,w152,w205,w207,w229,w244],[w113,w126,w137,w152,w205,w229,w244],[w113,w126,w137,w152,w207,w229,w244],[0xaa00a000aa00a000,w126,w137,w152,w207,w229,w244],[w114,w121,w126,w137,w152,w199,w229,w244],[w114,w121,w137,w152,w207,w229,w257],[w114,w122,w137,w152,w207,w229,w244],[w114,w123,w137,w152,w207,w229,w244],[w114,w126,w137,0xddff0000ddff0000,w152,w207,w229,w244],[w114,w126,w137,w150,w152,w207,w229,w244],[w114,w126,w137,w152,w154,w207,w229,w244],[w114,w126,w137,w152,w157,w207,w229,w244],[w114,w126,w137,w152,w157,w229,w244],[w114,w126,w137,w152,w159,w229,w244],[w114,w126,w137,w152,w164,w229,w244],[w114,w126,w137,w152,w168,w207,w229,w244],[w114,w126,w137,w152,w173,w207,w229,w244],[w114,w126,w137,w152,w184,w207,w229,w244],[w114,w126,w137,w152,w190,w207,w229,w244],[w114,w126,w137,w152,w193,w199,w229,w244],[w114,w126,w137,w152,w199,w207,w239,w244],[w114,w126,w137,w152,w199,w207,w241,w244],[w114,w126,w137,w152,w199,w219,w229,w244],[w114,w126,w137,w152,w199,w222,w229,w244],[w114,w126,w137,w152,w199,w229,w254],[w114,w126,w137,w152,w199,w229,w257],[w114,w126,w137,w152,w199,w229,w258],[w114,w126,w137,w152,w199,w229,w261],[w114,w126,w137,w152,w199,w239,w244],[w114,w126,w137,w152,w199,w241,w244],[w114,w126,w137,w152,w202,w229,w244],[w114,w126,w137,w152,w205,w207,w229,w244],[w114,w126,w137,w152,w205,w229,w244],[w114,w126,w137,w152,w206,w207,w229,w244],[w114,w126,w137,w152,w206,w229,w244],[w114,w126,w137,w152,w207,w222,w229,w244],[w114,w126,w137,w152,w207,w229,w239,w258],[w114,w126,w137,w152,w207,w229,w241,w254],[w114,w126,w137,w152,w207,w229,w241,w257],[w114,w126,w137,w152,w221,w229,w244],[w114,w126,w137,w152,w222,w229,w244],[w114,w126,w137,w152,w225,w229,w239,w244],[w114,w126,w138,w152,w207,w229,w244],[w114,w126,w152,w184,w193,w207,w229,w244],[w114,w126,w152,w190,w193,w207,w229,w244],[w114,w126,w152,w193,w199,w207,w229,w244],[w114,w126,w152,w193,w199,w229,w244],[w114,w126,w152,w193,w207,w229,w254],[w114,w126,w152,w193,w207,w229,w257],[w114,w137,w152,w182,w199,w229,w244],[w114,w137,w152,w182,w207,w229,w239,w244],[w114,w137,w152,w193,w207,w229,w257],[w114,w137,w152,w199,w216,w229,w244],[w114,w137,w152,w199,w229,w257],[w114,w137,w152,w207,w229,w239,w257],[w114,w137,w152,w207,w229,w241,w257],[w114,w152,w193,w207,w229,w257],[w115,w121,w137,w152,w207,w229,w244],[w115,w126,w137,w152,w193,w207,w229,w244],[w115,w126,w152,w193,w207,w229,w244],[w116,w126,w137,w152,w193,w207,w229,w244],[w116,w126,w137,w152,w199,w229,w244],[w116,w126,w152,w193,w207,w229,w244],[w117,w126,w152,w193,w207,w229,w244],[0xaa880000aa880000,w126,w137,w152,w207,w229,w244],[w118,w126,w137,w152,w199,w207,w229,w244],[w119,w121,w137,w152,w207,w229,w244],[0xaaa00000aaa00000,w126,w137,w152,w207,w229,w244],[0xaaa0a0a0aaa0a0a0,w126,w137,w152,w207,w229,w244],[w120,w126,w137,w152,w199,w229,w244],[w120,w126,w137,w152,w207,w229,w239,w244],[w121,w126,w131,w137,w152,w207,w229,w244],[w121,w126,w137,0xdd00ff00dd00ff00,w152,w207,w229,w244],[w121,w126,w137,w145,w152,w207,w229,w244],[w121,w126,w137,w147,w152,w207,w229,w257],[w121,w126,w137,w152,w164,w207,w229,w244],[w121,w126,w137,w152,w165,w207,w229,w244],[w121,w126,w137,w152,w167,w207,w229,w244],[w121,w126,w137,w152,w168,w207,w244],[w121,w126,w137,w152,w184,w207,w229,w244],[w121,w126,w137,w152,w193,w207,w229,w257],[w121,w126,w137,w152,w199,w207,w229,w257],[w121,w126,w137,w152,w207,w213,w244],[w121,w126,w137,w152,w207,w217,w241,w244],[w121,w126,w137,w152,w207,w241,w255],[w121,w126,w137,w152,w207,w241,w257],[w121,w126,w137,0xf0faf0f0f0faf0f0,w207,w229,w244],[w121,w126,0xcceecccccceecccc,w152,w207,w229,w244],[w121,w126,w139,w152,w207,w229,w244],[w121,w126,w152,w184,w193,w207,w229,w244],[w121,w126,w152,w193,w207,w217,w229,w244],[w121,w126,w152,w193,w207,w229,w255],[w121,w126,w152,w193,w207,w229,w257],[w121,w126,w179,w193,w207,w229,w244],[w122,w126,w137,w152,w207,w229,0xffffffffaaaa00aa],[w122,w126,w137,w152,w207,w229,w257],[w122,w126,w137,w152,w207,w229,w258],[w122,w126,w152,w193,w207,w229,w244],[w122,w137,w152,w182,w207,w229,w244],[0xaaaa0202aaaa0202,w126,w152,w193,w207,w229,w244],[w123,w126,w137,w152,w207,0xffaaff88ffaaff88,w229,w244],[w123,w126,w137,w152,w207,w225,w229,w244],[w123,w126,w137,w152,w207,w229,w256],[w123,w126,w137,w152,w207,w229,w257],[w123,w126,w137,w152,w207,w229,w258],[w123,w137,w152,w181,w207,w229,w244],[w123,w137,w152,w182,w207,w229,w244],[w123,w137,w152,w207,0xffaaff88ffaaff88,w229,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 978) (nx := stop_x_6) (decHints stop_P 3116 [0x93df1e10f0bec081,0x3ec1e20020e12e2c,0x4b0e20020e520311,0xe26dd93df6d224b,0xfa93df1e2211dffc,0x10f0becbc6fdfd0b,0x3ec2bc4e2e93df1e,0xb0e29920e0b22311,0x226df93df6d224b4,0xfb93df02ffc1e2fc,0x11662e34e1fdfd48,0x30e51e3a73df003,0xe1bbbb336e13e20,0xe0b1e3b73df880e3,0x3e12be10e2119930,0xb33ea3df0e3111e2,0x39bda3df9b0e34b4,0x2e21e128e18b8b2e,0x34b4b3110e25b3df,0x6e330f3b3df30f0e,0x3df32a94df318b8b,0xa3dfc7f2605310a9,0xb69b17a3dfc0f61a,0x9b4e9416205ec224,0xf1b1b2573df5523e,0xb26d6d0e23e9e73d,0x4e921e9b921e90e9,0x424e9f73dfaa27e4,0xe41e2960df960df,0xdf321e49220e4242,0xb310bb93df32dc4,0x3df0b3dfb5f28bab,0x22930fc0fdaf129a,0x294e26d1e10f0bec,0xdf1b1b2673df0b0b,0x6d6d2990e2992083,0x4f922920e90e30f2,0xdf44244e230f30f0,0x992183df1b1b2773,0xb6d6d28b8b2992e2,0xf922420e8b1b1b28,0x9b6ec0e4b21e8b12,0x64b119a0df9a0df6,0x96633220e9a0df1e,0xd93df221e960df2e,0xb1b2873df373df44,0x5e960df4e9c73df1,0xee50df94e960df99,0xa3df2e41b4aa3dfb,0xfec0e4b2661b44b,0xb1e9a0df668b30f3,0x8b8b332266f3f2e4,0xd6df93df20e8b1e2,0x1b1b2973df473df6,0xdf960df1e9d73df,0x935f5e9bee50df96,0x1b0b3df1e9fb0df9,0xb6d6d1b3df2e6d1b,0xdf3e35ed60df1e11,0x10e616e62e3032a3,0x337e11e62e16160e,0xb12e8b2e3833a3df,0xe1bc16b3df1e13e8,0xbc31a3df6638e8b2,0x60dfd60df5e8b2e3,0xc113bed60dfbe8bd,0x1124e65e8b1313eb,0xb63b0df4e63113ec,0xf3b0df66bb3df664,0xb0df0e6ecec63b0d,0x121e62e8b13b0df3,0x3b0df2e8b3113ec1,0xbcb3df8b8b4b4b66,0xf3b0df3b0df668b8,0x3f166a2fececab3d,0xe27bfb3df0e05008,0x200d43df02e20e40,0xe20e0220e4273df0,0xf2e20e022e63df00,0x1f0053df1e0fb3d,0xb03c046f0fb3df20,0x7b5e30e22c3df307,0xe02e20e4ce20e00e,0xe00e7b5e3ce2a020,0xe02e20e4ae23e30,0x202200220e401f02,0x735e7b5e35e20e02,0xe7b6e37b308e28c,0xc2e2be31e7b330e0,0xdf00e20e34e23e33,0xe20e0ce25e300c63,0xe24d4df2e21e306,0x9930e0b1e35c2e31,0xe20e00e2114e32e2,0xbe300b63df0303b,0x3c2e26110e20030e,0x29bd24df9b223113,0x3df0c224b4b0e299,0x3c01e0c3e20c0cbc,0x4b4b9c3df2e10ffb,0x16f1df474df11eeb,0xc4c3df93113dddd,0xdf8c3df1e0c294df,0x5c3dfdd4b4bdd132,0xfebfc0c0cac3df0c,0xc6c3dfd72df7c3d,0x1103c2e20110e22e,0x4b4b0e20020e5200,0x3e20c0ccc3df0c22,0x53e33c5e30e21e0c,0x5001e17e20030e,0x2000e22e0dbdc3df,0x1e45f0df00e20e02,0x200d43df020e03e2,0xe0dc3df2e20e0220,0xa02e20e022002013,0xe0c6e255022000e2,0x62e2611220110e21,0x29be24df9b223113,0xc4e20e522000e299,0x600e4222eeb11e0,0xb20ab5b1301ec3df,0x5b20a5b13012c5b5,0xb12012c5ba82df5b,0xc3df288fc2b2bab2,0xf0df0d3df002b2bf,0x2b1d3df0060f60fd,0xf60fdf0df2b1f3df,0xe60f552df6e3df60,0x60f8e0552cd62df3,0xf60f60f0551e060f,0x60f060f452df7e3d,0xc60f055060f5c2df,0x4e2000e20e021e02,0x73e2003f3df00e20,0x2790f120177e42df,0x220211776fc5f3df,0xc7f3dfd63dfa64df,0xc0112813d3df076f,0x113cb10e0b2044e,0xcbcb2cf3df9084df,0xfebdf3df610a93df,0x50f50f5e3df50f50,0x50feb484401189b,0xeeb0e6b2a6b0122,0xdf50f104dfe04df0,0xf0e1d2f50f50fdd3,0x34f0881dff04dfd8,0x72df2cce3df204df,0x3d0df2e3df6c2df2,0xe42bf0e40e0502c,0xe02cf1e00c0e00c,0x8e3df0550e0281df,0x3dff62df0e3df0e4,0x3e41e2df42c2df6d,0xe0a0e426f0e4000c,0xa0f1e4fa0df0e0a0,0x1df0e0fb3df094f0,0xe00c0dc3df0e038,0x2df1e3df2e49e3df,0x2df43c2df7d3df07,0xfbfb55445bf3e4fe,0xc0e011000e102c2c,0xe7b481df7b7b02c2,0x3df4d3df2c2c0550,0xfb55bbf4e52e2c41,0xaa00a2e7b93f7bfb,0x81df2e7b96f7b0e0,0xae3df0550e7b08f5,0xdf9bdd3df9b062df,0x90f513df5d3df013,0x3df172df90f2e3df,0x55d03df54c2df8d,0x4df50f50f0eeb880,0xeb0ebeb11602df57,0x29faf3df50feb440,0xc450f50f18fff3df,0xbeb50f0c0c304df0,0x4d3dfbd2df1e50fe,0xb6b0e0c5d3df880c,0xf0110112c2ccbcb6,0xf004df2c2c0c6d3d,0x6b404df6b7d3df9a,0x2ceb2cebeb2c2c0c,0xc8d3dfeb2a1df2c,0x4e20e00e12200200,0x5e200504df00e20,0x848820443c01121e,0xb109f674df18110e,0xdf0c4931133c02ee,0xf9fbf3df1e0c394,0xc0c604df0c404b4b,0xfe72df4e3dfebfc0,0xa6b01132e0c9d3d,0x2ccbcb6b6b00e6b2,0xcad3df1100e102c,0x461df0704df02c2c,0xc6b804df6bbd3df0,0xc0e5cd3df04e2c0,0xb9cfab6b0113a3f1,0x82df2cde3df6b206,0x44011219b052c2cb,0xdf09d3df4d3df402,0x3df6ba0200e25b01,0xd0200e26bad3df6d,0x7d3df0200e29c9c1,0x1df0e02c7e0bd3df,0xd3df2c2c0550e0b4,0x6b03e53e2c613dfe,0xdf0e3df001cf2c6b,0x99f2c07f2c2c3d0,0xb1e3df047f0014df,0x3df3d0df6b114df6,0x2df0e2cee3df2c5e,0xdf00e2c7c2df2c27,0x402023d0df0e53e3,0xe2500fd3dfed3df,0xc2231133c2e2cb11,0xb4b0e21e0c8b4df0,0xe20c0c214df0c224,0xbec0ebc1121e0c3,0x23df331130b1e10f,0x3113314df94c4dfd,0x3df0b0b28bab0b31,0xc2c0b0bbcbc0b2de,0xe18be23dfb93df2,0xe0df8e3dfbc11bc6,0x1df8b414df62c2c4,0x514df0b9e3df8ba8,0x3df2cebeb4e0df0b,0xf50f3e2cee3dfce,0xf30f0bae3df0b0b5,0x20e4244e24e0df30,0xb0b2e40e290e424,0xe20e48e3df0e21e4,0xf0df0e42420e4244,0xb420b0b0e4242e24,0xe3df440e23e42428,0xaf3df2c2c5e00e49,0xf0e03e2c02c713df,0x201e7b0e0550e006,0xbf3dfaf3df4020,0x2d2dd93df2d2e4db,0xe42d42d2e40e29e4,0xccf3df1e40e51f4,0xe4df3df1e42d0c,0x4df6162df414df7e,0x3dfff3df213df6e0,0xf0572df7f04df781,0x7b8c2df004df9a2d,0x552e01e7b1e083f0,0xb3df076f0a0f1e40,0xc00fb3df000c00f,0xfdf3df45f63df0e0,0xdf4a0f262df4514d,0x4df0c4113df4104,0xe563f913df63f0c3,0xf114df204dfa0f2,0xca0f672df472dfa,0xc2df9c2df0c404df,0xb1df8e51f2df2e5a,0xccc3df0c2e43e55,0x41e63f3e42d2e40c,0xcd2df0c0c2d82df4,0xc304df0c42f2df4,0xe40c0c604df0c40c,0x9c9c2e4c04df40c4,0x51f6b073df0200e2,0xe51f6b6b2e63f51f,0xc6b51f51f0c5b0c1,0xdf0c6b0c0c404df0,0x6b221e6b00c0c804,0x3df424f93df2e23e,0x73df442428b8b4f2,0xf1e0bde51f0e40b1,0xf4e0b2db2f2d314d,0x3e30e0be0b514d,0x26e35501e30e04e2,0x114e280e40112611,0x29922e0b31132ebc,0x61e28221e0b33882,0xe30060112a3df611,0x30e030010e010e01,0x21120dbdb0ae3003,0xebc113a3df0e11f2,0x61e8b11f3ebc1130,0x14e28b8b331e11f6,0x22e0b3113623efc1,0x8220b0b4ebc0e299,0x7e10e0b614df1e2,0x8806e21e055034e,0x2af2914df0500eeb,0xe09e19714df814df,0xe24e355031e01e10,0xe21e055033e05e30,0x30e53e33c115e39,0x100112c088005e20,0x5500b81df02c1e0,0x2ca13dfb14df2c2c,0x24401121605001e,0x5c500c14dfb14df4,0x3c3c11863df2b33,0x4b60609044df3303,0xdf4229244dfe43df,0x17d77ba4df022511,0xcda4dff14df107b7,0x3df654df330105c5,0x330105c5c1b4df96,0x1d14dfa63dff54df,0xdf81be75e313e31e,0x4b323df4b4b312b4,0x4df4992190bf43df,0xb2aba23df9921b3b,0xf20a053df2e0402c,0x2e3226b1df0dc3d,0xe20e313e30e00e30,0xa332153df2e23c37,0x2e20e32e20e301e3,0x229c9c21ea2253df,0xa29c9c22a0e20e9c,0xe055033e05e32e2,0x34e07e17e2001e3,0xe07e16e24e10e055,0xe10e04e10e055034,0xdf4b4b315d4df007,0x53df4bb23df4b423,0xb5c332b6d4df90b4,0x59f0e28d4df2e280,0xb0e3553df0b0b2e3,0x2e30e20e321e38b8,0x992cc0e29d4df2e2,0x244653df442c23df,0xe20e8b28b0e2abab,0x32e18b8b1e2428b0,0x1e3753df36d4df2e,0x1e31ebcf8d4dfbcf,0xecb0e22e31e2112,0xb7b20e02e7b002e2,0x7b22aa1e27b7b227,0x2e20e40e2aa1e27b,0x2200220e4a024e0,0xe7b7e1aa1e20022a,0xe217b7b21e18c72a,0x2bd4df220e17eab0,0x20e15c5c8832e10e,0x33df2112eab0e0b2,0x1e08e10eab0e2112,0xab1e01003e2112e2,0xdf8835e16330e10e,0xeab30e0b331e1843,0x53c222e10e21e11,0x3df000e2446160e2,0x23e9446260e20595,0x21e94ea243df552e,0xe9b229ea9badad2e,0xe24e94e42e23e920,0x7e120e4224ea0e42,0xe5221e1343df002,0x221e19badad28e8c,0x22e8c0e9b034df9b,0x21e12e212443df4e,0x1df4b4b0e2092df2,0x9bf24df9b221e19e,0xe212543df21e1992,0x6221e16261e21e12,0x3c0e4b290e6034df,0xb12e7d10f10fadad,0xf0e10fadea2df4b4,0x5e69]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w123,w137,w152,w207,w218,w229,w244],[w123,w137,w152,w207,w225,w229,w244],[w123,w137,w152,w207,w229,w256],[w123,w137,w152,w207,w229,w257],[w123,w137,w152,w207,w229,w258],[w124,w126,w137,w152,w207,0xffaaffa0ffaaffa0,w229,w244],[w124,w126,w137,w152,w207,w229,0xffffffffaaaaa0a0],[w124,w126,w137,w152,w207,w229,w257],[w125,w126,w152,w193,w207,w229,w244],[w126,w127,w137,w152,w199,w207,w244],[w126,w127,w137,w152,w207,w241,w244],[w126,w127,w152,w193,w207,w229,w244],[w126,w128,w137,w152,w207,w229,w244],[w126,0xaaffa0f0aaffa0f0,w137,w152,w207,w229,w244],[w126,w130,w152,w193,w207,w229,w244],[w126,0xabab0000abab0000,w152,w193,w207,w229,w244],[w126,w131,w137,w152,w207,w229,w244],[w126,w136,w152,w207,w228,w229],[w126,w137,0xccffccff88aa88aa,w152,w207,w229],[w126,w137,w140,w152,w207,w229,w249],[w126,w137,w143,w152,w199,w207,w229,w244],[w126,w137,w143,w152,w199,w229,w244],[w126,w137,0xe0eee0eee0eee0ee,w152,w207,w229,w244],[w126,w137,0xee000000ee000000,w152,w207,w229,w244],[w126,w137,w146,w152,w199,w229,w244],[w126,w137,w147,w152,w207,w229,w255],[w126,w137,w150,w152,w207,w229,w257],[w126,w137,w151,w152,w207,w229,w257],[w126,w137,w152,w153,w207,w229,w257],[w126,w137,w152,w154,w207,w229,w257],[w126,w137,w152,0xf0f0ffffa0a0aaaa,w207,w229,w257],[w126,w137,w152,0xf0f0fffff0f0fafa,w207,w229,w257],[w126,w137,w152,0xf0f50000f0f50000,w207,w229,w244],[w126,w137,w152,0xf0fa0000f0fa0000,w207,w229,w244],[w126,w137,w152,w155,0xfcfefcfefcfefcfe,w207,w229,w244],[w126,w137,w152,w155,w199,w229,w244],[w126,w137,w152,w155,w207,w229,w239,w244],[w126,w137,w152,w155,w207,w229,0xfffff0fafffff0fa,w244],[w126,w137,w152,w156,w199,w207,w229,w244],[w126,w137,w152,w156,w207,w229,w244],[w126,w137,w152,w157,0xfaffaaaafaffaaaa,w207,w229,w244],[w126,w137,w152,w157,w199,w207,w244],[w126,w137,w152,w157,w207,w229,w257],[w126,w137,w152,0xf0ffa0aaf0ffa0aa,w207,w229,w244],[w126,w137,w152,w158,w207,w229,w244],[w126,w137,w152,0xf5000000f5000000,w207,w229,w244],[w126,w137,w152,0xf500f000f500f000,w207,w229,w244],[w126,w137,w152,w164,0xfdccfdccfdccfdcc,w207,w229,w244],[w126,w137,w152,w164,w199,w207,w229,w244],[w126,w137,w152,w164,w207,w229,w239,w244],[w126,w137,w152,w164,w207,w229,0xfffff500fffff500,w244],[w126,w137,w152,w164,w207,w229,w249],[w126,w137,w152,w164,w207,w229,w257],[w126,w137,w152,w165,w207,w229,w244],[w126,w137,w152,0xf5c4f5c4f5c4f5c4,w207,w229,w244],[w126,w137,w152,0xf5f00000f5f00000,w207,w229,w244],[w126,w137,w152,w166,0xfdfcfdfcfdfcfdfc,w207,w229,w244],[w126,w137,w152,w166,w199,w207,w229,w244],[w126,w137,w152,w166,w207,w229,w239,w244],[w126,w137,w152,w166,w207,w229,0xfffff5f0fffff5f0,w244],[w126,w137,w152,w167,w207,w229,w244],[w126,w137,w152,w168,w207,0xfff5ff00fff5ff00,w229,w244],[w126,w137,w152,w168,w207,w229,w249],[w126,w137,w152,w168,w207,w229,w257],[w126,w137,w152,w168,w207,w239,w244],[w126,w137,w152,0xf5f5c4c4f5f5c4c4,w207,w229,w244],[w126,w137,w152,0xf5f5f500f5f5f500,w207,w229,w244],[w126,w137,w152,w173,w207,w229,w244],[w126,w137,w152,0xf5fff0f0f5fff0f0,w207,w229,w244],[w126,w137,w152,0xf8faf8faf8faf8fa,w207,w229,w244],[w126,w137,w152,0xfa000000fa000000,w207,w229,w244],[w126,w137,w152,0xfa00f000fa00f000,w207,w229,w244],[w126,w137,w152,w176,w199,w229,w244],[w126,w137,w152,w176,w207,w229,w239,w244],[w126,w137,w152,0xfaf00000faf00000,w207,w229,w244],[w126,w137,w152,w177,w207,w229,w244],[w126,w137,w152,w178,w199,w229,w244],[w126,w137,w152,w178,w207,w229,w239,w244],[w126,w137,w152,0xfafa00fafafa00fa,w207,w229,w244],[w126,w137,w152,0xfafac8c8fafac8c8,w207,w229,w244],[w126,w137,w152,w179,w207,w217,w229,w244],[w126,w137,w152,w179,w207,0xfffafff0fffafff0,w229,w244],[w126,w137,w152,w179,w207,w229,w255],[w126,w137,w152,w179,w207,w229,w257],[w126,w137,w152,w179,w207,w229,w259],[w126,w137,w152,w180,w207,w229,w244],[w126,w137,w152,w181,w207,w229,w244],[w126,w137,w152,w182,w199,w207,w239,w244],[w126,w137,w152,w182,w205,w207,w229,w244],[w126,w137,w152,w182,w205,w229,w244],[w126,w137,w152,0xfafff0f0fafff0f0,w207,w229,w244],[w126,w137,w152,w183,w184,w207,w229,w244],[w126,w137,w152,w183,w207,w229,w244],[w126,w137,w152,w184,w199,w207,w229,w244],[w126,w137,w152,w184,w199,w229,w244],[w126,w137,w152,w184,w207,w229,w257],[w126,w137,w152,w184,w218,w229,w244],[w126,w137,w152,w186,w207,w229,w244],[w126,w137,w152,w187,w207,w229,w244],[w126,w137,w152,w188,w207,w229,w244],[w126,w137,w152,w190,w207,w218,w229,w244],[w126,w137,w152,w190,w207,w229,w257],[w126,w137,w152,w191,w207,w229,w257],[w126,w137,w152,w193,w199,w207,w229,w257],[w126,w137,w152,w193,w207,w228,w229,w257],[w126,w137,w152,w193,w207,w229,w245],[w126,w137,w152,w193,w207,w229,w254],[w126,w137,w152,w193,w207,w229,w255],[w126,w137,w152,w193,w207,w229,w261],[w126,w137,w152,0xfdf0fdf0fdf0fdf0,w207,w229,w244],[w126,w137,w152,w199,w207,w210,w229,w244],[w126,w137,w152,w199,w207,w216,w239,w244],[w126,w137,w152,w199,w207,w216,w241,w244],[w126,w137,w152,w199,w207,w219,w229,w257],[w126,w137,w152,w199,w207,w222,w229,w257],[w126,w137,w152,w199,w207,w239,w257],[w126,w137,w152,w199,w207,w239,w258],[w126,w137,w152,w199,w207,w239,w261],[w126,w137,w152,w199,w207,w241,w257],[w126,w137,w152,w199,w207,w241,w261],[w126,w137,w152,w199,w215,w229,w244],[w126,w137,w152,w199,w225,w239,w244],[w126,w137,w152,w202,w207,w223,w229,w244],[w126,w137,w152,w202,w207,w229,w257],[w126,w137,w152,w202,w207,w229,w258],[w126,w137,w152,w202,w225,w229,w244],[w126,w137,w152,w205,w207,w229,w257],[w126,w137,w152,w205,w207,w229,w258],[w126,w137,w152,w205,0xffaaeeaaffaaeeaa,w229,w244],[w126,w137,w152,w205,w218,w229,w244],[w126,w137,w152,w205,w224,w229,w244],[w126,w137,w152,w205,w225,w229,w244],[w126,w137,w152,w205,w229,w257],[w126,w137,w152,w205,w229,w258],[w126,w137,w152,w206,w207,0xffaafaaaffaafaaa,w229,w244],[w126,w137,w152,w206,w207,w229,w257],[w126,w137,w152,w206,w207,w229,w262],[w126,w137,w152,w207,w210,w229,w244],[w126,w137,w152,w207,w213,w239,w244],[w126,w137,w152,w207,w213,w241,w244],[w126,w137,w152,w207,0xff55cc44ff55cc44,w229,w244],[w126,w137,w152,w207,0xff55f050ff55f050,w229,w244],[w126,w137,w152,w207,w214,w239,w244],[w126,w137,w152,w207,w214,w241,w244],[w126,w137,w152,w207,w216,w219,w229,w244],[w126,w137,w152,w207,w216,w222,w229,w244],[w126,w137,w152,w207,0xffaacc88ffaacc88,w229,w244],[w126,w137,w152,w207,0xffaaf0a0ffaaf0a0,w229,w244],[w126,w137,w152,w207,w219,w229,w261],[w126,w137,w152,w207,w221,w239,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 978) (nx := stop_x_6) (decHints stop_P 2881 [0x2e64b69b63c0e4b2,0x69f2269bfa2df661,0xad853df4b4b0e25e,0x8c6e1adad14b7e8c,0xdadbc3df2e21e91e,0xe94ea643dff33dfa,0xe82dfadad29cecb1,0x2df9bf24df9b2e1b,0xea1ead1ea5e2df6e,0xdf44cc3df2e21e91,0xcb1e94ea743df043,0x42e1bf82df4429ce,0x3f2df4f2df4034df,0xdad25e11ea1e41ea,0x24df9b21e1143dfa,0xc339eab0dfe8c9bf,0xd33df555e30e2053,0x20ecb6e23e3aa2e3,0x9c23ea0e33df002e,0xe9c22a229c9c229c,0x2e0b1e11e0b7e120,0x221e0b1188112eab,0x3e31e03300302e1,0x3e9c33113309e33e,0x31e8b13c6e33c2e3,0x8b0e35c116e33e8b,0x6601e3c162f6e30e,0xe4df664b0e6942df,0x1b42df874df13e68,0xec66ecaecd23c3df,0xe31013c534df69b,0x3c2e38ecd6e31e9c,0xebc5b0df0ebc2e8b,0x5b0df1bcbc9e4df3,0x30f31130ebc1120e,0xc1e5b0df660e8b2e,0x34e10ebc634dffcf,0x834e1bbbb3318b8b,0x5e10e8b0e3523df8,0xdfbf0df01013113,0x6b53df2b222b2bbf,0xe2b111e3014e2b11,0xb49e3b2e56e3b338,0xf1e501fecb8c4dfc,0x2fb34dfa34df834d,0xf2ecbab2df9b2df7,0xe4990efe4ce5bc2d,0x1bce4284df1e4997,0xe7fe3df3e71e51e,0x2e1b07e34df5e722,0x9b30e10ec0f613e7,0xc0f7e34422cbcb00,0xfe13e0118e39e1,0x30e0be13e01e11e0,0xfe13e02e11e0550,0xcb2e9b0dbdb07e30,0xb9b0e3cb31eacf4e,0x9b2e303244df1e39,0xb0eab5b5b020232e,0xbeded0e1b1e5b2e1,0x2b1e75b5b2e1b5e5,0xdf0e74749790e72b,0x934df7dcb13df344,0x700f00f2b2b004e7,0xb4c4e271b3e7cc2e,0x3df4c5e1b1ecb4ea,0xe03e1bb72df00220,0x5b5b0202a4fa4f20,0x1b5b1e1b1ecb2eab,0xaa2e5b00eded002e,0x2eab5b5b02025b5b,0x5b001e1b2e5b0e1b,0x2021b1b2e5b2e1b,0x5e1b1ecb2eab5b5b,0x3e1b1e5b303df5b,0x1318e7aa2e5b1b0e,0x16e205533be2b633,0x1007e30301163313,0x8220b020030e51e3,0x52c0d342df0d90b8,0xd4df0d6a4df5e0df,0x13df544df880d0d2,0xf49f0d0d7a4df88c,0x984df0e0d49f8a4d,0xdf5005e0df5110d,0x1124b4b64b4b025e,0x4df544df69b7a2df,0xb3225b3d4df50064,0xa4df0f3df3300da6,0xf050110029a4df2a,0x33df4e24a1df844d,0x9f49f221612e2324,0xe52031131000e24,0x160f269b4df33002,0xe37f0df2b2bfc3df,0x10e310e31de3c0f1,0x3df2b1d3df020233,0xb90e2babab2b2b1f,0x5e2b5bde2b42b492,0x202111e007fe15e0,0x2b5e8c2b2b2d3df0,0xa44df11e2b03e1ee,0x305e36331318e711,0x37e030e51e311f7e,0x1e34e03e363312e,0x1e41f770e05503e3,0x7b312c31177ca4df,0x171341f610324df0,0x77b00054df252df1,0x7b2f3df0e7b5e737,0x1b0e70e7be14df7b,0x28e76a0df6a0df76,0x9e700052df1b1b7,0xe0f14df003f3df0e,0xdfaa701e79e40e70,0x54df2201013e0152,0xdf16165c5cc53df7,0xe34e5c11b0df1b0,0xe1003e1330550311,0x1318e71e01e11e0b,0x311f117e303e3633,0x54df66770030e51e,0x4df892df70b4df0c,0xdf0db312c33117ea,0xb42df11713610524,0x13774cdb00d54df,0x5cd53df064df2201,0x2df5ce8f5c16165c,0x11332e5ca6fa6f99,0x711f3384b3305503,0x4df71b5e74f3df1e,0x13df164df79b760d,0x7e722812df008e7d,0xf74749795e75f3df,0x9f008e7e13df264d,0xdf1217b0df3e7221,0xe10eab264df11724,0x36cf34e17b0df630,0xe71176f3df17e73e,0xe1212df006e71e12,0xe09e14e05771e8c1,0x4df2212131e01e11,0xe363312e3e53dfb6,0x43f30550e311f119,0xe31e0163312e37e0,0x22e02e32e07b7b00,0x23e12e211822e13e,0x20e5201e11e81e1,0xe055031e0be36e20,0x30e53e35c9e36e20,0xdf274df882c2c5e0,0x10e010e05e2cf13,0x40112160201e7b2e,0x2db00374df274df4,0x20e055033e09e36e,0x92df6e34d4df335e,0x30e53e35c112e3a,0x3df574df882c2c5e,0xe0100111e2c02c02,0xdf440112160207b2,0x15e07b00674df574,0x28e10e055026e0be,0xf1df0026e12e2116,0x4df0e60e5200e103,0x55c000e3da2df16d,0x55c33da2df7d4df0,0xdf6e38d4df335e20,0x34e2df9c2e3b92,0xc4e20030e53e3fbf,0xe29d4df23b4df0e9,0xc92df0e29c9c2490,0x403df9c0e2fc2df2,0x20e0220aa0f8f002,0xf6e3ad4df335e2aa,0x534e2df9c0e3d92d,0xdf4e2abab2e374f5,0x24e1bd4df1122533,0xe5200e15c5c001e,0x633df22e13e22eab,0x2e92df221e12e212,0xe5200e1085f000e,0xf1a0df18af3df002,0xdbf3df020448274d,0x44dd88374df0202d,0x411dd8c3df1edd11,0x174df1f5ff5f4e14,0x4df0edd1e1dd4b4b,0x31e9c010190edd49,0x37f30552e35c11ae,0xe10f0b0e184b181,0x3e13d3d974df0203,0x30e51e38e166e3,0x33e14b4df4b0b811,0xfdfdabfa93df880b,0xe30b1e13d3da74df,0x3e35b4df32e1c0f3,0x30bb74df0b1e35e1,0xdf6e4d93dfc93df2,0x94e43e980df44733,0x74df990e980df5e4,0xa74df1e43e1dfaa9,0xe4b82efd0e4b20e4,0x334b4b0e2b0df882,0xb2e14403028110e8,0xe16e80e12e8114e0,0x44fd81210e205308,0xe80e4b2203ec90df,0x311310010ec90df3,0xb5e60e8d74df0550,0x4e60e4b11e0b0e60,0x1370e6031132e80b,0x833dfcf3df020210,0xe1b4ecb991e1b0e9,0x4df0e1b01b974df6,0x2e44e92e41b01be7,0x49492e40e706e52f,0x74df1e452f2e493e,0x84df44999c1dfaae,0x944df3df0aa3df41,0xb6b4df3d3dcbcb94,0x4df1b58f1b974df1,0xba3df54f43da0a7,0x1b7b4dfcbcb94944,0x84df1b65f1be74df,0xb4bca3df4b2e9b01,0xe4b3e80e0b9b9b04,0xe80b662e10f84b84,0x42e10f1d1df74df2,0x4e42d42d2e40e2ce,0xd0c0c084df1e4f2f,0x33da3df32e9b1e42,0x9b1e31e0b0e37e9b,0x9b1e0b1e31e0b34e,0x4e9b1e31e0b0e3ee,0x1e32e0bb74df0b33,0x4b0e166e15e61e0b,0xef3df33110e60ce1,0xdff3df0501790f23,0x2004df34408117d7,0x814df104dfa6b6b1,0xcbfb1df443dcb940,0xfeded4df204df00e,0xdf0d2dff92df972d,0xaa6b0c1df6bed503,0x4304df1e4e41df00,0xecb3d3d1e43d1ea4,0xfa392df44cbcb440,0xf0e4aaaf2df4dd2d,0x44884df4a2e4aa8b,0xe34411fb4d3df1fb,0xe30ea5e10ec80df4,0xfc81df33fb115103,0xdf4e34433fb5d3d,0xfb6e3fbfb0e30ef6,0x3df22335300ea30e,0xdaa6b6b404df6b7d,0xa0eed226b2ecbede,0xdf6b6b2b2baaeded,0x6b0a6b6b66f6beb1,0xb6b8d3dfd81df31e,0x1ea0e3ace3363df6,0xf69f511aaf1c3df0,0x2df984df2e7d9c4d,0x1e069f5dc2df7d8a,0x14df1869f50e69f5,0xeb6f0e311440e4bb,0x103e32e14b4b1e10,0xe11a2dfc72df0e10,0x504df4e02c3df00,0x4df26e4bc4df1ea0,0xfa492df0b72df2b9,0x2e03eacf2df0ec2d,0xe0aeabee15e7b00a,0xdf9c3df27e104e13,0xdf1e4604df4e4cc3,0x2c94df28e4944933,0xf4592df441b082df,0x1e41ea1e43eadf2d,0xf5ffbfb9d3df0202,0xbdd01feab01fe144,0x4b12e7d4b1edd0e4,0xf0e10ff5fca2df4b,0x84b1edd0e4b25e69,0xe10ffb0b2df8812e,0x4df4b7c3df5e69f0,0xe8ce84dfdd4b4ba1,0xf221e8c7e14b14b7,0xe186e144dd88c14d,0x4042df41b1e41e87,0x861df4ac3df5c3df,0xcecb1e94ea033df4,0xbf72df1be84df1b9,0xfff2df4494df42e1,0xdf44c84df1eaef2d,0x5f6c3df5e11ea1a1,0xdf8c8c1e1f5fb7ff,0xf339eab0efe8c494,0x2a6b6b10db2704d,0x6b804df6bbd3df02,0x1e6b4ecbededaa6b,0xf91df2e6b3ea2eed,0xb31e6ba6b0a1df6b,0xf6b6bcd3dfdb7afd,0x904df77eaee3663d,0x1e72e3011e7d04df,0xf694df1610e5c0df,0x1070101717e7123d,0xdf32380775577001,0x17e32e8334433824,0xe31d6b1e232e8033,0xb28dd0e4b833001c,0xf3e84b449d9d10e4,0xfb7a2df4b4b1792d,0x31efb9e1d803e5cf,0xe310ce31d6b22121,0x8331e60331e60553,0x2e30303315e32e,0x2e30018e35e9c33,0x7d1180914dfe04df,0x4df33f04df44010e,0x2200d0d1aa2df30e,0x1e7d10e860dbab6b,0xdf4b4b12e64b0e60,0xe9c7e83e69f9bba2,0xb0030e54e310ae35,0x30714dffbdd3df3f,0xbfb0e31efb0e3440,0xdf180bef60df3e3f,0xe12e811440e4bed3,0x3e30108]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w126,w137,w152,w207,0xfff05550fff05550,w229,w244],[w126,w137,w152,w207,0xfff0ccc0fff0ccc0,w229,w244],[w126,w137,w152,w207,w222,w227,w229,w244],[w126,w137,w152,w207,w222,w229,w257],[w126,w137,w152,w207,w222,w229,w261],[w126,w137,w152,w207,w222,w229,w263],[w126,w137,w152,w207,w223,w229,w244],[w126,w137,w152,w207,w224,w229,w244],[w126,w137,w152,w207,w226,w229,w244],[w126,w137,w152,w207,0xfffaf0f0fffaf0f0,w229,w244],[w126,w137,w152,w207,w228,w229,0xffffcccceeeecccc,w257],[w126,w137,w152,w207,w228,w229,w240,w257],[w126,w137,w152,w207,w228,w241,w257],[w126,w137,w152,w207,w229,w232,w249],[w126,w137,w152,w207,w229,w238],[w126,w137,w152,w207,w229,w238,w257],[w126,w137,w152,w207,w229,w239,w245],[w126,w137,w152,w207,w229,w239,w249],[w126,w137,w152,w207,w229,w239,w254],[w126,w137,w152,w207,w229,w239,w260],[w126,w137,w152,w207,w229,0xfffff0f0aaaaa0a0,w257],[w126,w137,w152,w207,w229,w240,w257],[w126,w137,w152,w207,w229,w241,w245],[w126,w137,w152,w207,w229,w241,w254],[w126,w137,w155,w193,w207,w229,w244],[w126,w137,w155,w207,w229,w241,w244],[w126,w137,0xf5f0f0f0f5f0f0f0,w199,w207,w229,w244],[w126,w137,w166,w207,w229,w241,w244],[w126,w137,w179,w193,w207,w229,w244],[w126,w137,w193,w207,w222,w229,w244],[w126,0xddccccccddcccccc,w152,w199,w207,w229,w244],[w126,w144,w152,w199,w207,w229,w244],[w126,w152,w157,w194,w207,w229,w244],[w126,w152,w159,w195,w207,w229,w244],[w126,w152,0xf3f3f3f3a2a2a2a2,w207,w229,w257],[w126,w152,w163,w207,w229,w257],[w126,w152,w168,w197,w207,w229,w244],[w126,w152,w169,0xfdfdfcfcfdfdfcfc,w207,w229,w244],[w126,w152,w183,w184,w193,w207,w229,w244],[w126,w152,w183,w193,w207,w229,w244],[w126,w152,w184,w193,w199,w207,w229,w244],[w126,w152,w184,w193,w199,w229,w244],[w126,w152,w184,w193,w207,w229,w257],[w126,w152,w184,w193,w218,w229,w244],[w126,w152,w186,w193,w207,w229,w244],[w126,w152,w186,w207,w229,w244],[w126,w152,w187,w193,w207,w229,w244],[w126,w152,w188,w193,w207,w229,w244],[w126,w152,w190,w193,w207,w218,w229,w244],[w126,w152,w190,w193,w207,w229,w257],[w126,w152,w191,w193,w207,w229,w257],[w126,w152,w191,w207,w229,w257],[w126,w152,w192,w207,w229,w257],[w126,w152,w193,w199,w207,w216,w229,w244],[w126,w152,w193,w199,w207,w229,w257],[w126,w152,w193,w199,w207,w229,w261],[w126,w152,w193,w200,w207,w229,w244],[w126,w152,w193,w202,w207,w229,w244],[w126,w152,w193,w203,w207,w229,w244],[w126,w152,w193,w203,w229,w244],[w126,w152,w193,w207,w208,w229,w244],[w126,w152,w193,w207,w208,w244],[w126,w152,w193,w207,w213,w229,w244],[w126,w152,w193,w207,w214,w229,w244],[w126,w152,w193,w207,w228,w229,w257],[w126,w152,w193,w207,w229,0xffffffff0000aaaa],[w126,w152,w193,w207,w229,w245],[w126,w152,w193,w207,w229,w252],[w126,w152,w193,w207,w229,w254],[w126,w152,w193,w207,w229,w255],[w126,w152,w193,w207,w229,w261],[w126,w152,w193,w207,0xffff00fcffff00fc,w244],[w126,w155,w193,w207,w229,w244],[w126,w179,w193,w207,w229,w244],[w126,w193,w199,w207,w222,w229,w244],[w126,w193,w207,w222,w229,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 978) (nx := stop_x_6) (decHints stop_P 1716 [0xfd3df1e004fe15e0,0x55009fe14402028,0xa2df1e4df33014df,0xdfedab6b0db26b1a,0xb114df6b1e3df642,0x6b4dfabab02026b6,0xb9494eded2e4dfed,0xd2dfed972df5b1e6,0x5e6b603df6b0eed1,0x1df6bf41df2e6b02,0xe3df742df36b6b05,0x463df6b044f036b2,0xb4e36b4e33e4df33,0xe51e33e6be03df6,0x6b3e3df842df3003,0x63df6bdb941dfdb3,0x2e36b4e34e4df337,0xab0e33e6be03df6b,0xeabb94df0200e2ab,0x1c72df12a2df2e10,0x2024b4e3df05507e,0x14b14b7e8cc94df0,0xdf6b2212130550ce,0x9c0553e310ae3f53,0xe36b4e35e4df337e,0x940a0030e54e3104,0xfa34df6e4df1ecb,0x703df2d2dfbb2df0,0x9c6b6ba0e6b1b00f,0x226b1ecb00f00f3e,0xa771e6b00f00fa5b,0x20e1b77a04dfa01e,0x4df7e73e1b5e7cc7,0x72257077b84df7a8,0x242df41b991ecb3e,0xaa33df0e4c04df44,0x97ecb994ecb1e99e,0x4df2e1b692df441b,0xdf8d2df1b4a4df2a,0x84df1ea884dfa7d2,0x48e92e41ea4d3f4d,0xf2942ecb994ecb1e,0xdf441b9d2df25a4d,0x2889b9b3eabe4103,0x1e9b04b4ba24df4b,0xdf4b4b20e4b3e84b,0xbf84df4b1e89bed2,0xb2fbfb3e9b4e81e4,0xb1e9b01b1bc24df1,0xb9b9b0e1b2efb1b1,0x1b194df1b0efb3e1,0xa4df9b1b1efb01b,0xce24df0c0e42e9b,0xe590df3e42d2e40c,0x2df4fd2df0c0c241,0xc0c394df0c0e42e,0x1b7e41a4df40c2e4,0x1b1b2e41b1b034df,0x1e42e1b440e1b2e4,0x1b2e41b1b494df1b,0x3ea6b6b2e43a4df4,0xf1e6b5ecb00f00f,0x6b9c9c2ea6e6b0e0,0xdf00f7b4df3e9c6b,0xc2f949400f00f7e4,0xdf00f1e6bb34df6b,0xe00fbb2df00f3d2,0x1b1b26e6b803df6b,0x5e9c6b6b1b1b2e6b,0x1d21e3a0dfd4fd4f,0x3e6bd4fd4f1d5b0e,0xf2ff2f5e9c055022,0xc5b0e0c21e590df,0x3e6b223e6bf2ff2f,0xb88442e4b284b4b2,0x10f84b84e4b884b4,0x9f49f0e80b1e802e,0x6b1e26b6b86a4df4,0x32324b9b0df9b0df,0x9f6b9b0df6b30030,0xe49f01e49f8a4df4,0xdb031e003fe35e00,0x37375e9c332e0db,0xa4dfa6fea4df3003,0xdf1232f1120ea6ff,0x2e3bcf3b4df11ea3,0x11a0df11a0df0e16,0xdf33116331ebcf2e,0xdfb6f11b6f0e32b4,0xb4df3af5e3df17a3,0xe3ac1b6f0ec70df6,0xb4df2ec70df2e163,0x6630ec70df5b4df4,0xe004fe15e0330e1,0x7e011012e0dbdb03,0xe0dbdb030e006fe1,0xe3412df9b4df3012,0xb063df2b2b6e3df0,0x10e2b0e31e1618e2,0xbcb9fbc3bcbc131e,0x163df0b0b7e3df11,0xe0b0e10e8110b0b,0x31e10e0b35e16331,0x1bfe4ce91f08fe41,0xfe4b03df4ce91f99,0xf4b4b361ce73e10a,0x3e73e10e70e3b12d,0xf0e1bcbc614e711,0x14cf4b4b363310e3,0x11280df1e10e731e,0xf32631e10f0b1eaf,0xe39e1bb3113dab4d,0x111e3d30e0b1e310,0xb0beaf133e1cd4df,0xd6c1dfb93df390b4,0xdf32e13dbb4dffdf,0x4e35e10b0b3e3dd4,0xbcb4df0b0e311c0f,0x424f93dfe93df230,0xbfd0b0b998b223df,0x1e980df299b33df0,0xb4df99441e980df4,0x994e0b4e1df1b1ba,0xe0bbb4df0b0b75f,0x2b0df881efd2e4b2,0x20b0b3322f4e4b1e,0xf0bbc118a3df633,0x15e0b1e13e0b7e11,0xdf0eb70df11e0b1e,0xe0b31132ebc330a3,0xeb70df1e0b263df2,0x12de0b1e31e0b00f,0xb15cf0bfd0b2212,0x3e0b1ec90df2e81e,0xeb4df55f5e10f113,0xf0b0e68e8b0e10f,0xf82f5e10f1134e1,0xdf994242131310f1,0xdf9e1b99c33df314,0xb0c4df0e1b41bab4,0x5e91b2c4df2e1b41,0xb0b0b2e8b0efb0df,0xf3e0b52f0b0e42e8,0xb1bbc1df1b1b0c4d,0xe933f92c4df1e0b1,0xb5c4df0b0b0e940,0x8bfb0dffb0df2e8b,0xbde52f8e8b2e0b1e,0x45f7c4dffb4df1e0,0x4df8e0b990bac1df,0xbfa3df4e8b1e0b6c,0xb0e44e8b2e0b2e8,0xdf0b5e52f1ecb73e,0xcbcb1c4df1e0bc03,0xb1e1df3e0b8c1df,0x4df331e0b8c4df9e,0xb0b169b270e4df41,0x242723df0b3dfab0,0xb0b514df0b9e3df4,0xfed4dfed244abab0,0xdf9ab4df7eed2e4d,0xb3d3d0bbb4df9b91,0xb56f4e0b1b1b0b0,0x9b32e0b1b0b0b9bf,0xdf0b0bae3df9b28f,0xc4f333e4df2e3563,0xb0b90b30e0b6e35e,0xf4afbe3df3260e30,0xfe1830e1ababac4d,0x2631eab30e0b3306,0x5fe1ababbc4df226,0xf08fe17e8b3eab0,0xfe104fe8b8eab2e3,0x332632e8b2e30f0f,0xfe1cb33e13d0b311,0xf0e580df1be0b04,0xc251dfbc31e0b1ec,0xdf1883d3d0e0b0eb,0xe580dffd4df4e580,0x1210e37e0bbec0f6,0xb01fe3f01df0b22,0x5e4df2e37e8b338e,0xdf2e8b9e0bbe3133,0x2445e8b0b0b8b1b3,0x27e4df6e4dffc4df,0xf9e3f90c4df4e00f,0xb7e0b6c4df0b5c4d,0xe104fe30f1b440e1,0xf2b3df2e25e0b0ff,0xe87e30f2e0b2e30,0x4b3c4df1e0bbed4f,0x4fe30fde0b4b05f,0x1e0b1e1b2e2b0e9b,0xe30fee0b6e9011df,0xf1e0bbef2f0e404f,0x2de0b2de4f2d4c4d,0xb300fe30f3b3df2e,0xb1e31e0bbe59fcbc,0xf9b9b306fe30fde0,0x31e0bcb4df0bbec4,0x1e11e0b5e1de0b1e,0xb2e0bde10eab2e0b,0xb4b4b3df2e204fea,0xc22e0bbc823dfbc4,0xbff0df0e0b0ebc2b,0x2b3d4df2e2b881e0,0xdf0e0b2b2b6a2df,0xe6f4b1d4df1e0bff,0x29e0b2d4df2e0b4b,0x23df32f115b3df2e,0x2f2311332f232f29,0x3bcf32f32f9d4df3,0x1df37d4df36311bb,0xbcfad4dfbcf2e32f,0x2e1691df15d4df0e,0xf35ebcf31131ebcf,0xd5fce3df338f0e4d,0x1e18e3880dfed4df,0xdf3ac3e4dfac1e3,0xdf4e3ac33880df88,0xfde3df623df119a3,0x333df97facacee3d,0xdf31133e9f1e4df3,0xdf2e4df880df880,0xc1dd4dfcd4df0e88,0x2e1631bb31791dfa,0x3113111c31e880df,0xac4e4dfac2e31eac,0x3e880df]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ (stop_d_7_4 ++ (stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)))))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1126 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[0xffffcccc,w126,w137,w152,w207,w229],[w0,w41,w126,w137,w152,w207,w229,w244],[w1,w52,w126,w137,w152,w207,w229,w244],[0xaa000000aa00,w114,w126,w137,w152,w207,w229,w244],[w3,w11,w126,w137,w152,w207,w229,w244],[w3,w41,w126,w137,w152,w207,w229,w244],[w3,w52,w126,w137,w152,w207,w229,w244],[w3,w57,w126,w137,w152,w207,w244],[w3,w114,w126,w137,w152,w207,w229,w244],[w3,w126,w137,w152,w207,w225,w229,w244],[w3,w126,w137,w152,w207,w229,w257],[w3,w126,w137,w152,w207,w229,w258],[w3,w126,w152,w193,w207,w229,w244],[w5,w126,w152,w193,w207,w229,w244],[w6,w41,w126,w137,w152,w207,w229,w244],[w6,w52,w126,w137,w152,w207,w229,w244],[w6,w57,w126,w137,w152,w207,w244],[w6,w80,w126,w137,w152,w207,w229,w244],[w6,w114,w126,w137,w152,w207,w229,w244],[w6,w126,w137,w152,w182,w207,w229,w244],[w6,w126,w137,w152,w207,w229,w257],[w6,w126,w137,w152,w207,w229,w258],[w6,w126,w152,w193,w207,w229,w244],[w7,w126,w137,w152,w207,w229,w257],[w8,w41,w126,w137,w152,w207,w229,w244],[0xf0000000f0000,w57,w126,w137,w152,w207,w229,w244],[0xaa000000aa0000,w121,w126,w137,w152,w207,w229,w244],[w11,w41,w126,w137,w152,w207,w229,w244],[w11,w47,w126,w152,w207,w229,w244],[w11,w52,w126,w137,w152,w229,w244],[w11,w57,w126,w137,w152,w207,w229,w244],[w11,w67,w126,w137,w152,w207,w229,w244],[w11,w71,w126,w137,w152,w207,w229,w244],[w11,w121,w126,w137,w152,w207,w229,w244],[w11,w126,w137,w152,w193,w207,w229,w244],[w11,w126,w137,w152,w199,w229,w244],[w11,w126,w137,w152,w207,w229,w239,w244],[w11,w126,w137,w152,w207,w229,w241,w244],[w11,w126,w152,w193,w207,w229,w244],[w14,w126,w137,w152,w199,w207,w229,w244],[w14,w126,w137,w152,w207,w229,w244],[w17,w126,w152,w193,w207,w229,w244],[w19,w41,w126,w137,w152,w207,w229,w244],[w19,w47,w126,w152,w207,w229,w244],[w19,w52,w126,w137,w152,w229,w244],[w19,w57,w126,w137,w152,w207,w229,w244],[w19,w67,w126,w137,w152,w207,w229,w244],[w19,w114,w126,w137,w152,w229,w244],[w19,w121,w126,w137,w152,w207,w229,w244],[w19,w126,w137,w152,w193,w207,w229,w244],[w19,w126,w152,w193,w207,w229,w244],[0xff00aa00ff00aa,w126,w137,w152,w229,w244],[0xff00cc00ff00cc,w126,w137,w152,w229,w244],[w24,w41,w126,w137,w152,w207,w229,w244],[w26,w52,w126,w137,w152,w207,w229,w244],[w31,w52,w126,w137,w152,w207,w229,w244],[0x505000005050000,w57,w126,w137,w152,w207,w229,w244],[w34,w41,w126,w137,w152,w207,w229,w244],[w34,w52,w126,w137,w152,w207,w229,w244],[w34,w114,w126,w137,w152,w207,w229,w244],[w34,w126,w137,w152,w207,w229,w244],[w39,w41,w126,w137,w152,w207,w229,w244],[w39,w57,w126,w137,w152,w207,w229,w244],[w39,w121,w126,w137,w152,w207,w229,w244],[w39,w126,w137,w152,w207,w229,w244],[w41,w67,w126,w137,w152,w207,w229,w244],[w41,w70,w126,w137,w152,w207,w229,w244],[w41,w71,w126,w137,w152,w207,w229,w244],[w41,w80,w137,w152,w207,w229,w244],[w41,w84,w137,w152,w207,w229,w244],[w41,w114,w126,w137,w152,w207,w229,w244],[w41,w114,w137,w152,w207,w229,w244],[w41,w121,w126,w137,w152,w207,w229,w244],[w41,w121,w137,w152,w207,w229,w244],[w41,w126,w137,w140,w152,w207,w229,w244],[w41,w126,w137,w152,w164,w207,w229,w244],[w41,w126,w137,w152,w168,w207,w229,w244],[w41,w126,w137,w152,w199,w207,w229,w244],[w41,w126,w137,w152,w207,w211,w229,w244],[w41,w126,w137,w152,w207,w220,w229,w244],[w41,w126,w137,w152,w207,w229,w232,w244],[w41,w126,w137,w152,w207,w229,w239,w244],[w41,w126,w137,w152,w207,w229,w243,w244],[w41,w126,w137,w152,w207,w229,w249],[w41,w126,w137,w152,w207,w229,w257],[w47,w80,w126,w152,w207,w229,w244],[w47,w84,w126,w152,w207,w229,w244],[w47,w114,w126,w152,w207,w229,w244],[w47,w121,w126,w152,w207,w229,w244],[w47,w126,w152,w199,w207,w229,w244],[w47,w126,w152,w207,w218,w229,w244],[w47,w126,w152,w207,w229,w257],[0xe0e0e0e0e0e0e0e,w126,w137,w152,w207,w229,w244],[w48,w52,w126,w137,w152,w207,w229,w244],[w48,w57,w126,w137,w152,w207,w229,w244],[w48,w126,w137,w152,w199,w207,w229,w244],[w48,w126,w137,w152,w207,w229,w244],[w52,w67,w126,w137,w152,w207,w229,w244],[w52,w70,w126,w137,w152,w207,w229,w244],[w52,w71,w126,w137,w152,w207,w229,w244],[w52,w80,w126,w137,w152,w207,w229,w244],[w52,w84,w126,w137,w152,w207,w229,w244],[w52,w101,w126,w137,w152,w207,w229,w244],[w52,w114,w126,w137,w152,w207,w229,w244],[w52,w114,w126,w137,w152,w229,w244],[w52,w121,w126,w137,w152,w207,w229,w244],[w52,w126,w132,w137,w152,w207,w229,w244],[w52,w126,w137,w141,w152,w207,w229,w244],[w52,w126,w137,w148,w152,w207,w229,w244],[w52,w126,w137,w152,w157,w207,w229,w244],[w52,w126,w137,w152,w199,w207,w229,w244],[w52,w126,w137,w152,w199,w229,w244],[w52,w126,w137,w152,w207,w229,w233,w244],[w52,w126,w137,w152,w207,w229,w236,w244],[w52,w126,w137,w152,w207,w229,w239,w244],[w52,w126,w137,w152,w207,w229,w257],[w55,w126,w137,w152,w207,w229,w244],[0xf0c0f0c0f0c0f0c,w126,w137,w152,w207,w229,w244],[w57,w80,w126,w137,w152,w207,w229,w244],[w57,w84,w126,w137,w152,w207,w229,w244],[w57,w114,w126,w137,w152,w207,w229,w244],[w57,w121,w126,w137,w152,w207,w229,w244],[w57,w121,w126,w137,w152,w207,w244],[w57,w126,w137,w152,w199,w207,w229,w244],[w57,w126,w137,w152,w199,w207,w244],[w57,w126,w137,w152,w207,w218,w229,w244],[w57,w126,w137,w152,w207,w229,w257],[0xf0f0a0a0f0f0a0a,w126,w137,w152,w207,w229,w244],[w59,w126,w137,w152,w207,w229,w244],[0xf0f0f000f0f0f00,w126,w137,w152,w207,w229,w244],[w63,w126,w137,w152,w207,w229],[w63,w126,w137,w152,w207,w229,w257],[0x2200220022002200,w114,w126,w137,w152,w207,w229,w244],[w66,w121,w126,w137,w152,w207,w229,w244],[w67,w114,w126,w137,w152,w207,w229,w244],[w67,w121,w126,w137,w152,w207,w229,w244],[w67,w126,w137,w152,w199,w207,w229,w244],[w67,w126,w137,w152,w207,w225,w229,w244],[w67,w126,w137,w152,w207,w229,w257],[w67,w126,w137,w152,w207,w229,w258],[w69,w126,w137,w152,w199,w207,w229,w244],[w70,w80,w126,w137,w152,w207,w229,w244],[w70,w84,w126,w137,w152,w207,w229,w244],[w70,w114,w126,w137,w152,w207,w229,w244],[w70,w121,w126,w137,w152,w207,w229,w244],[w70,w126,w137,w152,w182,w207,w229,w244],[w70,w126,w137,w152,w199,w207,w229,w244],[w70,w126,w137,w152,w207,w229,w257],[w70,w126,w137,w152,w207,w229,w258],[w71,w80,w126,w137,w152,w207,w229,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1126) (nx := stop_x_7) (decHints stop_P 7998 [0x991108fedb999edb,0x211e51e10e517ebb,0x1872df3e17c217c,0xb010edb1e1172df0,0x22b3f2c3f0e23e13,0xabd6fab22f4f1211,0x1c13e21281f1e22e,0x3df3e11f2df0011c,0x23f0550e11c1c170,0x6b6b1e145fe1f14f,0xd3f1eabf1f12b3e1,0x23e16b1eab72f25f,0xfeb22634df2220f2,0xf02e261f0eeba54d,0x122e055020e0e44d,0xe002f5e02202e201,0x5e200d1f2e0220a0,0x10101f220e01e0c,0xe02e21eb0f0e20e,0x13e055020e08af02,0x5f9d00e10e02e261,0x21e03b00dbdb0e07,0x21e11e1d5e20e00e,0xf4e17c217c21e11c,0x62df0011c0e1872d,0x3e13b010edb10e0e,0xb2f122e1a2f00200,0x13b2e23b020edb20,0x13df2b1e15e2101,0x7c14c2df2c2df1e1,0x3df003df15507e1,0x200270f010e51e11,0x1220eab03e1001e1,0x7cae101eab04f101,0x6fe107e1d33dfce1,0x4c4c12f0e4c24c20,0x1011ea00fe14eab,0xe21eeb0e220f223e,0x20e0e44df020e02,0x12202e201122e055,0x23b3b00dbdb3e00e,0x20035f0e02e23b02,0x10e07e1011e0c5e,0x5df012e01e1915df,0xe0116e055010e023,0xba21e09e10106e11,0xcc0ecb8b4df8ecb3,0xb2ea715dfa0e0aa2,0xe3b35f6e3b080df3,0xb22f1b21e3b01ea2,0x2ea04f0023bcecb1,0x1e01eaf3f2e3b12f,0xe7b01fe1db111e3b,0xf12edb4e1815df10,0xb1e12edb5e170f70,0x7c11aeab0cfe15ed,0x1b65df0e10b01fe1,0xe1991e1375df0b4e,0x8b218b2e18b28b25,0xffe10eab8b8b22f,0x94df0e18b0e15eab,0xe1a65df0e10bbe13,0xf05f1e133f16eab3,0x65f991e182f55fe6,0x1fe1e4f01fe11e9,0x21e1082df71e15e9,0xdf213b3b012032df,0x12eab0e11c6e1e52,0x1e144f00e3f001e,0x92f1001eab0e5f6f,0x4e11eab24f1153f,0x11c1c1e11c1c2e1,0xe1703df4e1de2df0,0xe3f0e50e11c511c0,0xb4e1001e1441df00,0xab5562f0e5047f12,0x33df6e105e10111e,0xfae1003fe11c9e14,0xeac9faa43f5b5b37,0xf03c0e01ea06fe10,0x7a3df03c5e0101a1,0xe03c73caa3df2e3c,0x11e010941df18117,0xe053f2e034f3c00e,0x543f1e3cd9f0553,0xf0eb3e0101003c3c,0xeeb634df0eb2e020,0x80df0eb2eba34df2,0xe0e3f011eeb5e0b,0x92f0a00553e02eeb,0xeeb73f0550e05500,0xebeb0537feb62f00,0x2e09e1294df016e0,0x13e015e01ae4df01,0x1e11e01e106e1001,0xea000eab00550e0,0x5ecb0eaf84dfa0e0,0x9e5a5cc0ecb9b4df,0xea2e50024f01b1e4,0x2e5eecb1be9f1b44,0x1ea595f2e5c9f2ea,0x94df10e7b0e19e5,0xe11e55e19e500fe1,0x3ea08fe14eab2e51,0x194df0e18b0e17e5,0x3f1e1ceab1c00fe1,0xfabab1e1d9f0b0b7,0xeab0b12fe12eabe9,0xcbbb4df8ecb5e3b6,0xb2e57e3ba9e5cc0e,0xecb1bd41df1b46e3,0xf2e5b41df2ea2e5c,0x6c2002eaae5c41d,0x2972df2061106c0,0xdbdb0e0472df110,0x23e084b4b0e23b0,0x51df2151df2f41df,0xe0202e20e0550220,0xc31c330e41df1e20,0x3bb332e1e23df4c4,0xe5b31c3313843df3,0x13104e1334e10130,0x36eab5b135b751df,0x100964df0020f301,0x4df301bb301784df,0x284df30e07c0e368,0xe30e23b00dbdb033,0x55030e0a5f03006,0xe8d1e09e2001e30e,0x20161106c006c202,0xf110e01c0e2972df,0x23b00dbdb0e0372d,0xcf022e00e64b4b0e,0x55020371df9d9d2f,0x7f3e20e0204e20e0,0x3e85e8d6c7e80e0c,0xa2df2e8d92df8121,0x29e80b3e870f2e80,0xe840e6262861e82e,0x1f55be8b5f88e8d5,0x3df2e516e56c507,0x51df2b821e023e56,0xf2bd5f2af002b2bb,0x21e52b2becf2b25,0xdf0e50e0202e202,0x97f8361df83e8d1f,0x5b0300e507e8d1e8,0xc5b213df35b11011,0x1e5b0e8d1cb11cb6,0xf0e5be33df35b0e1,0x4b62002a0e5b243d,0xbd5f5b3af9d9d64b,0x225b4c2e5b0222e5,0x8d29d2e8d0f0df5b,0x1e5b7af461df5b0e,0xe11e01102e61e0,0xbdb0e0311002e266,0x2620e60e03e24e6d,0x224e00e20e0551e6,0x111e0a7f0e21e84b,0x1ebeb80e5cf3eb0f,0xe11e818883df881,0x8793df0e8493df38,0x4bb0f0e4b200290e,0x82eb0f4b44869e82,0xb0fb7fb0f88fb97f,0xf31e0a21e088b0f,0xaa10e02e26110e02,0xdbdb0e0284df30,0xe03e264b4b0e23b,0x20e055020e0dcf02,0xf0df02e20e01e200,0xe0b6c80e0d7f5e25,0xdf8d81bb61e0b111,0x110110e801e8da45,0x3110e4bef4df4b4b,0xb4b290e8505df0e8,0x4b04b4b27f4b284,0xb84e4b3e80b0b688,0xe80e8d0e82e5cf84,0xf2e5cf9d9d471df1,0xe5b80df500e8571d,0x5df2e5fb4df50cb2,0xd0a7f086e515541,0x87f00e61df0c7f0,0xdf0e50e09d0d7f0,0x5f8f71df571df8fa,0x8861df8671df80db,0xb0fb7fb0f9dc5f9d,0xdd71df771df0d0e5,0x9de7f9d0dd5f4af0,0xfa0df2e57af461df,0xfebeb82efa0df8e5,0x180c4df1cb881e5c,0xe80625df380e11e8,0xb825df4b4b110110,0x4b890e8245df84b4,0xb04b4b6af4b2860e,0x1df1e4b3e84b4404,0x88fb661df4b4b236,0xf7f4b4b9d9dc5f9d,0xbeb6b1efb6e81e4b,0xdb45df8d6b1cb11e,0x5df36b0e11e6b1e8,0x25df36b3e9d03072,0xba0e6b845df0e6b9,0xd6b0200e26b9c6b6,0x9d2e8d1eb0f8d8d1,0xde7f9d6b8d8d9d5b,0x9d9dc71df9d6b9d9,0x6c0b20550221e6b0,0x23e8da75df8d1e0b,0xb065df0b1210b0b,0x2e0b075df0b1213e,0x1df2e292e0b475df,0xb2e0b5af8b4b4bd6,0xf0e0b0e8b28b20b8,0xf1e0bde8d0e84f0d,0xf2e0b4b55f4be71d,0xf1811833be0bf71d,0xe9d0e01251df2c4d,0xbf03100a5087f00,0x30006f320e01f0e5,0x1df691df591df38f,0xf48f33191df87f79,0x1dfb0f481df36f01,0xb0fb0fd81dfb0f5a,0x18f21bf228f0a1df,0x1df1a1df9af2a1df,0xe09d9d01fe91dfa8,0xf7baa1df7bf91df0,0xf06f209d9d00e01,0x2b0fb0f121eaf622,0x121277f23c4df21,0x1df121e0a3a1df1e,0xf57b7a1df7b0054a,0xe0daf2e202023e01,0x1df02058f2291df0,0xf201f008a1df0039,0x81dfb0fea1dfb91d,0xf2eb0faaf00b0f25,0xf881df03bf020e01,0xfb81df9d64f9d208,0x1f07ba8f7b0c81d,0xe0b0e1d3e09d001f,0xe0bf64df0e0b8b0,0xb1e90b0b2ec60df,0xdf0b0b11975df11e,0xdf15e0bf65dfe65,0x2b1df2e0b1e90ec6,0x8990e0b0ebc1146f,0xb7e92e0bdec60df8,0x82df71e0be0b5bf0,0xb3b002612df21e06,0xd72df100252df003,0xf0110e80f1b1f601,0x18110e0ba0dfba0d,0x132e088f06bf0081,0xbf2e010e01e7b031,0xdf80f80f0033007,0xe00e80f0680df68,0x83bb2e85a2df2e81,0x80f0e8492df88368,0xe80bbe8bb830e12e,0x131e8b8f80e80f1b,0xe88e80f3e82efb31,0x8e2df2e50e15e813,0x8b1df1e01c5318e5,0x1188eb1df2b0088f,0x101182e2b1e132e8,0xe50e011380f80f0,0x1e11e80f11bb0df,0x2ebb0df1e52e1551,0xdf4c4c31c336e80f,0x3df331bb332e1c23,0xf890df330e10e384,0x1334e10130ea890d,0x135b54f13102e101,0x102e1337e10eab5b,0x16100e13e0111e06,0x3e10e010e00e33e,0xe05503e19bf010e,0xe00e10e03e13e011,0xdf2e0d34dfee010,0x12e088f5e087e0b8,0x6f801e56e07bfce0,0x2eeb60fb8f856f6,0xe50054febeb60f0e,0xe020f31e03b36e00,0xf100964df003b3b0,0xe312e3bb301884d,0x8bf030e07e3110e0,0x1e01e30e055030e0,0x64df663109e30e01,0xe1bb332e10b0b33a,0x13df4df333e10101,0x11fb1df8111e80e3,0xbb1e13e80b0b66f0,0xe14e81e10e0b11bb,0x314e81e12e8bbf81,0xb64df0b0b38b0b0b,0x910e0b32e80f0e0b,0xbf55dfe55df0b311,0xf0e80f15e0b1c2e0,0xcbc56fbcbc110c1d,0x1df2e0b31130b0bb,0xbabf0bde80f88130,0x55e0b17e0b1e11e0,0xc1df1100fe3b02fe,0xe52e3b1e51bebb17,0xea08c1df011e906f,0x91e51bebb2e90e53,0x61e1450df216212e,0xf662df10772df011,0x13b010edb3e1762d,0xdf4b4b0e2b1f123e,0x29bdbf9b221e1ec1,0xc111e212cbf4e299,0x10f03df0118811e8,0xf181e1cd2dfbd2df,0x10e53e1640df640d,0xdf7d1df3d1df70f0,0xec1f1e16d1df2d1,0xdf4d1df1e8c3e188,0xe10b1e8c5d1dfb51,0x8110e06c6c03e180,0xf1106c00803df4d0,0x62e1df02b5e09f2d,0xf770062d1df3e1df,0x74e1dfe1febf0e1d,0xdf4d4d0e00e4d4e0,0x3bb334e17c3301e1,0x833df5b5b3943df3,0xe10136e15e4c7c33,0xd220e0135e15e4c0,0x2df112720e061128,0xf0e23b020edb2056,0x312df0200b4f2e5,0x7f23cf2502df93f2,0x70df027bb9f7b225,0x3e22f1df2e8f2e21,0x82b2b0e06bf3f1df,0xf4d4d6f1df0e0811,0xe54bf08f2df11f8,0x12df02b70f07f1df,0xdf2bfb4f76f22b04,0xf4f1df2200b4f3d1,0x7b7b026f23fd02d,0x200e6c5f1df84f22,0x1228b1dfa9f6c6c0,0x2006fcfc2cf3df22,0x44dfebeb2e34df0,0xe202022e055020,0xdf0e04cf1e02023e,0xff1df2e0220170,0xd76f20e0ef1df3e2,0x4fb4f121002df628,0xf24d502df93f0e0b,0xfd4df09f121a3f74,0x70df57bf02df7b00,0x2020e02e202023e1,0xc170df00212df0e0,0xb4fbf1df00b4f3e6,0xdfb4f1cfb4fe02df,0xd2f86fbe6c0e170,0xe170df2e088f0e3f,0x2a72df2261123e10,0x20edb2772362df00,0xe2dd0df112113b0,0x21e22df120cf268f,0xcb22df4c22622df3,0x122df2e2a4fa4f24,0x3df333e10333e232,0xf33733df5b5b3a4,0x3eab5b343df5b33d,0x213130e13135e133,0x4e34e136eabbaf2,0xb33e74df33c74df0,0x317f4e3113b030ed,0x1e3caf3922df37c3,0xe3a4fa4f34c8cf4c,0x31e1630e16e21121,0x722df74f37c17f36,0xdf31d4df522df030,0x54cfaf4c03d0f622,0x24c2e24c1123ea4f,0x4cd22df4c231134c,0xdd0df1e7c11a4f4c,0x7c1ea4f2e1dd0df1,0xe60e15ea4f3113be,0x1273df0022e67e13,0x160e14e60edb201e,0x10edb3e1600160e,0xe21162100110113b,0xe18128172e100111,0x1b73df00bf1df006,0x2001e8c0e529f01e,0x13b010edb3e164e1,0x2e1441194f96f100,0x666e13e680df4e10,0x2df2e1983df881cf,0xdf9b9cf6b83df1a3,0x4e12001e8c9b893,0x1661e8c10e680df0,0x13e8c99f1139ff9f,0xf763b71f3b1d8f0e,0x2df71e0e8f0077cb,0xe3b3edb0e781f712,0x72df1e3b06c3b017,0x694f0063e4d1e3bf,0xbe4d1e639f6f32df,0xe10e3b3e053f0c8f,0x7002f1df2e611660,0x19e3b1edb031e13,0x7c3b3b352df1e3b,0x2e10161ed0f111e,0x313e0113bed0f661,0xfc0e21010e03e6c1,0x2e34df022e00e6fc,0xe055020f34dfebeb,0x20e00e20e0101122,0x2023b00dbdb1e011,0x23b0e03b2e00e20,0x90df0e0052df1e02,0x6c220e0542df3e24,0xdf2642df212000e,0xf0e0152df020e0cb,0x2c42df2842df742d,0x5dbe42dfdb2942df,0x120202490df052,0x442df23b3b01022,0xf42df00342df02,0xcb0df3e6c490df,0xdfd42dfcb0df96f,0xe490dfcb0dff9fcb,0xb42dfa42dfde6c0,0x5e490df007bf092f,0x20e61125e13e7c,0x74df32aa122b74df,0x112113b020edb20e,0x21c0e2a72df2216,0x20edb20e0142df0,0x3b21e3b013b1123b,0xbb52df3e3b11e3b2,0x10e7c5e2d80df0e3,0x80df680df11cb21e,0x2df2752df23b3b26,0x2df30e1c52df1255,0xdf3bdb952dfdb265,0xc33d52df312e3d80,0xf3852df442df37c7,0xdb0e3b3242df042d,0x11d80df3bdba52df,0x1680df1680df1e7c,0x113de7c1ed80df2e,0x1b1f12115ed80df3,0x1e174b4be5f2e61e,0xf7e790e7fa4df0e7,0x62df5e177117642d,0x1df741f5e72e1012,0x502df93f202e7ec,0xe7b3f70cff41df02,0xe72a0df0e7fc4df1,0xdf742df23b702013,0x1613e7552df72842,0x2cf11726e741f41f,0x2e7117b0df110e70,0x2df377051df757f1,0xad4df0e7f4f12162,0x2112e71670df0e7,0x652df377942df3b3,0x1b1f76e72df714e7,0x5e71a32df462df,0x8118110e702289f,0x25dfa05df774f320,0xc4df3777f251df25,0x1df0d2f86f3f1df9,0xdf03113cc4df50e4,0x10eba0df0e5862,0xdf3b3020442df321,0xc7fb42dfa42df542,0xcba0df962df33c8f,0x80df680df16161c1,0x72df1c1d8fb62df6,0xf0e0117e1cc72dfb,0xeba0df0edba62d,0xdf01e74b4b877011,0x3f768f4d771e0312,0x2df02e70e0551e7c,0xdf3b000e71f1e015,0x160162df770e0752,0xe010272df005e710,0x73e198f123e03e12,0xe01e7b01e12d4df1,0x13b1e0452df4e010,0xe1005e10e00e1001,0x1df73cf773e11e01,0xf771e1e22df17715,0x71a0e7f35df0e7d0,0x1c52df177c42df0e,0xe11e73b10111c121,0x1011d62df1c62dfb,0xb1f117710116c1df,0xdf88e02df661e11e,0xd4df1462df2e1dc4,0xdd4df173e107f12c,0xc9b345df9b572df6,0xd42df16611b1f0e8,0x11f52df1211f32df,0xb1f0e8c672df3b10,0xf1f62df1b62dfae1,0xe18c1df1011072d,0x13e04e1dbdb113b0,0xd4df173e178f121e,0x112e010e01e7b0e,0x9e1003b1e0062df0,0xcccc21e011000e10,0xe9bdbf2fa4df79b2,0x2fc4df71e7bb9f22,0x7d6f2f35df7b22df,0xcc2edb0e3b7ad4df,0xf2edbe42df2edbcc,0x7b9b3ecc7edb952d,0xcf9b572df9b29f7b,0x862dfbecc2edb9b9,0xcc21edb2e7bf6f7b,0x12df22e4929742cc,0xd22df20d4df71e02,0xe70f7bd4df7a2a7,0xf3b3b0e0cccc2e3b,0xe3bb52df2e3b052d,0x9f4672df2e43ecc4,0x962dfbecc2e3b49,0x68bbe61e3b2e024f,0x10e66c662e4d00fe,0x64d4d9e6992df0e6,0x4d1e6c82df5e683e,0x5e63e83c8b82dfbe,0xe68b8ebb0e61f3df,0xf66386632ed0f02f,0xfd0f9e6bb66592d,0x113bed0f3e617e6d,0xf6cbe61f1313e16f,0xf20e65e6c8829e61,0xf82df16f1eeb092d,0x9b1a2df9b49b616f,0x8663e6c1ef90df9b,0x2dffb40e6262660e,0x92dfde6c46fbfb39,0xf88b8f8eb8292df1,0xcebb7cdebb5ef90d,0x92df092df33e7c11,0xe6e82dfd82df8386,0xb2a2df9b792df9b2,0x22e7c11ea90df9b9,0x892df1e60e10e626,0xf3113de7ca90df66,0xfebb1c3ebb5ea90d,0x2df092df30e1c106,0xf63581df481df6a9,0xdfb5f88292df192d,0xbb92dffb83113b82,0xe108fe1c4c0df8f,0xa2dffbc92dffb2e8,0xebb11e4c0dffbfb3,0x8fe60b3e61313e82,0xe804fe71f9e63e80,0x1e4be610e8e92df9,0x5dfae21fcc21f21f,0xf0e4392df41ecc45,0xf44cb4892dfc82d,0x4cb4b92dfaecc0e7,0x15e3bcb44f92df2e,0x19a2df5e11eb1f0e,0x91e10ffe3b8e100e,0xf8f3e12e00ffe19,0xcfa2df8118ad2df0,0xdf02b2b0e1c03df1,0xf70f0ca2df0e5da2,0xdf0e1df9b2df4f1d,0x15b5bf0f11f0f3b2,0x2df32b10c2df12b1,0xfba2dfab5b5babab,0xe1caa2dfea2df2a,0x4c4c300e31e1c15b,0x3c43df331e1423df,0xb443df5b3380f331,0x31e1337e1313aa35,0x2df133af0b2df131,0x404df003136eab1b,0x5335c4df331e15e3,0xf318fcb2df3a030e,0x60dfbb2df4af5b2d,0x14e1c331c2dfae36,0xdf35bfb2df5b1e31,0x4f33115b660df660,0xdf4b2df0308b2df7,0x1c2df3631e163504,0x380fab2df30e11c,0xe660df55bdb2df5b,0xdf0e1c1f0f11f0f3,0xfd5f5b5b7b2df6b2,0xdf660df31132b2d,0x110e660dfeb2df66,0xdf2e15b1f0f1e1c,0x132e5b11ce1c1e66,0x1666a2df612b1e13,0xc03e1001e120020e,0xe15f2df004e181e8,0x422101170f010e53,0xe13e86e101001e14,0x2e1973df00bf1df0,0xe80010e503e12e8,0xe53e10e80e180e1,0x3e8c55dc2df70f01,0xe13ef0f6e100e10,0x880e16083df661cf,0xe10ef0f002e8c3e1,0xc2df05510ef0f002,0x8113e8c1d2df97fe,0x110d2df1fc2df1e1,0xe06c6c06c0e4d0e0,0xe8ecec66a3df02b4,0xa3df3c3c2b2df770,0x803df4d018114e0b,0x2f2df1106c001e4d,0xe4d0553e04d2e0,0xf02b1e02d2df050e,0x4e019f0712df5f3d,0x15e0311311006116,0xed0f1c1f801d03df,0xdf09e2df00550e00,0xff0f0e05a0df5a0,0xed0f0012e0d0f0f,0x2b0e033d0fd0f0e0,0x42f2e1df02b076f2,0x3b2df2e2b6d1df2b,0x181186c3e2b45f2b,0xdf112b2b50203e8d,0xe180df552b2b06d2,0xdf2b22b2b42f42f0,0x5e2b180df0e2b8d2,0x10e03e6c2b9d2df,0xcfc6cf3df02b2e01,0xfebeb6b2df220e8f,0xc0e0101183e0b34d,0x51e010dd2df001e6,0x50e03e56c070f005,0x2df006b0df6c6c05,0x2f01e2df052e02dc,0xdf0212002e6c2e06,0xb0df8d2df20e06e2,0x6b0df4d1dffd2df6,0x2df7b2dfba2df0e0,0xc34df0e2dfd3f2e,0x20012020255001e5,0xd2df020ed2df2102,0x22f0df004e2df005,0x2df0e02023e6c020,0x2f0df0557e2df55e,0xdf3e2df6b0df3e6c,0x556b0dfec2df6b0,0xb74f3f8f05507e6c,0x6e1dfca4df774df2,0xaf3df32b85f8e1df,0x3113110061162002,0xf18118110e5a0df0,0x31e7c903df7cce2d,0xdf5030ed2dfdd2df,0xdf0e5ae2df0e03d2,0x27c7cf0ff0f0e5a0,0xc5a0dfbe2df01102,0xf02b331e7c0100e7,0x2b68d2b2b1e0412d,0x2b9b2df2e2b7d1df,0xdf3f0df002e2b14f,0x1e06e2df002b03f0,0x50071f71f4e2b118,0xf2dfae2b113f2df1,0xb2b3e1df2b2bf2b4,0x2b3e12e81e1c1f12,0xd2df02b2b7d2df1e,0x1e17e2b2e8c2b2bf,0xa2df1e11e0117e2b,0x4df12b3e19a2df18,0x3e00e12e03e1002b,0x2e150e06f2df06e1,0xf2b26f1e10e011e0,0x12e2b11f0f2b4e1d,0x1f12b1ab2df32b0e,0xb0e2df06cf02e2bf,0xf2b10e2b780df2b2,0x11ce2bc1f2b8e03d,0xf31e2b01c2b2b503,0x3df0086f2b2b7f2d,0x35e13e1c0e8118ef,0xe505c4df32baa12b,0x2df0881df0dd2df0,0xc070df52d2df551e,0x2df151f0f18181c1,0xfa03df1c1fc2dfaf,0x1e1c0e503e1cc03d,0x15100e070df4e511,0xdf4f2dfd2fa9f4e5,0xf0fff3df9d2df1e1,0xc30e5f0ff0f11f0f,0xe1ef2df131e11e1,0xf0f1e070df7f2df3,0xed2df30e1c1f0f11,0x3113308f9afbf2df,0xfcf2df070df070df,0xf3e31e1c110e070d,0x70df0d2df33ff2d,0x5ce1c3b03df3111e,0xe070df5df2df530e,0x1e12bebf2bd02df3,0xb2b1e10c2df12e2b,0xf2b2e2df1e2b80f2,0x10eab2b02b2bee2d,0x2b11ef2df19e2b2e,0x151011510111c2b,0x15c2df3e1001e11e,0x7c4df12b3e17c2df,0x10e04e11e00e14e0,0x1151e0203df005e,0x1f104df66e02df1e,0x8c2df3e1881e11ec,0xc4df12b3e1bc2df1,0xdf3e2df1c1f1e8c8,0x110f2df1fe2df361,0xe8c503df4d2df10,0x1af2df5e185e1c1f,0x3df1303df11ff2df,0x1170f00e15101140,0x2b1e0212df84f155,0x95d1df92b44304df,0x2dfea2dfcccc52e4,0x6c4df2ba72fa2beb,0x2df01ecc1e44e52b,0xbe2df2e57e2df55e,0x42ecc0e70f0004f0,0xe541d2df4503df2e,0xf2df59ecc00cccc3,0xd1df17665e3bbe5c,0x3df313df5e52e618,0xb7cb4df7115f1741,0xe71f7e3b3e501fe3,0x713df6813df61e53,0xf19e57e71f3e51e6,0xe11ec1f2e100e198,0xe11e0ce8c6e14e55,0x12e51e14e90e5001,0x30e12e0ce10e07e,0xe4c282df4c314c10,0x2b2df0e3cecec64,0xb113e4c0e79a3df0,0xe14c36c4c0e4d1c,0x4c4d2e4c533df34c,0xc4c023df1e4c5b0e,0xf13df1e4d3c0e4d4,0x117c7c31e100143f,0x4c0e10136e101133,0x43df331bb330e15e,0x3d23df5b5b310e39,0xe10ea090df090df3,0x23135e14c4c11331,0x200212100300174f,0xdf0b2df0eebfcfc6,0x751df07b2df6b2,0xb5b5b055022934df,0x324c4c0e6c1cb11c,0x923dfa31121523df,0xedc0df5b543df5b,0xdf224c5b5b4c6c6c,0xc0df5bb23df5ba23,0x23df0e6c2eb2e6cd,0x4f37f823df723df6,0xe10011e7c314c4c5,0xe10136e1011330,0x10e3a43df335e131,0xdfa1e3223df5b5b3,0xb033df37e11ea643,0x33113110ea4e10ea,0x1311033b3b133131,0xeab1313aa4e10301,0xc7c33333df312e34,0x3df3f23df523df37,0xc133df4c3323df12,0xbbbb11bb2090dfa4,0x3df0e4c24c22e7c1,0xe7c11090df4c4c23,0x7c1e090df1bb1bb1,0x35e10131e090df7e,0x1011330e10011e1c,0x4cb81df4c313102e,0xdf3113461df723df,0xc43df39e10eaba33,0xfa1e31e10ea4e133,0x1313131337ea743d,0x133aa11c0f1c0f0e,0x1311030113110355,0xdf30e1c1bb11bb13,0x1dfa81df933df523,0xb5b823df623df3c8,0x33df5baf13df7af5,0x31e1c11890dfa5bb,0x90df1bbbb1bbbb1e,0xce1c3b43df3111e8,0xdf5bc33df5b30e1,0x7d64b4b61e4c3e89,0x5b413df5b31e5b7d,0x5b4c0550e715b13e,0xb1cb71f71f3e4c0e,0xb1e71f7d1e71f11c,0x5b115b1f33df32e5,0x1b1e4cd22dfbaf2e,0xcb91b91b41b9f3df,0x1e5beb2df1b2df2e,0x3dfcccc1b6b4df1b,0x4df1b1e5bd13df91,0xdf1ecccb1b1bcbab,0xdf4c5b5bb23dfa23,0xa4c233df033df023,0xbcb3eccaa4c4c12f,0x5b633dfcb2e1b5b5,0xa3ecc1be13df1b5b,0xab33dfa33df5ecca,0x3df043df2e5bc9fa,0x5e3bb41dfa5b5b14,0xb8e100e17c2df9e1,0xe11e3b003e105fe3,0xe107f1e12e014f,0x1bc2df5e11ebb2e1,0xe15511e909e100e,0x53dfe43df3e10ebb,0x991e1d43df661df0,0x11ebb1e16e9153df,0x15e91e1f43df0afe,0xdea4e5be100e178f,0xab0e5001e11e05e1,0xfbea5be10e0be14e,0x982dfe0fcc2e970d,0xfbd1df9d1df263df,0x63df55cc2df0e5e0,0xdf13f763dfa13df3,0xc3b753df3be0f463,0xdfe53df0ecc3bccc,0x63dfd53df3b55f53,0x5e0f3ecc3bf3f3b0,0xf863dfe0f853df5,0x5563df5ecc953dfe,0xf4a82df45e3b595f,0xf9cd1dfad1df9721,0x3dfb13df5e52e4cc,0xc77b4df7ac6fa7d1,0xcc4e3b2e58e3bccc,0xa53df4963df2e43e,0x3df2e5163df5e0f4,0x55ecc1e5c53df5b5,0x41df2e5663df00fe,0xebeb2602e2003e8c,0x222e055020834df,0xe041e011302e22e,0x1ffc220042e02204,0xecb10e0d63df1e26,0x16611874df004e12,0x1bb333e13b010edb,0xb1e3e63df4b4b31e,0xe11eacf39bf63df9,0x24e63e0104e12e22,0x551e62620e60e03e,0x302e20e00e1222e0,0x42e0226e641e011,0x173df1e20e6fc220,0xe16004e1cebb0e0,0x13b01dbdb1e611aa,0x73df0031e16334e,0xe21e15e60edb30e0,0xe1637e182e100112,0xdf0b4df155011631,0x1011a010e53e11b4,0xe144a7f173df0203,0x9e10011c0f4ebb4,0x100e16030edb30e,0x12e01e10e02e10e,0x17e0110e05503e16,0x1e07e10100e1005e,0x44997e49944994e4,0x908fe4501df1e499,0xe402e1b9e4995e49,0x12e9b119e4753df0,0xdb8e19b9b10e7b7e,0x109fe9b70f70f12e,0x15edb1e1de8cce,0x88112ecb4e18f3df,0x1df673df3a010e51,0x3df861df473df3d8,0xc0f3ebb3e13d3d57,0x3fb773dffb1e3be1,0xe0101e80e030e199,0x3c8ec0e8ec872e85,0xf18800e14e0551e8,0xf2e03110e010c73d,0x6ec2e8ec0553e094,0xf014e01e1801e105,0x403e102e100dd3d,0x12e01e18100e15e,0x102e10010e01e11e,0x2e82e00e63e0102e,0x51e8eb8fc662fc82,0x1df010e02efc2e05,0x400551e01130e0bf,0xc2e8fc0553e096f0,0xa73df05dc2df88f,0xb011831e1831e10e,0xebb4e17f3df213b3,0x334e13b010edb112,0x30e0873df0031e18,0x4402e10eacf030e5,0x2e05e13e03e102e1,0xe012e0403e101801,0x1100e106e100113,0x1400550e01e11e,0x51e811debb5e10e8,0x5a73df0aaf03a015,0x5be1c0f15e84e145,0x9944999e4012e84e,0x41e53e49944992e4,0x8e49905fe4ea4df4,0x3df0e502e1b9e499,0xefb10e9b0e19e585,0x70f512e59e156e12,0xae8c2e51e11e55e1,0x1e3c001ae502fe15,0xec7ec3c0eec4e616,0x16a83df8e60e3c00,0xe639f2e63113eb6,0x2e3cec66f73df668,0x3ce73df69b]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w71,w114,w126,w137,w152,w207,w229,w244],[w71,w126,w137,w152,w182,w207,w229,w244],[w71,w126,w137,w152,w199,w207,w244],[w71,w126,w137,w152,w207,w218,w229,w244],[w71,w126,w137,w152,w207,w225,w229,w244],[w71,w126,w137,w152,w207,w229,w257],[w71,w126,w137,w152,w207,w229,w258],[w72,w126,w137,w152,w207,w229,w257],[w72,w126,w152,w207,w229,w257],[w76,w126,w152,w193,w207,w229,w244],[0x5500000055000000,w126,w137,w152,w199,w207,w229,w244],[w80,w126,w137,w152,w193,w207,w229,w244],[w80,w126,w137,w152,w199,w207,w229,w244],[w80,w126,w137,w152,w207,w229,w239,w244],[w80,w126,w137,w152,w207,w229,w241,w244],[w80,w126,w152,w193,w207,w229,w244],[w80,w137,w152,w207,w229,w257],[w83,w121,w126,w137,w152,w207,w229,w244],[w83,w126,w137,w152,w207,w229,w244],[w84,w126,w137,w152,w193,w207,w229,w244],[w84,w126,w137,w152,w199,w207,w229,w244],[w84,w126,w152,w193,w207,w229,w244],[0x5555444455554444,w137,w152,w207,w229,w244],[0x5555555550505050,w126,w137,w152,w207,w229],[w89,w126,w137,w152,w207,w229,w244],[w96,w126,w137,w152,w207,w229,w244],[0xa0a0aaaaa0a0aaaa,w126,w137,w152,w207,w229,w244],[w101,w126,w137,w152,w207,w229,w244],[w106,w126,w137,w152,w207,w229,w244],[w106,w126,w152,w193,w207,w229,w244],[w111,w114,w126,w137,w152,w207,w229,w244],[w111,w121,w126,w137,w152,w207,w229,w244],[w111,w126,w137,w152,w199,w207,w229,w244],[w111,w126,w137,w152,w207,w229,w244],[w114,w121,w126,w137,w152,w207,w229,w244],[w114,w126,w137,w152,w193,w207,w229,w244],[w114,w126,w137,w152,w199,w207,w229,w244],[w114,w126,w137,w152,w199,w229,w244],[w114,w126,w137,w152,w207,w229,w239,w244],[w114,w126,w137,w152,w207,w229,w241,w244],[w114,w126,w137,w152,w207,w229,w254],[w114,w126,w137,w152,w207,w229,w257],[w114,w126,w137,w152,w207,w229,w258],[w114,w126,w137,w152,w225,w229,w244],[w114,w126,w152,w193,w207,w229,w244],[w114,w137,w152,w182,w207,w229,w244],[w114,w137,w152,w207,w229,w257],[w115,w126,w137,w152,w207,w229,w244],[w116,w126,w137,w152,w207,w229,w244],[w119,w126,w137,w152,w207,w229,w244],[w120,w126,w137,w152,w207,w229,w244],[w121,w126,w137,w147,w152,w207,w229,w244],[w121,w126,w137,w152,w179,w207,w229,w244],[w121,w126,w137,w152,w193,w207,w229,w244],[w121,w126,w137,w152,w199,w207,w229,w244],[w121,w126,w137,w152,w207,w217,w229,w244],[w121,w126,w137,w152,w207,w220,w229,w244],[w121,w126,w137,w152,w207,w225,w229,w244],[w121,w126,w137,w152,w207,w229,w255],[w121,w126,w137,w152,w207,w229,w257],[w121,w126,w137,w152,w207,w229,w258],[w121,w126,w137,w152,w207,w241,w244],[w121,w126,w152,w193,w207,w229,w244],[w121,w137,w152,w182,w207,w229,w244],[w122,w126,w137,w152,w207,w229,w244],[w123,w126,w137,w152,w207,w229,w244],[w123,w137,w152,w207,w229,w244],[w124,w126,w137,w152,w207,w229,w244],[w125,w126,w137,w152,w207,w229,w244],[w126,w127,w137,w152,w207,w229,w244],[w126,w136,w152,w207,w229,w257],[w126,w137,0xccff0000ccff0000,w152,w207,w229,w244],[w126,w137,w143,w152,w207,w229,w244],[w126,w137,0xdddd0000dddd0000,w152,w207,w229,w244],[w126,w137,w146,w152,w207,w229,w244],[w126,w137,0xeeee0000eeee0000,w152,w207,w229,w244],[w126,w137,w148,w152,w199,w207,w229,w244],[w126,w137,w150,w152,w207,w229,w244],[w126,w137,w152,w153,w207,w229,w244],[w126,w137,w152,w154,w207,w229,w244],[w126,w137,w152,w155,w207,w229,w244],[w126,w137,w152,w157,w207,w229,w244],[w126,w137,w152,w159,w207,w229,w244],[w126,w137,w152,w162,w207,w229,w244],[w126,w137,w152,0xf3f0f3f0f3f0f3f0,w207,w229,w244],[w126,w137,w152,w164,w207,w229,w244],[w126,w137,w152,w166,w207,w229,w244],[w126,w137,w152,w168,w207,w229,w244],[w126,w137,w152,w169,w207,w229,w244],[w126,w137,w152,w176,w207,w229,w244],[w126,w137,w152,w178,w207,w229,w244],[w126,w137,w152,0xfafa0000fafa0000,w207,w229,w244],[w126,w137,w152,w179,w207,w229,w244],[w126,w137,w152,w182,w199,w207,w229,w244],[w126,w137,w152,w182,w207,w229,w239,w244],[w126,w137,w152,w184,w207,w229,w244],[w126,w137,w152,w190,w207,w229,w244],[w126,w137,w152,w193,w199,w207,w229,w244],[w126,w137,w152,w193,w207,w218,w229,w244],[w126,w137,w152,w193,w207,w229,w257],[w126,w137,w152,w199,w207,w216,w229,w244],[w126,w137,w152,w199,w207,w219,w229,w244],[w126,w137,w152,w199,w207,w222,w229,w244],[w126,w137,w152,w199,w207,w229,w257],[w126,w137,w152,w199,w207,w229,w258],[w126,w137,w152,w199,w207,w229,w261],[w126,w137,w152,w199,w207,w239,w244],[w126,w137,w152,w199,w207,w241,w244],[w126,w137,w152,w199,w225,w229,w244],[w126,w137,w152,w202,w207,w229,w244],[w126,w137,w152,w203,w207,w229,w244],[w126,w137,w152,w203,w229,w244],[w126,w137,w152,w205,w207,w229,w244],[w126,w137,w152,w205,w229,w244],[w126,w137,w152,w206,w207,w229,w244],[w126,w137,w152,w207,w213,w229,w244],[w126,w137,w152,w207,w214,w229,w244],[w126,w137,w152,w207,w218,w229,w239,w244],[w126,w137,w152,w207,w218,w229,w241,w244],[w126,w137,w152,w207,0xffcc0000ffcc0000,w229,w244],[w126,w137,w152,w207,w221,w229,w244],[w126,w137,w152,w207,w222,w229,w244],[w126,w137,w152,w207,w225,w229,w239,w244],[w126,w137,w152,w207,w228,w229,w257],[w126,w137,w152,w207,w229,w239,w257],[w126,w137,w152,w207,w229,w239,w258],[w126,w137,w152,w207,w229,w241,w257],[w126,w137,w152,w207,w229,0xffffffff0000aaaa],[w126,w137,w152,w207,w229,w245],[w126,w137,w152,w207,w229,w249],[w126,w137,w152,w207,w229,0xffffffff22222222],[w126,w137,w152,w207,w229,0xffffffff33003300],[w126,w137,w152,w207,w229,w254],[w126,w137,w152,w207,w229,w255],[w126,w137,w152,w207,w229,w260],[w126,w137,w152,w207,w229,w261],[w126,w139,w152,w207,w229,w244],[w126,w144,w152,w207,w229,w244],[w126,w152,w184,w193,w207,w229,w244],[w126,w152,w190,w193,w207,w229,w244],[w126,w152,w193,w199,w207,w229,w244],[w126,w152,w193,w207,w218,w229,w244],[w126,w152,w193,w207,w229,w236,w244],[w126,w152,w193,w207,w229,w243,w244],[w126,w152,w193,w207,w229,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1126) (nx := stop_x_7) (decHints stop_P 7590 [0x20eeb001eeb121,0xeb00fc2fceb0efc2,0xeeb1efc0e805500e,0x1136611cfd83df10,0xf9949b993df9b463,0xdffb46886f9f583d,0x83df2eebfc4fb683,0x3df2d383dfec2df4,0xb9bebeb283dfeb18,0xcb21e1007e120019,0x611e610e1a0df001,0x68e144116583df1e,0xe61e1688c83df11,0xb1e83df90e6a93df,0x4ebb01552ec0f8eb,0x31d8fe83df18ec0f,0xdf183df328ff83df,0xfb8e73dfb7f88283,0xf2ebb3e3dfb093df,0x93df82e39ebb0ec0,0xffb80d2dffc2df83,0xffb30e13d8fb193d,0xe4b1e63e3dfb293d,0x7d3e613e4b74b7d0,0x7d4b1e60e81e602e,0x33e89b713df6616e,0x11e61e7d1593df,0x110e4b002e10eb6f,0xdf05511eb6f1e100,0xe144688783df8483,0x11393df181e1818a,0xe91e82e1693df18,0xb99cbcb993ecb440,0x40993ecb44099cbc,0x3df4499f41b3ecb4,0xe91ecbf73df0e468,0xd2df441b900fecb4,0x53df4a93df42e1b1,0xecb093dfcb953dfa,0x10e9b0e11ecb1e41,0xdf0e157e12ec80df,0xfb383dfce8c2ec80,0xa93df9b9b1e19bfb,0x3df19ce1ee8c9b9b,0x44999e45e8c1e119,0xefe49944997e499,0xe944997e4994499,0x502e1b5e521f21f5,0xf491e49e5b53df0e,0x449492e4ccf9555d,0xe3b2e52e3b21f21f,0xf91fb93df91f1e54,0xc53df0e5091fe13d,0xb8b3e570df2e19e5,0xa4df0e8b0b0e8b98,0xbba4df8b0e10e8ba,0xe8b570df570df9e8,0x3df8b8b5af1e8b13,0x11e8b0a3df5e8be9,0x93df9e9be570df66,0xdf11e09913ebc11f,0xc45df301bb301055,0x64df0020f301c0e3,0xa00550335a4df30d,0xfe31e038f31e00e3,0x332e0dbdb031e003,0x4d1bb61e8b113e8b,0xdfec6110110e600e,0x64d6e631136c6d14,0xe74e69b3df6684e,0x380df6ec6ec0b0b6,0xfca3dfec4d4d662e,0xa3dfec00ececda3d,0x10e02e380df3cece,0xaa1e0105d4df181,0x100b80df0020f31e,0xc8f2e05a4df30aa,0x54e0291df191df2e,0x6ec6b82df8b3df05,0xe73dffa3df3c3cec,0x2df02b2df74b3df7,0x3c05f13df0b3df2d,0x112e603c2e04e53c,0x3eb6166d4df1cb66,0xf3c6110110e60311,0x80e6f32df4e68a4d,0x1e603c3c8a3df3c6,0xcecec66ec66ab3df,0x69bd43df3c3c72e3,0xdf3c1b3df3cfa3df,0x9b3e603c03c3c2b3,0xf4d9c1cb110e9c1e,0xe3c36c9c1e4dd45d,0x3e3c0306a4df39c1,0x9c4d2e9c9a4df39c,0xc9cbb3df5e9c6b0e,0xc3c0e4d1e3c4d4d9,0xdf3c0b3df4d4d3c4,0x3e8b3ecd03c3c3b3,0x4df0e8b10e8b2e4d,0xe8b10e8b6c8b8be1,0x8b4d4d9e8b7a4df0,0xe8bcb3df5e8b0b7e,0x3df5b3dfbe4d0e61,0x3dfec2b1df0b0b6b,0x3df1e8bec82fec7b,0xb1e8b2e0bd9f0b8b,0xdf9b3df47e3b57e3,0xf2e4e2fc82df4cb3,0x2f6e54f73df4ab3d,0x2f023dfe2fbb3dfe,0xe0be5d53df0e50e,0xdfd74df161162001,0xea1f03110e318e1,0x3ce63dfec3df0e3c,0x3df35ccaf0d3df5c,0xe0a5f0303c3df2c,0x1f7b4d3df7b5c3df,0x42dfac3df3c3c0ea,0x1f6c3df03c3c0220,0x8c3dfd82df9c3dfa,0xc33a1f7c3df123df,0x3c3cabc3df1e03c3,0x3c3c1c63df1dc3df,0xdf8d4dffc3df5c5c,0xf2c3df5c5c85f7e1,0xdf3c3c1e020f3c3d,0xf03c3ea1f003bcc3,0x2df9d3df05c0073d,0x4c3df00242df14,0x3df0e03c0a1f0dcf,0xdf1d3df3ca1f005d,0x3c5ce82df3c8d3,0x5c0ea1f2e3c873df,0x7d3df3c5c3d2df00,0xf7b0323df223df3c,0xf2d3dfa1f07b6d3d,0xcd2e08bf03c03d3d,0xb332e18b8b33110e,0x14df333e10101e1b,0xb2e60e3c64df883a,0x1ed3df1611e8b11b,0xe16160e14e613e61,0x2e1010e3df113e62,0x301155df11e06610,0x20f31e053003e3bb,0x330d64df00550e0,0x3391df31e02e30e,0xb031e003fe30012e,0x3ed0f2e1012e0dbd,0x14df8b311910e8b3,0xb8b30b0e8bc14dfb,0x9e8b7c8b8be64df8,0xe8bfd3df8bd0fd0f,0xdfbed0f6613e8b1b,0x1131e8b2e1bc11e3,0x91106fe3b1313ebc,0x2e14d2df001bebb9,0xbe70f6e3baea1edb,0xe3b1e070f70f5e3b,0xc8cabab2e43e70f1,0xab03e3df2e70f008,0xdf0e0bb61e091ae0,0xde020f7e010e00e4,0x37e3df33ee0342df,0xf6e01e31e03f82df,0x9ce00e7b02e35d2d,0xe818821e4df2118e,0xe952e86f3df80e18,0xf3df22e801220119,0x84e9400dd3df0117,0xe81efb2e17e8995e,0xdf0e1001fe17c11a,0xe13b01e1559e12f3,0x3df4c23e14c24c27,0xb0cfe14eab4c4c9f,0xdf3df626c76f25ea,0x1e07e8d42f42f121,0x1004dfaf3df28d8d,0x2b004f3df3f3df12,0xf23e180df55204df,0x3df03e8d42f02042,0xe02026a3df0e0cf,0x3e8d180df00304df,0x4df42f973df0042f,0xdf42f083df42f10,0x3dfef3dfbe8d0e18,0xe0eb1df0441df0ff,0x60df9e90e180df2,0xf04df704df2115e,0x4df2be3df9e3df02,0x2fe3dfde3df1e1a0,0x60dfae959014df90,0x621e450df2060df0,0xc04df2627f2614df,0x9114df66ed3df611,0x95e060df5e9714df,0xbe450df94e060df9,0x15e9fb1df11e04df,0xdf20e8b3e450df2e,0x3df0b20b314df904,0x1e1b04df2ce3dfae,0x4df9920f3dfee3df,0xdf213e9575df941,0x4df8b28b2e911e45,0xd04df28bd61df281,0x4df8b8bfd3df8b11,0x60df2e9914df951,0xf5e9be450df060df,0xc1df11214df4e933,0xcfc2daf221225e90,0x20e04c3df02e26f,0x21e02e203022e055,0x20f0e0424df2e02,0xf5e200024df2e022,0x5e3258f223e0f14d,0x23b030edb31e0a1f,0x3df30a24df05e30e,0x24df7b1e33c3df2c,0x20e301e320f037b5,0x2d3df307e301f37e,0xa030e5300333d3df,0xf306f32e24df3033,0xdf124dfe61dff14d,0x7b30e0eb03fe32e3,0xe3020f037b824df,0x36313136301f06f2,0x3df1374f37e4df31,0xf7b2e0a1f3c3df2c,0x3023e20f57b324d,0x22442df2d24df22,0xf00624df0e02030e,0x3092df3c24df3320,0x320f20f302e300eb,0xd2dfdd2df0b24df0,0x3523df33924df33e,0xb0320f07b724df7b,0x1e020f300e0c3e0e,0x12202e201122e011,0xe23b00dbdb3e010,0x3df020e03e26fcfc,0x20020e055020e04c,0x200534df00e22e02,0xbb62880e0434df5e,0xc20e6c10e61f3efc,0x660fc03efc704dff,0x40b605df0b463113,0x2026c6c8bfcfc299,0x40b364df0b468860,0xc0b0b61f0e22e61f,0xc662e2d61ffc61ff,0x44dffc00144df1e6,0x6f344df2e2debfc2,0x86f010118002d2d6,0x32e0111e020f300,0x42df0a00553e010e,0x52e0daf691df2e0a,0x192dfd54df0550e0,0xfa73df00ebfc6fc6,0x2354df2183df444d,0xdf1e2df002c6b2df,0xe5ebeb05623df544,0xebeb555e0eb2e04,0x8e4df02ccb0d63df,0xf14df0d2fef1df,0x100f14df00ebebaa,0xdf00844df1e0ebeb,0xf02c0173df0ebb80,0xf0b42df542df164d,0x1df3b464df00f14d,0xb0434df00791df59,0x5564df5944df0e0e,0xdf344df2cb80df05,0xdfeb2c292dfebe54,0xdfebeb473dfeb644,0x55eb283dfebebc44,0xf2c854df744df2c0,0x4dfeb2c7b2df5b2d,0x50823df723dfebd4,0x51e0b80df05a44df,0x85eb80dfdb5b44df,0xf9e4df11efc1eeb8,0xdfeb23113661e02d,0xf9b460eb03eeb234,0x4dffceb9949b445d,0xdfeb26886d42df26,0xdf0c40eb0ebeb734,0xcfcebebfc0c0c664,0x23e2df954df2eebf,0xc454dfe43dfebeb,0xc0cc44df0c444df,0xc0c054df0cf44df,0x50c0c503e0c0eb0,0xc9c0e6c11eeb6b6b,0xf3231121924df329,0xdfa030112110334d,0xe0c6b945df6b554,0xe29c6b6b9c6c6c,0x6b764df6b654df02,0xeb2e6c1eeb6c6c0c,0xfeb544df6c6ceb6c,0xfeb154dfebebd44d,0x5e0c0eb0ebeb254d,0xf3e04cf0e0f2f9e4,0x3b2e002f0e0424d,0x4201e5de0f42df5e,0x24e2df02fe4f54df,0xf1e02923df2554df,0x9e4be0844df0353d,0x4df3e0212df0e0cc,0xe4cd0df2e0a0e062,0x52e0052df0e051f6,0xe3b534df3b3b001e,0x4064df422e3b35f0,0x2654df25e2df04fe,0xf0e53df1e02a23df,0x12109b255ce0944d,0xe7b02e6c017b7b0,0xe54e7b10e7b724df,0x7b6c6c5edb70f501,0xf9b1e53e6c01e5ce,0xc1e9b383df9b454d,0x5e0be5a44df509e6,0x6c00fe0b24df5e01,0x1e03e6c01e5ce00e,0x1e8483df8954df8,0xbe0754df07e6c06c,0xc904df25e6c0b0b2,0x8b8bbc3a3dfbc1ef,0x3dfbc121bcc24df2,0xdf0bf54df0b9bc7e,0x6c1e390df0b0b675,0xb0e0b0e8bfcfc23e,0x64df0e8b28b28b8,0x390df0b0b864df0b,0xdfde6c0e61f390df,0xfcc54dffc0b0bb54,0xdfd54df1e2dfc05f,0xb0b56f0b73f0be54,0xf8e012e05e390df0,0xf65e03e6c7e0d24d,0x6c01e6583df6264d,0xdf2e05ce09e6c3e0,0x1df051f1e4be0164,0x1f0024df3b3b00ff,0xf364df458e3df00d,0x2e451f392df4864d,0xf7e54683df4664df,0xf51f764df51f7e2d,0xf53df0e5051fb23d,0xe061e0be5564df5,0x8e0612df0e010e01,0xb001e54e010e020f,0x64df5e0252df5e03,0xdfa64df201e55e09,0xeeb1e02492df8b64,0xdfebeb28e2df5e02,0xe0604fe00e500c23,0xf3e019f0e010e010,0x352df00fe010e020,0xf6e64dfc64df6ee0,0xe02eeb1e011f592d,0x3dfebeb11f9e2df5,0xd64df000edb00d2,0x8e098f0e0118e9be,0x91e54e010e0074df,0x4df5e0452df1e06e,0x61f991101e55e027,0x6ee00e502e11e0be,0xdf0e0ae6c0e010e0,0xb001e54e010e0374,0xc01e5ae00e6c5e03,0x3df8674df81e03e6,0x574df0be6c1e878,0xe16331e1bb33119e,0x9b1e3ec3df4b4b31,0x11bb129939b5b4df,0xacfa74df32e15ebb,0x101974df4e1bb11e,0x3e33e1acfacf102e,0xe4df310e317f337c,0xe4df9c1e30d3df3c,0xe3a70dfa70df39ce,0x1e13b0e2d52df221,0x6e3d84df330e2112,0xe3333df1e3ce2df,0x33aa0e38e1df00,0x1bb33113b030edb3,0xe3e45df331bb333e,0x331e133a04df3310,0x1e31d3df8831a3df,0xbb129930b705df0b,0x1c04df12110ebb11,0xcf084df30e13b101,0xb1bb0e1bb0e1acfa,0xdf3e11e760df2e1b,0xf760df102e101f74,0x53320f7e311760d,0x3df2d3df3550333e,0x302e3a030e51e33d,0xd7f434df358f323b,0x103fe3a184df0110,0x7d0e03ea0edb30e0,0xdfce4df2b84b4b0e,0xf1e0a24df032b922,0xe01e7b0e0a1f0a1,0x7d5e0852df07d7d,0x1016692dfa84df0e,0x3df384df613df001,0x12e0110e30e07bf2,0xe133074df331e07e,0xe05501e3ad3df331,0x3b1e0274df001e10,0x7e10e00e10e00e1,0x7c18118111e01e10,0xdf032e0b24df030e,0xd3df0bd3df3e0374,0x6fb6f0e01e7b0e0c,0x67c7c0e015e07c0b,0xe33e7c07c0e01101,0x5b4df32ecb2e0110,0xdf359f3cb3f63df3,0x24df359f38cf3ee4,0xb4d3df5c3df1e7b5,0xdf5edbcb21e3b0e7,0xdf335edba6edba52,0x3cb3cb3792df3b84,0xae2df7b7b31edb2e,0xb3133df33484df33,0x32e7baa3553df1ed,0x929a74df2ecb0edb,0x22df2fe4df2cc244,0x3df1e0624df2cc2d,0xcb21ea0e05d3df6c,0x4df3b3bb52df5e3b,0xf23b3b0e0a5e3b53,0x2892df4c84df084d,0xdf0022e3b1ecb2e4,0x33dfa584dfa2be2,0xdf063df2e3b233df,0x30e11e3b2e0a0184,0xf33e7c119b31e19b,0x3df7c3df1e7b724d,0xb6e3df6edb0e7b6d,0x3edb11c80df270fd,0xc115edb15edb7c7c,0xc1edb2e19b19b1e7,0x13132e7b1133b9e7,0x924df310e312e31e,0x7d3df8c3df3384df,0xea484df0ea5e3df3,0x9c29c22e7c13ebb0,0x110ea584dfa204ea,0xea2e7c19ebb1e7c,0xd84df32e19ea1e7c,0x4df33e7cb75df7c,0x24df32a3df30e13b,0x9c3df0b30ba84dfc,0x84df30f2e8b8d3df,0xf30f30f775df30fb,0x4df22e7c11e760d,0x8b28b2e93df8b11d,0xbc84df0e8b30e10e,0xe7cbbbb1760df8b8,0xdf2e146f1984dfd,0x35e760df31131e76,0xd24df31e10e312e,0xdb1e09d3dfac3df0,0xb01cb21e7c113b1e,0xc0e3b102e10163b3,0xb1e016e3bde7c3b7,0x8ebb1313e01131e3,0x12032df21f4df211,0xaa1fbc3df1e020f2,0x3ebb3ea5ae84df8e,0xf22e52df2294df01,0xf6ea7a3df0e0634d,0xb1194df112eaf84d,0xea11de2df001beb,0x9eea094dfaa433df,0x1207f22f4df2118e,0xdf020494df234df2,0x694df8ea1c3dffb3,0xdf2a94df211be95a,0x94df6734df212f52,0xdf8ea8a3df66af2c,0x99113eaf94dfa794,0xfe2df1594df1bebb,0x99ea0e9894df92e1,0xdf1132df994df11e,0xc3df1afb94dff24,0xb99110eae94df3ea,0x10f2df1d94df1beb,0xbb9ea0e90a4df92e,0xdf334df33e7c118e,0xeb3dfdb3df0301a4,0xebb3ea5a2a4df8ea,0xf5ea9c29c22e7c13,0xebb1e7c110ea3a4d,0xe0118ebb9eabe7c9,0xb003e57ea8e078f0,0xe0062df1e02ebb03,0x4a4df1101e52e018,0xa0e502e11e0bebb1,0x1fe3bf72dfde3bce,0xf4df313631313630,0x1e020f313282df36,0xdf338e3ba1fcc3df,0x2e30063992df37a4,0xdf332f2df0036630,0xb1edb3533df336a4,0x3e034f3c05a4df33,0xf21f44e3b2e59e3b,0xb52f2e5ae21f665d,0x163df2e5633dfcbc,0x882e11e5da4df8e5,0xefb1e11e81e101e1,0x16e96e812fe16e92,0x97e69918fe6ae8ce,0x61e10e6905df6e69,0x115e6373df60e10e,0x61e9b2e15f2df100,0x9bf0111b4df0b4df,0xfe10e917fe612e0,0xfe14e63e1011661,0xe61f8e90ffe05e60,0xdf3e09a2df0e011d,0x16f2dfce010e03b4,0xe04b4df000edb02e,0x13fe102fe3bbebbb,0x4e3b3e100e13b4df,0xe100e12e002fe1,0x311333b4df3ee17e,0x4b4df01133fa1df,0x30e09e11e02e150e,0xf104e1012e0dbdb0,0x5b5b934df3e1382d,0xb4dfabab1e19a3df,0xfeab1c0ffe13eab6,0xc101e1872df5e11c,0xdfa23e14c24c2117,0xf0e101efe10ea8b4,0xe100fea559e14c2d,0xba34df11032df108,0x4dfaa1e1aa3df5b5,0x1703df10fe10ea9b,0x2020cfea1c0e10ce,0x22e8d972df0e8d20,0xe50e02022e50e06c,0x8da45df8d2ec0df0,0xeb4df621e8da75df,0xf80c4df81e512881,0x5df8d23e54e8883d,0xb4df2551e08e8db4,0xdf113df1211c4dfd,0xdf50eec0df6e5213,0xf1f0f11f0f9e5fb4,0x4c4dfaf3df30e80,0xfb34df037cfb12df,0xba3dfecf2b2bc34d,0xdf780df780df3113,0xe80f110e780df6c4,0x2df639255df11631,0xf2e12b1f0f11bb88,0x31108fe80f1e780d,0xf1cab2df380f80f0,0x7f115c4df35e780d,0x1011813132e2b4,0x2df00bf3df30e80f,0xd34df0e0612df51,0x1df0e50e0113550,0x55df11631e80f114,0x1e511bb782df6393,0x43df1e80f1ae51e1,0xe00e80f2e50e80f8,0xe604fe51c35e80f1,0x6e190df8e199113f,0x1660e1007fe8c2e1,0x5e61e13b01e1558e,0xfb1e11e8188108e1,0x1e83e1bb8e14e92e,0x8e1880e10ae18de1,0xf041f9e83b01e155,0x1e4d0012e70273d,0xb74df0fcf00e34df,0xdf000d4df0e0a2f0,0xf1bc4df673e4d2a0,0xf0041f41f1741f41,0xfdc4df41fb73df41,0xe6a0df41f983df41,0xc502df93f06fe4d0,0xf171ec4df9c4df76,0x2a0df00582df482d,0xdf3e044f0cc4df3e,0x63e4d10fe3b0e2a0,0xdf006176614d4df6,0x6a83df66d4df6c73,0xf4d4d803df2e4d4e,0x76c602dfce4dd45d,0x2df1717d4df3d4df,0x5d4df5e3b282df18,0xdf0e3b3e0941df0,0xf1ed0f0e13e7117b,0x74df37371df7f34d,0x77bd4df773b2f11e,0x11631ed0f11670df,0xf11bbfbf639655df,0x4df0e17b0df17b0d,0x1e670dfb83df11cd,0x4df9c4df306fed0f,0x3f12dfe12df0309d,0x135e670df7c622df,0x110fe3b5e670df31,0x9755df11631ed0f1,0xe101611bbde1df63,0x3df3ed0f1e014e62,0xdf33b2edb0ed0f94,0xf19f812df1e0ac4,0x3e01135e3b7c33ed,0xe0603e6c0efe0131,0x83df65e4df61e012,0x4df1e006fe6c1e6c,0xb001edb4e010e02e,0x3e6c1cfe04e4df03,0xdfed0df1e012e060,0xdfd83dfed0df9e4,0xe0de6c4e06c1e0ed,0xe054e010e06e4df0,0xfe3b9e08e4df03b2,0x116311631e7c110e,0x6fe7c66102e1016,0xdfbe1df1e02e4df3,0x130e3b4edb2e0ce1,0xe7c19c1121313e01,0x9c21e12e7ca72df0,0xcfe4df9c231139c2,0xce45df11a70df9c9,0x6311631e7cb75df7,0x2e11a0df11a0df11,0xe7c17f7c31ea70df,0xca43df2e7c903df2,0x30de4df3e4df33e7,0x3033e7c85f9e1df0,0xa70df59c0f4df9c0,0x105ea70df31133e,0x164df4e0d24df32e,0x1610181c1c003300,0xf4df1a0df1a0df16,0xf307e1c01ce83df3,0xb1df0b1df1e02e4d,0x13050e04e4df2e01,0x7b0e011a00551e01,0xdf1e610e6012e01e,0x11a94df12116264,0x112e190df0e14401,0x6885e4df3e165e16,0x3e63e1be4df121e1,0xf13f4df90e6545df,0x1010115f4df14f4d,0xdf11e90e9b11000e,0xb704df604df0e640,0xf0c93df0d1df4b04,0xca3df8cf4df8144d,0xe3df11f74dfda3df,0x640df4e9bf4df990,0x1e10e0b5e280df5e,0xfe640df7e280df99,0x18f4df7f4df0e102,0xf4df5e9ed1df4b1e,0xe988bbf811af4df9,0x4df02e1a04df6e15,0xa3df471df005df24,0xe14e9105df991e1e,0xe18f4df1afe10e94,0xbb5e91e14e93e100,0xdf63011e04dfbb11,0xdf571df344df6b91,0x31e1bb0e13d3d305,0xb0e1bbbb30e1bbbb,0x1c0f1e1bbbb11bbb,0x3f45df31e12e3d0e,0xf311338f4df36e13,0x4df9f4df11335b1d,0xe3d11aa1e15011af,0x30b805df0b1e3112,0x614df4b2e630e199,0x4b6e60e80e604b4b,0x64b61612e0b1bb6e,0xb4b2e71f1662e10f,0xf0e4b00e4bcf4df4,0xf1610e614b4bff4d,0x1134e10f7d7d005d,0xc8b1e921f21f42e6,0x9714df9114df91ec,0xf0e4364df43b902e,0xe9441b4084df9b3d,0xb21f21f2e93e21f1,0x1f9921f21f0e90e0,0xe0b21f21f9921f2,0x9bf4df9becc440e9,0x9a0e9105df0e900e,0x5df9900e9205df0e,0xb44405df2e41b430,0x464df3e0e24df301,0x92df765df00331e0,0xe7d673df6c25df6a,0xf7f83dfb05df1010,0xbf2df0cb2df7d25d,0x3dfc05df513df001,0x1f001f7d7d07b93,0x51e0a2e01e7b0e0,0xba00551e011307d0,0xdf35a1dfc25df31b,0x33174df671df644,0xebb3113d3dd05df,0xde1c0f4e10ebb0e1,0x993fb035dffb33e8,0x1510011aa1e38ebb,0x31bfd25df3b72df3,0x51df03771df744df,0xdf33370dfe05df02,0x1c2df30e1cde3c75,0x3e3b03dfa03df0e3,0x6b1e31e10e3b43df,0xdf370df36b635df,0xaa3e36b1e1530337,0xed1e4a030e530033,0x24df124df0962df0,0xdf0e08a1df48f006,0x84df2e5564df5944,0x5df305df4aa00a01,0x5df44edb92df486,0x500cb59573df449d,0x93dfcbaf05dfa45,0xdfe05dfeded2e5cb,0xb2dfbb2dfeded535,0xfaedcf2df0e50ede,0x5b33dfa33dfa215d,0x1df9e5aa5563df2e,0xbbe5a1e5bc1df5ac,0x724df30e1c17b11f,0xe7ba8fe91df7b7b,0x53113557b7ba44df,0x9b31e1c113e3df2e,0xe51c80df5119b311,0x5193df11015df110,0xdf9e51ea04fe1c1e,0xb7e510e5170f5cc1,0x37ba62df7b37b33f,0xdff91df7b7b824df,0x7b7bb44df0e7baa1,0x334e3df2e53aa355,0x39b33c92df3965df,0xf5773df39b3035df,0x33115df331e5f60d,0x5df3c4f31e5293df,0x1e53fb2df3c4f363,0xdf33315df33df2df,0x5aa5a63df1e53c33,0x1ebb7e5a0e51ea1e,0x62df3f4df1c0fc0f,0xdf30a1dfb05df31b,0x3dfc5f88c44df444,0xf110eaf05df5eafa,0xbb0ec0f6ebbc0fc0,0x515df82e35ec0f3e,0xea11ff2dfaf2df8,0x84ea015dfaaf43df,0xea5a06ea115dfa0e,0x924df30e1c11ebb7,0xdf364f1a1dfc05df,0xfe7f6b6bd44df544,0x10ea215df3ea0b3d,0xabe1c02febb1e1c1,0xa9c1df30e11e1c0e,0x185ea07ea315df0e,0xf0b24df31c1c0101,0x574df003bf2a1d,0xfe0df0e50e011355,0x5501cb51e31e1c11,0x10393df11515df11,0x9e1c51c531331155,0x12e5fe0df5e50e1,0xe62df011ebb1314e,0x3a1df0020f224df0,0x8af00e44df0e001f,0xdf110ea715df3ea0,0x15df1106febb1b65,0x2df3c2df11835df6,0xf003df0915df014c,0xaad33df0ea11103d,0x110fe012fea815df,0x1108febb1c65df1,0x3df2e0107c2df2e,0xdb00cea0edb02e12,0xf1104fe3b05fea1e,0xc2df001bebb1d65d,0xb0edb4ea1edb2e16,0x62df4f4df11e92e3,0xb04b234df034df1f,0x44df04a3df381df4,0xf7f8d15df8054dff,0x5df3ea2b3df1b3df,0x108febb99110eaa1,0x9c2df14b935df4b1,0xf18f15df811bc2df,0x5df92e1403df303d,0xdf11e912fea3e9b1,0xdf134df1072df5f4,0x3ea5a3df281dfc15,0xbebb99110ea025df,0x92e1ac2df1e15df1,0x11ebb9ea0e9125df,0x225df334df30e1c,0x54df03181df081df,0xfc71df6b6b254df1,0x10ea325df3ea3b3d,0x6fe1c04febb1e1c1,0x2fea5a425dfbea0,0xf32e0372df030308,0xf30001f4a1df0020,0xe50e075f9d0284d,0x2df3075df336f0df,0xdf331363133e83d9,0x3df6e5493df33625,0x3df313a35df31360,0xe33df33725df3321,0x3b0ffe56f0df1e53,0x92df3175df3310fe,0x5df331363133e83e,0xf3135e5593df33a2,0xdf33413df313b35d,0x3b1e53f33df33b25,0x60e80e66e3b0cfe5,0xe604b4bc94df4b0e,0x3e7d161e7d2e84b1,0x3df4b4b7813df661,0x4bd15df4b3e89b05,0x61e7d1a25df3601e,0x611614b4be25df4b,0x7e9c0e6b9c1e9bae,0x3e71f15e7d71f71f,0x6e6b71f71f7d5b7d,0xdf36b1e7d1b25df3,0x9f4e6b0e7d110f25,0x1074df11e05e13e6,0xe12e90e5001e102e,0x1c0101180efe521f,0x4df35500754df01c,0x113000af67f0037,0x1e1c110b0df0e50e,0x1135df1e163113e8,0x506fe1c5e5693df1,0x11b6f4e0b0df08fe,0xf1cc72df0e1c1b6f,0x1df6b6b854df354d,0x5df474df34b3dfd7,0x1130377f351df043,0x535df370df370df3,0x1cf45df110e370df,0x16b1b6f1e1cd75df,0x1e370df3e1631163,0xdf1c1cc03df1e1c1,0x7e1cc43df2e1c1c2,0x33e1c1e6b31131e1,0xdf56b735df6b030,0x74df8954df187e37,0x1d94df1594df6886,0x1eb6f1e811440101,0x515df185e18188e1,0x1e4bf15df4b4b11,0xdf4b4b2e1135df18,0x551ae81e14b4b335,0x5df4ee3b2e56e3b1,0xff92df4275df40,0xd73df449c35df3e4,0xf6e5da4df53ecb9,0xf745dfd35df00f0,0xfd13dfc13df00f0,0x3df043dfae35dfa0,0xa04fe5663df2e514,0x41b991ecba50e01e,0xf0e4664df44672df,0x4dfa794df2eaab3d,0x4ecb4e93b902eaf9,0x3df441b9aecb0e9,0x1b153df2e9cc2ea5,0x63df963df4545df4,0xaa15df2eaf05dfa8,0xea4e45902ea025df,0x501ea045df145df3,0x4df3e10ee90df199,0x894df2e19bfbfb45,0x9bdb13b2e10a4df1,0xf5e8c9b9b545df9b,0x5dfaa0ffe11ee90d,0x125dfab15df2ea01,0x1e170fbeab5152ea,0x54df1ecc1ecb1155,0xb3df9c6b6b764df6,0xa3a4df2ea584dfab,0x3fecb3ecc0ea02e,0xccaccaa7eccb93df,0x325df2ea215dfa3e,0xe35df1ea1e6b02ea,0xdbaa00ea645df2ea,0xbebb1375df1104fe,0xedbaea1e52e10e51,0xdf505df87edb2e56,0x81e5d4f0a2df8475,0xe51e8793df8245df,0x43dfd4f845dfd4f1,0xb9e5253df1e5d4f2,0xe53ecc7edb2e56ed,0xb893df9b345df9b1,0x4fedb9e57ecc6e59,0x2e12e5ce21f99110,0x91104fedb9e591e5,0x52e10e51be290df9,0x5df404fedb9e591e,0xf2f1a2df4675df60,0xe4993df4445df2e4,0xff2f945dff2f1e51,0x453df0e50f2f543d,0x705dfcb04fedb9e5,0x559f2a2dfcb775df,0xdfaa59f4e52ecb1e,0x3b9e5653df2e5643,0x2e43ecc4e3b2e56e,0xc6e54a93df4545df,0xdf9b06fedbae53ec,0xf3a2df9b875df805,0xf4e52ef60df1e5c4,0x63df2e5743dfaac4,0xe0d72df011e99e5b,0xe90e50e010884df2,0x2e15001ee94a2df2,0xfe3b3e9be591e5,0xf001ce97a2df9911,0x5df3b1edb2e1d03d,0xdf13b3b13e01115,0x4b904df804df0e64,0x8bd93df1d1df4b8b,0xbd55df0bb54df1e9,0x984df6b3df5b3df0,0xe9c55df991e3df11,0xde640df97e640df0,0x55df855df0e10e0b,0xb9e9fd1df4b1e19,0xa55df2e9e4f991e1,0xb0babf0b11b55df,0x8b2e1b04df2e15e9,0x1df265dfc54df1e1,0x65df991e17b3dfe7,0xe1955df0dfe10e93,0x15e98e1ce93e10b0,0xf93df11214df0e1c,0x36f8b765dfc24df3,0x4dfd54df8b3ea1df,0x8b3dff71df0b0be5,0xdfca0dfca0df3113,0x1bbbb10eca0df865,0x1cd75dfc75df1c31,0x1df313955df306fe,0xb1b55dfa55df136b,0x2e3d11c0f0e15bf0,0x65df0b930b0b30e1,0xa0df0b0b875df0b9,0x3133e0b0e10b11ec,0xb3e8b814df2e8b1,0x4fe71f0e69e8b3e,0x165df2e0bd55df0b,0xbe6f4b265df12e0b,0xb10e0b175dfde0b4,0xe8b3e13e8b5e1be0,0x65df1c65df20fe15,0xfeab7c1df10b2e1d,0xa4df2e11e0b5e101,0xe10eab2e0b8b2e14,0xb4e14e0b3e10b1af,0x14df514df1ecc4e0,0xf064df0a3df8b999,0xfcb3df8b0b8b864d,0xf998b8b22f8bc84d,0xb0bc55dfbecc0e21,0x65df965f9365df90,0x5dfccf90b9565df4,0x275df2e0be9f0b86,0xd41df0b0b]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 295 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w3,w126,w137,w152,w207,w229,w244],[w6,w126,w137,w152,w207,w229,w244],[w11,w126,w137,w152,w207,w229,w244],[w19,w126,w137,w152,w207,w229,w244],[w41,w126,w137,w152,w207,w229,w244],[w47,w126,w152,w207,w229,w244],[w52,w126,w137,w152,w207,w229,w244],[w57,w126,w137,w152,w207,w229,w244],[w67,w126,w137,w152,w207,w229,w244],[w70,w126,w137,w152,w207,w229,w244],[w71,w126,w137,w152,w207,w229,w244],[w80,w126,w137,w152,w207,w229,w244],[w84,w126,w137,w152,w207,w229,w244],[w114,w126,w137,w152,w207,w229,w244],[w121,w126,w137,w152,w207,w229,w244],[w126,w137,w148,w152,w207,w229,w244],[w126,w137,w152,w182,w207,w229,w244],[w126,w137,w152,w193,w207,w229,w244],[w126,w137,w152,w199,w207,w229,w244],[w126,w137,w152,w207,w218,w229,w244],[w126,w137,w152,w207,w220,w229,w244],[w126,w137,w152,w207,w225,w229,w244],[w126,w137,w152,w207,w229,w236,w244],[w126,w137,w152,w207,w229,w239,w244],[w126,w137,w152,w207,w229,w241,w244],[w126,w137,w152,w207,w229,w243,w244],[w126,w137,w152,w207,w229,w257],[w126,w137,w152,w207,w229,w258],[w126,w152,w193,w207,w229,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 295) (nx := stop_x_8) (decHints stop_P 1912 [0xbb1cf8ebb080dfaa,0xb12dfa515aa11c0e,0xbb03f2ead22df5ea,0xf3bd3f3b25f3b11e,0xa45f0ea3b2ea3bd6,0x72f1bebb1f1f110e,0x4faa23f0ea11e1f1,0xafbfaa13baa1cea1,0xa1c0ebb76f5ebb0e,0x2f11ebb8eaea0dfa,0x3ea02f5504f113f1,0xdebb1a2f110eaf3f,0xaad1f0ea11c6f551,0x3f506ea55ea35f,0xef1df550bb550955,0x22df550a3e51c0e5,0x803f2e5e22df2e51,0x1e50082f08d0e6f0,0xe50e0d6f0e3f53b,0x33f862f53f8cd0df,0x1e865f8f6f81e58d,0xe4f8d24f8d05f2e5,0xe592f5cd0df1e58d,0x91e5ccf5503b550b,0x55040f40f0e5096f,0xdf2e51c0e5002df,0xf080f034f085e5ea,0xa044f550047f0095,0x41df8ee0df0e50e0,0xbb580fd9f8e9f9,0xf441df5e52ebb55,0x5ee0df1e5a73faa8,0x1f0e1c0e51e0aa3e,0x1f9d41df997fb1fb,0x77f151df0e3bb1fb,0xf361df575f5661df,0x3fa861dfa5f67f26,0x3b3b502df461dfab,0xdfdbdb17fdbdcfdb,0xd3b1af3bb1f1e970,0xb3af2af1c0e3b0e5,0xbd5f4afc7f3b82f3,0x27f3b3bb5f3b25f3,0xb1f3e5d970df3b3b,0xfb7fb1f87fb1fa7f,0xe970dfb1fb51dfb1,0x5f13f5af7afbe5d0,0xf5d3e40f5e970df9,0x3ffcfd7f1e5d9e40,0x1dfbbbb6afd61df3,0x71df790df790dfe6,0xbecfbe5d0e790df3,0x1df5e790dfd9fbbb,0x41df3b281df77f25,0xc1f9c1dfe71df3bf,0xf9e41df9381dfc1f,0x71df0e1c0e5c1fc1,0xdfaf4fa881dfc5f5,0xf5ea80dfff1df581,0xe5dc1fe7f481dfc1,0x5f55081dff71df1,0xe1f08f181dfc71df,0xfa80dfa80dfd71df,0xf3e5d0ea80dfb81d,0xfa81dfc1f8af55c1,0x50e70f55c1ff7fc1,0xc6f59af18f9e5d0e,0x1ea80df1e5441df5,0x3b051df3b1a5f0af,0xbb19191bb18c1df1,0x522f51c5f671df1e,0xdf11e70f1bf1df1,0xf0e5d1bb11bb2e87,0x1dfaafe4f591df38,0xa28f23f11291df19,0xe870df691df870df,0xf2e1bb1bb1e5d110,0xe5daa3e5d11e870d,0x3fd1f1106f391df5,0x2e91e40f5e870df7,0xf65159911c0e9e5f,0xf1df10ebb9916f1d,0x3f2e9032df1e917,0x91df61af6193b2e9,0xe616f91df6e6f6e,0x95e40f2e9662a1df,0xf11a1df13b4e40f9,0xdf0e93a1df92e1e7,0x3b9915e934f110a1,0xe92bf3e97c1df991,0xf10ebb9910ebb1c0,0x2e9132df1e915f1d,0xdf187fa8f11e903f,0x18a1df5a1df557a1,0xe40f4e964f991bf1,0x13e40f991e40f552,0xf9953bf52e18af55,0xb9911e92e511aa1d,0x9bbbb992ebb99bbb,0xe93ebb51599bbbb9,0x1df1b51dffa1df18,0xebb36f65f1b1dfea,0xdf1eebb4e946f991,0xe95bf92e1f7f12b1,0xb5e91ebb0b1dfbb0,0x3b3b0bb3b3b093e3,0x3f3b01c0e3b93f,0xb3f1df3b3b0a3b3b,0xf5e3b54e3bc7fde3,0x68bf88f61e3beb1d,0x65a1df0064dd61df,0xdf004d1e636f6b8f,0xb4daaf4d54f4dc71,0xb3e002f07bf3b1ed,0xf40f0e3b029f97e3,0xe3b602df3b3b040,0x1df3b3b053b3b01c,0xb6e3b080df3b3bed,0xb0aa8e3bb5f5e3bb,0xe61df69bf66f61e3,0xe62ebb1bf006d0f,0xfaad0fd71df00d0f,0xe0a056f3b1edba28,0x9061f61f5500e3b3,0xf09f06c6cbb090bf,0xf3b3b01c077f351d,0xdf0ac3fa0dbfcc1d,0x7f56d1df03b06c1,0x91df061f0e03f055,0x3af2afbd1df06c0e,0xb0d1df3b00e53b00,0xdf57d1df0e3bd3f3,0x1d1df6c03f055cd1,0x61f6cd7f61fad1df,0xf4d1df61f7a1df00,0x6c05561fea1df61,0x81dff71df09d1df,0xf56c38f6c5d1df6c,0xdf2d1df03f058d1d,0x3f0047f004f03d1,0x948f91e1df2ebb5e,0xd2f2e1df7c7cbbbb,0xfcbf7c7ca5f751df,0xffb1df555f5ebfdb,0xb8e1dfdb2e3b0c1d,0xb1e080dfdbdb78fd,0x7cbb3bf91df3bbbb,0xf3bd5f4afde1df3b,0xea0e3be3f3b0d1d,0xdf3b3b9e1df1e3b,0xbbce1df3e1dfbb08,0xdfbb6e1dfbb7c6af,0x7c0e080df2ebb8a1,0xfa7c181df7c7e1df,0xa291df191dfabe1d,0xdf080df3bdb85fdb,0x4e080dfa44faa4e1,0xf3e907fe3b1e40f,0x471df3b3b11c1be4,0xb3b150e3ba9f0e3b,0x17e3ba0e3b4bf3,0x4f3b1edb2e1481df,0xb5d5d5e3b13e0118,0xe1df2e3bbd1df4e3,0xe3b0bb63e5d7e3bd,0x1df63cf6a8f00691,0xbe5d3b5d3b1e6fa,0x6f3b3b053b3b057f,0xe3b2cf4e3ba0e3b8,0x3b3e012f0a3f03f2,0x5d140f1e90e40f0e,0x1df3b2e9ac1df90e,0x3e1df88f53fb9f1d,0x40f2e94cf9966f11,0x40f9940f40f2e93e,0x40f9940f40f9940f,0xf9be5dbbbb7e940f,0xe02df99150e9d02d,0xdf11f02df7e9a0e9,0xa1df84fbb5e9941,0xc1df1c7afa3f1cbb,0x7f43f3b212dfdbfe,0x1df2d1df3b8b1df3,0xa4e1df7bf92f553d,0xdfa5512df5a56fa,0xbba32dff02dfbbea,0xb9312dfbbbb1cecf,0xb55bbbb94a1dfbbb,0xb812dfbbbbaa1dfb,0xc1ca55bb0b1dfbbb,0xf1c1c722df412df1,0x8f56cf51cc5f771d,0x391dfa19fa1c9af1,0xa0dfa5612df5a06f,0x5712df5aa0e50eae,0xea551eea0df5594f,0x3b3e57e3b1ea3e50,0x71ffcf6d8fb9f69e,0xdf6caf692e5bb2e5,0xdf2e51c2e51e61b1,0x91df71f0cf71fc81,0xaf8e53b3b1e571f5,0xa7f011e9be5a0e5b,0xdf3b1e50fd1df3e0,0xf2e90e50e0116e1,0xe511c550019e95e4,0xe5991e52e1d81df1,0xf08be5a0e5522df8,0x9d1df01e5d01a1d,0xdf3b2e50e1df0e50,0x1df0e50e072f07e1,0x892e5bb2e53e5d20,0x3e5d1e82b1df868f,0x6e56cf5ae5d55d55,0xbe3bbe5a0e5622df,0xebb19cf115e3b3ea,0xb11c2e108f00104f,0xedb3b3b791df1e3,0x3b52ea89fa7cf3ea,0x1ebbbea2e3bb41df,0xf4d1df1b7f3cf199,0xfaf8f2eab8ff6fca,0xfaf99bbf93b2ea74,0xf19ebb0e94ebb4e9,0xe911c2e1a81df168,0xfa0e9b22df99daf1,0x2dfae12df2ea812d,0xa2e9c41df952eaf1,0xbb9981f1e9103f6e,0xf0cf5d1df0e5d11e,0x8f2eabe1dfa54f24,0x110ea8cfaa3b2eae,0xaa7e5d02febb1e5d,0x2ea19fa1e5d0ea5d,0x1ebb01fea52ea98f,0x2f1df2ea2e05af01,0x99f11a0e5003b2ea,0x1c2e1500104febb1,0x3ea5aa2e558f1e51,0x2a1df3b21fbea4e5,0x7d1df3b27f3bcc3b,0xfeb1df3b53bcd1df,0x3f3b3b45f3b9e1d,0xdf21fc8f4cfcc03f,0x21f64f5521fcc371,0xf1df21f46f21ffaf,0x5cc6b1df5b1df554,0x1dfcc8cfccb81df5,0xafb91df52cf5cc69,0x2df2e5f3f5512dfe,0xdfdbe90dfb2f5592,0x558d1df1e5ddb3a1,0xcf0edb14fdb85fdb,0x90df3e5dabfdbdb2,0xb22dfe90df3bf55e,0xf55e90df5bfe90df,0x12df03f6e5d70f70,0x70f5570f2e535f56,0xdf6bf99bc1df1e5d,0xe1df8bf62fd8fad1,0xa0df99bff1f9cfc,0xd0e40f0e0a0dfc8f,0xf9f9f9c9f939fbe5,0xa2f99fa32df2e915,0x4e0a0df9e9f]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w126,w137,w152,w207,w229,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (decHints stop_P 57 [0x1f5d40fd3fc6f40f,0xff4f12f15f5dd6fd,0xdff1f81fa2f13f14,0xd70df55fd70dfd70,0x25f40f33f02f5d0e,0xf72f40ff3f40f5d,0xdf40f45f40fb2f4,0x5de1f5d35f5d0ed7,0xfd70df5d23f5d75f,0xf22f04f0ed70df82,0x5ed70dfc3fb3]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6341056165005947128
def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [6]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 3) (p1 := 11) (p2 := 15) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127550__k13

theorem PEqualNP.Outside.V_meta_127550__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6341056165005947128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6341056165005947128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127550__k13.upper, PEqualNP.Outside.V_meta_127550__k13.lower⟩
