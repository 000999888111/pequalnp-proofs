import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127747__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xf000f000f000f000f000f000f000f000
def w6:=0x88888888888888888888888888888888
def w7:=0xffffccccffffccccffffccccffffcccc
def w8:=0x22222222222222222222222222222222
def w9:=0xaaaa0000aaaa0000aaaa0000aaaa
def w10:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w11:=0xff00ff0000000000ff00ff0000000000
def w12:=0x44444444444444444444444444444444
def w13:=0xfafafafafafafafafafafafafafafafa
def w14:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w15:=0x55005500550055005500550055005500
def w16:=0xffff4444ffff4444ffff4444ffff4444
def w17:=0xf0f00000f0f00000f0f00000f0f0
def w18:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w19:=0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w20:=0xffccffccffccffccffccffccffccffcc
def w21:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w22:=0xffffeeeeffffeeeeffffeeeeffffeeee
def w23:=0xffffffff00000000ffffffff00000000
def w24:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w25:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w26:=0x50505050505050505050505050505050
def w27:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w28:=0x2222000022220000222200002222
def w29:=0x55554444555544445555444455554444
def w30:=0xfffafffafafafafafffafffafafafafa
def w31:=0xcccc0000cccc0000cccc0000cccc
def w32:=0x30303030303030303030303030303030
def w33:=0xfa00fafafafafa00fa00fafafafafa
def w34:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w35:=0xf000f0f0f0f0f000f000f0f0f0f0f0
def w36:=0x33332222333322223333222233332222
def w37:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w38:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w39:=0x66666666666666666666666666666666
def w40:=0xffff2222ffff2222ffff2222ffff2222
def w41:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w42:=0xcccceeeecccceeeecccceeeecccceeee
def w43:=0xeeee0000eeee0000eeee0000eeee
def w44:=0xff00cc00ff00cc00ff00cc00ff00cc
def w45:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w46:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w47:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w48:=0xf888f888f888f888f888f888f888f888
def w49:=0xff005500ff005500ff005500ff005500
def w50:=0xffffffccffffffccffffffccffffffcc
def w51:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc
def w52:=0xffff00ccffff00ccffff00ccffff00cc
def w53:=0xffcc0000ffcc0000ffcc0000ffcc
def w54:=0xf000f000f000f000f000f000f000f0
def w55:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w56:=0x55505550505050505550555050505050
def w57:=0xaaf0aaf0a0f0a0f0aaf0aaf0a0f0a0f0
def w58:=0xffffff00ffffff00ffffff00ffffff00
def w59:=0xfffffff0fffffff0fffffff0fffffff0
def w60:=0x77007700770077007700770077007700
def w61:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w62:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w63:=0xffff8888ffff8888ffff8888ffff8888
def w64:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w65:=0xf000f000f000f000f000f000f000f00
def w66:=0x33003300330033003300330033003300
def w67:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w68:=0xcccc4444cccc4444cccc4444cccc4444
def w69:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w70:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w71:=0xffff4c4cffff4c4cffff4c4cffff4c4c
def w72:=0x77776666777766667777666677776666
def w73:=0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w74:=0xf000faaaf000faaaf000faaaf000faaa
def w75:=0xfefefefefefefefefefefefefefefefe
def w76:=0x4444000044440000444400004444
def w77:=0xcc00cccccccccc00cc00cccccccccc
def w78:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w79:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w80:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w81:=0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w82:=0xcccc8888cccc8888cccc8888cccc8888
def w83:=0xf0f0d0d0f0f0d0d0f0f0d0d0f0f0d0d0
def w84:=0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
def w85:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w86:=0xff004400ff004400ff004400ff004400
def w87:=0x8888000088880000888800008888
def w88:=0xff000000ff000000ff000000ff00
def w89:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w90:=0xff00f000ff00f000ff00f000ff00f0
def w91:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w92:=0x32323232323232323232323232323232
def w93:=0x54545454545454545454545454545454
def w94:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w95:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w96:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w97:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w98:=0xaaaa2222aaaa2222aaaa2222aaaa2222
def w99:=0xaafaaafafafafafaaafaaafafafafafa
def w100:=0xbabababababababababababababababa
def w101:=0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w102:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w103:=0xcececececececececececececececece
def w104:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w105:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w106:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w107:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w108:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w109:=0xa0a00000a0a00000a0a00000a0a0
def w110:=0xee00ee00ee00ee00ee00ee00ee00ee
def w111:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w112:=0xfff0ff00fff0ff00fff0ff00fff0ff0
def w113:=0x33223322332233223322332233223322
def w114:=0x55445544554455445544554455445544
def w115:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w116:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w117:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w118:=0xcccc4c4ccccc4c4ccccc4c4ccccc4c4c
def w119:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w120:=0xddccddccddccddccddccddccddccddcc
def w121:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w122:=0xecececececececececececececececec
def w123:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w124:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w125:=0xfffafffafffafffafffafffafffafffa
def w126:=0xffff5050ffff5050ffff5050ffff5050
def w127:=0x2a2a00002a2a00002a2a00002a2a
def w128:=0xb0b00000b0b00000b0b00000b0b0
def w129:=0x2020202020202020202020202020202
def w130:=0x5000500050005000500050005000500
def w131:=0xfff04440fff04440fff04440fff0444
def w132:=0xfff0eee0fff0eee0fff0eee0fff0eee
def w133:=0x2222a2a22222a2a22222a2a22222a2a2
def w134:=0x2222f2f22222f2f22222f2f22222f2f2
def w135:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w136:=0x33303330333033303330333033303330
def w137:=0x3f3f2a2a3f3f2a2a3f3f2a2a3f3f2a2a
def w138:=0x4444eeee4444eeee4444eeee4444eeee
def w139:=0x4444f4f44444f4f44444f4f44444f4f4
def w140:=0x50005000500050005000500050005000
def w141:=0x55505550555055505550555055505550
def w142:=0x5f5f4c4c5f5f4c4c5f5f4c4c5f5f4c4c
def w143:=0x70707070707070707070707070707070
def w144:=0x77774444777744447777444477774444
def w145:=0x8888a8a88888a8a88888a8a88888a8a8
def w146:=0x8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc
def w147:=0xaaaa8080aaaa8080aaaa8080aaaa8080
def w148:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w149:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w150:=0xcccc0000cccc0000cccc0000cccc0000
def w151:=0xccccffccccccffccccccffccccccffcc
def w152:=0xdddcdddcdddcdddcdddcdddcdddcdddc
def w153:=0xeeee0e0eeeee0e0eeeee0e0eeeee0e0e
def w154:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w155:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w156:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w157:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w158:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w159:=0xff02ff02ff02ff02ff02ff02ff02ff02
def w160:=0xff0eff0eff0eff0eff0eff0eff0eff0e
def w161:=0xff54ff54ff54ff54ff54ff54ff54ff54
def w162:=0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w163:=0xffff2a2affff2a2affff2a2affff2a2a
def w164:=0x3030000030300000303000003030
def w165:=0x5050000050500000505000005050
def w166:=0xbaba0000baba0000baba0000baba
def w167:=0xdcdc0000dcdc0000dcdc0000dcdc
def w168:=0xeaea0000eaea0000eaea0000eaea
def w169:=0xecec0000ecec0000ecec0000ecec
def w170:=0xa000a000a000a000a000a000a000a
def w171:=0x220022002200220022002200220022
def w172:=0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def w173:=0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e
def w174:=0xf0f2e2e0f0f2e2e0f0f2e2e0f0f2e2e
def w175:=0xfff0c4c0fff0c4c0fff0c4c0fff0c4c
def w176:=0x10101010101010101010101010101010
def w177:=0x11001100110011001100110011001100
def w178:=0x20202020202020202020202020202020
def w179:=0x22220202222202022222020222220202
def w180:=0x22223232222232322222323222223232
def w181:=0x22226666222266662222666622226666
def w182:=0x2222eeee2222eeee2222eeee2222eeee
def w183:=0x30f030f030f030f030f030f030f030f0
def w184:=0x33331010333310103333101033331010
def w185:=0x33332020333320203333202033332020
def w186:=0x33336666333366663333666633336666
def w187:=0x44445454444454544444545444445454
def w188:=0x44446666444466664444666644446666
def w189:=0x5050dcdc5050dcdc5050dcdc5050dcdc
def w190:=0x50f050f050f050f050f050f050f050f0
def w191:=0x55551010555510105555101055551010
def w192:=0x55554040555540405555404055554040
def w193:=0x55556666555566665555666655556666
def w194:=0x5f005f005f005f005f005f005f005f00
def w195:=0x77772222777722227777222277772222
def w196:=0x8888f8f88888f8f88888f8f88888f8f8
def w197:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w198:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w199:=0xa0a0ececa0a0ececa0a0ececa0a0ecec
def w200:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w201:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w202:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w203:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w204:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w205:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w206:=0xaaaa2020aaaa2020aaaa2020aaaa2020
def w207:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w208:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w209:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w210:=0xaf00af00af00af00af00af00af00af00
def w211:=0xafaf8c8cafaf8c8cafaf8c8cafaf8c8c
def w212:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w213:=0xbbbabbbabbbabbbabbbabbbabbbabbba
def w214:=0xc0c0eaeac0c0eaeac0c0eaeac0c0eaea
def w215:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w216:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w217:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w218:=0xcccc00cccccc00cccccc00cccccc00cc
def w219:=0xcccc6666cccc6666cccc6666cccc6666
def w220:=0xccccececccccececccccececccccecec
def w221:=0xcceecceecceecceecceecceecceeccee
def w222:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w223:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w224:=0xeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeae
def w225:=0xeeeececeeeeececeeeeececeeeeecece
def w226:=0xeeeefefeeeeefefeeeeefefeeeeefefe
def w227:=0xf000c000f000c000f000c000f000c000
def w228:=0xf000f222f000f222f000f222f000f222
def w229:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w230:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w231:=0xf0f04040f0f04040f0f04040f0f04040
def w232:=0xf0f05050f0f05050f0f05050f0f05050
def w233:=0xf0f0e2e2f0f0e2e2f0f0e2e2f0f0e2e2
def w234:=0xf0f0f2f2f0f0f2f2f0f0f2f2f0f0f2f2
def w235:=0xf0f2f0f2f0f2f0f2f0f2f0f2f0f2f0f2
def w236:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w237:=0xf0fef0fef0fef0fef0fef0fef0fef0fe
def w238:=0xf300f300f300f300f300f300f300f300
def w239:=0xf500f500f500f500f500f500f500f500
def w240:=0xf8faf8faf8faf8faf8faf8faf8faf8fa
def w241:=0xf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fc
def w242:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w243:=0xff00dd00ff00dd00ff00dd00ff00dd00
def w244:=0xff00ee00ff00ee00ff00ee00ff00ee00
def w245:=0xff00ffccff00ffccff00ffccff00ffcc
def w246:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w247:=0xff330000ff330000ff330000ff330000
def w248:=0xff50ff5050505050ff50ff5050505050
def w249:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w250:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w251:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w252:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w253:=0xffff3030ffff3030ffff3030ffff3030
def w254:=0xffff8a8affff8a8affff8a8affff8a8a
def w255:=0xffff8c8cffff8c8cffff8c8cffff8c8c
def w256:=0xffffdcdcffffdcdcffffdcdcffffdcdc
def w257:=0xffffeaeaffffeaeaffffeaeaffffeaea
def w258:=0xffffececffffececffffececffffecec
def w259:=0xfffff000fffff000fffff000fffff000
def s1_T : Nat := 0x7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,0))) (RL (4,0))) (RN (RL (6,7)) (RL (3,0)))) (RN (RN (RL (2,0)) (RL (3,7))) (RN (RL (5,7)) (RL (5,0))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w0,w103,w1],[2,3,5,6,1]),([w94,w2,w1],[1,3,2,6,5]),([w0,w2,w104],[2,4,3,5,1]),([w0,w2,w119],[1,3,2,6,4])]
noncomputable def s1_G2x1:=[([w95,w0,w1],[1,4,2,6,5]),([w115,w2,w1],[1,3,5,6]),([w0,w212,w2],[1,6,4,2,3]),([w21,w2,w13],[2,4,8]),([w96,w2,w1],[1,3,2,4]),([w0,w2,w156],[1,3,5,4,2]),([w0,w61,w1],[1,3,2,4]),([w0,w25,w18],[1,3,9]),([w0,w149,w1],[1,3,2,4]),([w100,w2,w1],[1,3,2,4]),([w6,w10,w1],[5,6,7])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BL s1_G2x1))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LL s1_B s1_W s1_I1 s1_C2x1))
noncomputable def s1_G3x0:=[([w21,w0,w2,w1],[2,4,3,6,5,1,0]),([w45,w0,w2,w1],[2,4,1,6,3,5,8,0]),([w26,w0,w2,w1],[2,4,3,5,1,6,8,0]),([w0,w2,w1,w13],[2,4,3,6,1,5,0]),([w32,w0,w2,w1],[1,3,4,5,2,6,9,0]),([w0,w2,w1,w18],[1,3,4,6,2,5,0]),([w0,w25,w2,w1],[1,3,4,6,5,2,0]),([w27,w0,w2,w1],[1,3,2,6,5,4,9,0]),([w6,w0,w2,w1],[5,6,3,4,2,1,0]),([w0,w2,w10,w1],[5,6,3,4,1,2,0]),([w8,w0,w2,w1],[5,6,1,4,2,3,7,0]),([w12,w0,w2,w1],[5,6,3,2,1,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
noncomputable def s1_G4x0:=[([w0,w2,w1],[1,3,2,4,5,6,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w103,w1],[1,3]),([w2,w104],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w45,w2,w1],[2,3,1,5,0]),([w2,w1,w13],[2,3,4]),([w2,w10,w1],[4,5,2]),([w8,w2,w1],[4,5,3,1,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w0,w2,w1],[1,2,6,4,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x7fe07fe07fe07fe07fe07fe07fe07fe
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s1_B s1_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (1,[(2,0,2)]))) (RN (RL (2,[(1,0,2)])) (RL (0,[(1,1,2)])))) (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(3,0,2),(1,3,1)]))) (RL (0,[(1,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,2)]))) (RN (RL (0,[])) (RL (0,[(3,1,2)])))) (RN (RN (RL (0,[(3,1,2),(1,3,0)])) (RL (0,[(3,0,2)]))) (RL (1,[(2,0,2),(1,3,1)])))))
def s3_t : Tabs := (14,18,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RN (RL (10,11)) (RL (6,12))) (RL (8,12))) (RN (RL (4,0)) (RL (7,13)))) (RN (RN (RL (9,13)) (RL (9,0))) (RN (RL (2,0)) (RL (6,14))))) (RN (RN (RN (RN (RL (9,11)) (RL (3,0))) (RL (10,0))) (RN (RL (10,14)) (RL (8,0)))) (RN (RN (RL (3,11)) (RL (5,13))) (RN (RL (1,0)) (RL (7,14)))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w15,w0,w241,w3],[9,7,2,10,8,4,11,23]),([w0,w2,w237,w3],[1,2,3,6,11,13,10,26,24]),([w66,w2,w240,w3],[3,8,1,11,7,4,10,21])]
noncomputable def s3_D3:=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
noncomputable def s3_G4x0:=[([w66,w116,w2,w1,w3],[6,3,1,4,7,2,12,10,5,19,20]),([w15,w0,w120,w1,w3],[3,9,2,4,8,1,17,11,5,20,19]),([w0,w2,w223,w1,w3],[8,3,1,7,5,2,6,4]),([w110,w0,w2,w1,w3],[3,1,2,14,6,4,27,11,10,5,19,24,0])]
noncomputable def s3_G4x1:=[([w177,w0,w2,w1,w3],[9,8,1,6,4,3,14,7,2,5,22,21]),([w113,w0,w2,w1,w3],[3,1,4,6,7,8,2,18,16,10,5,20,22,19]),([w0,w120,w1,w3],[8,2,9,17,1,3,4,12,5,20,29]),([w0,w2,w120,w1,w3],[8,3,1,6,12,4,7]),([w15,w198,w0,w1,w3],[3,2,9,4,8,21,10,11,5,23,0]),([w114,w0,w2,w1,w3],[9,2,4,3,21,1,6,13,5]),([w66,w197,w2,w1,w3],[6,1,3,4,7,11,10,5,19,22,21,0]),([w66,w0,w10,w1,w3],[3,5,2,4,1,7,16,10,20,19]),([w116,w2,w1,w3],[7,1,6,15,2,3,4,12,5,22,19]),([w0,w116,w2,w1,w3],[7,9,2,15,4,6,3,8]),([w15,w2,w10,w1,w3],[9,1,4,6,2,8,5,13,11,19,20])]
noncomputable def s3_G4x2:=[([w0,w2,w1,w3,w124],[3,5,2,1,4,8,6,13,7,14,21]),([w15,w2,w1,w3,w37],[7,9,5,2,1,20,6,23]),([w66,w0,w1,w3,w20],[8,3,5,1,2,19,21])]
noncomputable def s3_D4:=(BN (BL []) (BN (BN (BL []) (BN (BL s3_G4x0) (BL s3_G4x1))) (BL s3_G4x2)))
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x1 : K true s3_T s3_t 3 s3_D3 s3_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x2 : K true s3_T s3_t 3 s3_D3 s3_G4x2 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LN levelEmpty (LN (LN levelEmpty (LN (LL s3_B s3_W s3_I3 s3_C4x0) (LL s3_B s3_W s3_I3 s3_C4x1))) (LL s3_B s3_W s3_I3 s3_C4x2)))
noncomputable def s3_G5x0:=[([w0,w2,w10,w1,w3],[3,4,14,5,2,1,19,25,20,6,0]),([w0,w2,w1,w3,w20],[1,3,8,5,2,4,19,31,21,6,7,0]),([w66,w0,w2,w1,w3],[8,6,3,1,15,7,4,19,32,20,2,5,0]),([w0,w2,w1,w3,w37],[2,3,7,5,1,4,28,20,6,23,8,0]),([w15,w0,w2,w1,w3],[7,3,6,2,4,8,12,20,30,1,19,5,0])]
noncomputable def s3_D5:=(BL s3_G5x0)
set_option maxHeartbeats 0 in theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
noncomputable def s3_G6x0:=[([w0,w2,w1,w3],[8,7,3,4,24,1,2,6,20,5,19,0])]
noncomputable def s3_D6:=(BL s3_G6x0)
theorem s3_C6x0 : K true s3_T s3_t 5 s3_D5 s3_G6x0 = true := rfl
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := (LL s3_B s3_W s3_I5 s3_C6x0)
theorem s3_L : LowN true s3_R s3_T 7 := lowSearchT s3_B s3_I6 5 (rfl)
def s4_T : Nat := 0xbebebebebebebebebebebebebebebebe
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,7,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (5,6)) (RL (2,6)))) (RN (RN (RL (2,0)) (RL (7,6))) (RL (4,6)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0:=[([w12,w13],[1,3,2]),([w26,w10],[1,3,5])]
noncomputable def s4_D1:=(BL s4_G1x0)
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0:=[([w0,w2,w13],[2,4,3,1,0]),([w26,w0,w2],[2,4,6,1,0]),([w0,w10,w1],[5,1,3,4,2,0]),([w12,w0,w1],[5,3,2,4,1,0])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w0,w2,w1],[1,6,2,5,4,7,0])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0x7f607f607f607f607f607f607f607f6
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[2,0,1]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s2_B s2_L rfl,mkSlice (w:=0) s5_B s4_B s4_L rfl,mkSlice (w:=0) s5_B s2_B s2_L rfl,mkSlice (w:=0) s5_B s2_B s2_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(3,0,2)]))) (RL (1,[(1,0,1)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(2,0,1),(1,3,2)])))) (RN (RN (RL (2,[])) (RL (1,[(1,0,2)]))) (RN (RL (0,[(1,0,2)])) (RL (1,[(3,0,1)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (3,[(1,0,2)]))) (RL (2,[(1,0,2)]))) (RN (RL (2,[(1,0,1)])) (RL (2,[(2,0,1)])))) (RN (RN (RL (1,[])) (RL (0,[(2,0,2)]))) (RN (RL (0,[(2,0,1)])) (RL (3,[(1,0,1)]))))))
def s5_t : Tabs := (18,28,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (9,13)) (RL (5,3))) (RN (RL (9,11)) (RL (10,0)))) (RN (RN (RL (10,11)) (RL (8,11))) (RL (7,3)))) (RN (RN (RN (RL (2,3)) (RL (5,12))) (RN (RL (9,3)) (RL (2,14)))) (RN (RN (RL (1,0)) (RL (10,13))) (RL (10,12))))) (RN (RN (RN (RN (RL (8,0)) (RL (10,3))) (RN (RL (4,0)) (RL (9,12)))) (RN (RN (RL (5,13)) (RL (9,0))) (RL (6,3)))) (RN (RN (RN (RL (1,3)) (RL (7,14))) (RN (RL (10,14)) (RL (1,13)))) (RN (RN (RL (2,0)) (RL (7,15))) (RL (6,14)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0:=[([w0,w2,w1,w160],[3,4,1,10,7,15,8,41,31]),([w0,w152,w1,w3],[3,15,1,7,5,11,2,13]),([w213,w2,w1,w3],[3,8,1,19,13,10,2,11,30]),([w79,w0,w18,w3],[5,4,15,6,8,7,18,9,29]),([w79,w2,w13,w3],[8,14,19,4,10,5,11,30]),([w78,w0,w18,w3],[4,2,15,17,10,18,3,11]),([w41,w0,w18,w3],[7,5,9,10,31,29]),([w41,w2,w13,w3],[14,7,5,1,11,19,20]),([w78,w2,w13,w3],[1,10,14,3,2,4,11,18])]
noncomputable def s5_D3:=(BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0:=[([w79,w0,w2,w1,w3],[4,5,6,8,10,1,18,11,27,30,32,0]),([w93,w0,w1,w18,w3],[2,16,7,17,15,3,4,21,6,1,30]),([w89,w0,w2,w1,w3],[3,12,9,13,5,7,6,1,2,25,31,29]),([w0,w2,w1,w3,w106],[7,5,12,1,6,16,8,13,10,2]),([w0,w10,w1,w18,w3],[2,6,3,4,17,23,30,15,31,0]),([w0,w1,w18,w3,w37],[17,4,15,8,6,5,18,7,1,9,2,29,0]),([w0,w1,w18,w75,w3],[2,6,3,14,23,4,7,1,33,0]),([w136,w0,w2,w1,w3],[7,12,16,1,6,3,9,13,30,0]),([w45,w2,w1,w3,w20],[3,10,12,7,5,14,9,11,20,8,2]),([w0,w1,w18,w3,w20],[7,5,13,9,15,32,31,29,0]),([w78,w0,w2,w1,w3],[2,3,4,6,36,1,11,31,32,0])]
noncomputable def s5_G4x1:=[([w92,w0,w2,w1,w3],[6,3,12,1,16,4,2,8,21,30,29]),([w0,w2,w1,w3,w125],[8,12,4,6,1,18,5,7,11,13,10,2]),([w113,w0,w2,w1,w3],[1,3,13,16,38,4,10]),([w93,w0,w2,w1,w3],[16,4,1,12,6,3,2,7,21,30,29]),([w114,w0,w2,w1,w3],[12,4,6,1,35,3,10]),([w89,w0,w1,w18,w3],[7,15,17,3,5,6,1,2,9,25,32]),([w92,w2,w1,w13,w3],[2,19,8,14,1,4,3,21,20,12,31]),([w27,w0,w1,w3,w37],[4,10,1,8,6,17,11,18,5,7,2]),([w110,w0,w2,w1,w3],[13,3,1,4,5,9,6,40]),([w2,w1,w13,w3,w125],[8,4,19,14,1,11,12,18,5,2,32,0]),([w2,w10,w1,w13,w3],[2,6,4,14,3,1,31,11,26,30,0]),([w0,w1,w18,w3,w106],[7,5,17,15,1,6,11,9,2,32,0])]
noncomputable def s5_G4x2:=[([w0,w2,w1,w3,w124],[1,10,4,3,6,35,7,17,8,2]),([w111,w0,w2,w1,w3],[4,12,5,13,9,8,6,1,2,22,30,29]),([w2,w1,w13,w75,w3],[2,19,4,14,1,3,8,11,12,34,0]),([w2,w1,w13,w3,w37],[8,1,5,4,19,13,11,32,30,29,0]),([w141,w0,w2,w1,w3],[8,1,6,12,3,5,7,22,11,13,31,30,29,0]),([w0,w2,w1,w75,w3],[2,6,4,3,1,33,7,8,11,10]),([w111,w2,w1,w13,w3],[8,14,1,4,9,19,12,2,5,22,32]),([w41,w0,w2,w1,w3],[3,9,16,7,10,1,18,11,28,31,32,0]),([w2,w1,w13,w3,w20],[1,3,14,7,20,11,9,8,10,5,2,29,0])]
noncomputable def s5_D4:=(BN (BL s5_G4x0) (BN (BL s5_G4x1) (BL s5_G4x2)))
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x1 : K true s5_T s5_t 3 s5_D3 s5_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x2 : K true s5_T s5_t 3 s5_D3 s5_G4x2 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN (LL s5_B s5_W s5_I3 s5_C4x0) (LN (LL s5_B s5_W s5_I3 s5_C4x1) (LL s5_B s5_W s5_I3 s5_C4x2)))
noncomputable def s5_G5x0:=[([w27,w0,w1,w3],[3,2,6,31,29,4,1,10,9,5,17,36,45,0]),([w0,w2,w10,w1,w3],[10,2,1,6,4,3,31,5,9,30,17,29,32,0]),([w0,w2,w1,w3,w70],[7,8,5,9,1,12,6,29,16,32,30,31,0]),([w0,w1,w18,w3],[7,6,2,5,29,4,17,15,33,9,39,31,0]),([w0,w2,w1,w18,w3],[3,6,2,7,13,31,12,5,16,29,33,39,0]),([w0,w2,w1,w3,w20],[3,1,10,9,24,7,31,5,35,32,15,46,0]),([w0,w2,w1,w3,w37],[4,1,10,8,24,5,32,13,6,30,38,44,0]),([w2,w1,w13,w3],[8,20,2,9,29,3,14,1,34,5,37,30,0]),([w0,w2,w1,w13,w3],[4,6,2,8,13,1,30,9,16,29,34,37,0]),([w45,w2,w1,w3],[8,2,9,29,30,12,10,3,5,20,14,42,43,0])]
noncomputable def s5_D5:=(BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
noncomputable def s5_G6x0:=[([w0,w2,w1,w3],[7,8,1,6,10,5,9,16,13,29,30,31,32,0])]
noncomputable def s5_D6:=(BL s5_G6x0)
theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 5 (rfl)
def s6_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,10,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w143,w2],[1,3,2]),([w80,w1],[1,3,2])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w21,w2,w1],[1,5,7,3,2,0]),([w26,w2,w1],[1,8,2]),([w6,w2,w1],[2,4,3,5,1,0]),([w12,w2,w1],[2,6,1])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w0,w2,w1],[9,10,6,7,4,8,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0xaff8aff8aff8aff8aff8aff8aff8aff8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s6_B s6_L rfl,mkSlice (w:=2) s7_B s4_B s4_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,2)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (0,[(0,0,1),(3,3,2)])) (RL (0,[(3,0,2)]))) (RL (1,[(3,0,1)])))) (RN (RN (RN (RL (0,[])) (RL (1,[(1,0,2)]))) (RL (0,[(3,0,1)]))) (RN (RN (RL (0,[(0,0,1)])) (RL (1,[(3,0,2)]))) (RL (0,[(0,0,2),(3,3,1)])))))
def s7_t : Tabs := (12,19,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RL (3,2)) (RL (4,1))) (RL (8,2))) (RN (RL (8,0)) (RL (10,12)))) (RN (RN (RN (RL (3,1)) (RL (9,0))) (RL (9,1))) (RN (RL (4,2)) (RL (6,12))))) (RN (RN (RN (RN (RL (13,12)) (RL (5,0))) (RL (4,12))) (RN (RL (8,12)) (RL (13,1)))) (RN (RN (RL (4,0)) (RL (8,1))) (RN (RL (5,1)) (RL (15,14)))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w0,w2,w5,w70],[2,1,3,13,6,7,4,14]),([w0,w2,w1,w250],[2,1,3,4,6,7,20,21]),([w194,w0,w2,w1],[1,5,6,3,8,2,7,20,22]),([w190,w0,w2,w3],[1,4,5,3,2,6,12,9,20,27]),([w0,w2,w242,w3],[2,1,3,5,6,9,4,20]),([w200,w2,w1,w3],[1,2,3,4,5,7,9,6]),([w209,w2,w1,w3],[1,2,3,8,5,13,9,6]),([w148,w2,w1,w3],[1,2,3,4,12,7,15,10]),([w202,w2,w1,w3],[1,2,3,4,5,7,9,6])]
noncomputable def s7_D3:=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w0,w2,w5,w1,w3],[2,1,3,4,5,7,9,6,10,21,20,0]),([w0,w2,w1,w3,w70],[2,1,3,6,10,13,15,4,5,20,21,0]),([w26,w0,w2,w1,w3],[5,10,1,8,26,25,2,4,18,12]),([w201,w0,w2,w1,w3],[4,3,1,5,2,11,8,12,7,9,6,28,20,0]),([w38,w0,w2,w1,w3],[4,3,8,5,2,1,11,16,19,7,9,6,21,20]),([w21,w0,w2,w1,w3],[5,3,1,4,2,8,17,12,7,9,6,23,20,0]),([w45,w0,w2,w1,w3],[5,3,11,4,2,1,8,16,18,7,9,6,21,20]),([w0,w2,w1,w3,w37],[3,4,8,11,2,29,12,1,6,5,21]),([w15,w0,w2,w1,w3],[4,3,6,1,11,2,5,8,19,7,30,31]),([w54,w0,w2,w1,w3],[2,3,1,6,5,4,10,13,9,14,21,20,0]),([w0,w2,w1,w13,w3],[3,5,11,8,2,24,17,1,4,10,21]),([w65,w0,w2,w1,w3],[2,3,1,4,10,6,5,7,15,14,21,20,0])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0:=[([w0,w2,w1,w3],[2,1,21,4,3,5,6,8,11,10,20,0])]
noncomputable def s7_D5:=(BL s7_G5x0)
theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0x2ffc2ffc2ffc2ffc2ffc2ffc2ffc2ffc
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s8_B s1_B s1_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D4 : BTree StP := BL []
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := levelEmpty
noncomputable def s8_G5x0:=[([w0,w2,w1,w3],[1])]
noncomputable def s8_D5:=(BL s8_G5x0)
theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 5 (rfl)
def s9_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,8,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D0 : BTree StP := BL []
theorem s9_I0 : LevelNT true s9_T 0 s9_D0 := levelEmpty
noncomputable def s9_G1x0:=[([w0,w25],[1,3,2])]
noncomputable def s9_D1:=(BL s9_G1x0)
theorem s9_C1x0 : K true s9_T s9_t 0 s9_D0 s9_G1x0 = true := rfl
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := (LL s9_B s9_W s9_I0 s9_C1x0)
noncomputable def s9_G2x0:=[([w0,w25,w1],[1,6,3,2,5]),([w27,w0,w2],[1,4,0]),([w32,w0,w1],[1,6,0]),([w0,w25],[1,8,2,3]),([w0,w25,w2],[1,4,7,5,2])]
noncomputable def s9_D2:=(BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0:=[([w0,w2,w1],[1,2,5,4,6,3,7,0])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 63 (rfl)
def s10_T : Nat := 0x3eee3eee3eee3eee3eee3eee3eee3eee
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w0,w2,w1,w3],[1])]
noncomputable def s10_D4:=(BL s10_G4x0)
theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 5 (rfl)
def s11_T : Nat := 0x777aff80777aff80777aff80777aff8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[2,3,1,4]),(0xcccccccccccccccccccccccccccccccc,7,[2,3,0,4]),(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,3]),(0x33333333333333333333333333333333,6,[0,4,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[3,4,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[2,4,0,1]),(0xf000f000f000f000f000f000f000f,4,[4,0,1])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s11_B s3_B s3_L rfl,mkSlice (w:=2) s11_B s5_B s5_L rfl,mkSlice (w:=0) s11_B s7_B s7_L rfl,mkSlice (w:=0) s11_B s8_B s8_L rfl,mkSlice (w:=0) s11_B s10_B s10_L rfl,mkSlice (w:=0) s11_B s10_B s10_L rfl,mkSlice (w:=0) s11_B s9_B s9_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(0,0,1),(1,0,1),(1,5,3)]))) (RL (0,[(1,0,3)]))) (RN (RL (2,[(0,2,3)])) (RL (1,[(2,0,1),(1,4,3)])))) (RN (RN (RN (RL (4,[])) (RL (1,[(3,0,1)]))) (RL (0,[(1,1,3)]))) (RN (RL (0,[(3,0,1)])) (RL (1,[(1,0,1)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,1),(1,0,1)]))) (RL (0,[(1,0,3),(2,4,1)]))) (RN (RL (0,[(2,1,3)])) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (2,[(2,2,3)])) (RL (0,[(0,0,1)]))) (RL (0,[(1,1,3),(2,4,0)]))) (RN (RL (1,[(3,0,1),(1,4,3)])) (RL (0,[(0,0,1),(1,1,3)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(0,0,1),(1,0,1)]))) (RL (1,[(1,0,3)]))) (RN (RL (1,[(2,0,1)])) (RL (0,[(2,0,1),(1,4,3)])))) (RN (RN (RN (RL (5,[])) (RL (1,[(0,0,1)]))) (RL (1,[(1,1,3)]))) (RN (RL (0,[(3,0,1),(1,4,3)])) (RL (0,[(1,0,1)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,1),(1,4,3)]))) (RL (0,[(2,0,3)]))) (RN (RL (0,[(2,0,1),(1,1,3)])) (RL (0,[(1,0,1),(1,4,3)])))) (RN (RN (RL (2,[(3,2,3)])) (RL (0,[]))) (RN (RL (0,[(3,0,1),(1,0,3)])) (RL (0,[(0,0,1),(1,0,3)])))))))
def s11_t : Tabs := (39,29,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RL (13,12)) (RL (6,2))) (RN (RL (24,28)) (RL (11,27)))) (RN (RN (RL (13,29)) (RL (16,0))) (RN (RL (13,1)) (RL (25,29))))) (RN (RN (RN (RL (18,19)) (RL (10,14))) (RN (RL (4,0)) (RL (26,28)))) (RN (RN (RL (4,12)) (RL (7,23))) (RL (15,31))))) (RN (RN (RN (RN (RL (3,1)) (RL (10,2))) (RN (RL (8,12)) (RL (10,12)))) (RN (RN (RL (3,2)) (RL (22,23))) (RL (20,28)))) (RN (RN (RN (RL (21,23)) (RL (26,30))) (RN (RL (8,0)) (RL (21,29)))) (RN (RN (RL (25,27)) (RL (26,27))) (RL (22,30)))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w112,w0,w2,w4,w59],[1,2,4,3,30,6]),([w112,w0,w2,w4,w64],[1,2,4,3,30,6]),([w112,w0,w2,w4,w58],[1,2,4,3,30,6])]
noncomputable def s11_D4:=(BL s11_G4x0)
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
noncomputable def s11_G5x0:=[([w0,w2,w5,w4,w58,w59],[1,2,6,4,10,3,30,26,5,7,0]),([w90,w0,w2,w1,w4,w59],[1,2,4,3,7,5,30,6,13]),([w54,w91,w0,w2,w4,w58],[22,4,14,6,2,11,30,3,8,1,0]),([w0,w2,w5,w4,w64,w59],[1,2,6,4,7,3,30,27,5,10,0]),([w91,w0,w2,w3,w4,w59],[1,2,8,3,10,5,30,6,13]),([w90,w65,w0,w2,w4,w64],[1,2,4,9,3,12,30,6,24,8,0]),([w0,w2,w5,w4,w59],[1,2,6,5,19,4,9,11,62,30,3,15,17,13,0])]
noncomputable def s11_D5:=(BL s11_G5x0)
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
noncomputable def s11_G6x0:=[([w0,w2,w5,w3,w4,w64],[30,1,8,5,6,2,18,61,20,3,9,15,11,17,12,7,10,36,38,0]),([w0,w2,w1,w3,w4,w64,w59],[1,4,6,2,7,5,30,3,8,9,10,12,37,0]),([w91,w0,w2,w1,w3,w4],[30,1,8,3,15,2,16,17,52,11,7,5,10,37,13,33,32,0]),([w0,w2,w1,w3,w4,w58,w59],[1,4,6,2,10,14,5,30,3,8,11,7,36,0]),([w90,w0,w2,w1,w3,w4,w64],[1,2,3,4,12,9,5,30,6,7,8,10,31,0]),([w0,w2,w5,w70,w4],[30,1,5,63,64,3,10,11,2,4,13,9,0]),([w65,w0,w2,w3,w4,w64],[30,24,8,6,2,29,16,5,11,1,45,7,15,17,31,20,13,34,0]),([w54,w0,w2,w1,w4,w58],[30,22,4,6,2,28,19,5,12,1,41,15,18,9,31,16,13,35,0])]
noncomputable def s11_G6x1:=[([w0,w2,w1,w3,w4,w59],[30,1,4,5,6,2,16,57,19,7,3,15,9,11,12,33,32,0]),([w0,w2,w1,w3,w4,w251],[30,1,4,3,18,2,14,19,23,55,54,36]),([w90,w0,w2,w1,w3,w4],[30,1,4,3,15,2,19,18,48,12,5,36,7,10,13,33,32,0]),([w91,w0,w2,w1,w3,w4,w58],[1,2,3,8,11,14,5,30,6,10,4,7,31,0]),([w0,w2,w1,w3,w4,w259],[1,4,17,12,9,6,5,2,14,65,35,3,34,18,15,33,32]),([w0,w2,w1,w3,w4,w252],[30,1,4,3,16,2,17,7,9,43,44]),([w0,w2,w5,w1,w4,w58],[30,1,4,5,6,2,17,60,16,3,14,15,12,18,11,10,7,37,38,0])]
noncomputable def s11_D6:=(BN (BL s11_G6x0) (BL s11_G6x1))
set_option maxHeartbeats 0 in theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x1 : K true s11_T s11_t 5 s11_D5 s11_G6x1 = true := rfl
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LN (LL s11_B s11_W s11_I5 s11_C6x0) (LL s11_B s11_W s11_I5 s11_C6x1))
noncomputable def s11_G7x0:=[([w65,w0,w2,w1,w3,w4],[30,24,25,8,1,66,11,42,16,2,10,7,13,5,34,31,0]),([w17,w0,w2,w1,w3,w4],[30,1,31,7,4,18,49,6,21,20,25,5,9,32,33]),([w0,w2,w1,w3,w4,w64],[1,47,12,46,14,31,9,30,4,6,2,3,8,5,0]),([w54,w0,w2,w1,w3,w4],[30,22,23,4,1,39,12,56,19,2,7,13,9,5,35,31,0]),([w0,w2,w1,w3,w70,w4],[30,1,5,4,58,59,7,3,19,16,2,9,35,34,31,0]),([w0,w2,w1,w3,w4,w58],[1,51,11,50,9,31,4,6,30,14,2,3,8,5,0]),([w0,w2,w5,w1,w3,w4],[34,1,5,67,35,68,3,11,12,2,8,10,7,33,31,0]),([w88,w0,w2,w1,w3,w4],[30,1,31,10,8,17,40,6,21,16,23,5,14,32,33])]
noncomputable def s11_D7:=(BL s11_G7x0)
set_option maxHeartbeats 0 in theorem s11_C7x0 : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LL s11_B s11_W s11_I6 s11_C7x0)
noncomputable def s11_G8x0:=[([w0,w2,w1,w3,w4],[1,3,21,32,11,12,5,53,9,14,2,4,31,8,0])]
noncomputable def s11_D8:=(BL s11_G8x0)
theorem s11_C8x0 : K true s11_T s11_t 7 s11_D7 s11_G8x0 = true := rfl
theorem s11_I8 : LevelNT true s11_T 8 s11_D8 := (LL s11_B s11_W s11_I7 s11_C8x0)
theorem s11_L : LowN true s11_R s11_T 9 := lowSearchT s11_B s11_I8 48 (rfl)
def s12_T : Nat := 0x9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,7,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (1,0)) (RL (3,2))) (RN (RL (4,5)) (RL (1,5)))) (RN (RN (RL (4,6)) (RL (4,0))) (RL (7,5)))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D0 : BTree StP := BL []
theorem s12_I0 : LevelNT true s12_T 0 s12_D0 := levelEmpty
noncomputable def s12_G1x0:=[([w32,w0],[1,4,2])]
noncomputable def s12_D1:=(BL s12_G1x0)
theorem s12_C1x0 : K true s12_T s12_t 0 s12_D0 s12_G1x0 = true := rfl
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := (LL s12_B s12_W s12_I0 s12_C1x0)
noncomputable def s12_G2x0:=[([w32,w0],[1,3,2,4]),([w0,w25,w1],[1,3,4,2,0]),([w0,w2,w18],[1,5,0]),([w32,w0,w1],[1,3,6]),([w32,w0,w2],[1,3,5,2])]
noncomputable def s12_D2:=(BL s12_G2x0)
set_option maxHeartbeats 0 in theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0:=[([w0,w2,w1],[1,2,6,5,3,4,7,0])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 63 (rfl)
def s13_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,4,s13_C.map (mkCut true s13_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D1 : BTree StP := BL []
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := levelEmpty
noncomputable def s13_G2x0:=[([w0,w2,w1],[1,2,4,3])]
noncomputable def s13_D2:=(BL s13_G2x0)
theorem s13_C2x0 : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := rfl
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_C2x0)
theorem s13_L : LowN true s13_R s13_T 3 := lowSearchT s13_B s13_I2 63 (rfl)
def s14_T : Nat := 0x7a607a607a607a607a607a607a607a6
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,2,1]),(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s2_B s2_L rfl,mkSlice (w:=0) s14_B s12_B s12_L rfl,mkSlice (w:=0) s14_B s13_B s13_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (1,[(1,1,2)]))) (RN (RL (1,[])) (RL (0,[(1,0,2)])))) (RN (RN (RL (0,[])) (RL (0,[(1,0,1)]))) (RL (1,[(3,1,2)]))))
def s14_t : Tabs := (7,27,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RL (9,13)) (RL (5,6))) (RN (RL (1,0)) (RL (10,14)))) (RN (RN (RL (8,0)) (RL (9,3))) (RL (8,12)))) (RN (RN (RN (RL (2,6)) (RL (8,11))) (RN (RL (9,11)) (RL (1,13)))) (RN (RN (RL (1,3)) (RL (10,3))) (RL (7,4))))) (RN (RN (RN (RN (RL (5,13)) (RL (9,0))) (RN (RL (10,11)) (RL (8,6)))) (RN (RN (RL (2,3)) (RL (5,0))) (RL (5,4)))) (RN (RN (RN (RL (2,0)) (RL (7,6))) (RL (7,3))) (RN (RN (RL (7,15)) (RL (10,0))) (RL (10,12)))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D1 : BTree StP := BL []
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := levelEmpty
noncomputable def s14_G2x0:=[([w38,w41,w6],[12,4,9,8])]
noncomputable def s14_D2:=(BL s14_G2x0)
theorem s14_C2x0 : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := rfl
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_C2x0)
noncomputable def s14_G3x0:=[([w0,w2,w1,w159],[4,6,1,3,15,9,7,30]),([w0,w1,w18,w105],[9,5,2,15,28]),([w41,w0,w2,w62],[9,6,11,16,2,8,28,29]),([w27,w0,w155,w3],[4,10,5,7,2,11,9,29]),([w97,w1,w75,w3],[2,5,6,15,19,13]),([w0,w1,w18,w161],[9,2,10,12,3,7,1,4])]
noncomputable def s14_G3x1:=[([w0,w2,w1,w160],[6,14,7,1,2,16,4,29]),([w0,w2,w235,w3],[4,6,2,5,15,9,7,8,29]),([w97,w10,w1,w3],[2,5,3,13,15,6,28]),([w27,w41,w0,w62],[9,6,16,31]),([w78,w0,w18,w3],[7,13,3,6,16,2,5,28]),([w41,w6,w0,w3],[12,2,4,8,9,6,28,0]),([w41,w8,w0,w3],[1,4,8,2,9,6,10]),([w38,w41,w0,w2],[12,11,3,9,2,8,1,10,0])]
noncomputable def s14_G3x2:=[([w0,w104,w18,w3],[4,1,6,2,5,28,29]),([w8,w0,w1,w62],[1,2,4,13,28]),([w39,w0,w1,w3],[3,2,5,12,28]),([w0,w152,w1,w3],[6,1,3,2,9,8,10]),([w38,w6,w1,w20],[9,8,3,12,7,4,0]),([w0,w1,w18,w159],[6,2,15,4,11,9,1,29]),([w172,w0,w2,w3],[6,7,1,2,4,17,10,8,29]),([w41,w0,w18,w3],[9,10,3,2,11,21,28]),([w8,w0,w1,w105],[1,2,4,3,28]),([w0,w2,w1,w161],[9,7,1,10,3,8,28,29]),([w96,w0,w1,w62],[1,2,4,13,28]),([w27,w79,w0,w3],[7,1,15,10,11,4,2,29])]
noncomputable def s14_D3:=(BN (BN (BL s14_G3x0) (BL s14_G3x1)) (BL s14_G3x2))
set_option maxHeartbeats 0 in theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C3x1 : K true s14_T s14_t 2 s14_D2 s14_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C3x2 : K true s14_T s14_t 2 s14_D2 s14_G3x2 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LN (LN (LL s14_B s14_W s14_I2 s14_C3x0) (LL s14_B s14_W s14_I2 s14_C3x1)) (LL s14_B s14_W s14_I2 s14_C3x2))
noncomputable def s14_G4x0:=[([w0,w2,w1,w123],[4,14,10,3,1,8,7,33,28]),([w79,w0,w2,w1,w3],[7,14,10,8,4,3,1,33,2,0]),([w170,w0,w2,w1,w3],[7,3,1,4,5,8,9,12,33]),([w205,w0,w2,w1,w3],[11,1,3,4,2,5,14]),([w0,w2,w1,w156,w3],[7,9,2,5,14,28,15,3,8,29]),([w45,w0,w2,w1,w239],[4,8,5,7,3,9,12,14,22,13,33])]
noncomputable def s14_G4x1:=[([w38,w0,w1,w18,w3],[12,4,16,7,5,9,2,10,18,1,11]),([w129,w0,w2,w1,w3],[5,8,4,6,12,13,9,7,1,15,30,0]),([w97,w0,w2,w1,w3],[2,4,5,12,13,6,9,8,28,29,0]),([w0,w1,w18,w3,w20],[9,10,12,11,16,30,28,29,0])]
noncomputable def s14_G4x2:=[([w6,w0,w1,w18,w3],[8,5,12,3,9,17,6,7,28]),([w0,w10,w1,w18,w3],[2,5,6,12,7,3,4,28,29,0]),([w8,w0,w1,w18,w3],[5,2,3,4,15,7,6,19,28,29,0]),([w12,w0,w1,w18,w3],[2,5,3,15,9,6,28,4,32,0]),([w0,w1,w18,w3,w37],[3,4,11,12,2,23,10,9,1,16,5]),([w0,w1,w18,w75,w3],[2,5,6,15,7,9,1,4,0]),([w136,w0,w2,w1,w3],[9,2,3,1,8,10,14,11]),([w34,w0,w1,w18,w3],[6,3,9,2,5,28,4,8,12]),([w0,w2,w1,w236,w3],[6,2,5,9,12,8,28,3,29])]
noncomputable def s14_G4x3:=[([w93,w0,w1,w18,w3],[5,2,3,12,6,4,9,7,19,1,32,0]),([w89,w0,w2,w1,w3],[9,1,3,11,6,10,2,5,24,30,29]),([w0,w2,w103,w1,w3],[14,2,6,3,13,8,5,4])]
noncomputable def s14_G4x4:=[([w0,w2,w229,w3,w20],[9,10,1,3,8,21,11,4,5,31]),([w0,w2,w1,w3,w106],[9,10,1,3,2,8,4,5,31]),([w41,w0,w2,w3,w20],[9,10,8,11,31,2,28,29]),([w45,w2,w1,w3,w37],[4,3,13,7,8,1,10,9,2,5,30]),([w0,w2,w1,w157,w3],[4,9,2,5,14,28,17,12,8,29]),([w38,w0,w2,w1,w70],[4,2,10,1,5,7,13,18,16,11,30,29]),([w78,w0,w2,w1,w3],[7,5,6,14,8,4,3,13,29,30,0]),([w38,w45,w2,w1,w3],[7,14,10,3,13,11,4,2,1,30,29]),([w0,w2,w1,w3,w123],[4,3,1,11,14,10,5]),([w41,w0,w2,w3],[9,10,3,1,11,2,8,31,0])]
noncomputable def s14_G4x5:=[([w0,w2,w1,w104,w3],[4,6,2,14,5,1,7,8,3,29,0]),([w96,w0,w2,w1,w3],[4,1,3,2,5,28,7,6,8]),([w89,w0,w1,w18,w3],[9,15,3,16,10,2,1,5,11,24,30]),([w27,w0,w115,w1,w3],[2,5,1,13,11,6,4,12,7,28]),([w27,w0,w1,w3,w20],[6,14,8,1,3,11,4,10,26,31,28,29]),([w27,w0,w1,w3,w37],[4,11,1,10,2,3,13,23,9,5,33,0]),([w0,w2,w1,w3,w62],[6,1,11,14,31,10,16,28]),([w97,w0,w1,w18,w3],[5,2,12,3,6,7,9,4,13,0]),([w129,w0,w1,w18,w3],[5,2,6,15,9,7,4,19,13,32,0])]
noncomputable def s14_G4x6:=[([w8,w0,w2,w1,w3],[3,1,5,2,4,9,7,6,15,8]),([w6,w0,w10,w1,w3],[12,13,8,5,6,28,0]),([w8,w0,w10,w1,w3],[1,2,5,13,28]),([w0,w2,w10,w1,w3],[1,2,3,5,8,13,28,6,4]),([w8,w12,w0,w1,w3],[1,3,2,5,6,4,28,0]),([w38,w0,w2,w1,w37],[4,3,7,12,30,1]),([w27,w0,w1,w62],[6,15,1,5,2,11,13,31,16,28,34,0]),([w203,w0,w2,w1,w3],[4,1,3,11,2,5,28]),([w34,w8,w0,w1,w3],[3,1,6,2,5,7,28,8]),([w0,w2,w1,w105],[7,9,3,2,1,10,11,12,14,28,30,29,0]),([w45,w0,w2,w1,w123],[4,7,3,14,13,10,1,22,2,30,29]),([w0,w208,w2,w1,w3],[1,2,7,5,13,28,6,3,4,8])]
noncomputable def s14_G4x7:=[([w38,w6,w2,w1,w3],[12,1,4,10,9,5,17,2,7,30,0]),([w171,w0,w2,w1,w3],[3,1,4,6,8,5,9,7,2,15,29,0]),([w38,w12,w2,w1,w3],[12,1,7,11,10,6,3,2,4,30]),([w0,w2,w221,w1,w3],[6,1,3,8,5,17,7,4,30,28]),([w27,w0,w18,w3],[6,5,9,2,12,16,13,1,10,31,28,29]),([w204,w0,w2,w1,w3],[1,3,4,8,5,6,9,17,28,30]),([w110,w0,w2,w1,w3],[7,3,1,6,10,11,2,17]),([w38,w0,w2,w1,w20],[3,8,10,11,5,12,18,1,30,28,0])]
noncomputable def s14_G4x8:=[([w38,w2,w1,w13,w3],[4,12,1,7,11,10,9,2,3,30]),([w92,w0,w2,w1,w3],[1,3,2,6,14,8,7,5]),([w0,w2,w1,w3,w125],[4,10,14,1,12,7,9,8,2,3,5]),([w113,w0,w2,w1,w3],[1,3,2,6,8,7,4,15,10,28,30]),([w93,w0,w2,w1,w3],[5,7,1,3,8,6,9,19,28,29,30,0]),([w114,w0,w2,w1,w3],[3,1,7,2,9,6,15,18,8,28,30]),([w0,w2,w1,w155,w3],[4,10,14,8,5,7,12,3,0]),([w0,w1,w18,w3,w106],[9,15,2,10,1,3,16,21,11,5,30,0])]
noncomputable def s14_G4x9:=[([w0,w2,w1,w62],[6,14,11,13,5,2,28,1,16,31,34,0]),([w38,w27,w0,w1,w3],[7,1,4,5,10,9,2,3,11,13,18,29,31,0]),([w111,w0,w2,w1,w3],[7,12,10,14,1,11,2]),([w27,w0,w1,w238],[6,15,2,5,13,7,4,1,31,3,11,28,32]),([w141,w0,w2,w1,w3],[4,1,2,13,6,12,14,9,18,8,28,29,30,0]),([w27,w96,w0,w1,w3],[5,2,1,13,4,7,6,3,28,0])]
noncomputable def s14_G4x10:=[([w0,w2,w1,w3,w124],[1,3,6,7,2,17,10,9,8,4,5,29,0]),([w6,w0,w1,w3,w20],[12,8,9,3,4,6,28,7,17,1,0]),([w8,w0,w1,w3,w20],[3,1,4,8,11,6,10,15,28,30,0]),([w0,w2,w1,w3,w105],[7,9,1,10,12,11,3,28]),([w6,w2,w1,w3,w37],[3,1,8,2,12,4,7,6,17,5,28]),([w0,w2,w1,w75,w3],[2,5,7,6,1,3,17,9,4,8,13]),([w0,w2,w1,w3,w246],[4,6,1,3,11,10,5]),([w12,w2,w1,w3,w37],[1,3,10,7,8,4,30,2,15,5,28]),([w41,w0,w2,w1,w3],[9,2,11,10,14,31,3,27,28,0]),([w0,w2,w1,w3,w249],[4,9,1,3,10,11,28]),([w27,w0,w1,w3,w62],[6,15,1,31,10,16,28])]
noncomputable def s14_G4x11:=[([w27,w0,w10,w1,w3],[2,5,6,17,1,13,4,3,11,7,28]),([w27,w8,w0,w1,w3],[5,2,6,1,13,4,7,3,28,0]),([w2,w1,w13,w3,w37],[4,12,10,1,7,8,14,2,3,5,29,30]),([w0,w115,w2,w1,w3],[1,2,7,5,13,28,6,4,12,8]),([w45,w0,w2,w13,w3],[4,5,7,8,29,1,12])]
noncomputable def s14_D4:=(BN (BN (BN (BL s14_G4x0) (BN (BN (BL s14_G4x1) (BL s14_G4x2)) (BL s14_G4x3))) (BL s14_G4x4)) (BN (BN (BL s14_G4x5) (BN (BN (BL s14_G4x6) (BL s14_G4x7)) (BL s14_G4x8))) (BN (BL s14_G4x9) (BN (BL s14_G4x10) (BL s14_G4x11)))))
set_option maxHeartbeats 0 in theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x1 : K true s14_T s14_t 3 s14_D3 s14_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x2 : K true s14_T s14_t 3 s14_D3 s14_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x3 : K true s14_T s14_t 3 s14_D3 s14_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x4 : K true s14_T s14_t 3 s14_D3 s14_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x5 : K true s14_T s14_t 3 s14_D3 s14_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x6 : K true s14_T s14_t 3 s14_D3 s14_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x7 : K true s14_T s14_t 3 s14_D3 s14_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x8 : K true s14_T s14_t 3 s14_D3 s14_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x9 : K true s14_T s14_t 3 s14_D3 s14_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x10 : K true s14_T s14_t 3 s14_D3 s14_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C4x11 : K true s14_T s14_t 3 s14_D3 s14_G4x11 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LN (LN (LN (LL s14_B s14_W s14_I3 s14_C4x0) (LN (LN (LL s14_B s14_W s14_I3 s14_C4x1) (LL s14_B s14_W s14_I3 s14_C4x2)) (LL s14_B s14_W s14_I3 s14_C4x3))) (LL s14_B s14_W s14_I3 s14_C4x4)) (LN (LN (LL s14_B s14_W s14_I3 s14_C4x5) (LN (LN (LL s14_B s14_W s14_I3 s14_C4x6) (LL s14_B s14_W s14_I3 s14_C4x7)) (LL s14_B s14_W s14_I3 s14_C4x8))) (LN (LL s14_B s14_W s14_I3 s14_C4x9) (LN (LL s14_B s14_W s14_I3 s14_C4x10) (LL s14_B s14_W s14_I3 s14_C4x11)))))
noncomputable def s14_G5x0:=[([w0,w2,w1,w3,w70],[9,4,10,11,1,2,25,29,8,30,28,0]),([w0,w1,w18,w3],[15,5,2,9,29,4,11,12,10,16,32,1,0]),([w0,w2,w1,w18,w3],[9,5,8,10,12,25,29,32,28,0]),([w45,w0,w2,w1,w3],[4,5,8,11,3,14,13,29,20,1,30,28,0])]
noncomputable def s14_G5x1:=[([w27,w0,w1,w3],[9,5,2,4,11,29,10,1,13,31,28,3,0]),([w6,w0,w2,w1,w3],[12,8,5,1,9,4,28,3,14,6,7,17,29,30,0]),([w0,w2,w10,w1,w3],[3,5,8,1,6,7,13,20,10,11,28,17,4,29,30,0]),([w8,w0,w2,w1,w3],[3,1,5,2,4,6,8,20,10,28,7,15,29,30,0]),([w12,w0,w2,w1,w3],[3,1,5,8,28,7,9,14,6,4,15,11,30,29,0]),([w27,w0,w2,w1,w3],[6,5,14,8,28,1,29,10,3,13,31,30,0]),([w38,w0,w2,w1,w3],[4,3,1,7,5,10,30,12,2,11,28,29,0]),([w0,w2,w1,w3,w20],[9,3,10,1,11,8,30,14,28,34,29,0]),([w34,w0,w2,w1,w3],[6,3,1,14,2,11,5,28,30,8,29,0]),([w0,w2,w1,w3,w37],[4,3,1,7,8,10,30,2,33,5,28,0]),([w0,w2,w1,w13,w3],[4,5,8,11,12,14,1,29,20,3,28,30,0])]
noncomputable def s14_D5:=(BN (BL s14_G5x0) (BL s14_G5x1))
set_option maxHeartbeats 0 in theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x1 : K true s14_T s14_t 4 s14_D4 s14_G5x1 = true := rfl
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LN (LL s14_B s14_W s14_I4 s14_C5x0) (LL s14_B s14_W s14_I4 s14_C5x1))
noncomputable def s14_G6x0:=[([w0,w2,w1,w3],[9,4,3,1,5,8,10,11,29,14,30,0])]
noncomputable def s14_D6:=(BL s14_G6x0)
theorem s14_C6x0 : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LL s14_B s14_W s14_I5 s14_C6x0)
theorem s14_L : LowN true s14_R s14_T 7 := lowSearchT s14_B s14_I6 5 (rfl)
def s15_T : Nat := 0x9ada9ada9ada9ada9ada9ada9ada9ada
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s6_B s6_L rfl,mkSlice (w:=8) s15_B s12_B s12_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(3,0,1)]))) (RL (0,[(0,0,2)]))) (RN (RL (1,[(3,1,2)])) (RL (0,[(0,0,1),(3,3,2)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(1,1,2)]))) (RL (0,[(3,0,2)]))) (RN (RL (1,[(0,1,2)])) (RL (0,[(0,0,1)])))))
def s15_t : Tabs := (10,24,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RL (12,14)) (RL (3,0))) (RL (9,8))) (RN (RN (RL (4,5)) (RL (15,14))) (RL (11,14)))) (RN (RN (RN (RL (1,0)) (RL (12,13))) (RL (6,14))) (RN (RN (RL (12,8)) (RL (6,0))) (RL (9,13))))) (RN (RN (RN (RN (RL (6,2)) (RL (1,2))) (RL (1,5))) (RN (RN (RL (7,5)) (RL (4,2))) (RL (6,8)))) (RN (RN (RN (RL (4,0)) (RL (7,2))) (RL (11,10))) (RN (RN (RL (3,2)) (RL (1,8))) (RL (15,13)))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w143,w0,w2,w3],[3,2,1,7,9,5,8,31]),([w0,w2,w157,w3],[3,6,4,1,9,7,5,2]),([w32,w26,w0,w3],[6,1,2,3,9,5,14,27]),([w32,w0,w13,w3],[1,6,5,13,2,4,3,14,27]),([w0,w103,w1,w3],[1,8,4,5,12,7,2,25]),([w92,w0,w1,w3],[1,2,15,6,5,12]),([w0,w149,w1,w3],[3,1,4,9,7,8,5,2,25]),([w32,w0,w25,w3],[3,4,2,7,9,5,13,14,27]),([w0,w216,w1,w3],[3,6,4,1,9,7,5,2])]
noncomputable def s15_D3:=(BL s15_G3x0)
set_option maxHeartbeats 0 in theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
noncomputable def s15_G4x0:=[([w0,w2,w1,w18,w3],[3,11,8,2,1,5,24,22,6,4,27,34,25]),([w21,w0,w2,w1,w3],[1,6,4,3,9,7,5,10,13,2,25,26]),([w45,w0,w2,w1,w3],[1,6,4,5,19,7,3,10,20,2,25,26,0]),([w32,w0,w1,w3],[3,11,5,27,6,2,1,4,30,28,0]),([w32,w0,w2,w1,w3],[3,11,5,8,2,27,1,4,23,30,0])]
noncomputable def s15_G4x1:=[([w0,w25,w2,w1,w3],[3,21,11,4,1,2,22,28,29,0]),([w6,w0,w2,w1,w3],[4,1,3,9,7,32,8,6,18,5,2,26,0]),([w0,w2,w10,w1,w3],[10,7,6,8,12,16,18,3,1,2,25,26]),([w8,w0,w2,w1,w3],[4,10,1,8,12,7,33,3,6,17,2,26]),([w12,w0,w2,w1,w3],[4,2,3,6,9,16,7,8,1,17,5,25,26]),([w26,w0,w2,w1,w3],[6,1,10,3,9,15,5,4,20,25,26,0]),([w27,w0,w2,w1,w3],[3,8,4,1,9,6,7,28,2,5,23,25]),([w0,w25,w1,w3],[3,21,11,1,6,4,10,28,29,2,27,0]),([w0,w2,w1,w13,w3],[1,6,10,5,19,15,13,3,4,25,26,0])]
noncomputable def s15_D4:=(BN (BL s15_G4x0) (BL s15_G4x1))
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C4x1 : K true s15_T s15_t 3 s15_D3 s15_G4x1 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LN (LL s15_B s15_W s15_I3 s15_C4x0) (LL s15_B s15_W s15_I3 s15_C4x1))
noncomputable def s15_G5x0:=[([w0,w2,w1,w3],[3,26,6,4,1,5,2,8,10,25,0])]
noncomputable def s15_D5:=(BL s15_G5x0)
theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 5 (rfl)
def s16_T : Nat := 0x7ae07ae07ae07ae07ae07ae07ae07ae
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s1_B s1_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D4 : BTree StP := BL []
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := levelEmpty
noncomputable def s16_G5x0:=[([w0,w2,w1,w3],[1])]
noncomputable def s16_D5:=(BL s16_G5x0)
theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_C5x0)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 5 (rfl)
def s17_T : Nat := 0x2eee2eee2eee2eee2eee2eee2eee2eee
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s17_B s13_B s13_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D2 : BTree StP := BL []
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := levelEmpty
noncomputable def s17_G3x0:=[([w0,w2,w1,w3],[1])]
noncomputable def s17_D3:=(BL s17_G3x0)
theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_C3x0)
theorem s17_L : LowN true s17_R s17_T 4 := lowSearchT s17_B s17_I3 5 (rfl)
def s18_T : Nat := 0x777a6e60777a6e60777a6e60777a6e6
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,6,14),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,2,4]),(0xffff0000ffff0000ffff0000ffff,6,[0,2,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[2,4,0,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4]),(0xf000f000f000f000f000f000f000f0,5,[0,1,4]),(0xf000f000f000f000f000f000f000f,4,[4,0,1]),(0x33333333333333333333333333333333,4,[0,4,2,3]),(0x30303030303030303030303030303030,3,[0,4,3])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s18_B s14_B s14_L rfl,mkSlice (w:=0) s18_B s15_B s15_L rfl,mkSlice (w:=0) s18_B s8_B s8_L rfl,mkSlice (w:=4) s18_B s16_B s16_L rfl,mkSlice (w:=4) s18_B s1_B s1_L rfl,mkSlice (w:=0) s18_B s2_B s2_L rfl,mkSlice (w:=0) s18_B s17_B s17_L rfl,mkSlice (w:=4) s18_B s13_B s13_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,0,3),(2,4,1)]))) (RL (3,[(3,0,3)]))) (RN (RL (2,[(2,2,3)])) (RL (2,[(3,1,3)])))) (RN (RN (RL (0,[(1,1,3),(3,4,0)])) (RL (2,[(2,1,3),(3,4,2)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(2,2,3)]))))) (RN (RN (RN (RL (1,[(0,1,3)])) (RL (0,[(0,0,1),(1,0,1),(3,4,5)]))) (RN (RL (0,[(2,0,3),(3,0,1)])) (RL (0,[(2,0,1),(2,1,3)])))) (RN (RN (RL (0,[(2,0,1),(3,0,1)])) (RL (1,[(0,1,3),(3,1,2)]))) (RN (RL (0,[(3,1,3),(3,4,0)])) (RL (0,[(2,0,3)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,2,3),(0,4,0),(2,1,5)]))) (RL (2,[(0,2,3),(1,2,3)]))) (RN (RL (0,[(0,0,1),(1,1,3),(2,5,2)])) (RL (1,[(0,2,3)])))) (RN (RN (RL (1,[(0,1,2)])) (RL (1,[(0,1,3),(3,4,2)]))) (RN (RL (0,[(1,1,3),(1,4,0)])) (RL (0,[(1,1,3),(3,4,0),(1,2,5)]))))) (RN (RN (RN (RL (4,[])) (RL (1,[(0,1,2),(0,1,3)]))) (RN (RL (1,[(0,0,1),(0,1,3)])) (RL (0,[(0,0,1),(2,0,3),(1,1,3)])))) (RN (RN (RL (2,[(1,2,3)])) (RL (1,[(0,1,3),(1,4,0)]))) (RN (RL (1,[(0,0,2),(3,4,3)])) (RL (0,[(0,0,2),(3,4,1),(1,3,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(2,0,3),(3,4,1)]))) (RL (3,[(3,1,3)]))) (RN (RL (3,[(2,0,3),(1,4,1)])) (RL (0,[(1,1,3),(2,1,3)])))) (RN (RN (RL (2,[(3,2,3),(1,4,1)])) (RL (2,[(2,1,2),(1,4,3)]))) (RN (RL (1,[(3,0,1)])) (RL (0,[(1,0,1),(2,4,3)]))))) (RN (RN (RN (RL (1,[(3,0,2)])) (RL (1,[(0,1,3),(2,0,1)]))) (RN (RL (2,[(3,2,3)])) (RL (0,[(0,0,2),(1,4,1)])))) (RN (RN (RL (0,[(3,0,1),(1,4,3)])) (RL (0,[(2,0,3),(1,1,3),(2,5,2)]))) (RN (RL (2,[(1,1,2)])) (RL (0,[(3,0,1),(3,4,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(2,0,3),(3,4,2)]))) (RL (0,[(2,0,3),(1,4,1)]))) (RN (RL (0,[(1,0,3),(3,0,1)])) (RL (0,[(2,2,3),(2,4,1)])))) (RN (RN (RL (3,[(2,0,1)])) (RL (0,[(3,1,2)]))) (RN (RL (0,[(1,0,1),(2,0,1)])) (RL (0,[(2,0,1),(1,1,3)]))))) (RN (RN (RN (RL (0,[(3,0,1),(1,4,3),(2,0,1)])) (RL (4,[(3,0,1),(1,3,2)]))) (RN (RL (1,[(0,0,1),(3,4,2),(0,1,3)])) (RL (0,[(0,0,1),(1,1,3)])))) (RN (RN (RL (3,[(1,0,3)])) (RL (0,[(0,1,2),(1,4,3)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(3,0,2),(3,4,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,3)]))) (RL (0,[(0,0,1),(1,4,3)]))) (RN (RL (2,[(3,1,2)])) (RL (0,[(2,1,3)])))) (RN (RN (RL (5,[(1,0,1)])) (RL (0,[(1,1,3),(2,4,0)]))) (RN (RL (0,[(1,1,3),(3,4,0),(2,2,5)])) (RL (0,[(1,1,3),(1,4,0),(3,2,5)]))))) (RN (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(1,1,3),(1,4,0),(0,2,5)]))) (RN (RL (2,[(0,2,3)])) (RL (0,[(0,0,1),(3,0,1),(1,5,3)])))) (RN (RN (RL (0,[(1,1,3),(0,4,2)])) (RL (0,[(2,0,3),(1,4,2)]))) (RN (RL (0,[(3,0,2)])) (RL (2,[(3,2,3),(3,4,1)])))))) (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,2,3),(0,4,0)]))) (RL (1,[(1,1,2)]))) (RN (RL (3,[(2,0,3)])) (RL (0,[(1,1,3)])))) (RN (RN (RL (5,[(1,0,2)])) (RL (0,[(1,1,3),(2,4,2)]))) (RN (RL (0,[(3,0,1)])) (RL (1,[(2,0,2),(3,4,1)]))))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,3),(0,4,0)]))) (RN (RL (3,[(0,0,3)])) (RL (0,[(0,0,1),(2,0,3),(1,1,3),(2,6,2)])))) (RN (RN (RL (2,[(1,1,3)])) (RL (1,[(0,1,2),(3,3,4)]))) (RN (RL (0,[(3,0,2),(1,4,3)])) (RL (0,[(3,0,2),(1,4,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,2,3),(0,4,0),(1,1,5)]))) (RL (0,[(2,1,3),(3,4,0)]))) (RN (RL (0,[(0,0,1)])) (RL (0,[(2,1,3),(1,4,0)])))) (RN (RN (RL (3,[(1,0,1)])) (RL (1,[(2,0,1)]))) (RN (RL (1,[(0,0,1),(3,4,2)])) (RL (0,[(2,0,1),(1,4,3)]))))) (RN (RN (RN (RL (0,[(0,0,1),(1,0,1)])) (RL (1,[(3,1,2)]))) (RN (RL (1,[(0,0,1)])) (RL (0,[(0,0,1),(1,0,3)])))) (RN (RN (RL (0,[(0,0,1),(2,0,3)])) (RL (0,[(2,0,3),(1,1,3)]))) (RN (RL (3,[(1,1,3),(2,4,2)])) (RL (1,[(0,0,1),(1,4,2)])))))) (RN (RN (RN (RN (RL (1,[(0,0,2)])) (RL (1,[(3,0,3)]))) (RN (RL (1,[(3,1,2),(3,0,2)])) (RL (0,[(1,1,3),(2,2,3)])))) (RN (RN (RL (3,[(1,1,3)])) (RL (4,[(1,1,2)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(2,0,1),(1,1,3),(2,5,2)]))))) (RN (RN (RN (RL (0,[(2,0,1)])) (RL (0,[(0,1,2)]))) (RN (RL (4,[(2,0,2)])) (RL (0,[(0,0,1),(1,4,2)])))) (RN (RN (RL (2,[(2,2,3),(1,4,1)])) (RL (1,[(2,1,2)]))) (RN (RL (0,[(2,1,3),(0,4,0)])) (RL (0,[(1,0,3),(2,0,3)])))))))))
def s18_t : Tabs := (135,67,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RN (RL (6,14)) (RL (25,8))) (RL (16,19))) (RN (RL (7,4)) (RL (5,12)))) (RN (RN (RL (25,29)) (RL (15,29))) (RN (RL (10,3)) (RL (15,11))))) (RN (RN (RN (RL (16,0)) (RL (15,31))) (RN (RL (10,8)) (RL (21,4)))) (RN (RN (RL (18,19)) (RL (1,4))) (RN (RL (9,3)) (RL (26,27)))))) (RN (RN (RN (RN (RN (RL (21,29)) (RL (9,31))) (RL (17,0))) (RN (RL (15,14)) (RL (15,12)))) (RN (RN (RL (2,3)) (RL (13,28))) (RN (RL (26,29)) (RL (13,12))))) (RN (RN (RN (RL (10,14)) (RL (9,29))) (RN (RL (20,28)) (RL (26,30)))) (RN (RN (RL (6,4)) (RL (18,23))) (RN (RL (22,29)) (RL (2,4))))))) (RN (RN (RN (RN (RN (RN (RL (7,3)) (RL (21,19))) (RL (1,8))) (RN (RL (21,23)) (RL (17,23)))) (RN (RN (RL (7,23)) (RL (18,0))) (RN (RL (24,28)) (RL (22,19))))) (RN (RN (RN (RL (13,29)) (RL (9,8))) (RN (RL (5,4)) (RL (9,11)))) (RN (RN (RL (17,19)) (RL (25,27))) (RN (RL (17,3)) (RL (6,0)))))) (RN (RN (RN (RN (RL (2,0)) (RL (24,8))) (RN (RL (18,3)) (RL (15,30)))) (RN (RN (RL (1,0)) (RL (26,19))) (RN (RL (22,23)) (RL (6,3))))) (RN (RN (RN (RL (1,3)) (RL (25,19))) (RN (RL (20,4)) (RL (5,3)))) (RN (RN (RL (13,14)) (RL (1,19))) (RN (RL (2,19)) (RL (22,30)))))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0:=[([w0,w118,w74,w4],[4,1,5,8,6,14,69]),([w17,w2,w48,w14],[4,2,20,1,12,6,8,16,68]),([w21,w10,w48,w4],[11,6,5,23,16,27,68]),([w9,w1,w48,w7],[12,10,13,2,4,27,15,8]),([w8,w0,w5,w71],[1,4,6,9,68]),([w17,w132,w0,w2],[2,1,11,8,19,6,16,69]),([w9,w51,w6,w1],[10,12,4,13,2,8,1,18]),([w72,w24,w3,w4],[16,1,13,2,27,31,25,68]),([w17,w0,w48,w7],[12,2,9,4,1,22,16,8,68]),([w9,w72,w1,w3],[4,27,2,16,17,21]),([w175,w0,w2,w71],[12,11,14,1,6,37,70,81])]
noncomputable def s18_D3:=(BL s18_G3x0)
set_option maxHeartbeats 0 in theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
noncomputable def s18_G4x0:=[([w6,w24,w3,w4,w22],[1,11,2,27,13,31,25,15,12,21,5,0]),([w39,w0,w117,w1,w3],[6,5,4,1,7,2,16,17,21]),([w51,w0,w25,w2,w4],[12,1,6,10,19,13,80,18]),([w109,w0,w2,w74,w4],[4,1,9,14,5,19,2,6,13,32,80,0]),([w145,w10,w1,w3,w4],[5,2,1,10,27,12,17,11,16,15,21,31]),([w8,w0,w5,w1,w16],[6,4,8,13,3,1,68,7]),([w17,w36,w0,w2,w5],[11,2,6,9,1,19,4,8,17,68,76]),([w17,w29,w0,w2,w5],[2,8,1,9,12,24,22,6,11,17,68,76]),([w17,w0,w2,w5,w22],[2,1,9,11,8,19,6,16,12,4,69,72,0]),([w8,w29,w24,w3,w4],[9,3,1,7,12,14,4,13,2,0])]
noncomputable def s18_G4x1:=[([w6,w21,w10,w5,w4],[6,1,5,11,2,16,23,33,20,68,0]),([w0,w10,w1,w48,w4],[2,1,6,5,8,4,68,23,0]),([w9,w36,w12,w1,w3],[7,1,2,5,3,8,11,6,17,9,0]),([w6,w10,w24,w3,w4],[2,1,10,5,16,12,33,25,11,15,21,31]),([w6,w1,w47,w4,w22],[2,27,11,16,13,31,25,17,12,15,21,5]),([w9,w8,w29,w1,w3],[7,3,2,8,1,17,6,11,9,0]),([w174,w0,w2,w3,w4],[8,11,1,10,15,3,69,6,13,14,72,73]),([w72,w2,w1,w3,w4],[11,6,16,2,9,10,1,31,70,73]),([w72,w0,w1,w3,w4],[6,7,16,2,1,3,11,12,5,9,70,69,73,0]),([w21,w0,w2,w5,w16],[3,6,1,8,2,13,12,10,68,69])]
noncomputable def s18_G4x2:=[([w6,w1,w3,w16,w14],[2,1,4,27,12,8,6,29,20,17,31,68]),([w0,w2,w5,w4,w71],[11,9,14,1,12,13,114,68,81,104])]
noncomputable def s18_G4x3:=[([w39,w0,w5,w1,w4],[4,6,5,16,33,1,23,7,68]),([w6,w0,w1,w86,w16],[2,7,8,12,10,4,3,17,40,1,6]),([w17,w6,w2,w5,w14],[6,1,2,12,9,8,20,11,4,16,68,0]),([w39,w0,w1,w3,w16],[8,1,6,5,7,2,3,29,70]),([w8,w0,w1,w86,w16],[9,2,17,8,3,1,14,12,7,4,11,6]),([w17,w12,w2,w5,w14],[2,12,1,9,20,8,52,6,4,17,68,76]),([w72,w1,w3,w4,w14],[4,27,1,2,31,7,21,6,20,11,70,0]),([w181,w0,w1,w3,w4],[6,5,7,2,1,16,17,69,73]),([w43,w6,w1,w3,w14],[4,2,1,27,31,8,16,5,20,29,11]),([w9,w6,w1,w3,w22],[27,1,2,16,10,4,8,29,15,21,70,0]),([w2,w1,w48,w4,w14],[4,2,1,13,10,12,15,8,6,16,5,68,0]),([w17,w51,w0,w2,w7],[2,12,11,1,14,22,41,6,67,68,127,80])]
noncomputable def s18_G4x4:=[([w9,w55,w6,w3,w7],[10,1,2,27,13,15,34,4,40,68,107,177]),([w132,w0,w2,w1,w4],[11,8,3,2,6,19,18,4,16,13,81,73,0]),([w36,w0,w1,w3,w16],[8,3,6,4,7,1,2,68]),([w0,w2,w84,w3,w16],[12,8,2,3,10,7,13,1,6,68]),([w0,w102,w1,w3,w16],[12,8,3,5,37,17,1,2,7,70]),([w9,w0,w2,w5,w107],[4,1,5,2,8,9,12,6,69]),([w39,w60,w0,w1,w4],[1,4,6,5,16,2,7,31,73,70])]
noncomputable def s18_G4x5:=[([w21,w0,w2,w48,w4],[6,4,5,2,12,68,69,9,11,10,0]),([w186,w0,w1,w3,w4],[6,7,16,13,2,1,5,9,3,70,69,73]),([w9,w0,w118,w5,w4],[8,1,9,4,5,12,6,13,32,14,69,0]),([w127,w0,w2,w5,w4],[8,1,9,4,5,10,12,57,6,81]),([w147,w0,w2,w5,w4],[9,1,5,10,2,12,11,13,68]),([w6,w1,w3,w40,w7],[2,1,12,27,4,6,11,25,20,17,31]),([w0,w61,w1,w3,w16],[12,3,5,8,2,7,1,6,15,70]),([w0,w2,w24,w3,w16],[8,13,2,7,3,12,1,10,37,68]),([w73,w0,w2,w5,w14],[4,1,9,8,20,22,112]),([w9,w0,w2,w5,w108],[8,1,5,2,4,9,12,37,7,69])]
noncomputable def s18_G4x6:=[([w17,w0,w2,w5,w40],[11,2,4,6,1,9,19,17,20,8,68]),([w8,w0,w1,w3,w71],[7,1,4,6,9,3,70,0]),([w0,w25,w2,w74,w4],[13,1,37,5,19,4,8,2,15,70]),([w6,w1,w3,w16,w22],[2,1,27,8,16,12,10,29,17,38,4,68])]
noncomputable def s18_G4x7:=[([w43,w6,w1,w3,w7],[12,1,2,27,16,5,11,20,31,25,8]),([w9,w6,w5,w1,w7],[10,12,1,2,13,4,37,18,8,27,15,0]),([w0,w1,w48,w4,w7],[12,3,2,10,4,68,11,16,14,8,71,0]),([w72,w1,w3,w4,w7],[12,1,2,13,27,16,31,25,17,6,0]),([w188,w2,w1,w3,w4],[11,5,9,16,2,17,3,1,6,10,72]),([w17,w6,w0,w5,w7],[2,1,12,4,14,9,22,11,8,16,39,68,0]),([w17,w8,w0,w5,w7],[2,1,15,9,14,11,41,19,17,39,68,76]),([w0,w2,w83,w3,w40],[4,11,2,1,6,3,5,17,7,20,8]),([w0,w2,w233,w3,w4],[4,11,1,6,5,14,69,25,8,21,72,73])]
noncomputable def s18_G4x8:=[([w0,w2,w24,w3,w40],[4,11,2,1,6,3,14,7,20,68]),([w73,w0,w2,w5,w7],[9,1,5,2,22,19,12,6,4,39,68]),([w9,w60,w6,w1,w7],[12,2,10,1,27,4,34,40,21,8,15]),([w0,w2,w5,w71],[11,59,14,1,5,9,2,6,68,146,114,0]),([w21,w0,w2,w74,w4],[4,6,5,18,1,80,19,68]),([w193,w2,w1,w3,w4],[11,9,16,14,2,10,3,1,6,72])]
noncomputable def s18_G4x9:=[([w128,w0,w2,w5,w16],[12,8,9,2,5,1,22,17,11,14,39,68,82]),([w131,w0,w2,w1,w16],[12,2,8,13,18,3,22,6,39,82,81]),([w51,w21,w0,w2,w4],[3,1,14,6,2,12,13,22,18,39,10]),([w17,w0,w2,w5,w16],[12,2,1,8,5,9,22,17,11,14,39,68]),([w9,w2,w1,w48,w4],[4,2,1,12,19,5,13,6,15,8,24,0]),([w9,w51,w0,w2,w1],[2,1,14,10,3,6,13,12,39,5,28,18,0])]
noncomputable def s18_G4x10:=[([w17,w0,w2,w5,w63],[12,2,1,9,4,20,14,22,68]),([w9,w144,w6,w1,w3],[1,27,2,8,12,16,17,34,4,21,29,71]),([w8,w80,w0,w5,w4],[9,1,5,6,4,8,11,68,0]),([w137,w0,w2,w5,w4],[2,9,1,6,4,8,13,10,20,69]),([w9,w6,w1,w49,w7],[27,2,4,13,12,10,1,34,40,8,15,21]),([w9,w6,w1,w47,w7],[12,37,27,2,1,40,13,8,4,15,21]),([w142,w0,w2,w5,w4],[11,2,1,3,6,12,10,68,13]),([w51,w0,w2,w24,w4],[12,1,2,13,14,10,19,18,30,6,69,68])]
noncomputable def s18_G4x11:=[([w0,w2,w228,w1,w4],[4,11,2,6,5,19,17,8,15,10,81,72,73]),([w6,w42,w1,w49,w4],[2,16,5,10,7,3,17,11,25,12,15]),([w51,w6,w0,w1,w4],[4,2,6,14,12,10,8,31,11,18,16,39,68,0]),([w51,w8,w0,w1,w4],[3,4,2,10,18,11,12,14,6,19,13,39]),([w9,w6,w24,w3,w7],[10,1,27,2,13,4,34,40,8,15,21,68])]
noncomputable def s18_G4x12:=[([w17,w0,w2,w48,w4],[12,1,9,4,2,5,22,16,68,0]),([w0,w2,w153,w5,w4],[11,8,9,1,5,2,16,20,14,69,68]),([w134,w0,w2,w5,w4],[4,1,2,11,9,6,5,7,17,41,68]),([w0,w219,w1,w3,w4],[4,7,16,1,13,5,2,3,17,6,9]),([w0,w2,w5,w4,w163],[4,1,9,14,13,20,6,12,5,69]),([w0,w101,w10,w5,w4],[6,1,5,8,11,16,23,4,7,14,68]),([w9,w6,w1,w3,w16],[8,1,2,27,13,12,34,16,29,4,21]),([w138,w2,w1,w3,w16],[8,12,1,11,2,9,3,17,16,25,71]),([w139,w0,w2,w5,w4],[12,1,9,5,14,11,68,17,52,8,69]),([w131,w0,w2,w1,w4],[12,2,6,13,8,18,22,39,71,70,73,72]),([w133,w0,w2,w5,w4],[4,9,1,6,5,68,8,11,41])]
noncomputable def s18_D4:=(BN (BN (BN (BN (BL s18_G4x0) (BL s18_G4x1)) (BL s18_G4x2)) (BN (BN (BL s18_G4x3) (BN (BL s18_G4x4) (BL s18_G4x5))) (BL s18_G4x6))) (BN (BN (BN (BL s18_G4x7) (BL s18_G4x8)) (BL s18_G4x9)) (BN (BN (BL s18_G4x10) (BL s18_G4x11)) (BL s18_G4x12))))
set_option maxHeartbeats 0 in theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x1 : K true s18_T s18_t 3 s18_D3 s18_G4x1 = true := rfl
theorem s18_C4x2 : K true s18_T s18_t 3 s18_D3 s18_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x3 : K true s18_T s18_t 3 s18_D3 s18_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x4 : K true s18_T s18_t 3 s18_D3 s18_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x5 : K true s18_T s18_t 3 s18_D3 s18_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x6 : K true s18_T s18_t 3 s18_D3 s18_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x7 : K true s18_T s18_t 3 s18_D3 s18_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x8 : K true s18_T s18_t 3 s18_D3 s18_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x9 : K true s18_T s18_t 3 s18_D3 s18_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x10 : K true s18_T s18_t 3 s18_D3 s18_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x11 : K true s18_T s18_t 3 s18_D3 s18_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x12 : K true s18_T s18_t 3 s18_D3 s18_G4x12 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LN (LN (LN (LN (LL s18_B s18_W s18_I3 s18_C4x0) (LL s18_B s18_W s18_I3 s18_C4x1)) (LL s18_B s18_W s18_I3 s18_C4x2)) (LN (LN (LL s18_B s18_W s18_I3 s18_C4x3) (LN (LL s18_B s18_W s18_I3 s18_C4x4) (LL s18_B s18_W s18_I3 s18_C4x5))) (LL s18_B s18_W s18_I3 s18_C4x6))) (LN (LN (LN (LL s18_B s18_W s18_I3 s18_C4x7) (LL s18_B s18_W s18_I3 s18_C4x8)) (LL s18_B s18_W s18_I3 s18_C4x9)) (LN (LN (LL s18_B s18_W s18_I3 s18_C4x10) (LL s18_B s18_W s18_I3 s18_C4x11)) (LL s18_B s18_W s18_I3 s18_C4x12))))
noncomputable def s18_G5x0:=[([w8,w12,w0,w117,w1,w3],[3,7,1,6,5,2,8,11,68,82,0]),([w179,w0,w2,w1,w3,w4],[2,1,5,3,10,4,7,12,8,11,17,15,71,72]),([w0,w2,w24,w3,w4,w22],[1,11,8,2,9,3,13,14,7,12,4,5,69,93,0]),([w0,w2,w225,w1,w3,w4],[22,1,5,2,10,11,3,9,4,69,72,73]),([w145,w0,w2,w1,w3,w4],[5,4,2,3,10,7,1,11,12,15,69,70,73,0]),([w43,w0,w2,w1,w3,w14],[6,8,9,3,1,7,13,5,4,2,11,42,71,0]),([w0,w2,w153,w1,w3,w4],[11,8,1,5,9,3,22,15,20,14,24,72,71,0]),([w8,w0,w2,w83,w3,w4],[2,3,1,5,10,7,4,12,8,11,17,185,72,70,0]),([w0,w2,w5,w1,w16],[68,13,1,5,8,59,6,18,3,2,86,7,0])]
noncomputable def s18_G5x1:=[([w21,w0,w2,w10,w5,w4],[3,6,1,5,8,18,23,68,11,4,0]),([w0,w101,w10,w1,w3,w4],[6,1,9,5,8,11,16,23,4,2,29,14,68,69,0]),([w0,w2,w224,w1,w3,w4],[1,6,8,5,2,11,68,9,25,4,10,69,73])]
noncomputable def s18_G5x2:=[([w8,w6,w10,w1,w3,w4],[2,1,6,5,11,16,7,4,8,12,27,31,17,25,20,15,21]),([w39,w2,w1,w3,w4],[68,11,1,5,16,23,33,6,2,9,13,73]),([w39,w2,w10,w1,w3,w4],[1,6,2,23,26,5,11,16,68,17,10]),([w39,w0,w1,w3,w4],[4,17,2,23,5,6,7,16,1,14,33,3,9,140,72,0]),([w39,w0,w10,w1,w3,w4],[7,1,6,5,2,23,16,26,11,70,31]),([w39,w6,w0,w1,w3,w4],[1,6,2,7,5,4,10,140,17,31,70,0]),([w39,w0,w2,w1,w3,w4],[6,7,1,5,2,70,3,10,8,4,16,17,69,73]),([w8,w12,w10,w1,w3,w4],[3,6,7,5,1,2,33,16,8,68,4,13,11,23]),([w29,w2,w1,w3,w4,w22],[7,1,8,11,9,3,13,12,16,2,10,6,17,22,38,35,73]),([w36,w0,w1,w3,w4,w22],[9,3,11,8,2,1,6,4,16,10,7,13,17,15,21,42,73]),([w0,w2,w84,w3,w4,w22],[1,11,8,2,6,9,3,16,7,13,12,10,4,5,72,69,141]),([w173,w0,w2,w3,w4,w22],[1,7,11,9,3,8,6,2,16,13,22,10,15,24,69,80,181]),([w8,w39,w2,w1,w3,w4],[2,9,1,5,3,6,11,10,70,16,25]),([w12,w39,w0,w1,w3,w4],[7,1,6,2,5,3,8,4,16,29,70,0]),([w8,w39,w0,w1,w3,w4],[2,1,5,6,9,3,4,7,70,11,21]),([w9,w55,w0,w2,w3,w7],[3,2,10,13,9,14,24,1,7,12,37,5,53,15,68,158,0]),([w29,w0,w2,w24,w3,w4],[8,7,1,3,9,10,12,11,4,2,35,14,88,0]),([w133,w0,w2,w1,w3,w4],[4,6,5,1,7,11,68,8,25,41,69,70,73,0])]
noncomputable def s18_G5x3:=[([w0,w2,w1,w48,w4],[68,12,1,5,10,4,2,3,19,15,179,109,0]),([w196,w0,w2,w1,w3,w4],[12,4,3,10,5,1,2,9,15,11,16,69,68]),([w9,w46,w2,w1,w3,w7],[12,1,10,7,14,2,3,5,34,75,35,9,24,36]),([w0,w61,w10,w1,w3,w4],[8,2,1,6,5,11,15,7,3,70,10,23,68,69]),([w9,w0,w2,w1,w3,w22],[7,3,8,2,1,6,10,5,11,13,35,9,4,24,36,70,0]),([w0,w2,w10,w84,w3,w4],[2,1,6,5,8,11,23,7,16,12,25,4,10,68,70,69]),([w0,w2,w5,w1,w4,w40],[4,11,3,1,2,14,13,19,6,15,7,5,72,69,0]),([w8,w29,w0,w1,w3,w4],[9,3,1,7,6,10,12,2,11,4,17,82,0]),([w8,w29,w2,w1,w3,w4],[2,3,1,6,9,10,11,68,8,0]),([w139,w0,w2,w1,w3,w4],[12,3,5,8,7,1,15,68,11,52,14,69,0]),([w12,w0,w102,w1,w3,w4],[7,1,3,10,2,5,8,11,4,15,12,17,68,0]),([w31,w21,w0,w2,w5,w4],[1,3,2,11,68,6,5,4,10,14,42])]
noncomputable def s18_G5x4:=[([w6,w2,w1,w3,w4,w22],[2,1,9,6,10,12,8,11,25,16,31,4,38,5,68,0]),([w6,w0,w1,w3,w4,w22],[2,1,10,7,6,16,4,11,8,29,31,12,9,21,5,68,0]),([w36,w6,w2,w1,w3,w4],[3,6,2,9,10,1,16,17,11,25,71]),([w29,w6,w0,w1,w3,w4],[1,2,10,7,3,8,16,4,17,29,6,12,35,9,71,68]),([w6,w0,w2,w24,w3,w4],[2,10,3,5,7,1,4,11,8,12,70,69,93,0]),([w8,w0,w1,w3,w4,w22],[9,3,1,7,6,10,4,16,2,11,13,17,15,21,5,71]),([w12,w2,w1,w3,w4,w22],[7,1,9,3,10,6,12,16,11,2,13,17,38,5,71,68]),([w36,w0,w10,w1,w3,w4],[8,9,3,6,11,4,2,1,5,17,7,13,15,21,42,70]),([w29,w2,w10,w1,w3,w4],[11,1,2,10,8,12,9,3,68,17,6,22,38,35]),([w0,w2,w10,w24,w3,w4],[2,26,1,5,10,3,23,11,8,4,68,0]),([w0,w2,w1,w244,w4,w22],[2,11,8,1,6,9,3,16,7,13,12,10,4,5,69,80,73]),([w0,w102,w10,w1,w3,w4],[8,5,2,1,10,3,15,7,11,23,69,68,70,0]),([w0,w2,w226,w1,w3,w4],[2,1,6,5,8,11,7,15,3,12,4,10,71,72,81,73]),([w28,w0,w42,w1,w3,w4],[2,1,4,11,5,10,3,8,7,16,54,48,17,15,102]),([w8,w46,w1,w3,w4,w7],[12,2,3,14,1,9,11,4,7,20,17,15,21,5,70]),([w8,w0,w2,w24,w3,w4],[9,3,1,7,5,10,8,2,4,11,33,68,88,0]),([w12,w0,w61,w1,w3,w4],[7,1,3,6,2,8,5,11,4,68,15,10,0]),([w12,w82,w1,w3,w4,w14],[4,7,1,2,13,3,8,10,29,6,17,9,5]),([w36,w12,w2,w1,w3,w4],[3,6,7,1,9,10,8,4,11,2,13,0]),([w36,w12,w0,w1,w3,w4],[3,6,7,1,9,8,17,5,11,4,2,70,0]),([w12,w0,w2,w24,w3,w4],[7,1,3,10,2,5,8,11,4,33,12,70,88,0]),([w0,w2,w1,w47,w4,w22],[2,11,8,1,9,3,13,14,7,12,4,5,69,80,84,0]),([w29,w0,w2,w1,w47,w4],[8,1,2,3,10,7,12,9,11,4,5,17,35,14,150,86]),([w51,w0,w2,w1,w4,w7],[12,2,13,14,10,152,7,22,18,6,68,81,153,0]),([w180,w0,w2,w1,w3,w4],[11,1,6,2,9,22,10,8,4,25,5,21,69,73]),([w187,w0,w2,w1,w3,w4],[6,8,2,3,1,15,7,5,11,24,10,70])]
noncomputable def s18_G5x5:=[([w134,w0,w2,w1,w3,w4],[4,11,1,6,5,22,15,9,25,21,41,69,72,73,0])]
noncomputable def s18_G5x6:=[([w60,w6,w2,w1,w4,w14],[2,9,4,1,3,6,10,7,44,8,11,16,5,70]),([w8,w80,w0,w1,w3,w4],[3,5,7,1,6,4,11,68,8,70,69,0]),([w189,w0,w2,w1,w3,w4],[6,11,1,9,2,14,15,5,68,10,25,69,73]),([w137,w0,w2,w1,w3,w4],[8,6,7,1,9,3,4,13,10,20,70,71,0]),([w0,w2,w5,w154,w4,w14],[4,1,3,18,2,13,6,28,20,12,5,85,72]),([w0,w68,w2,w1,w49,w4],[12,2,3,1,13,5,7,9,4,10,8,30,86]),([w0,w81,w2,w5,w1,w4],[6,8,5,11,3,2,23,18,68,1,4,7,69]),([w9,w6,w42,w1,w3,w4],[7,1,8,5,2,13,4,9,3,16,10,14,29,70,0]),([w21,w0,w2,w5,w4,w14],[4,3,1,18,6,28,2,20,13,5,132,85]),([w9,w0,w2,w5,w1,w14],[4,1,2,8,3,6,20,10,13,28,32,15,7,5,24,85])]
noncomputable def s18_G5x7:=[([w31,w8,w0,w5,w1,w4],[11,1,2,3,5,6,4,68,8,15,10,14,7]),([w31,w8,w0,w1,w3,w7],[2,1,11,9,3,6,5,68,30,4]),([w142,w0,w2,w1,w3,w4],[11,7,1,6,14,3,12,26,69,45,13,10,72,70,71,0]),([w9,w0,w2,w74,w1,w4],[4,2,8,5,13,3,115,19,6,32,14,71,95,0]),([w31,w0,w2,w1,w47,w7],[12,9,11,2,1,70,30,7,25,42,5,24,6,81])]
noncomputable def s18_G5x8:=[([w17,w0,w2,w1,w3,w63],[12,15,3,1,9,22,4,68,2,16,11,71,69,0]),([w76,w6,w1,w3,w4,w14],[7,1,2,31,8,6,16,29,20,17,27,5,71,0]),([w8,w0,w68,w1,w3,w4],[3,6,7,1,5,2,4,14,8,68,11,82]),([w0,w2,w1,w3,w16,w14],[8,2,7,3,6,1,13,10,71,12,9,70,0]),([w12,w2,w1,w3,w16,w14],[2,3,7,1,8,6,78,13,9,17,10,70,0]),([w31,w0,w2,w24,w3,w7],[11,1,2,12,68,7,30,25,42,5,36,69]),([w6,w2,w5,w1,w4,w14],[1,2,6,10,4,3,13,12,8,28,11,15,16,7,5,68,0]),([w12,w2,w5,w1,w4,w14],[3,1,2,28,8,6,12,18,4,13,20,17,7,5,68,76,0]),([w55,w46,w0,w2,w3,w4],[2,15,3,14,1,7,24,10,9,11]),([w26,w0,w2,w1,w3,w16],[8,3,24,1,10,2,9,13,68,7,6,0]),([w87,w0,w2,w1,w49,w4],[2,9,12,3,1,13,4,14,11,8,10,7,84])]
noncomputable def s18_G5x9:=[([w6,w0,w10,w5,w1,w4],[6,5,2,1,8,18,16,4,11,31,23,7,68,0]),([w8,w0,w10,w5,w1,w4],[6,5,3,2,23,68,8,18,11,19,4,15,7]),([w43,w0,w2,w1,w3,w22],[9,1,13,6,8,2,3,5,11,10,16,7,35,42,24,36,73]),([w28,w0,w2,w1,w3,w40],[2,1,4,11,5,10,3,6,7,43,48,17,15,99,0]),([w8,w12,w0,w5,w1,w4],[6,5,3,1,4,8,15,33,68,11,7,0]),([w9,w0,w42,w1,w3,w7],[7,1,5,8,2,14,3,11,37,10,13,9,24,36,70,71])]
noncomputable def s18_G5x10:=[([w55,w6,w0,w3,w4,w7],[3,2,10,7,12,14,1,15,4,11,40,16,68,70,107,104,0]),([w0,w82,w10,w1,w3,w4],[7,1,6,5,8,2,16,4,11,3,29,10,21,68,0]),([w28,w46,w2,w1,w3,w4],[2,1,4,11,5,10,3,12,7,16,45,34,43,17,15,73]),([w55,w8,w0,w3,w4,w7],[1,9,7,3,15,10,14,11,2,4,30,13,17,68,107,187]),([w169,w0,w2,w1,w3,w4],[12,2,1,9,3,14,11,13,6,7,5,42,70,69]),([w0,w2,w1,w3,w126,w14],[4,2,3,6,26,1,8,24,10,13,12,71,69]),([w0,w2,w5,w4,w108],[12,4,9,13,1,14,2,10,69,68,7,144,161,0])]
noncomputable def s18_G5x11:=[([w6,w0,w1,w3,w16],[68,10,12,2,7,1,173,4,8,17,14,3,82,0]),([w0,w2,w10,w1,w3,w16],[3,6,2,26,5,1,10,23,70,13,82]),([w8,w0,w1,w3,w16],[2,1,4,6,9,3,13,51,8,46,7,68,82,0]),([w8,w12,w0,w1,w3,w16],[3,7,2,1,6,5,8,13,4,68,0]),([w8,w0,w2,w1,w3,w16],[2,1,6,9,3,5,13,10,68,8]),([w0,w2,w1,w86,w16],[146,61,5,46,10,7,12,2,8,1,3,9,82,0]),([w12,w0,w2,w1,w86,w16],[2,7,1,3,8,12,10,5,13,17,9,6,189,0]),([w36,w12,w1,w3,w4,w14],[9,3,1,7,6,13,4,10,2,70,0]),([w0,w2,w5,w4,w107],[12,4,9,1,13,14,6,2,10,69,68,112,0]),([w100,w2,w1,w3,w4,w14],[4,7,1,3,9,13,8,6,2,71,10,5]),([w0,w2,w84,w3,w4,w14],[4,7,1,3,9,8,6,2,20,13,12,10,5]),([w17,w0,w2,w5,w14],[85,2,4,8,9,1,20,6,43,12,98,76,68,0])]
noncomputable def s18_G5x12:=[([w0,w2,w121,w10,w5,w4],[3,6,5,23,8,11,18,16,2,68,1,4])]
noncomputable def s18_G5x13:=[([w9,w6,w2,w1,w3,w14],[7,1,2,4,6,10,3,8,44,13,32,15,5,70,0]),([w28,w0,w2,w234,w3,w4],[4,11,2,5,9,184,45,6,17,7,20,80,102,69]),([w128,w0,w2,w1,w3,w16],[12,8,1,22,5,7,3,2,17,11,9,14,68,36,82,86,0]),([w9,w12,w2,w1,w3,w14],[7,3,2,8,1,5,6,10,20,4,13,9,70,71,0]),([w9,w0,w2,w1,w49,w14],[4,7,2,8,3,1,20,6,32,15,81]),([w109,w9,w0,w2,w5,w4],[4,1,9,8,2,5,12,13,32,14,142,85,95,0]),([w28,w55,w0,w2,w3,w4],[1,7,11,15,9,3,14,13,12,6,2,102,80,104,0]),([w60,w6,w0,w10,w1,w4],[2,6,5,7,1,4,10,29,16,31,21,11,68,0]),([w17,w0,w2,w1,w3,w16],[12,8,3,36,22,1,18,9,2,72,17,11,70,69,0]),([w0,w2,w1,w3,w4,w254],[4,7,1,3,9,13,22,8,2,10,68])]
noncomputable def s18_G5x14:=[([w6,w21,w0,w2,w5,w4],[10,3,5,1,2,68,11,8,4,69,0]),([w8,w21,w0,w2,w5,w4],[3,1,5,6,4,2,68,8,11,33,10,72,0]),([w12,w21,w0,w2,w5,w4],[1,3,6,5,8,4,68,2,33,10,87,112,0]),([w0,w2,w1,w3,w4,w257],[4,2,1,13,19,9,8,10,6,12,21,5,69,72,73]),([w36,w0,w2,w5,w1,w4],[6,11,3,1,2,10,4,8,17,19,13,15,7,68,76,69,0]),([w29,w0,w2,w5,w1,w4],[8,6,1,3,2,12,18,11,68,17,22,35,7,76,69,0]),([w98,w0,w2,w1,w3,w7],[2,3,10,11,9,1,5,6,68,4])]
noncomputable def s18_G5x15:=[([w12,w6,w1,w3,w4,w14],[2,1,7,6,3,4,8,13,16,29,10,17,9,5,70,0]),([w6,w10,w1,w3,w4,w14],[2,1,6,4,7,31,8,33,27,29,20,11,15,21,16,5,70,0]),([w28,w6,w1,w3,w4,w7],[1,2,27,11,12,13,4,31,34,16,25,17,15,21,5,71,68,0]),([w0,w2,w1,w3,w40,w7],[11,2,1,10,14,6,9,3,7,70,43,4,99,0]),([w8,w0,w1,w3,w40,w7],[2,1,4,6,3,9,11,7,20,71,70,0]),([w29,w0,w2,w1,w3,w16],[2,3,8,7,1,6,12,10,13,78,17,9,70]),([w31,w0,w61,w1,w3,w4],[11,2,1,9,3,6,14,68,4,10,5,71]),([w167,w0,w2,w1,w3,w4],[11,2,1,9,3,15,14,12,10,7,6,5]),([w0,w82,w1,w3,w4,w22],[7,1,16,13,8,6,2,10,4,12,29,9,21,5,68,0]),([w0,w2,w1,w3,w4,w163],[4,7,1,9,3,14,13,20,6,5,70,71,0])]
noncomputable def s18_G5x16:=[([w0,w2,w1,w3,w71],[89,38,11,7,1,9,6,3,14,5,68,119,192,0]),([w6,w1,w3,w4,w14,w22],[2,1,27,31,8,7,4,29,20,6,11,15,21,70,0]),([w6,w0,w81,w1,w3,w4],[2,10,1,5,7,3,4,11,29,8,21,68,0]),([w8,w0,w81,w1,w3,w4],[9,3,6,5,1,7,4,70,2,15,21]),([w9,w0,w25,w2,w5,w4],[1,9,2,8,4,5,13,12,6,28,32,15,14,69,0]),([w73,w0,w2,w1,w3,w7],[3,7,10,22,19,9,1,5,12,6,4,24,36,70,0]),([w95,w0,w10,w1,w3,w4],[2,10,1,5,11,16,23,9,4,29,8,68,69]),([w76,w8,w0,w1,w3,w4],[7,1,3,6,5,2,11,8,68,82,0]),([w8,w182,w0,w1,w3,w4],[9,3,6,5,1,4,7,70,2,11,15,21]),([w191,w0,w2,w1,w3,w4],[4,1,6,2,24,11,9,68,15,25,10,69,73])]
noncomputable def s18_G5x17:=[([w0,w2,w5,w1,w4,w22],[11,8,3,2,1,6,18,16,19,13,12,4,7,5,69,72,0]),([w9,w0,w2,w1,w3,w40],[4,7,1,5,2,3,6,14,9,11,48,13,99,71]),([w98,w0,w2,w5,w1,w4],[4,5,6,3,1,2,14,68,11,15,7,69]),([w17,w6,w0,w1,w3,w7],[1,10,9,12,4,18,22,3,2,11,14,40,8,16,68,21,0]),([w17,w8,w0,w1,w3,w7],[1,15,10,9,3,26,21,14,11,41,19,2,17,68,71,0]),([w9,w36,w0,w2,w1,w3],[7,3,5,4,2,1,10,6,9,13,11,8,71,0]),([w76,w36,w0,w1,w3,w4],[7,1,3,9,8,6,17,11,2,5,13,70,0]),([w9,w94,w2,w1,w3,w4],[4,1,7,13,2,8,26,3,14,71,49,6,44,69]),([w9,w29,w0,w2,w1,w3],[8,7,2,1,3,6,10,74,12,4,35,9,0]),([w0,w25,w2,w5,w4,w7],[19,1,12,9,10,68,13,18,134,80,0])]
noncomputable def s18_G5x18:=[([w26,w6,w10,w1,w3,w4],[1,24,2,6,27,12,16,11,19,7,31,33,25,20,21,68]),([w195,w6,w2,w1,w3,w4],[3,6,2,9,10,1,16,4,12,17,11,25,71]),([w6,w2,w1,w3,w4,w40],[2,9,1,3,11,13,4,17,25,6,16,12,5,0]),([w12,w2,w1,w3,w4,w40],[7,1,9,3,11,13,17,14,4,2,5]),([w0,w2,w1,w3,w16,w22],[2,3,8,7,13,6,1,10,11,12,9,68,86,82,71,0]),([w12,w2,w1,w3,w16,w22],[2,3,7,1,8,10,6,12,11,9,17,38,78,68,0]),([w192,w0,w2,w1,w3,w4],[2,1,6,4,12,9,10,13,71,69,11,22,25,32,21,70,73])]
noncomputable def s18_G5x19:=[([w0,w2,w1,w3,w4,w256],[12,2,1,13,9,3,15,14,7,4,6,69,72,73]),([w9,w29,w2,w1,w3,w7],[1,2,12,10,14,7,3,35,11,34,75,9,8,53,65]),([w9,w0,w2,w24,w3,w7],[3,14,10,13,2,7,5,1,12,30,37,35,9,4,24,36,0]),([w8,w0,w2,w119,w5,w4],[9,1,5,10,2,6,4,11,8,17,19,15,68]),([w8,w46,w2,w1,w3,w4],[11,2,3,1,5,10,12,4,7,16,45,43,15,70]),([w0,w2,w84,w3,w4,w7],[12,2,1,13,3,9,30,14,10,4,7,6,69,68,141]),([w17,w0,w2,w5,w7],[89,22,11,9,2,1,14,5,41,4,39,91,76,68,0])]
noncomputable def s18_G5x20:=[([w6,w0,w24,w3,w4,w7],[1,2,10,12,7,14,3,4,11,40,30,8,68,21,0]),([w8,w29,w1,w3,w4,w7],[2,3,12,1,14,9,11,13,17,7,4,51,6,0]),([w8,w0,w24,w3,w4,w7],[1,9,3,7,4,10,14,11,12,2,30,13,15,21,5,88,0]),([w0,w61,w1,w3,w4,w7],[11,2,1,14,9,3,15,12,13,7,71,68,69,193]),([w0,w2,w1,w3,w126,w7],[12,2,1,10,26,11,3,24,68,4,37,71,69,129]),([w0,w2,w24,w47,w4,w7],[12,2,1,13,9,3,7,30,14,10,4,5,80,93]),([w9,w6,w2,w5,w1,w4],[4,13,12,5,1,2,3,16,49,6,8,28,32,15,7,24,68,124,0]),([w9,w12,w2,w5,w1,w4],[8,1,2,3,18,28,12,5,11,49,6,4,13,7,24,68,76])]
noncomputable def s18_G5x21:=[([w8,w6,w1,w3,w4,w7],[2,3,9,12,10,4,1,11,14,16,25,17,15,21,70,0]),([w6,w10,w1,w3,w4,w7],[2,1,12,10,27,16,11,33,25,8,68,38,4,31,136,0]),([w6,w0,w1,w47,w4,w7],[7,10,2,12,3,14,1,4,11,40,30,8,9,15,21,5,0]),([w8,w0,w1,w47,w4,w7],[2,3,1,9,4,10,11,14,12,30,7,13,17,15,21,5,150]),([w0,w2,w1,w3,w4,w71],[11,1,7,14,9,3,12,13,68,119,69,73,0]),([w94,w2,w1,w3,w4,w14],[4,7,1,2,10,8,6,3,26,44,13,12,5]),([w0,w2,w1,w3,w4,w255],[11,1,2,3,9,12,10,68,13,71,69])]
noncomputable def s18_G5x22:=[([w17,w0,w2,w1,w3,w40],[11,15,3,1,9,6,19,4,68,2,17,8,69,71,0]),([w0,w2,w1,w3,w4,w258],[12,2,1,13,9,3,6,10,7,4,5,69,72,73]),([w199,w0,w2,w1,w3,w4],[6,11,1,14,5,2,26,68,25,10,69,73]),([w9,w60,w6,w2,w1,w4],[2,9,12,5,1,4,3,13,34,16,6,44,8,128,0]),([w9,w6,w2,w1,w3,w7],[10,1,12,7,2,9,3,5,34,14,44,13,4,24,36,78]),([w9,w6,w0,w1,w3,w7],[7,1,2,4,10,14,3,12,37,13,40,8,35,15,21,70,0]),([w0,w25,w2,w10,w5,w4],[6,1,23,19,10,11,5,68,18,90]),([w9,w8,w0,w1,w3,w7],[7,1,4,10,2,3,9,75,11,37,8,13,15,21,82,0]),([w9,w12,w2,w1,w3,w7],[1,2,10,12,3,7,9,5,11,34,8,24,36,75]),([w9,w0,w2,w1,w49,w7],[7,14,5,2,13,3,10,1,12,30,37,35,9,4,24,36,86,0]),([w9,w0,w2,w1,w47,w7],[7,14,10,13,2,5,3,1,12,30,37,35,9,4,24,36,86,0]),([w0,w2,w83,w3,w4,w7],[12,7,1,13,3,9,30,14,10,4,2,5,69,68,117])]
noncomputable def s18_G5x23:=[([w6,w21,w10,w1,w3,w4],[1,6,5,18,11,12,7,33,25,2,16,31,21,68,0]),([w12,w138,w2,w1,w3,w4],[7,1,5,3,9,8,14,16,11,2,12,6,71,0]),([w55,w29,w0,w2,w3,w4],[7,1,9,3,14,6,12,2,11,107,17,53,68]),([w28,w0,w2,w5,w1,w4],[1,2,4,11,3,5,10,12,8,6,17,19,15,7,69,72,0]),([w17,w36,w0,w2,w1,w3],[11,3,1,9,6,15,19,4,68,2,8,17,69,71,0]),([w46,w0,w2,w5,w1,w4],[14,5,10,3,1,15,2,11,12,22,7,68,69]),([w17,w29,w0,w2,w1,w3],[1,8,3,9,6,12,22,24,10,2,11,68,17,18,69,71,0])]
noncomputable def s18_G5x24:=[([w60,w0,w2,w1,w4,w63],[12,3,2,1,4,13,7,14,9,70]),([w73,w0,w2,w1,w3,w14],[4,1,7,3,9,8,20,22,111,0]),([w9,w0,w68,w1,w3,w7],[7,1,2,5,13,3,8,12,10,41,30,14,4,24,36,71]),([w43,w6,w2,w1,w3,w4],[1,2,9,3,11,13,16,4,12,6,8,25,5,0]),([w43,w6,w0,w1,w3,w4],[1,2,9,16,8,3,14,4,6,11,7,29,5,70,0]),([w43,w8,w0,w1,w3,w4],[2,1,3,9,11,8,14,13,6,16,7]),([w43,w12,w2,w1,w3,w4],[1,7,3,9,11,8,13,14,6,16,2]),([w9,w21,w0,w2,w5,w4],[4,1,3,18,2,8,5,12,6,28,13,32,69,72,0])]
noncomputable def s18_G5x25:=[([w6,w0,w1,w3,w4,w16],[2,3,7,8,12,14,1,4,9,17,29,16,21,70,0]),([w8,w0,w1,w3,w4,w16],[9,3,2,1,17,13,8,14,4,21,70]),([w0,w2,w1,w86,w4,w16],[12,8,2,9,13,3,1,14,7,5,73]),([w0,w2,w42,w5,w1,w4],[11,5,10,3,1,2,8,16,19,4,7,68,124,102,69]),([w17,w6,w2,w1,w3,w14],[1,6,9,10,12,4,20,3,2,8,28,44,11,27,16,68,0]),([w17,w12,w2,w1,w3,w14],[12,1,3,9,6,20,8,52,10,2,4,28,18,17,68,71,0]),([w0,w25,w2,w5,w4,w14],[9,1,2,4,8,6,13,10,28,20,12,15,5,69,0]),([w0,w2,w5,w1,w4,w63],[4,12,3,1,2,13,14,68,15,7,69,0]),([w8,w0,w25,w2,w5,w4],[9,1,5,10,19,6,68,15,87]),([w21,w0,w2,w1,w3,w16],[18,1,6,8,3,13,7,12,69,2,68,0]),([w9,w0,w2,w1,w3,w16],[8,7,2,1,14,13,3,5,12,6,35,9,36,82,86,0]),([w9,w12,w2,w1,w3,w16],[1,2,7,8,14,3,12,34,6,9,5,36,71,0])]
noncomputable def s18_G5x26:=[([w28,w0,w2,w83,w3,w4],[4,11,2,5,9,117,12,8,17,7,20,69,72,0]),([w9,w6,w1,w3,w7],[10,38,27,1,2,4,13,176,15,18,78,0])]
noncomputable def s18_G5x27:=[([w28,w6,w2,w1,w3,w4],[2,1,5,10,7,3,12,16,45,34,6,17,11,25,4,15,124]),([w6,w1,w3,w4,w7,w22],[2,1,27,11,13,16,12,31,25,8,38,6,4,68,0]),([w46,w2,w10,w1,w3,w4],[1,9,10,5,3,11,2,12,68,4,22,38,0]),([w43,w0,w2,w1,w3,w7],[10,9,1,11,2,3,5,14,71,7,35,8,24,36,0]),([w28,w0,w2,w1,w243,w4],[2,4,11,1,5,10,3,7,12,8,17,15,69,80,73,99]),([w28,w12,w2,w1,w3,w4],[1,7,9,3,10,12,5,8,34,6,4,11,2,13,68,0]),([w184,w0,w2,w1,w3,w4],[12,2,1,9,3,10,24,11,15,7,71,68]),([w28,w0,w2,w1,w49,w4],[2,4,11,1,5,10,3,7,12,8,17,15,69,80,131,99]),([w0,w214,w2,w1,w3,w4],[4,13,2,19,9,5,1,3,8,10]),([w46,w0,w2,w1,w47,w4],[4,3,5,10,2,1,7,14,11,15]),([w28,w0,w2,w1,w47,w4],[2,4,11,1,5,10,3,7,12,8,17,15,69,80,120,99])]
noncomputable def s18_G5x28:=[([w9,w6,w68,w1,w3,w4],[8,1,2,7,13,5,3,16,12,34,6,4,29,9,0]),([w55,w0,w2,w3,w4,w22],[1,7,11,9,3,14,6,2,16,13,12,10,15,24,80,104,0])]
noncomputable def s18_G5x29:=[([w0,w211,w2,w1,w3,w4],[12,2,1,15,3,14,13,9,10,22,69,72,70]),([w46,w0,w2,w24,w3,w4],[4,2,3,1,14,5,10,7,11,15]),([w28,w29,w2,w1,w3,w4],[2,1,17,11,9,3,12,13,14,8,45,34,6,4,7,0]),([w28,w0,w2,w24,w3,w4],[1,4,11,2,5,9,3,14,12,8,7,20,69,93,0])]
noncomputable def s18_G5x30:=[([w6,w0,w122,w1,w3,w4],[2,10,1,5,7,4,12,16,11,8,21,6,69,174,68]),([w6,w2,w42,w1,w3,w4],[2,9,1,5,10,3,8,11,25,4,0]),([w6,w0,w42,w1,w3,w4],[2,1,10,5,7,3,4,11,14,8,29,16,68]),([w8,w0,w122,w1,w3,w4],[3,5,6,4,2,1,7,18,68,11,21,69,70]),([w8,w0,w42,w1,w3,w4],[4,9,3,1,7,5,8,11,16,2,48,20,6,70]),([w12,w2,w42,w1,w3,w4],[7,1,9,3,10,5,16,11,2,13,17,71]),([w185,w0,w2,w1,w3,w4],[12,2,1,6,9,10,13,14,7,25,4,21,68,71,69,73]),([w0,w2,w42,w1,w49,w4],[11,2,1,5,9,3,10,8,12,7,4,148,0]),([w46,w2,w1,w3,w4,w22],[2,1,16,14,11,9,3,12,7,20,6,4,22,38,5,0]),([w51,w0,w2,w1,w4],[12,1,2,6,14,3,13,127,152,39,104,97,0])]
noncomputable def s18_G5x31:=[([w9,w0,w2,w1,w3,w63],[7,4,2,3,5,1,10,14,12,37,13,15,70,71]),([w9,w6,w2,w1,w3,w63],[10,1,12,7,2,4,3,34,14,44,13,15,5,75]),([w0,w2,w5,w1,w4,w16],[8,12,3,2,13,18,1,68,7,69,0]),([w144,w6,w0,w1,w3,w4],[1,2,10,7,12,4,8,3,16,21,17,29,9,68,71,0]),([w80,w0,w2,w5,w4],[68,11,1,10,9,2,18,5,69,13,72,114,0]),([w135,w0,w2,w5,w4],[4,9,1,5,14,6,2,19,28,69,10,68,0])]
noncomputable def s18_G5x32:=[([w166,w0,w2,w1,w3,w4],[8,7,1,13,22,3,14,2,9,69,73,68]),([w0,w2,w5,w24,w4,w7],[12,3,19,2,1,10,14,13,18,30,4,7,68,69,0]),([w0,w2,w227,w24,w4,w7],[12,19,10,14,3,1,2,13,18,30,4,7,5,89,80,0]),([w9,w100,w2,w1,w3,w4],[8,1,7,2,3,4,9,13,14,12,49,6,71,69])]
noncomputable def s18_G5x33:=[([w17,w6,w0,w2,w5,w4],[1,9,2,5,12,4,68,22,11,8,16,69,76,0]),([w17,w0,w2,w10,w5,w4],[1,9,2,5,11,8,23,19,16,20,4,14,68,69,76,0]),([w17,w8,w0,w2,w5,w4],[1,9,2,5,11,4,19,15,8,17,20,68,69,76,0]),([w17,w12,w0,w2,w5,w4],[1,9,2,5,12,8,22,11,4,17,14,68,69,76,0]),([w21,w0,w2,w5,w4,w7],[3,1,2,12,13,14,10,18,89,30,4,68,0]),([w9,w0,w2,w5,w1,w7],[10,13,14,5,3,2,1,12,37,28,35,18,4,7,24,68,89,0]),([w60,w6,w0,w1,w4,w7],[2,12,3,10,7,4,1,68,40,21,11,8,16,9,0]),([w43,w0,w2,w5,w1,w4],[13,8,19,18,1,3,2,6,16,7,24,5,68,69]),([w87,w0,w42,w1,w3,w4],[2,1,9,16,3,4,13,11,8,29,10,6,5,70,0])]
noncomputable def s18_G5x34:=[([w9,w0,w2,w1,w3,w107],[4,7,1,5,8,9,3,6,12,69,14,71,0]),([w9,w0,w220,w1,w3,w4],[4,2,1,9,3,8,7,5,12,10,13,32,14,69,199]),([w206,w0,w2,w1,w3,w4],[14,1,6,5,15,2,7,68,12,25,69,73]),([w0,w2,w1,w3,w16,w7],[13,3,2,12,7,1,10,70,8,37,68,86,82,0]),([w0,w2,w231,w1,w3,w16],[8,12,3,28,18,1,2,36,7,57,68,86,82,69]),([w9,w0,w2,w83,w3,w4],[4,7,1,2,3,8,5,9,12,10,13,32,14,69,117]),([w73,w0,w2,w5,w4],[4,9,1,5,14,2,22,19,69,142,43,68,113,0])]
noncomputable def s18_G5x35:=[([w9,w12,w6,w1,w3,w4],[1,2,7,5,8,14,3,16,12,34,6,13,4,29,9,0]),([w9,w6,w10,w1,w3,w4],[27,1,2,8,13,4,5,12,16,6,33,29,15,21,31,136,0]),([w9,w6,w2,w1,w49,w4],[2,9,4,13,1,5,12,3,34,10,8,44,32,148,0]),([w6,w0,w5,w1,w4,w7],[2,3,10,12,14,4,1,68,11,18,8,16,7,0]),([w8,w0,w5,w1,w4,w7],[1,2,3,4,10,18,11,14,30,19,13,17,7,15,68,76,0]),([w9,w12,w2,w1,w49,w4],[2,9,8,3,1,14,13,11,7,34,10,4,5,139]),([w9,w0,w118,w1,w3,w4],[8,7,1,9,3,4,5,12,6,13,32,14,69,68,200,0]),([w127,w0,w2,w1,w3,w4],[8,7,1,9,3,4,5,10,12,6,69,72,73,0]),([w147,w0,w2,w1,w3,w4],[7,1,5,4,10,3,12,13,11,45,15,71,70,69,0]),([w0,w101,w2,w5,w4],[68,11,1,9,2,5,6,15,13,69,7,41,72,156,0])]
noncomputable def s18_G5x36:=[([w17,w0,w2,w1,w3,w22],[1,11,6,9,8,19,36,10,2,16,12,18,3,4,72,69,0]),([w95,w0,w1,w3,w4,w7],[11,2,1,14,9,12,3,13,68,40,4,69,71,194]),([w28,w0,w68,w1,w3,w4],[7,3,4,17,1,13,9,8,14,12,54,6,2,68,0]),([w9,w0,w2,w1,w3,w108],[8,9,3,5,4,37,13,1,18,12,69,26,32,36,71,0]),([w0,w2,w74,w1,w4],[115,4,49,6,8,2,13,1,14,3,5,37,157,160,0]),([w168,w0,w2,w1,w3,w4],[8,13,2,19,9,1,3,14,4,6])]
noncomputable def s18_D5:=(BN (BN (BN (BN (BN (BL s18_G5x0) (BN (BL s18_G5x1) (BL s18_G5x2))) (BN (BL s18_G5x3) (BN (BL s18_G5x4) (BL s18_G5x5)))) (BN (BN (BL s18_G5x6) (BL s18_G5x7)) (BL s18_G5x8))) (BN (BN (BN (BN (BL s18_G5x9) (BL s18_G5x10)) (BN (BL s18_G5x11) (BL s18_G5x12))) (BN (BL s18_G5x13) (BN (BL s18_G5x14) (BL s18_G5x15)))) (BN (BL s18_G5x16) (BN (BL s18_G5x17) (BL s18_G5x18))))) (BN (BN (BN (BN (BL s18_G5x19) (BL s18_G5x20)) (BN (BL s18_G5x21) (BL s18_G5x22))) (BN (BN (BL s18_G5x23) (BL s18_G5x24)) (BL s18_G5x25))) (BN (BN (BN (BL s18_G5x26) (BN (BL s18_G5x27) (BL s18_G5x28))) (BN (BN (BL s18_G5x29) (BL s18_G5x30)) (BL s18_G5x31))) (BN (BN (BL s18_G5x32) (BL s18_G5x33)) (BN (BL s18_G5x34) (BN (BL s18_G5x35) (BL s18_G5x36)))))))
set_option maxHeartbeats 0 in theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x1 : K true s18_T s18_t 4 s18_D4 s18_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x2 : K true s18_T s18_t 4 s18_D4 s18_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x3 : K true s18_T s18_t 4 s18_D4 s18_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x4 : K true s18_T s18_t 4 s18_D4 s18_G5x4 = true := rfl
theorem s18_C5x5 : K true s18_T s18_t 4 s18_D4 s18_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x6 : K true s18_T s18_t 4 s18_D4 s18_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x7 : K true s18_T s18_t 4 s18_D4 s18_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x8 : K true s18_T s18_t 4 s18_D4 s18_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x9 : K true s18_T s18_t 4 s18_D4 s18_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x10 : K true s18_T s18_t 4 s18_D4 s18_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x11 : K true s18_T s18_t 4 s18_D4 s18_G5x11 = true := rfl
theorem s18_C5x12 : K true s18_T s18_t 4 s18_D4 s18_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x13 : K true s18_T s18_t 4 s18_D4 s18_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x14 : K true s18_T s18_t 4 s18_D4 s18_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x15 : K true s18_T s18_t 4 s18_D4 s18_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x16 : K true s18_T s18_t 4 s18_D4 s18_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x17 : K true s18_T s18_t 4 s18_D4 s18_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x18 : K true s18_T s18_t 4 s18_D4 s18_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x19 : K true s18_T s18_t 4 s18_D4 s18_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x20 : K true s18_T s18_t 4 s18_D4 s18_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x21 : K true s18_T s18_t 4 s18_D4 s18_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x22 : K true s18_T s18_t 4 s18_D4 s18_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x23 : K true s18_T s18_t 4 s18_D4 s18_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x24 : K true s18_T s18_t 4 s18_D4 s18_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x25 : K true s18_T s18_t 4 s18_D4 s18_G5x25 = true := rfl
theorem s18_C5x26 : K true s18_T s18_t 4 s18_D4 s18_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x27 : K true s18_T s18_t 4 s18_D4 s18_G5x27 = true := rfl
theorem s18_C5x28 : K true s18_T s18_t 4 s18_D4 s18_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x29 : K true s18_T s18_t 4 s18_D4 s18_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x30 : K true s18_T s18_t 4 s18_D4 s18_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x31 : K true s18_T s18_t 4 s18_D4 s18_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x32 : K true s18_T s18_t 4 s18_D4 s18_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x33 : K true s18_T s18_t 4 s18_D4 s18_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x34 : K true s18_T s18_t 4 s18_D4 s18_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x35 : K true s18_T s18_t 4 s18_D4 s18_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x36 : K true s18_T s18_t 4 s18_D4 s18_G5x36 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I4 s18_C5x0) (LN (LL s18_B s18_W s18_I4 s18_C5x1) (LL s18_B s18_W s18_I4 s18_C5x2))) (LN (LL s18_B s18_W s18_I4 s18_C5x3) (LN (LL s18_B s18_W s18_I4 s18_C5x4) (LL s18_B s18_W s18_I4 s18_C5x5)))) (LN (LN (LL s18_B s18_W s18_I4 s18_C5x6) (LL s18_B s18_W s18_I4 s18_C5x7)) (LL s18_B s18_W s18_I4 s18_C5x8))) (LN (LN (LN (LN (LL s18_B s18_W s18_I4 s18_C5x9) (LL s18_B s18_W s18_I4 s18_C5x10)) (LN (LL s18_B s18_W s18_I4 s18_C5x11) (LL s18_B s18_W s18_I4 s18_C5x12))) (LN (LL s18_B s18_W s18_I4 s18_C5x13) (LN (LL s18_B s18_W s18_I4 s18_C5x14) (LL s18_B s18_W s18_I4 s18_C5x15)))) (LN (LL s18_B s18_W s18_I4 s18_C5x16) (LN (LL s18_B s18_W s18_I4 s18_C5x17) (LL s18_B s18_W s18_I4 s18_C5x18))))) (LN (LN (LN (LN (LL s18_B s18_W s18_I4 s18_C5x19) (LL s18_B s18_W s18_I4 s18_C5x20)) (LN (LL s18_B s18_W s18_I4 s18_C5x21) (LL s18_B s18_W s18_I4 s18_C5x22))) (LN (LN (LL s18_B s18_W s18_I4 s18_C5x23) (LL s18_B s18_W s18_I4 s18_C5x24)) (LL s18_B s18_W s18_I4 s18_C5x25))) (LN (LN (LN (LL s18_B s18_W s18_I4 s18_C5x26) (LN (LL s18_B s18_W s18_I4 s18_C5x27) (LL s18_B s18_W s18_I4 s18_C5x28))) (LN (LN (LL s18_B s18_W s18_I4 s18_C5x29) (LL s18_B s18_W s18_I4 s18_C5x30)) (LL s18_B s18_W s18_I4 s18_C5x31))) (LN (LN (LL s18_B s18_W s18_I4 s18_C5x32) (LL s18_B s18_W s18_I4 s18_C5x33)) (LN (LL s18_B s18_W s18_I4 s18_C5x34) (LN (LL s18_B s18_W s18_I4 s18_C5x35) (LL s18_B s18_W s18_I4 s18_C5x36)))))))
noncomputable def s18_G6x0:=[([w73,w0,w2,w1,w3,w4],[69,4,14,9,5,3,7,1,22,151,19,43,70,113,0]),([w46,w0,w2,w1,w3,w4,w7],[7,1,3,9,14,10,12,75,11,2,5,70,78,145,0]),([w28,w0,w2,w1,w3,w4,w7],[2,1,11,9,14,10,84,12,7,13,30,4,5,74,91,97,0])]
noncomputable def s18_G6x1:=[([w0,w101,w2,w1,w3,w4],[68,11,69,15,1,3,13,143,5,6,41,9,72,73,0])]
noncomputable def s18_G6x2:=[([w8,w6,w2,w1,w3,w4],[68,10,2,9,1,3,6,12,19,13,15,79,17,21,83,0]),([w8,w6,w0,w2,w1,w3,w4],[2,1,5,9,3,10,6,7,92,79,68,100,0]),([w12,w6,w0,w1,w3,w4],[68,7,10,1,2,3,12,5,4,8,38,6,92,16,14,9,79,0]),([w6,w2,w10,w1,w3,w4],[68,10,2,26,1,23,12,19,13,5,16,79,8,4,0]),([w6,w0,w10,w1,w3,w4],[2,26,10,1,5,79,8,4,18,16,3,68,11,23,122,0]),([w6,w0,w2,w10,w1,w3,w4],[2,26,10,1,5,3,23,11,8,4,70,79,96,0]),([w8,w0,w10,w1,w3,w4],[2,1,5,6,26,3,8,4,11,18,19,122,9,13,15,16,17,23,79,92,0]),([w8,w0,w2,w10,w1,w3,w4],[2,1,5,6,26,3,9,10,23,70,0]),([w12,w2,w10,w1,w3,w4],[68,1,7,12,26,23,5,6,11,46,8,13,38,2,79,17,0]),([w12,w0,w2,w10,w1,w3,w4],[7,1,5,3,10,26,2,23,79,70,74,92,0]),([w8,w12,w2,w1,w3,w4],[68,1,2,10,9,3,6,12,19,13,38,51,33,8,4,0]),([w8,w12,w0,w1,w3,w4],[2,1,5,3,6,7,8,4,33,51,9,46,15,68,122,92,0]),([w8,w12,w0,w2,w1,w3,w4],[2,1,3,5,9,6,7,10,8,11,4,70,77,0]),([w26,w0,w2,w1,w3,w4,w14],[4,3,1,2,6,8,15,13,9,28,7,71,47,20,12,10,5,72,69,0])]
noncomputable def s18_G6x3:=[([w0,w25,w2,w1,w3,w4,w14],[3,1,9,4,13,6,28,8,10,20,12,15,2,56,69,5,88,72,0]),([w76,w0,w2,w1,w3,w4,w14],[2,3,1,7,8,6,13,9,4,20,12,10,5,74,70,0]),([w0,w207,w2,w1,w3,w4],[69,6,4,19,2,26,8,5,3,1,130,22,23,10,70,0]),([w176,w0,w2,w10,w1,w3,w4],[1,6,23,2,24,9,11,8,68,26,16,7,25,4,10,69,87,0]),([w31,w26,w0,w2,w1,w3,w4],[1,3,2,11,9,14,24,6,68,4,10,7,42,69,0]),([w9,w0,w2,w232,w1,w3,w4],[4,2,13,5,202,8,105,15,85,12,32,14,7,101]),([w0,w100,w2,w1,w3,w4],[68,69,8,1,5,6,4,3,2,22,9,14,72,71,0]),([w32,w0,w2,w1,w3,w4,w7],[12,1,10,2,3,13,68,55,69,18,14,50,4,70,154]),([w0,w2,w102,w1,w3,w4],[69,10,5,12,3,13,2,1,9,15,7,137,0])]
noncomputable def s18_G6x4:=[([w0,w2,w1,w3,w4,w22],[7,1,11,8,6,3,9,120,13,18,19,74,69,16,2,12,4,72,5,78,77,0]),([w0,w2,w10,w1,w3,w4,w22],[2,1,26,6,3,11,8,23,16,13,10,5,74,87,96,79,0]),([w0,w2,w61,w1,w3,w4],[69,6,12,13,2,3,10,1,9,15,7,5,72,71,70,83,0]),([w36,w0,w2,w1,w3,w4],[11,2,1,6,9,3,10,4,77,19,196,7,15,8,17,13,70,69,72,74,0]),([w29,w0,w2,w1,w3,w4],[8,2,3,6,1,7,12,78,9,149,22,18,11,4,17,35,69,72,74,70,94,0]),([w0,w2,w24,w3,w4],[69,88,3,10,12,11,1,5,2,7,4,8,72,0]),([w17,w6,w0,w2,w1,w3,w4],[3,12,15,1,9,5,22,4,69,2,68,11,8,16,72,180,71,0]),([w17,w0,w2,w10,w1,w3,w4],[3,11,8,1,9,5,19,18,23,69,2,16,20,4,39,68,72,71,0]),([w17,w8,w0,w2,w1,w3,w4],[3,1,9,5,11,4,19,15,69,2,8,17,20,39,68,72,71,0]),([w17,w12,w0,w2,w1,w3,w4],[3,1,9,5,12,8,22,18,68,2,11,4,17,69,72,71,0])]
noncomputable def s18_G6x5:=[([w21,w0,w2,w1,w3,w4,w7],[1,14,10,3,7,12,13,18,89,2,45,30,4,68,72,123,0]),([w0,w68,w2,w1,w3,w4],[68,13,1,7,3,38,8,2,5,6,78,4,54,30,79,70,81,94,0]),([w0,w82,w2,w1,w3,w4,w14],[2,3,1,7,10,13,6,4,64,9,75,8,5,77,70,0]),([w31,w0,w81,w2,w1,w3,w4],[2,26,1,23,11,6,14,5,70,8,10,25,42,77]),([w31,w0,w2,w5,w1,w4],[68,11,1,5,14,3,2,6,76,164,10,18,7,69,72,0]),([w0,w2,w5,w1,w4,w14],[4,1,3,2,13,10,8,98,6,76,126,7,5,68,69,0]),([w31,w0,w2,w1,w3,w7],[68,11,1,2,5,6,166,10,14,12,71,7,3,70,0]),([w87,w0,w2,w1,w3,w4],[68,12,7,1,3,14,5,2,6,21,38,135,75,8,10,69,70]),([w80,w0,w2,w1,w3,w4],[68,11,1,7,10,3,69,18,5,13,72,71,79,119,0]),([w135,w0,w2,w1,w3,w4],[69,6,4,14,9,3,5,7,1,19,28,10,70,71,79,83,0]),([w98,w0,w2,w1,w3,w4],[4,2,1,5,3,9,6,14,11,19,77,68,135,7,15,69,79,0])]
noncomputable def s18_G6x6:=[([w6,w0,w2,w5,w1,w4],[68,10,1,12,2,3,4,5,109,11,8,16,15,7,83,69,72,76,0]),([w0,w2,w10,w5,w1,w4],[5,6,1,2,8,11,23,19,87,10,96,13,14,68,16,3,4,7,76,83,69,0]),([w8,w0,w2,w5,w1,w4],[5,6,1,3,2,4,11,90,100,10,13,68,8,17,7,76,96,69,0]),([w12,w0,w2,w5,w1,w4],[68,1,12,5,8,3,2,6,18,110,11,4,17,7,76,96,69,72,0]),([w165,w0,w2,w1,w3,w4,w14],[4,3,1,2,26,8,15,6,7,13,20,12,10,5,130,69,98,0]),([w0,w82,w2,w1,w3,w4],[68,13,10,7,1,3,2,38,4,5,6,75,83,8,21,81,70,0]),([w36,w0,w2,w1,w3,w4,w14],[2,1,3,9,13,6,10,7,4,75,8,20,11,0]),([w9,w0,w2,w42,w1,w3,w4],[7,1,9,3,8,13,5,2,11,10,32,4,71,70,138,108,0]),([w55,w0,w2,w3,w4,w7],[155,11,1,12,143,9,3,18,10,7,2,68,13,93,153,0]),([w0,w81,w2,w1,w3,w4],[8,7,1,5,6,11,26,23,2,19,18,74,167,68,16,3,4,10,69,83,0]),([w31,w98,w0,w2,w1,w3,w4],[2,1,3,9,11,6,14,5,68,4,77,74,0])]
noncomputable def s18_G6x7:=[([w31,w6,w0,w1,w3,w4],[68,2,1,12,46,3,5,4,6,7,75,14,38,16,21,10,11,70,77,0]),([w0,w25,w2,w10,w1,w3,w4],[6,1,19,23,9,11,5,10,8,18,90,2,56,70,69,0]),([w31,w8,w0,w1,w3,w4],[2,1,3,9,11,6,5,4,14,19,68,15,21,46,7,77,8,17,10,74,172,0]),([w0,w2,w1,w3,w16],[94,13,2,8,6,7,18,68,12,1,71,3,69,70,78,0]),([w12,w0,w2,w1,w3,w16],[68,1,7,10,2,12,8,94,5,13,17,3,14,78,70,0]),([w28,w9,w0,w2,w1,w3,w4],[2,1,4,9,3,14,7,8,11,10,13,5,32,75,105,95,101,84,0]),([w9,w32,w0,w2,w1,w3,w4],[1,8,2,3,13,24,7,4,5,69,12,6,15,9,32,50,14,68,154,0])]
noncomputable def s18_G6x8:=[([w26,w6,w0,w2,w1,w3,w4],[3,6,15,1,2,9,24,10,4,12,7,8,90,68,69,125,0]),([w26,w0,w2,w10,w1,w3,w4],[3,6,8,24,2,23,9,11,68,7,1,47,4,10,69,72,0]),([w8,w0,w2,w119,w1,w3,w4],[3,5,1,10,9,4,11,90,6,8,17,2,68,69,0]),([w9,w0,w2,w1,w3,w14],[4,7,1,2,8,3,6,13,5,10,195,9,71,28,15,24,85,0]),([w21,w0,w2,w5,w4],[69,6,18,4,3,1,12,13,2,5,10,112,72,0]),([w60,w6,w0,w2,w1,w4],[68,10,2,1,9,12,3,4,5,6,103,7,11,8,16,100,128,0]),([w6,w2,w1,w3,w4,w14],[7,1,6,4,2,10,3,13,12,9,175,28,15,75,8,11,16,5,68,106,77,0]),([w6,w0,w2,w1,w3,w4,w14],[7,1,3,9,10,6,2,4,13,8,43,12,5,106,126,77,70,0]),([w0,w2,w10,w1,w3,w4,w14],[2,3,26,1,8,6,13,7,23,74,4,10,5,106,70,0]),([w8,w0,w2,w1,w3,w4,w14],[2,1,3,9,6,10,7,4,13,8,33,20,11,5,75,0]),([w12,w2,w1,w3,w4,w14],[2,3,1,13,8,6,12,7,9,18,78,106,28,4,10,17,5,68,75,0]),([w12,w0,w2,w1,w3,w4,w14],[2,3,1,7,6,8,9,74,4,33,43,12,10,5,70,0])]
noncomputable def s18_G6x9:=[([w31,w0,w2,w10,w1,w3,w4],[2,26,1,23,11,6,5,14,70,8,10,25,48,77]),([w31,w8,w0,w2,w1,w3,w4],[2,1,3,9,11,6,5,68,4,10,42,74,0]),([w12,w0,w117,w2,w1,w3],[68,1,7,10,12,3,8,2,5,190,78,11,4,17,74,70,94,0]),([w0,w2,w1,w3,w4,w14,w22],[2,3,1,8,7,6,13,9,20,11,10,4,78,98,126,106,0]),([w0,w2,w222,w1,w3,w4],[69,6,4,14,19,2,26,5,3,1,28,10,23,70,71,79,83,0]),([w8,w0,w25,w2,w1,w3,w4],[3,5,1,10,9,19,11,6,4,87,15,2,63,70,69,0]),([w76,w0,w2,w1,w3,w4],[68,1,13,7,3,9,38,8,5,6,46,2,11,4,94,74,69,0]),([w95,w0,w2,w1,w3,w4],[68,11,10,69,1,15,3,5,13,2,9,83,72,71,0])]
noncomputable def s18_G6x10:=[([w8,w26,w0,w2,w1,w3,w4],[3,5,1,2,9,6,4,15,24,11,68,8,7,33,47,10]),([w12,w26,w0,w2,w1,w3,w4],[1,6,3,2,8,24,9,68,11,4,7,33,12,10,72,69,118,0]),([w9,w21,w0,w2,w1,w3,w4],[4,1,18,3,7,5,8,13,69,72,12,6,28,2,58,32,26,123,71,0]),([w17,w0,w2,w1,w3,w7],[89,22,1,11,10,9,3,36,91,14,71,41,70,171,0]),([w0,w2,w1,w3,w4,w40],[4,11,7,1,3,9,14,6,13,183,77,19,15,2,5,69,72,70,74,0]),([w8,w0,w2,w1,w3,w4,w40],[2,1,3,9,11,4,13,6,14,77,17,7,5,0]),([w0,w2,w24,w1,w3,w4,w7],[12,1,19,10,14,18,3,89,13,30,4,2,93,91,97,68,0])]
noncomputable def s18_G6x11:=[([w32,w0,w2,w10,w1,w3,w4],[1,5,6,11,23,2,68,8,18,69,25,4,50,10,7,70]),([w29,w0,w2,w1,w3,w4,w7],[2,3,1,14,10,7,12,9,75,11,30,8,6,149,0]),([w0,w2,w24,w3,w4,w7],[12,1,19,7,10,14,3,9,88,93,91,2,13,5,89,69,0]),([w164,w0,w2,w1,w3,w4,w7],[12,1,9,13,2,3,22,68,30,14,10,4,93,69,137,97,91,170]),([w9,w0,w2,w5,w1,w4],[4,1,2,13,5,3,8,105,76,101,6,14,7,68,69,0])]
noncomputable def s18_G6x12:=[([w6,w0,w1,w3,w4,w7],[7,1,10,12,2,4,14,3,178,75,15,18,68,11,8,16,9,77,78,0]),([w6,w0,w2,w1,w3,w4,w7],[2,3,10,12,9,1,68,11,14,4,84,97,78,109,103,0]),([w0,w2,w10,w1,w3,w4,w7],[2,1,26,11,23,10,14,74,25,13,70,77,87,96,79,0]),([w8,w0,w1,w3,w4,w7],[2,1,14,11,10,4,9,3,19,77,15,186,18,7,12,13,17,6,75,0]),([w8,w0,w2,w1,w3,w4,w7],[2,1,3,9,11,10,77,14,33,7,13,70,74,90,100,83,0]),([w12,w0,w2,w1,w3,w4,w7],[7,1,3,9,12,10,14,11,75,33,68,8,2,110,92,0]),([w0,w2,w1,w47,w4,w7],[155,12,13,7,1,3,14,168,9,2,10,5,84,69,0]),([w178,w8,w0,w2,w1,w3,w4],[1,5,3,6,2,4,7,68,9,8,11,17,10,90,69,0]),([w28,w8,w0,w2,w1,w3,w4],[2,1,3,9,5,10,11,6,14,4,17,7,77,90,83,100,0]),([w9,w0,w68,w2,w1,w3,w4],[7,1,3,9,8,13,5,2,12,74,6,32,4,70,198,108,0]),([w9,w0,w2,w1,w3,w7],[7,1,14,5,10,13,2,3,159,9,24,71,28,18,70,30,35,89,94,0])]
noncomputable def s18_G6x13:=[([w0,w2,w1,w3,w4,w16],[12,8,7,1,13,18,2,3,9,78,94,68,69,74,0]),([w12,w0,w2,w1,w3,w4,w16],[7,1,3,9,8,12,14,2,78,13,17,70,110,92,0]),([w9,w6,w0,w2,w1,w3,w4],[7,1,4,2,5,3,9,70,12,6,13,8,35,71,95,84,109,101,0]),([w21,w0,w2,w10,w1,w3,w4],[1,5,6,8,18,3,7,11,23,68,2,60,4,69,72,0]),([w9,w0,w2,w10,w1,w3,w4],[7,1,14,5,2,3,26,8,13,23,11,78,6,32,4,79,96,0]),([w9,w8,w0,w2,w1,w3,w4],[7,1,9,3,4,5,2,13,75,11,6,8,33,32,84,83,100,0]),([w9,w12,w0,w2,w1,w3,w4],[7,1,3,9,8,14,2,5,74,12,6,4,33,35,92,110,0]),([w17,w0,w2,w1,w3,w14],[85,15,3,8,1,9,6,98,20,71,43,10,68,0]),([w0,w2,w154,w1,w3,w4,w14],[4,3,18,1,7,13,6,28,85,20,12,2,5,98,0]),([w31,w21,w0,w2,w1,w3,w4],[1,3,7,11,18,6,5,14,68,4,10,2,42,69,72,0]),([w43,w0,w2,w1,w3,w4],[13,14,9,3,2,1,19,5,74,182,7,18,6,16,24,69,72,70,84,0]),([w0,w25,w2,w5,w4],[69,19,6,4,9,1,14,10,5,2,12,13,68,144,72,0])]
noncomputable def s18_G6x14:=[([w26,w0,w2,w1,w3,w4,w7],[3,14,10,1,2,12,13,9,69,7,47,30,4,68,71,72,125,0]),([w28,w0,w2,w1,w3,w4],[2,1,4,11,10,3,5,9,14,19,84,7,15,69,12,8,72,6,77,75,74,0]),([w94,w0,w2,w1,w3,w4],[68,69,10,15,1,14,3,5,22,2,7,73,71,0]),([w46,w0,w2,w1,w3,w4],[4,7,1,5,3,10,9,14,12,145,75,22,15,11,2,69,72,84,70,0]),([w0,w2,w1,w3,w4,w7,w22],[2,1,11,9,3,14,13,7,12,30,10,8,6,77,120,91,97,0])]
noncomputable def s18_G6x15:=[([w32,w0,w2,w1,w3,w4,w14],[1,3,2,4,13,6,7,10,8,15,9,20,12,50,55,5,69,68,0]),([w0,w2,w1,w3,w4,w63],[12,4,7,1,3,9,13,14,10,133,68,75,15,2,69,84,0]),([w6,w0,w2,w1,w3,w4,w63],[2,1,3,9,12,4,10,7,70,13,14,16,75,133,0]),([w0,w2,w122,w1,w3,w4],[69,6,12,13,2,26,3,5,18,1,10,23,191,72,79,70,0]),([w0,w2,w42,w1,w3,w4],[11,7,1,10,3,5,9,8,74,19,138,102,16,2,4,70,69,84,0]),([w9,w0,w25,w2,w1,w3,w4],[3,8,9,1,13,5,4,28,69,12,6,32,15,2,56,14,24,72,147,71,0]),([w8,w32,w0,w2,w1,w3,w4],[3,5,1,6,2,11,68,4,69,8,15,62,10,7,70]),([w87,w9,w0,w2,w1,w3,w4],[7,1,2,4,3,14,9,8,12,6,13,5,32,77,95,101,70,131,0]),([w0,w25,w2,w1,w3,w4,w7],[19,1,12,10,9,3,14,88,13,18,2,66,70,134,80,147,0])]
noncomputable def s18_G6x16:=[([w0,w2,w1,w3,w4,w126],[69,12,13,4,2,26,14,3,1,24,118,70,129,72,0]),([w17,w0,w2,w5,w4],[69,76,22,9,15,14,1,5,2,11,20,72,0]),([w0,w2,w121,w10,w1,w3,w4],[6,1,5,8,11,19,18,23,26,16,4,2,68,87,69,0]),([w21,w0,w2,w1,w3,w4,w14],[4,1,18,3,7,6,13,85,28,2,132,58,20,5,0]),([w0,w2,w1,w3,w4,w253],[68,11,1,69,8,3,13,14,2,9,24,6,4,0])]
noncomputable def s18_G6x17:=[([w0,w2,w1,w3,w4,w108],[69,22,18,4,3,13,9,1,10,88,55,70,162,0]),([w6,w21,w0,w2,w1,w3,w4],[10,1,5,3,7,4,68,69,11,8,2,12,15,72,123,0]),([w9,w6,w2,w1,w3,w4],[7,1,13,4,12,5,2,75,95,9,28,15,16,6,8,3,24,68,108,0]),([w8,w21,w0,w2,w1,w3,w4],[3,5,1,6,4,7,11,68,8,2,33,60,15,10,69,72,0]),([w12,w21,w0,w2,w1,w3,w4],[1,5,3,7,18,6,8,12,87,4,2,33,68,69,111,0]),([w9,w12,w2,w1,w3,w4],[7,1,14,5,2,3,12,13,8,9,108,78,28,18,11,6,4,24,68,74,75,0]),([w9,w26,w0,w2,w1,w3,w4],[4,3,1,2,9,8,24,15,5,13,6,28,7,47,32,14,113,69,125]),([w9,w0,w2,w1,w49,w4],[115,21,7,8,139,2,3,13,5,10,9,1,14,95,0]),([w0,w2,w5,w1,w4,w7],[12,19,1,2,10,14,3,91,76,97,13,68,7,69,0]),([w43,w0,w2,w10,w1,w3,w4],[9,3,1,7,13,14,11,8,26,23,2,6,16,5,74,0]),([w109,w9,w0,w2,w1,w3,w4],[4,1,7,9,3,8,5,2,12,85,13,32,14,151,95,101,105,201,0]),([w0,w2,w1,w3,w4,w107],[69,12,13,4,9,14,3,7,1,6,10,111,70,72,0])]
noncomputable def s18_D6:=(BN (BN (BN (BN (BN (BL s18_G6x0) (BN (BL s18_G6x1) (BL s18_G6x2))) (BN (BL s18_G6x3) (BL s18_G6x4))) (BL s18_G6x5)) (BN (BN (BN (BL s18_G6x6) (BL s18_G6x7)) (BL s18_G6x8)) (BN (BL s18_G6x9) (BL s18_G6x10)))) (BN (BN (BN (BL s18_G6x11) (BL s18_G6x12)) (BL s18_G6x13)) (BN (BN (BL s18_G6x14) (BL s18_G6x15)) (BN (BL s18_G6x16) (BL s18_G6x17)))))
set_option maxHeartbeats 0 in theorem s18_C6x0 : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
theorem s18_C6x1 : K true s18_T s18_t 5 s18_D5 s18_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x2 : K true s18_T s18_t 5 s18_D5 s18_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x3 : K true s18_T s18_t 5 s18_D5 s18_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x4 : K true s18_T s18_t 5 s18_D5 s18_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x5 : K true s18_T s18_t 5 s18_D5 s18_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x6 : K true s18_T s18_t 5 s18_D5 s18_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x7 : K true s18_T s18_t 5 s18_D5 s18_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x8 : K true s18_T s18_t 5 s18_D5 s18_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x9 : K true s18_T s18_t 5 s18_D5 s18_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x10 : K true s18_T s18_t 5 s18_D5 s18_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x11 : K true s18_T s18_t 5 s18_D5 s18_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x12 : K true s18_T s18_t 5 s18_D5 s18_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x13 : K true s18_T s18_t 5 s18_D5 s18_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x14 : K true s18_T s18_t 5 s18_D5 s18_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x15 : K true s18_T s18_t 5 s18_D5 s18_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x16 : K true s18_T s18_t 5 s18_D5 s18_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x17 : K true s18_T s18_t 5 s18_D5 s18_G6x17 = true := rfl
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I5 s18_C6x0) (LN (LL s18_B s18_W s18_I5 s18_C6x1) (LL s18_B s18_W s18_I5 s18_C6x2))) (LN (LL s18_B s18_W s18_I5 s18_C6x3) (LL s18_B s18_W s18_I5 s18_C6x4))) (LL s18_B s18_W s18_I5 s18_C6x5)) (LN (LN (LN (LL s18_B s18_W s18_I5 s18_C6x6) (LL s18_B s18_W s18_I5 s18_C6x7)) (LL s18_B s18_W s18_I5 s18_C6x8)) (LN (LL s18_B s18_W s18_I5 s18_C6x9) (LL s18_B s18_W s18_I5 s18_C6x10)))) (LN (LN (LN (LL s18_B s18_W s18_I5 s18_C6x11) (LL s18_B s18_W s18_I5 s18_C6x12)) (LL s18_B s18_W s18_I5 s18_C6x13)) (LN (LN (LL s18_B s18_W s18_I5 s18_C6x14) (LL s18_B s18_W s18_I5 s18_C6x15)) (LN (LL s18_B s18_W s18_I5 s18_C6x16) (LL s18_B s18_W s18_I5 s18_C6x17)))))
noncomputable def s18_G7x0:=[([w0,w2,w5,w1,w4],[12,4,5,6,72,3,1,14,81,13,2,10,76,73,0]),([w17,w0,w2,w1,w3,w4],[69,22,15,3,1,71,14,9,5,11,72,20,0]),([w31,w0,w2,w1,w3,w4],[12,165,2,9,71,11,14,68,1,5,7,3,6,18,10,69,72,0]),([w26,w0,w2,w1,w3,w4],[69,15,24,3,1,10,14,2,12,13,9,118,72,7,0]),([w6,w0,w2,w1,w3,w4],[7,10,103,5,2,4,68,12,9,1,75,3,15,11,8,16,69,72,83,121,81,0]),([w0,w2,w10,w1,w3,w4],[7,1,5,10,116,9,11,8,87,26,23,74,13,14,16,12,2,3,4,69,121,83,0]),([w8,w0,w2,w1,w3,w4],[2,83,5,9,6,4,11,1,3,90,77,7,10,13,12,8,17,69,103,116,0]),([w12,w0,w2,w1,w3,w4],[2,121,5,10,12,8,68,7,1,18,9,3,78,11,4,17,69,72,116,103,71,0]),([w0,w25,w2,w1,w3,w4],[69,19,6,3,4,1,14,9,10,5,12,72,13,88,70,2,0]),([w0,w2,w1,w3,w4,w14],[4,197,2,71,13,8,7,3,9,98,1,10,6,5,69,0])]
noncomputable def s18_G7x1:=[([w0,w2,w1,w3,w4,w7],[12,169,2,13,71,14,3,9,91,7,1,10,6,69,72,81,0]),([w21,w0,w2,w1,w3,w4],[69,6,18,3,4,1,12,13,7,72,5,10,111,2,0]),([w9,w0,w2,w1,w3,w4],[4,188,2,71,13,9,8,3,105,7,5,1,6,14,69,81,0]),([w32,w0,w2,w1,w3,w4],[69,6,22,3,1,13,4,14,2,72,5,10,163,9,68,7,0])]
noncomputable def s18_D7:=(BN (BL s18_G7x0) (BL s18_G7x1))
set_option maxHeartbeats 0 in theorem s18_C7x0 : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C7x1 : K true s18_T s18_t 6 s18_D6 s18_G7x1 = true := rfl
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LN (LL s18_B s18_W s18_I6 s18_C7x0) (LL s18_B s18_W s18_I6 s18_C7x1))
noncomputable def s18_G8x0:=[([w0,w2,w1,w3,w4],[12,73,4,2,5,10,13,9,1,14,72,7,3,71,0])]
noncomputable def s18_D8:=(BL s18_G8x0)
theorem s18_C8x0 : K true s18_T s18_t 7 s18_D7 s18_G8x0 = true := rfl
theorem s18_I8 : LevelNT true s18_T 8 s18_D8 := (LL s18_B s18_W s18_I7 s18_C8x0)
theorem s18_L : LowN true s18_R s18_T 9 := lowSearchT s18_B s18_I8 48 (rfl)
def s19_T : Nat := 0xaf80af80af80af80af80af80af80af8
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s19_B s2_B s2_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0:=[([w0,w2,w1,w3],[1])]
noncomputable def s19_D4:=(BL s19_G4x0)
theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchT s19_B s19_I4 5 (rfl)
def s20_T : Nat := 0x9ab89ab89ab89ab89ab89ab89ab89ab8
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[2,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s20_B s4_B s4_L rfl,mkSlice (w:=0) s20_B s9_B s9_L rfl,mkSlice (w:=8) s20_B s12_B s12_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s20_t : Tabs := (3,7,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RL (9,8)) (RL (3,1))) (RN (RL (4,0)) (RL (5,13)))) (RN (RN (RL (4,6)) (RL (9,1))) (RL (7,6)))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0:=[([w0,w2,w1,w3],[1,4,2,10,3,5,8,9,6,7])]
noncomputable def s20_D5:=(BL s20_G5x0)
theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 5 (rfl)
def s21_T : Nat := 0xafc0afc0afc0afc0afc0afc0afc0afc
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s21_B s2_B s2_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D3 : BTree StP := BL []
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := levelEmpty
noncomputable def s21_G4x0:=[([w0,w2,w1,w3],[1])]
noncomputable def s21_D4:=(BL s21_G4x0)
theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchT s21_B s21_I4 5 (rfl)
def s22_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  intro s hs; cases hs
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s22_t : Tabs := (0,8,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D0 : BTree StP := BL []
theorem s22_I0 : LevelNT true s22_T 0 s22_D0 := levelEmpty
noncomputable def s22_G1x0:=[([w61,w1],[1,2]),([w2,w121],[1,6])]
noncomputable def s22_D1:=(BL s22_G1x0)
theorem s22_C1x0 : K true s22_T s22_t 0 s22_D0 s22_G1x0 = true := rfl
theorem s22_I1 : LevelNT true s22_T 1 s22_D1 := (LL s22_B s22_W s22_I0 s22_C1x0)
noncomputable def s22_G2x0:=[([w21,w2,w1],[1,4,3]),([w26,w2,w1],[1,4,2,7,0]),([w2,w10,w1],[3,5,1,6,2,0]),([w8,w2,w1],[7,3,1])]
noncomputable def s22_D2:=(BL s22_G2x0)
set_option maxHeartbeats 0 in theorem s22_C2x0 : K true s22_T s22_t 1 s22_D1 s22_G2x0 = true := rfl
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := (LL s22_B s22_W s22_I1 s22_C2x0)
noncomputable def s22_G3x0:=[([w0,w2,w1],[2,5,4,8,3,0])]
noncomputable def s22_D3:=(BL s22_G3x0)
theorem s22_C3x0 : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_C3x0)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearchT s22_B s22_I3 63 (rfl)
def s23_T : Nat := 0x7faa6c007faa6c007faa6c007faa6c
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[4,1,0,2]),(0x33333333333333333333333333333333,5,[0,2,4,3]),(0xffff0000ffff0000ffff0000ffff,6,[0,3,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,4,3]),(0xff000000ff000000ff000000ff,4,[1,0,2]),(0x3030303030303030303030303030303,4,[0,4,3]),(0xf000f000f000f000f000f000f000f0,4,[4,0,1])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s23_B s5_B s5_L rfl,mkSlice (w:=4) s23_B s14_B s14_L rfl,mkSlice (w:=0) s23_B s10_B s10_L rfl,mkSlice (w:=0) s23_B s19_B s19_L rfl,mkSlice (w:=0) s23_B s20_B s20_L rfl,mkSlice (w:=0) s23_B s21_B s21_L rfl,mkSlice (w:=0) s23_B s9_B s9_L rfl,mkSlice (w:=0) s23_B s22_B s22_L rfl,mkSlice (w:=4) s23_B s2_B s2_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(1,2,3)]))) (RN (RL (1,[(2,1,2),(1,3,4)])) (RL (0,[(0,0,2),(3,4,1)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (0,[(3,0,2)]))) (RL (1,[(2,1,3)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,3),(2,1,2)]))) (RL (0,[(1,0,2),(1,3,4)]))) (RN (RN (RL (1,[(1,1,3),(2,4,2)])) (RL (0,[(1,0,2),(1,0,3)]))) (RL (0,[(2,0,2),(2,1,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,2)]))) (RL (1,[(1,1,2),(2,4,3)]))) (RN (RN (RL (2,[])) (RL (0,[(2,0,2),(2,3,4)]))) (RL (1,[(1,1,3),(2,2,3)])))) (RN (RN (RN (RL (0,[(1,0,2)])) (RL (0,[(1,0,3)]))) (RL (0,[(1,0,2),(2,0,2)]))) (RN (RN (RL (1,[(2,1,2)])) (RL (1,[(1,1,2),(2,1,2)]))) (RL (0,[(2,0,3),(1,4,2)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(2,1,2)]))) (RL (0,[]))) (RN (RN (RL (0,[(2,0,2)])) (RL (0,[(1,0,3),(2,0,2)]))) (RL (0,[(1,0,3),(2,2,3)])))) (RN (RN (RN (RL (8,[])) (RL (1,[(1,1,3)]))) (RL (0,[(1,0,2),(3,3,4)]))) (RN (RN (RL (5,[])) (RL (0,[(1,0,2),(1,0,3),(2,5,2)]))) (RL (0,[(2,0,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,2,3)]))) (RL (1,[(1,1,2),(1,4,3)]))) (RN (RN (RL (0,[(2,2,3),(1,4,0)])) (RL (0,[(1,0,2),(2,0,3)]))) (RL (0,[(1,0,3),(2,4,2)])))) (RN (RN (RN (RL (0,[(2,0,2),(1,4,3)])) (RL (0,[(3,0,2),(3,4,1)]))) (RL (0,[(1,0,2),(2,1,2)]))) (RN (RN (RL (1,[(2,1,2),(1,3,4),(3,2,5)])) (RL (0,[(1,0,2),(2,0,2),(1,5,3)]))) (RL (0,[(2,2,3)])))))))
def s23_t : Tabs := (49,33,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RN (RN (RL (9,8)) (RL (15,31))) (RL (9,25))) (RN (RL (16,0)) (RL (15,29)))) (RN (RN (RL (20,28)) (RL (5,29))) (RN (RL (2,10)) (RL (6,8))))) (RN (RN (RN (RL (5,4)) (RL (16,4))) (RN (RL (19,23)) (RL (13,7)))) (RN (RN (RL (22,23)) (RL (20,4))) (RN (RL (18,24)) (RL (16,24)))))) (RN (RN (RN (RN (RL (5,1)) (RL (18,26))) (RN (RL (9,1)) (RL (6,4)))) (RN (RN (RL (3,7)) (RL (21,7))) (RN (RL (2,8)) (RL (11,10))))) (RN (RN (RN (RL (11,27)) (RL (6,14))) (RN (RL (21,23)) (RL (11,1)))) (RN (RN (RL (6,7)) (RL (22,24))) (RN (RL (2,0)) (RL (3,1))))))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0:=[([w44,w0,w1,w20,w52],[3,6,8,2,34,1]),([w53,w44,w0,w1,w20],[3,2,8,6,34,1])]
noncomputable def s23_D4:=(BL s23_G4x0)
theorem s23_C4x0 : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_C4x0)
noncomputable def s23_G5x0:=[([w44,w0,w2,w1,w4,w50],[3,2,7,11,5,12,34,1,21]),([w44,w0,w1,w20,w4,w50],[3,2,7,11,34,15,1,12,0]),([w44,w0,w1,w20,w4,w7],[3,6,7,12,2,34,11,1,17,35]),([w53,w34,w0,w1,w20,w4],[3,6,8,2,9,15,34,4,1,7,19,5]),([w0,w1,w3,w20,w52],[3,2,4,1,15,6,34,81,35,8,24,0]),([w53,w0,w1,w3,w20,w50],[3,1,2,6,14,34,4,29,5,0]),([w53,w0,w1,w3,w20,w7],[3,6,1,2,13,34,8,24,5,35,0]),([w53,w0,w2,w1,w3,w7],[3,6,13,8,2,5,34,1,21]),([w53,w0,w2,w1,w3,w50],[3,2,1,6,13,5,8,34,21])]
noncomputable def s23_G5x1:=[([w44,w0,w2,w1,w20,w4],[3,6,7,4,2,34,1,17,11,21,35]),([w44,w0,w2,w1,w3,w52],[3,6,8,2,10,34,1,5,4,49,0]),([w34,w0,w1,w20,w4,w50],[3,2,7,11,34,15,1,5,9]),([w88,w44,w0,w2,w1,w7],[1,8,2,6,4,10,34,13,33]),([w34,w44,w0,w1,w3,w52],[3,2,8,6,1,10,34,5,4,49,0]),([w0,w2,w1,w3,w52,w50],[3,2,8,6,5,18,4,1,34,10]),([w44,w0,w1,w20,w4],[3,14,2,4,10,7,12,11,27,1,34,79,25,36,0]),([w34,w0,w1,w3,w52,w50],[3,2,8,6,1,5,34,15,31,4,10])]
noncomputable def s23_D5:=(BN (BL s23_G5x0) (BL s23_G5x1))
set_option maxHeartbeats 0 in theorem s23_C5x0 : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s23_C5x1 : K true s23_T s23_t 4 s23_D4 s23_G5x1 = true := rfl
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LN (LL s23_B s23_W s23_I4 s23_C5x0) (LL s23_B s23_W s23_I4 s23_C5x1))
noncomputable def s23_G6x0:=[([w53,w0,w1,w3,w20,w4],[3,2,1,34,6,14,9,12,55,52,15,4,5,0]),([w31,w0,w1,w3,w20,w4],[35,8,34,12,9,17,6,77,2,3,13,4,24,19]),([w0,w2,w1,w3,w245,w4],[34,35,8,4,9,6,64,2,20,3,19]),([w54,w0,w3,w20,w4],[34,1,57,23,4,42,3,35,36]),([w53,w0,w2,w1,w3,w20,w4],[3,6,1,9,2,20,18,7,34,4,19,5,0]),([w183,w0,w2,w3,w4],[82,9,47,26,5,36,44,3,2,10,11,12,7,14]),([w34,w0,w1,w20,w4],[35,8,5,56,2,11,9,4,27,15,34,3,7,0]),([w44,w0,w2,w1,w3,w4,w7],[3,6,7,10,2,4,12,34,1,5,11,17,36,46,0]),([w0,w151,w1,w3,w4],[34,45,39,14,16,9,5,1,4,3,2,6]),([w0,w2,w151,w1,w3,w4],[34,1,2,9,6,13,3,5,4,45,39,8]),([w0,w218,w1,w3,w4],[35,34,7,5,10,16,25,39,9,14,22,51]),([w0,w2,w230,w3,w4],[35,34,7,5,12,10,16,39,4,9,14])]
noncomputable def s23_G6x1:=[([w0,w2,w1,w3,w4,w7,w50],[3,2,7,11,13,5,1,34,12,10,17,0]),([w54,w0,w2,w3,w20,w4],[35,8,4,9,34,2,3,6,57,20,19,1]),([w53,w0,w2,w1,w3,w4],[34,1,2,13,6,5,3,12,9,55,52,8,4,0]),([w0,w215,w2,w3,w4],[35,34,4,16,9,6,73,3,1,19,14,38]),([w34,w0,w1,w3,w247],[35,34,5,32,10,6,16,9,14,22,3,76,19,36]),([w0,w2,w1,w3,w52],[35,8,5,4,41,22,6,1,10,34,15,50,36,0]),([w88,w0,w2,w1,w3,w7],[34,1,8,2,6,4,18,60,59,5,36,21,37,0]),([w34,w0,w1,w3,w20,w4],[8,6,9,35,4,34,56,3,80,1,36,0]),([w34,w54,w0,w3,w4],[35,34,12,16,9,4,3,1,62,14,5,19]),([w34,w0,w1,w3,w52],[35,8,5,41,6,10,1,34,4,50,15,36,0])]
noncomputable def s23_G6x2:=[([w0,w2,w1,w3,w4,w50],[34,1,2,7,6,5,4,54,53,3,17,13,10,9,0]),([w0,w2,w1,w3,w4,w52],[34,35,7,5,11,10,1,2,41,12,15]),([w54,w0,w2,w3,w4,w7],[35,8,13,34,11,1,2,70,18,10,5,7]),([w44,w0,w2,w1,w3,w4],[34,1,7,2,4,6,10,12,46,61,5,17,21,36,0]),([w34,w0,w1,w3,w4,w52],[8,6,35,5,10,34,41,2,1,15,7,11]),([w34,w0,w1,w3,w4,w7],[35,8,5,10,34,11,75,2,1,12,13,7]),([w0,w1,w3,w20,w4,w50],[1,2,3,11,34,54,53,14,15,7,5,12,9,0]),([w0,w1,w3,w20,w4,w7],[34,1,11,7,2,20,12,78,15,35,3,25,42,0]),([w0,w2,w1,w3,w20,w4,w7],[8,6,1,4,2,20,34,3,18,36,7,11,0]),([w0,w2,w1,w3,w20,w4,w50],[3,2,7,11,4,20,1,34,18,17,5,9,0])]
noncomputable def s23_D6:=(BN (BN (BL s23_G6x0) (BL s23_G6x1)) (BL s23_G6x2))
set_option maxHeartbeats 0 in theorem s23_C6x0 : K true s23_T s23_t 5 s23_D5 s23_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s23_C6x1 : K true s23_T s23_t 5 s23_D5 s23_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s23_C6x2 : K true s23_T s23_t 5 s23_D5 s23_G6x2 = true := rfl
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := (LN (LN (LL s23_B s23_W s23_I5 s23_C6x0) (LL s23_B s23_W s23_I5 s23_C6x1)) (LL s23_B s23_W s23_I5 s23_C6x2))
noncomputable def s23_G7x0:=[([w0,w2,w1,w3,w4,w7],[3,2,10,71,72,13,37,7,11,12,1,34,5,36,4,0]),([w0,w217,w2,w1,w3,w4],[34,30,36,4,23,68,3,6,5,10,13,26,16,14,38,43,47,0]),([w34,w0,w1,w3,w4],[8,6,9,43,48,16,1,10,12,5,34,4,14,7,11,36,40,0]),([w34,w0,w2,w1,w3,w4],[35,8,6,4,43,9,5,34,10,48,13,1,7,28,36,40,37,0]),([w31,w0,w2,w1,w3,w4],[35,8,13,6,63,37,9,12,5,36,4,1,17,58,44,0]),([w66,w0,w2,w1,w3,w4],[34,1,17,74,23,16,26,13,8,35,6,4,20,28,40,38,36,0]),([w54,w0,w2,w3,w4],[1,7,16,23,4,67,12,13,6,35,34,11,18,38,10,36,39,0]),([w0,w2,w1,w3,w4,w58],[34,1,12,11,7,66,18,69,2,5,4,17,37,36,44,0]),([w88,w0,w2,w1,w3,w4],[39,1,37,2,65,9,18,5,16,4,8,6,22,36,38,0]),([w0,w1,w3,w20,w4],[1,42,9,4,40,2,3,14,16,11,15,34,12,7,10,43,0]),([w0,w2,w1,w3,w20,w4],[3,9,2,40,42,4,34,13,7,11,36,1,18,14,0])]
noncomputable def s23_D7:=(BL s23_G7x0)
set_option maxHeartbeats 0 in theorem s23_C7x0 : K true s23_T s23_t 6 s23_D6 s23_G7x0 = true := rfl
theorem s23_I7 : LevelNT true s23_T 7 s23_D7 := (LL s23_B s23_W s23_I6 s23_C7x0)
noncomputable def s23_G8x0:=[([w0,w2,w1,w3,w4],[3,16,9,38,10,4,51,13,2,1,7,12,11,5,37,0])]
noncomputable def s23_D8:=(BL s23_G8x0)
theorem s23_C8x0 : K true s23_T s23_t 7 s23_D7 s23_G8x0 = true := rfl
theorem s23_I8 : LevelNT true s23_T 8 s23_D8 := (LL s23_B s23_W s23_I7 s23_C8x0)
theorem s23_L : LowN true s23_R s23_T 9 := lowSearchT s23_B s23_I8 48 (rfl)
def s24_T : Nat := 0x7faaec007faaec007faaec007faaec
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s24_B s3_B s3_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D6 : BTree StP := BL []
theorem s24_I6 : LevelNT true s24_T 6 s24_D6 := levelEmpty
noncomputable def s24_G7x0:=[([w0,w2,w1,w3,w4],[1])]
noncomputable def s24_D7:=(BL s24_G7x0)
theorem s24_C7x0 : K true s24_T s24_t 6 s24_D6 s24_G7x0 = true := rfl
theorem s24_I7 : LevelNT true s24_T 7 s24_D7 := (LL s24_B s24_W s24_I6 s24_C7x0)
theorem s24_L : LowN true s24_R s24_T 8 := lowSearchT s24_B s24_I7 48 (rfl)
def s25_T : Nat := 0xaaecaaecaaecaaecaaecaaecaaecaaec
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := []
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  intro s hs; cases hs
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s25_t : Tabs := (0,9,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RL (2,1)) (RL (6,10))) (RL (2,4))) (RN (RL (9,8)) (RL (2,8)))) (RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (5,4)) (RL (9,1))))),RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D2 : BTree StP := BL []
theorem s25_I2 : LevelNT true s25_T 2 s25_D2 := levelEmpty
noncomputable def s25_G3x0:=[([w0,w2,w1,w3],[2,3,4,6,8,1,5,7,9])]
noncomputable def s25_D3:=(BL s25_G3x0)
theorem s25_C3x0 : K true s25_T s25_t 2 s25_D2 s25_G3x0 = true := rfl
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := (LL s25_B s25_W s25_I2 s25_C3x0)
theorem s25_L : LowN true s25_R s25_T 4 := lowSearchT s25_B s25_I3 5 (rfl)
def s26_T : Nat := 0x9ab8daf09ab8daf09ab8daf09ab8daf0
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,0,4),(3,1,9),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,4,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4]),(0x3333000033330000333300003333,4,[2,0,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s26_B s7_B s7_L rfl,mkSlice (w:=8) s26_B s15_B s15_L rfl,mkSlice (w:=0) s26_B s9_B s9_L rfl,mkSlice (w:=2) s26_B s25_B s25_L rfl,mkSlice (w:=16) s26_B s20_B s20_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (1,[(3,1,2)]))) (RN (RL (0,[(1,0,2)])) (RL (1,[(0,1,3)])))) (RN (RN (RL (3,[])) (RL (1,[(0,1,3),(3,1,2)]))) (RL (0,[(3,0,2)])))) (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,1),(3,0,2)]))) (RL (1,[(1,1,2)]))) (RN (RN (RL (0,[])) (RL (0,[(0,0,1)]))) (RL (1,[])))))
def s26_t : Tabs := (13,14,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RL (12,13)) (RL (20,22))) (RN (RL (6,22)) (RL (4,0)))) (RN (RN (RL (6,2)) (RL (9,8))) (RL (15,13)))) (RN (RN (RN (RL (19,18)) (RL (9,1))) (RN (RL (19,17)) (RL (14,10)))) (RN (RN (RL (5,13)) (RL (11,3))) (RL (19,3))))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D4 : BTree StP := BL []
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := levelEmpty
noncomputable def s26_G5x0:=[([w32,w0,w150,w1,w3],[1,2,4,5,3,10,6,7,15,25,24,9,17])]
noncomputable def s26_D5:=(BL s26_G5x0)
theorem s26_C5x0 : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_C5x0)
noncomputable def s26_G6x0:=[([w0,w2,w1,w18,w3,w4],[15,2,10,5,4,1,17,3,8,19,14,20,7,9,11,6,16]),([w0,w150,w2,w1,w3],[15,2,27,3,26,5,8,12,7,1,4,16,0]),([w32,w0,w2,w1,w3,w4],[15,2,1,4,5,10,3,17,8,23,21,9,6,16,0])]
noncomputable def s26_D6:=(BL s26_G6x0)
set_option maxHeartbeats 0 in theorem s26_C6x0 : K true s26_T s26_t 5 s26_D5 s26_G6x0 = true := rfl
theorem s26_I6 : LevelNT true s26_T 6 s26_D6 := (LL s26_B s26_W s26_I5 s26_C6x0)
noncomputable def s26_G7x0:=[([w0,w2,w1,w3,w4],[11,16,13,12,7,18,6,22,2,3,5,4,1,8,15,0])]
noncomputable def s26_D7:=(BL s26_G7x0)
theorem s26_C7x0 : K true s26_T s26_t 6 s26_D6 s26_G7x0 = true := rfl
theorem s26_I7 : LevelNT true s26_T 7 s26_D7 := (LL s26_B s26_W s26_I6 s26_C7x0)
theorem s26_L : LowN true s26_R s26_T 8 := lowSearchT s26_B s26_I7 48 (rfl)
def s27_T : Nat := 0x2ccc2ccc2ccc2ccc2ccc2ccc2ccc2ccc
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s27_B s9_B s9_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D3 : BTree StP := BL []
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := levelEmpty
noncomputable def s27_G4x0:=[([w0,w2,w1,w3],[1])]
noncomputable def s27_D4:=(BL s27_G4x0)
theorem s27_C4x0 : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_C4x0)
theorem s27_L : LowN true s27_R s27_T 5 := lowSearchT s27_B s27_I4 5 (rfl)
def s28_T : Nat := 0xaf8f8f80af8f8f80af8f8f80af8f8f8
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,17,25),(4,9,25)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s28_B s27_B s27_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s28_t : Tabs := (1,0,s28_C.map (mkCut true s28_Z),RE,RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D4 : BTree StP := BL []
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := levelEmpty
noncomputable def s28_G5x0:=[([w0,w2,w1,w3,w4],[1])]
noncomputable def s28_D5:=(BL s28_G5x0)
theorem s28_C5x0 : K true s28_T s28_t 4 s28_D4 s28_G5x0 = true := rfl
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := (LL s28_B s28_W s28_I4 s28_C5x0)
theorem s28_L : LowN true s28_R s28_T 6 := lowSearchT s28_B s28_I5 48 (rfl)
def s29_T : Nat := 0xbcccbcccbcccbcccbcccbcccbcccbccc
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,4,12)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s29_B s9_B s9_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s29_t : Tabs := (1,0,s29_C.map (mkCut true s29_Z),RE,RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D3 : BTree StP := BL []
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := levelEmpty
noncomputable def s29_G4x0:=[([w0,w2,w1,w3],[1])]
noncomputable def s29_D4:=(BL s29_G4x0)
theorem s29_C4x0 : K true s29_T s29_t 3 s29_D3 s29_G4x0 = true := rfl
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := (LL s29_B s29_W s29_I3 s29_C4x0)
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchT s29_B s29_I4 5 (rfl)
def stop_T : Nat := 0x553e00fa7e3efafa553e00fa7e3efafa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,22,30),(4,2,18),(5,9,41)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,9,[3,5,1,2,0]),(0xcccccccccccccccccccccccccccccccc,9,[4,2,3,5,0]),(0xffffffff00000000ffffffff00000000,9,[4,2,1,3,0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[4,2,1,5,0]),(0x55555555555555555555555555555555,8,[4,3,2,1,5]),(0xcccccccc00000000cccccccc,6,[3,0,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[4,1,0,3,5]),(0xff00ff0000000000ff00ff00000000,5,[0,2,1,4]),(0x3030303030303030303030303030303,5,[4,0,3,5]),(0xf000f000f000f000f000f000f000f00,5,[4,1,0,5]),(0x555555550000000055555555,5,[3,2,1,4]),(0x550055000000000055005500000000,4,[2,1,4]),(0x3000300030003000300030003000300,4,[4,0,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) stop_B s11_B s11_L rfl,mkSlice (w:=2) stop_B s18_B s18_L rfl,mkSlice (w:=32) stop_B s23_B s23_L rfl,mkSlice (w:=8) stop_B s24_B s24_L rfl,mkSlice (w:=0) stop_B s26_B s26_L rfl,mkSlice (w:=2) stop_B s8_B s8_L rfl,mkSlice (w:=0) stop_B s28_B s28_L rfl,mkSlice (w:=32) stop_B s10_B s10_L rfl,mkSlice (w:=0) stop_B s27_B s27_L rfl,mkSlice (w:=8) stop_B s19_B s19_L rfl,mkSlice (w:=0) stop_B s29_B s29_L rfl,mkSlice (w:=32) stop_B s9_B s9_L rfl,mkSlice (w:=8) stop_B s22_B s22_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (2,[(1,1,4)]))) (RL (0,[(0,0,3),(1,5,4)]))) (RN (RN (RL (1,[(1,1,4),(0,5,2)])) (RL (0,[(2,3,4),(0,5,0),(2,2,6)]))) (RL (3,[(2,2,3)])))) (RN (RN (RN (RL (3,[(1,1,4),(1,1,3)])) (RL (3,[(3,1,4)]))) (RL (2,[(2,3,4)]))) (RN (RL (0,[(0,0,1),(2,0,4),(3,6,3)])) (RL (1,[(0,2,3),(0,1,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (2,[(0,1,3),(1,1,4)]))) (RL (0,[(2,0,4),(0,0,1),(1,3,6),(3,5,7),(1,4,7)]))) (RN (RL (0,[(0,0,1),(1,3,5),(3,4,6)])) (RL (1,[(3,1,2)])))) (RN (RN (RN (RL (1,[(1,1,4),(2,2,4),(1,1,6)])) (RL (1,[(2,1,4),(0,2,3),(1,5,6)]))) (RL (6,[]))) (RN (RL (3,[(1,1,4),(2,2,3)])) (RL (0,[(1,3,4),(2,0,5)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,3,4),(0,0,1),(2,5,6),(2,0,4)]))) (RL (1,[(0,1,2),(3,1,2)]))) (RN (RN (RL (0,[(0,0,1),(2,3,5)])) (RL (4,[(0,1,4),(2,3,5)]))) (RL (0,[(0,0,1),(1,4,5)])))) (RN (RN (RN (RL (4,[(0,1,2)])) (RL (0,[(0,0,1),(1,3,5),(2,3,4)]))) (RL (1,[(2,2,4),(3,5,1),(0,2,3)]))) (RN (RL (2,[(1,1,4),(2,5,3)])) (RL (0,[(1,3,4),(0,0,1),(1,3,6),(2,5,6),(2,0,4)]))))) (RN (RN (RN (RN (RL (5,[(1,1,2)])) (RL (1,[(1,1,4)]))) (RL (1,[(2,2,4),(0,2,3),(1,4,6)]))) (RN (RL (1,[])) (RL (1,[(1,1,4),(2,2,4),(2,1,6)])))) (RN (RN (RN (RL (0,[(1,3,4),(0,5,0),(0,0,1)])) (RL (0,[(2,3,4),(3,5,0)]))) (RL (1,[(1,1,4),(2,2,4)]))) (RN (RL (0,[(2,0,4),(0,0,1),(1,3,6),(3,5,7)])) (RL (1,[(2,2,4),(0,2,3),(1,1,6),(2,4,7)]))))))) (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(1,3,4),(2,0,3)]))) (RL (0,[(0,0,3)]))) (RN (RN (RL (4,[(3,1,2)])) (RL (3,[(1,1,4),(2,5,3)]))) (RL (0,[(0,0,1)])))) (RN (RN (RN (RL (8,[(0,2,3)])) (RL (0,[(1,3,4),(2,0,4),(0,0,1),(2,2,7)]))) (RL (2,[(2,3,4),(3,5,1)]))) (RN (RL (0,[(2,0,4),(1,5,3)])) (RL (0,[(1,3,4),(0,0,1),(1,3,6)]))))) (RN (RN (RN (RN (RL (3,[(1,1,4)])) (RL (1,[(1,1,4),(0,1,2)]))) (RL (0,[(1,3,4),(0,0,5),(2,0,4)]))) (RN (RL (5,[(3,0,2)])) (RL (0,[(0,0,1),(2,3,5),(0,0,3)])))) (RN (RN (RN (RL (3,[(1,1,3),(3,4,5)])) (RL (2,[(2,1,4)]))) (RL (0,[(0,0,1),(1,5,3),(2,3,5)]))) (RN (RL (1,[(1,1,4),(2,2,4),(0,2,3),(1,1,6)])) (RL (0,[(2,0,4),(2,5,3)])))))) (RN (RN (RN (RN (RN (RL (7,[(1,0,1)])) (RL (1,[(1,1,4),(0,2,3),(0,1,2)]))) (RL (2,[(1,1,4),(2,3,4)]))) (RN (RN (RL (0,[(0,0,1),(1,3,5)])) (RL (0,[(1,3,4),(0,0,1),(2,3,6)]))) (RL (2,[(3,1,3)])))) (RN (RN (RN (RL (3,[(1,1,4),(3,1,4)])) (RL (0,[(0,0,1),(2,3,4)]))) (RL (3,[(2,1,3)]))) (RN (RL (1,[(1,1,4),(2,2,4),(0,2,3)])) (RL (1,[(1,1,4),(0,2,3)]))))) (RN (RN (RN (RN (RL (4,[(0,1,4),(3,1,2)])) (RL (0,[(1,3,4)]))) (RL (0,[(0,0,1),(2,0,4)]))) (RN (RL (0,[(0,0,1),(1,3,5),(2,0,4)])) (RL (1,[(0,2,3),(1,1,5),(0,1,2)])))) (RN (RN (RN (RL (1,[(1,1,4),(0,5,2),(0,2,3)])) (RL (0,[(2,3,4),(0,5,0)]))) (RL (0,[(1,3,4),(2,0,4),(1,6,3),(0,0,1)]))) (RN (RL (0,[(0,0,1),(1,5,3),(2,3,5),(2,0,4)])) (RL (4,[(0,1,4),(0,2,5)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (1,[(1,1,4),(3,1,2)]))) (RL (0,[(0,0,3),(1,5,4),(0,0,1)]))) (RN (RN (RL (3,[(1,1,3),(1,1,4),(2,6,3)])) (RL (1,[(2,1,4)]))) (RL (0,[(0,0,1),(2,2,5)])))) (RN (RN (RN (RL (3,[(1,3,4),(1,5,1)])) (RL (2,[(2,3,4),(1,5,1)]))) (RL (0,[(2,0,4)]))) (RN (RL (0,[(2,0,4),(3,5,3)])) (RL (0,[(1,3,4),(2,0,4),(0,0,1),(2,3,7)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(1,1,4),(2,2,4),(0,2,3),(2,5,7)]))) (RL (3,[(1,1,3),(0,4,5)]))) (RN (RL (3,[(1,1,3)])) (RL (1,[(3,1,2),(1,5,4)])))) (RN (RN (RN (RL (3,[(1,1,3),(1,4,5)])) (RL (1,[(0,2,3),(2,1,4)]))) (RL (2,[(1,1,3),(2,1,3)]))) (RN (RL (2,[(1,1,3),(1,1,4),(2,6,3),(1,4,7)])) (RL (1,[(2,2,4),(2,5,1)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (2,[(1,1,4),(2,5,3),(1,4,6)]))) (RL (2,[(0,1,3)]))) (RN (RN (RL (0,[(0,0,1),(2,3,5),(1,4,6)])) (RL (0,[(1,3,4),(0,0,1),(1,5,6)]))) (RL (1,[(0,2,3)])))) (RN (RN (RN (RL (2,[(1,1,4),(2,1,4)])) (RL (6,[(0,3,4),(2,1,5)]))) (RL (3,[(1,3,4)]))) (RN (RL (1,[(0,2,3),(1,1,5),(2,1,2),(1,7,4)])) (RL (0,[(1,3,4),(0,0,1)]))))) (RN (RN (RN (RN (RL (5,[(1,1,2),(2,0,1)])) (RL (0,[(2,3,4)]))) (RL (0,[(0,0,1),(1,4,5),(2,0,4)]))) (RN (RL (0,[(2,0,4),(0,0,1),(2,3,6),(1,4,7)])) (RL (0,[(1,3,4),(2,0,4),(3,6,3),(0,0,1)])))) (RN (RN (RN (RL (2,[(1,1,3),(1,1,4),(2,6,3)])) (RL (0,[(0,0,1),(2,3,4),(0,6,0)]))) (RL (0,[(1,3,4),(2,0,4),(1,6,3)]))) (RN (RL (0,[(0,0,1),(1,3,5),(1,4,6),(2,0,4)])) (RL (1,[(2,2,4),(0,2,3),(1,1,6),(3,1,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,3,4),(0,0,1),(1,5,6),(2,0,4)]))) (RL (1,[(0,1,2)]))) (RN (RN (RL (0,[(2,0,4),(0,0,1),(2,3,6)])) (RL (0,[(1,3,4),(0,0,1),(2,5,6)]))) (RL (0,[(1,3,4),(0,0,1),(2,0,4)])))) (RN (RN (RN (RL (4,[(1,1,2)])) (RL (1,[(2,2,4)]))) (RL (0,[(0,0,1),(1,3,5),(2,0,4),(3,7,3)]))) (RN (RL (1,[(1,1,4),(0,2,3),(2,5,6)])) (RL (0,[(1,3,4),(0,0,1),(2,2,6)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(1,3,4),(0,0,3)]))) (RL (0,[(2,0,4),(0,0,1),(2,2,6)]))) (RN (RL (0,[(0,0,3),(0,0,1),(1,3,6)])) (RL (0,[(1,3,4),(2,0,4),(3,6,3)])))) (RN (RN (RN (RL (2,[(2,1,3)])) (RL (1,[(1,1,4),(2,2,4),(0,2,5)]))) (RL (0,[(1,3,4),(2,3,4)]))) (RN (RL (0,[(1,3,4),(2,0,4)])) (RL (0,[])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,3,4),(0,0,3),(0,0,1)]))) (RL (0,[(0,0,3),(0,0,1)]))) (RN (RN (RL (1,[(0,2,3),(1,1,5),(3,4,6)])) (RL (0,[(1,3,4),(0,0,1),(1,3,6),(2,5,6)]))) (RL (0,[(2,0,3)])))) (RN (RN (RN (RL (2,[(1,1,3)])) (RL (0,[(2,3,4),(0,0,1),(1,5,6)]))) (RL (1,[(1,1,4),(2,1,4)]))) (RN (RL (4,[(0,1,4),(0,1,2)])) (RL (1,[(1,1,4),(2,2,5)]))))) (RN (RN (RN (RN (RL (4,[(0,1,4)])) (RL (0,[(2,0,4),(1,5,3),(0,0,1)]))) (RL (1,[(0,2,3),(2,2,4)]))) (RN (RL (1,[(0,2,3),(1,1,5),(2,2,4)])) (RL (0,[(0,0,3),(0,0,1),(2,2,6)])))) (RN (RN (RN (RL (0,[(1,3,4),(0,5,0)])) (RL (0,[(2,3,4),(0,5,0),(2,2,6),(0,0,1)]))) (RL (0,[(0,0,1),(1,3,5),(1,4,6)]))) (RN (RL (1,[(1,1,4),(2,2,4),(0,2,3),(2,1,6)])) (RL (0,[(1,3,4),(0,0,1),(1,3,6),(2,0,4)])))))))))
def stop_t : Tabs := (168,56,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RL (21,23)) (RL (28,44))) (RN (RL (13,41)) (RL (50,48)))) (RN (RN (RL (1,0)) (RL (29,41))) (RL (4,0)))) (RN (RN (RN (RL (30,22)) (RL (9,8))) (RN (RL (56,48)) (RL (14,10)))) (RN (RN (RL (26,24)) (RL (27,23))) (RL (29,31))))) (RN (RN (RN (RN (RL (18,16)) (RL (20,22))) (RN (RL (7,22)) (RL (11,43)))) (RN (RN (RL (12,44)) (RL (26,59))) (RL (14,44)))) (RN (RN (RN (RL (60,61)) (RL (33,40))) (RN (RL (12,8)) (RL (19,31)))) (RN (RN (RL (56,24)) (RL (39,43))) (RL (3,2)))))) (RN (RN (RN (RN (RN (RL (56,42)) (RL (60,57))) (RN (RL (7,23)) (RL (60,44)))) (RN (RN (RL (6,22)) (RL (35,43))) (RL (56,57)))) (RN (RN (RN (RL (33,41)) (RL (50,59))) (RN (RL (27,31)) (RL (17,16)))) (RN (RN (RL (9,41)) (RL (39,41))) (RL (15,31))))) (RN (RN (RN (RN (RL (30,31)) (RL (11,41))) (RN (RL (19,23)) (RL (36,44)))) (RN (RN (RL (26,10)) (RL (56,44))) (RL (35,41)))) (RN (RN (RN (RL (18,2)) (RL (13,45))) (RN (RL (19,22)) (RL (14,42)))) (RN (RN (RL (37,45)) (RL (30,23))) (RL (56,40))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w33,w57,w2,w19,w4],[9,1,19,3,8,17,24,2]),([w33,w57,w2,w30,w4],[3,19,1,8,57,2])]
noncomputable def stop_D4:=(BL stop_G4x0)
theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w33,w15,w2,w1,w19,w4],[4,9,1,19,12,3,16,26,38,21,2,24]),([w33,w56,w2,w3,w19,w4],[9,1,10,5,12,13,17,4,7,57,2,38]),([w57,w2,w1,w11,w30,w4],[3,8,1,19,16,39,57,27,2,21,33]),([w33,w15,w2,w19,w4],[7,11,3,15,8,31,44,24,4,1,173,13,19,63,0]),([w33,w15,w2,w1,w30,w4],[7,3,19,12,1,4,24,60,34,38,21,2]),([w57,w2,w13,w11,w19,w4],[3,8,1,19,17,63,26,46,2,23,21,41,58,0]),([w57,w2,w11,w30,w4],[3,8,44,7,17,1,24,9,57,19,129,47,31,11,21,0]),([w35,w0,w57,w2,w19,w4],[1,10,3,9,8,57,17,39,19,2,58]),([w33,w15,w2,w19,w30,w4],[4,3,19,12,1,7,57,2,114,0]),([w33,w15,w2,w13,w19,w4],[4,3,24,19,12,15,1,7,26,2,61,114]),([w57,w2,w11,w19,w30,w4],[3,8,1,19,17,57,7,46,2,39,41,0]),([w35,w15,w2,w19,w30,w4],[4,3,19,12,1,7,57,39,2,58])]
noncomputable def stop_D5:=(BL stop_G5x0)
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LL stop_B stop_W stop_I4 stop_C5x0)
noncomputable def stop_G6x0:=[([w15,w2,w1,w13,w11,w19,w4],[3,4,12,19,1,16,63,7,58,27,2,33,71,182,0]),([w15,w2,w1,w11,w19,w30,w4],[4,12,3,19,1,16,57,7,34,27,2,6,33,58,0]),([w33,w15,w2,w1,w13,w11,w4],[4,3,8,24,7,1,19,15,32,60,6,34,26,190,194,0]),([w67,w0,w2,w11,w19,w4],[59,10,57,1,34,9,140,3,16,8,27,110]),([w35,w56,w0,w2,w3,w19,w4],[1,10,5,17,13,12,37,57,14,54,4,2,59,62]),([w35,w15,w2,w13,w11,w4],[63,12,1,4,19,3,6,7,170,70,15,58,25,17,28,2,183])]
noncomputable def stop_G6x1:=[([w35,w0,w2,w3,w19,w30,w4],[3,10,5,1,12,4,57,17,14,9,18,13,2,58,0]),([w0,w57,w2,w11,w19,w4],[57,1,44,31,3,8,17,117,11,10,47,23,53,110,9,21,59,130,0]),([w33,w0,w2,w1,w3,w19,w4],[3,8,4,5,1,18,57,26,90,43,2,0]),([w33,w15,w2,w1,w11,w4],[63,32,19,3,7,1,4,38,9,189,70,26,60,6,15,0]),([w35,w15,w0,w2,w19,w4],[59,10,5,6,1,12,9,3,119,17,60,61,21,0]),([w35,w15,w99,w2,w11,w4],[59,19,57,4,1,15,6,12,3,102,17,28]),([w15,w2,w1,w69,w13,w11,w4],[3,19,6,15,12,1,4,58,16,8,7,28,2,24,23])]
noncomputable def stop_G6x2:=[([w15,w2,w69,w13,w11,w4],[63,13,12,23,6,15,115,151,3,8,7,19,1,2,58,79]),([w33,w0,w2,w13,w3,w19,w4],[3,10,20,5,1,12,4,57,17,26,18,13,2,21,86,0]),([w0,w57,w2,w1,w11,w19,w4],[1,9,8,3,16,10,57,11,19,27,2,21,33,58,0]),([w56,w2,w1,w11,w3,w30,w4],[3,8,4,5,22,14,10,1,7,57,27,13,2,17,6,43,33,37,12]),([w15,w99,w2,w1,w11,w4],[57,59,12,15,6,19,1,3,4,102,28,17]),([w33,w0,w2,w1,w3,w30,w4],[3,10,5,1,12,4,14,57,22,43,18,13,2,21,0]),([w33,w0,w2,w3,w19,w4],[57,1,18,17,5,20,13,8,4,224,69,90,7,2,0]),([w146,w0,w1,w11,w4],[57,75,1,42,20,31,25,7,10,216,17])]
noncomputable def stop_G6x3:=[([w77,w15,w1,w13,w11,w4],[70,7,2,19,3,16,15,24,1,63,203,28,34,25,113,221,206]),([w15,w2,w1,w13,w11,w30,w4],[3,4,12,19,1,6,7,24,63,34,28,2,17,15,33,60,74,58,0]),([w56,w2,w1,w13,w11,w3,w4],[3,4,8,14,5,22,37,10,7,57,1,27,13,2,17,43,6,33,12]),([w56,w2,w13,w11,w3,w19,w4],[3,8,37,4,5,17,10,1,57,7,27,13,2,16,14,41,22,12,0]),([w15,w2,w11,w19,w30,w4],[57,12,3,4,1,19,118,7,70,47,17,2,6,82,0]),([w33,w0,w2,w3,w19,w30,w4],[3,10,5,1,12,4,57,17,22,18,13,2,86,0]),([w15,w2,w13,w11,w19,w4],[63,13,12,7,1,19,17,184,70,71,46,2,58,73,181,0]),([w15,w2,w1,w11,w30,w4],[63,13,12,7,1,19,6,188,70,26,16,28,2,25,15,74,60,0]),([w56,w2,w11,w3,w19,w30,w4],[3,8,5,10,4,1,7,57,17,27,13,2,16,14,41,22,37,12,0]),([w15,w67,w2,w13,w11,w4],[63,13,12,6,1,19,15,120,166,58,4,25,17,2,112])]
noncomputable def stop_D6:=(BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3)))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3)))
noncomputable def stop_G7x0:=[([w33,w0,w2,w1,w11,w3,w4],[57,32,18,1,4,13,5,26,15,22,220,108,14,109,219,0]),([w15,w0,w2,w1,w69,w11,w4],[57,13,12,15,31,23,6,200,1,3,59,53,16,8,115,28,2,10,0]),([w15,w67,w0,w2,w1,w11,w4],[57,59,16,13,15,1,10,105,5,23,12,9,28,64,0]),([w15,w0,w2,w1,w11,w19,w4],[61,13,12,31,1,5,10,11,103,60,104,16,58,2,71,0]),([w0,w2,w1,w11,w3,w19,w30,w4],[1,18,5,13,8,4,26,11,57,82,9,27,2,16,14,33,0]),([w35,w0,w99,w2,w11,w3,w4],[57,59,18,1,14,15,22,8,3,94,17,36,6,58,60,0]),([w67,w0,w2,w1,w11,w4],[59,10,16,71,1,105,3,9,34,26,28,32,61,64,80,141,0]),([w0,w2,w1,w13,w11,w3,w19,w4],[1,18,5,4,3,8,11,57,58,7,27,2,16,33,73,0]),([w0,w2,w1,w11,w3,w248,w4],[57,1,58,31,10,7,11,209,8,208,35,22,2,52]),([w0,w2,w5,w1,w11,w19,w4],[59,4,30,57,29,11,100,3,9,8,7,27,99])]
noncomputable def stop_G7x1:=[([w35,w15,w0,w2,w11,w4],[61,23,92,60,20,6,9,13,12,1,59,5,15,42,17,10,31,2,0]),([w35,w0,w2,w13,w11,w3,w4],[57,1,18,58,14,15,69,8,22,223,3,17,36,2,6,60,0]),([w15,w2,w1,w69,w13,w3,w4,w23],[3,19,11,6,12,1,14,9,16,4,58,8,15,7,48,2,49,24,23,0]),([w56,w0,w2,w1,w11,w3,w19,w4],[8,1,5,9,10,40,13,57,11,83,4,54,27,2,16,14,33,59,62,0]),([w35,w0,w2,w3,w19,w4],[59,10,4,5,9,147,3,17,14,60,62,16,18,8,146,58,0]),([w35,w0,w2,w5,w11,w4],[57,59,4,30,29,163,7,11,20,25,28,5,6,84]),([w33,w0,w2,w1,w13,w11,w3,w4],[3,8,5,1,18,15,57,4,32,7,22,14,26,13,109,108,0])]
noncomputable def stop_G7x2:=[([w15,w67,w2,w13,w3,w4,w23],[63,13,12,14,58,1,19,15,165,164,6,4,21,24,25,2,79,77,0]),([w15,w0,w2,w11,w19,w4],[60,104,103,23,61,11,9,13,17,12,4,5,24,1,2,6,10,0]),([w26,w0,w2,w11,w3,w19,w4],[57,59,10,9,1,26,205,35,11,5,3,8,4,27,16,58,73]),([w0,w2,w5,w1,w13,w11,w4],[75,30,11,57,29,192,3,7,21,8,4,22,71,191]),([w0,w2,w5,w11,w19,w4],[57,29,30,4,167,11,100,9,3,8,7,2,16,23,59,99]),([w0,w2,w13,w11,w3,w19,w4],[57,1,18,13,5,17,8,4,20,171,69,73,58,7,27,2,16,0]),([w15,w2,w1,w13,w11,w4],[3,7,6,19,32,111,156,15,63,1,16,58,4,67,112,13,24,34,0]),([w0,w2,w11,w3,w19,w30,w4],[57,1,18,5,13,8,56,22,152,17,69,82,9,2,16,14,0]),([w56,w0,w2,w11,w3,w19,w4],[57,1,8,5,11,10,96,97,17,83,3,35,31,4,20,2,16,14,0]),([w140,w0,w2,w1,w11,w4],[57,75,50,1,9,5,214,4,23,24,6,21,28,10,17,58,65,0]),([w35,w15,w0,w2,w1,w11,w4],[59,10,61,5,1,92,6,60,15,58,16,12,9,28,0]),([w0,w99,w2,w1,w11,w3,w4],[57,59,18,1,14,15,22,8,3,94,36,17,6,58,60,0])]
noncomputable def stop_G7x3:=[([w56,w0,w2,w1,w11,w3,w4],[57,1,8,11,5,10,31,96,14,97,83,3,35,4,20,2,6,0]),([w77,w0,w1,w13,w11,w3,w4],[57,2,18,1,5,3,11,22,15,4,69,172,75,7,27,113,6,0]),([w15,w2,w1,w11,w162,w4],[60,7,133,134,23,61,6,9,12,16,26,3,1,2,24,10,66,0])]
noncomputable def stop_G7x4:=[([w0,w2,w1,w85,w11,w4],[57,29,30,14,87,9,85,7,3,11,25,2,60,58,64,65]),([w0,w2,w1,w85,w13,w11,w4],[57,29,30,14,22,21,3,8,87,85,58,11,4,2,60]),([w0,w2,w1,w11,w3,w30,w4],[57,1,18,13,5,14,22,8,4,222,69,11,74,26,9,27,2,6,15,0]),([w15,w2,w69,w13,w3,w4,w23],[63,13,12,23,14,24,6,15,81,150,3,79,8,48,19,1,2,58,0]),([w0,w2,w1,w158,w11,w4],[57,1,20,18,42,21,122,25,59,4,3,16,2,62,60]),([w77,w0,w5,w1,w11,w4],[59,57,4,30,11,29,168,28,7,23,58]),([w146,w0,w1,w3,w4,w23],[57,68,1,9,10,6,217,25,58,24,45,61,0]),([w15,w2,w1,w85,w13,w4,w23],[63,13,12,7,6,24,1,19,11,21,15,212,131,77,4,2,58]),([w0,w2,w1,w13,w11,w3,w30,w4],[1,18,5,13,12,14,57,4,22,26,7,27,2,17,6,15,33,74,58,0]),([w77,w15,w0,w1,w11,w4],[61,2,13,23,20,60,132,1,15,16,59,10,31,5,28,111,0])]
noncomputable def stop_D7:=(BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BN (BL stop_G7x3) (BL stop_G7x4))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4))))
noncomputable def stop_G8x0:=[([w0,w2,w1,w11,w3,w19,w4],[62,7,95,9,98,1,18,3,5,8,40,60,58,11,27,2,16,80,0]),([w35,w0,w2,w11,w3,w4],[62,7,25,93,143,3,9,20,10,14,4,1,5,58,17,15,18,36,2,84,60,0]),([w67,w0,w2,w1,w3,w4,w23],[68,10,139,58,1,91,106,16,9,34,23,64,61,62,0]),([w15,w0,w2,w1,w69,w3,w4,w23],[57,13,12,14,23,9,6,107,11,1,3,59,16,81,8,5,38,2,10,0]),([w15,w67,w0,w2,w1,w3,w4,w23],[57,59,13,40,23,15,106,1,12,9,6,21,10,76,64,0]),([w0,w2,w1,w69,w3,w4,w23],[76,1,14,107,6,202,59,3,10,5,23,9,4,11,81,57,8,2,201])]
noncomputable def stop_G8x1:=[([w15,w0,w2,w1,w11,w4],[72,1,20,135,6,136,23,32,10,13,9,16,5,61,64,65,0]),([w65,w0,w2,w5,w1,w4,w23],[57,68,4,11,1,10,58,5,16,9,64,20,25,15,61,125]),([w0,w2,w1,w158,w3,w4,w23],[57,1,20,6,18,51,121,4,68,25,13,21,16,11,42,2,62,66,65,0]),([w26,w2,w1,w13,w3,w4,w23],[58,35,10,78,9,5,144,148,21,3,66,4,2,14,20,8,15]),([w0,w2,w1,w85,w3,w4,w23],[57,29,22,30,4,11,9,89,88,3,21,25,58,2,6,67,61,62,65,0]),([w0,w2,w1,w85,w13,w3,w4,w23],[57,29,30,22,11,21,3,8,4,15,89,88,67,58,7,2,6,0]),([w0,w2,w5,w1,w11,w4],[9,128,6,169,7,11,57,29,30,32,3,20,60,64,59,65,0]),([w0,w2,w1,w13,w11,w3,w4],[3,18,32,175,72,14,67,174,20,1,15,11,5,60,58,7,4,6,78,0]),([w35,w0,w2,w1,w11,w3,w4],[59,10,62,4,5,93,1,14,15,9,84,58,11,18,36,60,0])]
noncomputable def stop_G8x2:=[([w0,w2,w1,w11,w3,w162,w4],[57,62,157,7,23,14,5,20,18,1,13,40,26,36,2,142,8,6,58,66,65,0]),([w130,w0,w2,w1,w3,w4,w23],[57,13,12,4,20,11,179,9,178,5,6,1,10,23,21,2,58,61,76,62,65]),([w0,w210,w2,w1,w3,w4,w23],[57,58,1,31,22,10,26,213,68,25,2,51,5,52,62,65]),([w15,w2,w1,w13,w3,w4,w23],[67,3,19,127,149,12,116,24,14,15,1,7,6,58,66,13,34,2,16,11,61,0]),([w65,w0,w2,w1,w13,w3,w4,w23],[57,58,1,18,11,4,187,3,16,186,8,15,5,22,7,2,55,145]),([w77,w0,w1,w11,w3,w4],[62,2,7,9,153,18,154,1,20,3,14,11,5,60,6,101,59,0]),([w0,w2,w5,w1,w13,w3,w4,w23],[58,1,18,11,7,49,6,196,193,195,77,8,15,4,29,2,22,5,30,45,20,91,0]),([w0,w148,w2,w1,w3,w4,w23],[57,59,1,20,5,6,18,26,37,25,14,15,61,62,65,162]),([w0,w2,w11,w3,w19,w4],[62,7,25,95,9,98,1,17,18,20,3,8,60,11,27,2,16,14,80,0]),([w26,w0,w2,w1,w11,w3,w4],[59,10,35,11,207,5,72,9,20,1,26,4,22,6,32,58,210,67,62,78,0]),([w130,w0,w2,w1,w13,w3,w4,w23],[57,13,12,14,1,18,6,15,5,20,176,177,58,21,2,11,76,67]),([w140,w0,w2,w1,w3,w4,w23],[57,68,50,1,9,215,6,10,25,58,4,23,5,24,45,62,61,65,0])]
noncomputable def stop_D8:=(BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2)))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2)))
noncomputable def stop_G9x0:=[([w0,w2,w1,w11,w3,w4],[9,158,25,32,7,18,155,14,64,11,3,1,20,5,72,62,65,0]),([w15,w0,w2,w1,w3,w4,w23],[3,137,25,10,64,204,138,9,66,23,12,14,11,13,24,1,2,6,16,61,0]),([w26,w0,w2,w1,w3,w4,w23],[3,211,5,8,6,218,198,66,14,35,10,11,58,9,20,22,4,2,64,0]),([w0,w2,w1,w13,w3,w4,w23],[1,185,18,5,66,199,13,21,197,14,20,8,67,6,15,9,2,11,0]),([w65,w0,w2,w1,w3,w4,w23],[26,161,11,160,159,9,64,3,10,14,12,4,1,20,57,13,5,6,16,18,2,66,58,0]),([w0,w2,w5,w1,w3,w4,w23],[9,123,14,124,7,57,6,11,29,30,20,64,3,126,21,18,2,5,25,68,66,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
noncomputable def stop_G10x0:=[([w0,w2,w1,w3,w4,w23],[9,101,25,6,180,14,65,5,4,3,18,64,1,20,8,11,66,2,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (6142348017639815930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 113306321893058886923631558806713858810
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨4, by omega⟩ ⟨22, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨22, by omega⟩ ⟨30, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨30, by omega⟩ ⟨31, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨4, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨22, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨30, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨31, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127747__k13

theorem PEqualNP.Outside.V_meta_127747__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6142348017639815930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6142348017639815930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127747__k13.Main.upper, PEqualNP.Outside.V_meta_127747__k13.LB.lower⟩
