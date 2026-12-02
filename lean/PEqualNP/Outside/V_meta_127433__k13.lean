import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127433__k13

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
def w0:=0xcccccccccccccccccccccccccccccccc
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0x33333333000000003333333300000000
def w7:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w8:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w9:=0xffffffffccccccccffffffffcccccccc
def w10:=0x33003300330033003300330033003300
def w11:=0xfafafafafafafafafafafafafafafafa
def w12:=0x33333300333333003333330033333300
def w13:=0x44444444444444444444444444444444
def w14:=0xffffff00ffffff00ffffff00ffffff00
def w15:=0xff00ff0000000000ff00ff0000000000
def w16:=0xff000000ff000000ff000000ff0000
def w17:=0xffffff0000000000ffffff0000000000
def w18:=0xff000000ff000000ff000000ff00
def w19:=0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
def w20:=0xffccffccccccccccffccffcccccccccc
def w21:=0xfafa0000fafa0000fafa0000fafa
def w22:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w23:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w24:=0xf000f000f000f000f000f000f000f0
def w25:=0x50505050505050505050505050505050
def w26:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w27:=0xffccffccffccffccffccffccffccffcc
def w28:=0xffffffccccccccccffffffcccccccccc
def w29:=0xf0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c
def w30:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w31:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w32:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w33:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w34:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w35:=0x22222222222222222222222222222222
def w36:=0x88888888888888888888888888888888
def w37:=0xffffccccffffccccffffccccffffcccc
def w38:=0xcccc0000cccc0000cccc0000cccc
def w39:=0xffff000000000000ffff00000000
def w40:=0x11111100111111001111110011111100
def w41:=0x33333300000000003333330000000000
def w42:=0xccccffffccccccccccccffffcccccccc
def w43:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w44:=0xff000000ff000000ff000000ff000000
def w45:=0xffffff00cccccc00ffffff00cccccc00
def w46:=0x55005500550055005500550055005500
def w47:=0xffcc0000ffcc0000ffcc0000ffcc
def w48:=0xc0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c
def w49:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w50:=0x33003300000000003300330000000000
def w51:=0x33330000333300003333000033330000
def w52:=0x55555500555555005555550055555500
def w53:=0x55555555000000005555555500000000
def w54:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w55:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w56:=0xff44ff4444444444ff44ff4444444444
def w57:=0x333333000000000033333300
def w58:=0xfff00000fff00000fff00000fff0
def w59:=0xff00ff0000000000ff00ff00000000
def w60:=0xf0f0f0c0c0c0c0c0f0f0f0c0c0c0c0c
def w61:=0x32323232323232323232323232323232
def w62:=0x33333322222222223333332222222222
def w63:=0x55550000555500005555000055550000
def w64:=0xccffccffccccccccccffccffcccccccc
def w65:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w66:=0xffccccccffccccccffccccccffcccccc
def w67:=0xffff000000000000ffff000000000000
def w68:=0xffff00aaffff00aaffff00aaffff00aa
def w69:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w70:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w71:=0xffffff0000000000ffffff00000000
def w72:=0x30303030303030303030303030303030
def w73:=0xbbbbbbbb00000000bbbbbbbb00000000
def w74:=0xcc00cc00ff00ff00cc00cc00ff00ff00
def w75:=0xccffccccccffccccccffccccccffcccc
def w76:=0xff000000ff00ff00ff000000ff00ff00
def w77:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w78:=0xff00ffff00000000ff00ffff00000000
def w79:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w80:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w81:=0xffffccccccccccccffffcccccccccccc
def w82:=0xffffff4444444444ffffff4444444444
def w83:=0xffffffaaaaaaaaaaffffffaaaaaaaaaa
def w84:=0xbb00bbaaaaaaaa00bb00bbaaaaaaaa
def w85:=0xa080a080a080a080a080a080a080a08
def w86:=0xf000f000f000f000f000f000f000f00
def w87:=0xf040f04040404040f040f0404040404
def w88:=0x11111111000000001111111100000000
def w89:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w90:=0x33332222333322223333222233332222
def w91:=0x3333ffff000000003333ffff00000000
def w92:=0x33ff33ff0000000033ff33ff00000000
def w93:=0x4444ffff444444444444ffff44444444
def w94:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w95:=0x55555544444444445555554444444444
def w96:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w97:=0x88888888aaaaaaaa88888888aaaaaaaa
def w98:=0x88bb88bbaaaaaaaa88bb88bbaaaaaaaa
def w99:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w100:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w101:=0xbbaabbaaaaaaaaaabbaabbaaaaaaaaaa
def w102:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w103:=0xcccc0000cccc0000cccc0000cccc0000
def w104:=0xcccccc00cccccc00cccccc00cccccc00
def w105:=0xccffffffccccccccccffffffcccccccc
def w106:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w107:=0xf050f050f050f050f050f050f050f050
def w108:=0xf500f500f500f500f500f500f500f500
def w109:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w110:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w111:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w112:=0xff33ff3300000000ff33ff3300000000
def w113:=0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w114:=0xffccffffccccccccffccffffcccccccc
def w115:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w116:=0xffff333300000000ffff333300000000
def w117:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w118:=0xffffffeeeeeeeeeeffffffeeeeeeeeee
def w119:=0xcc000000cc000000cc000000cc
def w120:=0xcccccccccc000000cccccccccc
def w121:=0xeeeeeeeeee000000eeeeeeeeee
def w122:=0x3232000032320000323200003232
def w123:=0x3333000000000000333300000000
def w124:=0xaaaa0000aaaa0000aaaa0000aaaa
def w125:=0xf0f00000f0f00000f0f00000f0f0
def w126:=0xf3f00000f3f00000f3f00000f3f0
def w127:=0xff500000ff500000ff500000ff50
def w128:=0xfffa0000fffa0000fffa0000fffa
def w129:=0xa000a000a000a000a000a000a000a
def w130:=0xc000c000c000c000c000c000c000c
def w131:=0x330033000000000033003300000000
def w132:=0x500050005000500050005000500050
def w133:=0xa000a000a000a000a000a000a000a0
def w134:=0xcc00cccccccccc00cc00cccccccccc
def w135:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w136:=0x20a020a020a020a020a020a020a020a
def w137:=0xc0f0f0f0c0c0c0c0c0f0f0f0c0c0c0c
def w138:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w139:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w140:=0xf0c0f0f0c0c0c0c0f0c0f0f0c0c0c0c
def w141:=0xf0f0f000c0c0c000f0f0f000c0c0c00
def w142:=0x11001100110011001100110011001100
def w143:=0x222a222a222a222a222a222a222a222a
def w144:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w145:=0x33003300ff00ff0033003300ff00ff00
def w146:=0x3300ff000000ff003300ff000000ff00
def w147:=0x3300ff003300ff003300ff003300ff00
def w148:=0x33223322332233223322332233223322
def w149:=0x33330000000000003333000000000000
def w150:=0x33ff000000ff000033ff000000ff0000
def w151:=0x33ff000033ff000033ff000033ff0000
def w152:=0x44ff44ff4444444444ff44ff44444444
def w153:=0x44ffffff4444444444ffffff44444444
def w154:=0x55005500000000005500550000000000
def w155:=0x55445544554455445544554455445544
def w156:=0x55505550555055505550555055505550
def w157:=0x55554444555544445555444455554444
def w158:=0x55555500444444005555550044444400
def w159:=0x70707070707070707070707070707070
def w160:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w161:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w162:=0xaa08aa08aa08aa08aa08aa08aa08aa08
def w163:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w164:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w165:=0xaaaaaaeeeeeeeeeeaaaaaaeeeeeeeeee
def w166:=0xaaaabbbbaaaaaaaaaaaabbbbaaaaaaaa
def w167:=0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w168:=0xaaaaffff00000000aaaaffff00000000
def w169:=0xaaaaffffaaaaaaaaaaaaffffaaaaaaaa
def w170:=0xaabbaabbaaaaaaaaaabbaabbaaaaaaaa
def w171:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w172:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w173:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w174:=0xaaffaaff00000000aaffaaff00000000
def w175:=0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa
def w176:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w177:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w178:=0xbbbbaaaaaaaaaaaabbbbaaaaaaaaaaaa
def w179:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w180:=0xbbbbbb00bbbbbb00bbbbbb00bbbbbb00
def w181:=0xbbbbbbaabbbbbbaabbbbbbaabbbbbbaa
def w182:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w183:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w184:=0xc8fac8fac8fac8fac8fac8fac8fac8fa
def w185:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w186:=0xcccc0000ffff0000cccc0000ffff0000
def w187:=0xcccccc00ffffff00cccccc00ffffff00
def w188:=0xcccccccc00000000cccccccc00000000
def w189:=0xccccffff00000000ccccffff00000000
def w190:=0xccfeccfeccfeccfeccfeccfeccfeccfe
def w191:=0xccffccff00000000ccffccff00000000
def w192:=0xcececececececececececececececece
def w193:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w194:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w195:=0xddccddccddccddccddccddccddccddcc
def w196:=0xddddccccddddccccddddccccddddcccc
def w197:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w198:=0xecececececececececececececececec
def w199:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w200:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w201:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w202:=0xeeeeeeee00000000eeeeeeee00000000
def w203:=0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w204:=0xf000f000f000f000f000f000f000f000
def w205:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w206:=0xf0f00000f0f00000f0f00000f0f00000
def w207:=0xf0f3f0f3f0f0f0f0f0f3f0f3f0f0f0f0
def w208:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w209:=0xf0fbf0fbfafafafaf0fbf0fbfafafafa
def w210:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w211:=0xf2faf2faf2faf2faf2faf2faf2faf2fa
def w212:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w213:=0xf3f3f0f0f0f0f0f0f3f3f0f0f0f0f0f0
def w214:=0xf8fbf8fbfafafafaf8fbf8fbfafafafa
def w215:=0xfaf8faf8faf8faf8faf8faf8faf8faf8
def w216:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w217:=0xff003300ff003300ff003300ff003300
def w218:=0xff00ffccff00ffccff00ffccff00ffcc
def w219:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w220:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w221:=0xff33ff33ff00ff00ff33ff33ff00ff00
def w222:=0xff44ffff44444444ff44ffff44444444
def w223:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w224:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w225:=0xffaaffaa00000000ffaaffaa00000000
def w226:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w227:=0xffccff00ffccff00ffccff00ffccff00
def w228:=0xffccff00ffffff00ffccff00ffffff00
def w229:=0xffccffcc00000000ffccffcc00000000
def w230:=0xfffafffafffafffafffafffafffafffa
def w231:=0xffff000affff000affff000affff000a
def w232:=0xffff000cffff000cffff000cffff000c
def w233:=0xffff00a0ffff00a0ffff00a0ffff00a0
def w234:=0xffff3300ffff3300ffff3300ffff3300
def w235:=0xffff3333ffff0000ffff3333ffff0000
def w236:=0xffff444444444444ffff444444444444
def w237:=0xffffaaaa00000000ffffaaaa00000000
def w238:=0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w239:=0xffffcc00ffffff00ffffcc00ffffff00
def w240:=0xffffcccc00000000ffffcccc00000000
def w241:=0xffffffaaeeeeeeaaffffffaaeeeeeeaa
def s1_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,7,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w192,w1],[1,3]),([w0,w210],[1,3,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w8,w0,w1],[2,3,1,5,0]),([w0,w1,w11],[2,3,4]),([w0,w7,w1],[4,5,2]),([w35,w0,w1],[4,5,3,1,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w2,w0,w1],[1,2,6,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w106,w1],[1,2]),([w2,w176],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w2,w54,w1],[1,2,3,4,6,0]),([w72,w2,w1],[1,5,3]),([w2,w7,w1],[3,4,1]),([w13,w2,w1],[3,4,7,2,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w2,w0,w1],[1,2,4,6,8,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w2,w0,w1],[1,2,4,3])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x7f207f207f207f207f207f207f207f2
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[2,0,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[3,0,1])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=2) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (1,[(3,0,1),(3,3,2)]))) (RN (RL (1,[(1,0,1)])) (RL (1,[(3,1,2)])))) (RN (RN (RL (0,[])) (RL (0,[(1,0,2)]))) (RL (1,[(3,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,1,2)]))) (RL (0,[(2,0,1)]))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(2,0,2)]))) (RL (0,[(2,0,1),(1,3,2)])))))
def s4_t : Tabs := (13,19,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (1,3)) (RL (9,13))) (RL (9,12))) (RN (RL (4,0)) (RL (8,2)))) (RN (RN (RN (RL (1,0)) (RL (10,12))) (RL (5,12))) (RN (RL (5,13)) (RL (9,11))))) (RN (RN (RN (RN (RL (10,11)) (RL (9,3))) (RL (6,2))) (RN (RL (8,0)) (RL (9,0)))) (RN (RN (RL (8,12)) (RL (7,3))) (RN (RL (6,3)) (RL (10,2)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w2,w0,w1,w79],[1,2,10,4,9,3,27,20,21]),([w2,w0,w1,w108],[3,1,5,4,28,8,2,20,22]),([w8,w0,w1,w108],[1,5,6,3,28,8,2,4]),([w8,w0,w1,w79],[1,10,4,2,9,3,16,27]),([w8,w0,w11,w3],[1,6,9,8,5,10,13,4,21])]
noncomputable def s4_D3:=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w2,w0,w1,w3,w23],[3,1,2,15,4,9,19,7,5,20]),([w161,w2,w0,w1,w3],[17,5,3,6,29,2,7,11,22]),([w26,w2,w0,w1,w3],[12,4,1,2,6,3,7,14,13,31,21]),([w8,w2,w0,w1,w3],[6,1,7,26,20,12,25,0]),([w2,w0,w1,w3,w30],[1,5,4,2,7,9,11,3,10,18,6,30,21]),([w46,w2,w0,w1,w3],[4,5,3,7,32,2,6,8,14,22]),([w0,w1,w11,w3],[1,6,11,24,9,3,8,2,23,5,20,0]),([w2,w0,w1,w11,w3],[1,6,7,24,23,20,5,0]),([w86,w2,w0,w1,w3],[3,1,2,15,5,4,8,10,7,20]),([w8,w0,w1,w3],[1,6,3,2,4,26,5,20,8,25,0])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
noncomputable def s4_G5x0:=[([w2,w0,w1,w3],[3,21,5,6,7,1,12,2,4,20,22,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,10,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w159,w0],[1,3,2]),([w94,w1],[1,3,2])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w22,w0,w1],[1,5,7,3,2,0]),([w25,w0,w1],[1,8,2]),([w36,w0,w1],[2,4,3,5,1,0]),([w13,w0,w1],[2,6,1])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w2,w0,w1],[9,10,6,7,4,8,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x6060606060606060606060606060606
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,7,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (1,4))) (RN (RL (2,6)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (1,5))) (RL (2,0)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w8,w33],[1,2]),([w11,w43],[1,2])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w8,w0,w1],[4,1,2,5,3,0]),([w0,w1,w11],[4,5,2,1,3,0]),([w2,w1,w43],[1,2,3,6,0]),([w33,w2,w1],[1,2,3,5,0])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w2,w0,w1],[1,4,3,6,2,7,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x6e606e606e606e606e606e606e606e6
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[2,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s5_B s5_L rfl,mkSlice (w:=8) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(3,0,1)]))) (RN (RL (0,[(0,0,1),(3,3,2)])) (RL (0,[(0,0,2)])))) (RN (RN (RL (0,[])) (RL (0,[(0,0,2),(3,3,1)]))) (RN (RL (0,[(0,0,1)])) (RL (0,[(3,0,2)])))))
def s7_t : Tabs := (8,19,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RL (9,13)) (RL (5,0))) (RL (9,8))) (RN (RL (2,3)) (RL (7,4)))) (RN (RN (RN (RL (2,0)) (RL (6,0))) (RL (1,3))) (RN (RL (7,15)) (RL (1,4))))) (RN (RN (RN (RN (RL (5,13)) (RL (2,4))) (RL (10,14))) (RN (RL (7,3)) (RL (10,11)))) (RN (RN (RL (1,0)) (RL (6,4))) (RN (RL (5,4)) (RL (6,14)))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w36,w7,w1,w3],[6,7,1,2,4,13,8,9]),([w2,w198,w1,w3],[4,6,2,3,10,5,9,1,20]),([w2,w0,w197,w3],[4,1,2,6,5,7,8,9]),([w94,w2,w1,w3],[4,3,1,2,5,6,13,9,20,22]),([w144,w0,w1,w3],[4,1,13,7,2,5,8,3,25]),([w0,w106,w1,w3],[4,3,6,1,7,5,2,8,20]),([w138,w2,w0,w3],[8,14,1,6,11,2,7])]
noncomputable def s7_D3:=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w2,w54,w0,w1,w3],[4,2,7,1,5,8,9,12,6,18,3,26,0]),([w36,w2,w0,w1,w3],[1,2,6,7,4,5,11,3,8,9,0]),([w2,w0,w7,w1,w3],[1,2,10,5,11,4,14,3,7,6,21,20,0]),([w35,w2,w0,w1,w3],[6,2,1,7,5,4,11,3,13,10,14]),([w13,w2,w0,w1,w3],[1,2,10,4,11,5,3,13,9,7,6,21,20]),([w25,w2,w0,w1,w3],[3,2,12,5,1,9,8,10,17,7,6,21,20]),([w33,w2,w0,w1,w3],[4,2,5,1,12,3,6,8,9,19,7,27,20]),([w2,w0,w1,w43,w3],[4,2,5,6,12,10,9,18,3,7,1,21,20]),([w22,w2,w0,w1,w3],[3,2,5,10,9,8,1,15,12,7,23,20,0]),([w8,w2,w0,w1,w3],[3,2,11,10,16,4,1,8,17,12,24,20]),([w72,w2,w0,w1,w3],[4,2,8,7,5,6,12,1,9,3,19,10]),([w2,w0,w1,w11,w3],[3,2,11,1,16,6,15,8,4,10,21,20])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0:=[([w2,w0,w1,w3],[4,20,3,10,1,5,21,11,8,12,0])]
noncomputable def s7_D5:=(BL s7_G5x0)
theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,5,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0:=[([w2,w183],[1,2]),([w160,w0],[1,2])]
noncomputable def s8_D1:=(BL s8_G1x0)
theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := rfl
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0:=[([w33,w2,w0],[1,2,5,3,0]),([w2,w54,w0],[1,2,4]),([w22,w2,w0],[3,4,2]),([w8,w2,w0],[3,4,1,5,0])]
noncomputable def s8_D2:=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w2,w0,w1],[1,2,3,4,5,0])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x28282828282828282828282828282828
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,8,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D0 : BTree StP := BL []
theorem s9_I0 : LevelNT true s9_T 0 s9_D0 := levelEmpty
noncomputable def s9_G1x0:=[([w36,w22],[1,4,2]),([w8,w35],[1,3])]
noncomputable def s9_D1:=(BL s9_G1x0)
theorem s9_C1x0 : K true s9_T s9_t 0 s9_D0 s9_G1x0 = true := rfl
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := (LL s9_B s9_W s9_I0 s9_C1x0)
noncomputable def s9_G2x0:=[([w22,w2,w0],[3,4,1,2,0]),([w8,w2,w0],[4,3,2,1,0]),([w36,w2,w1],[3,4,1,2,5,0]),([w35,w2,w1],[3,4,2,1,6,0])]
noncomputable def s9_D2:=(BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0:=[([w2,w0,w1],[1,2,3,7,4,8,0])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 63 (rfl)
def s10_T : Nat := 0x2ee02ee02ee02ee02ee02ee02ee02ee0
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,3,1]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s10_B s8_B s8_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,mkSlice (w:=4) s10_B s3_B s3_L rfl,mkSlice (w:=8) s10_B s3_B s3_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,1,2),(3,3,0)]))) (RL (0,[(0,0,2)]))) (RN (RL (1,[])) (RL (0,[(2,0,2)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(2,1,2)]))) (RL (0,[(2,0,2),(3,3,1)]))) (RN (RL (0,[])) (RL (0,[(0,1,2)])))))
def s10_t : Tabs := (10,12,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (5,4)) (RL (13,14))) (RL (10,8))) (RN (RN (RL (5,1)) (RL (10,14))) (RL (6,14)))) (RN (RN (RN (RL (6,4)) (RL (5,3))) (RL (9,1))) (RN (RN (RL (9,8)) (RL (13,15))) (RL (6,2))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w2,w182,w0,w3],[1,2,4,5,3,13,21]),([w2,w0,w193,w1],[1,2,4,3,6,18,13])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0:=[([w2,w54,w0,w1,w3],[1,6,7,5,4,2,8,10,3,17,15]),([w2,w0,w204,w1,w3],[1,2,12,4,5,14,13,16,15]),([w10,w2,w0,w1,w3],[3,1,4,2,14,6,8,13,22,0]),([w2,w55,w0,w1,w3],[1,3,11,2,4,14,7,20,15]),([w72,w2,w0,w1,w3],[6,1,4,7,5,13,3,14,19,0])]
noncomputable def s10_D4:=(BL s10_G4x0)
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
noncomputable def s10_G5x0:=[([w2,w0,w1,w3],[1,2,3,6,7,15,5,14,8,9,13,16,0])]
noncomputable def s10_D5:=(BL s10_G5x0)
theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 5 (rfl)
def s11_T : Nat := 0xaa80aa80aa80aa80aa80aa80aa80aa8
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s11_B s1_B s1_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0x6e006e006e006e006e006e006e006e
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s12_B s6_B s6_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s12_t : Tabs := (1,0,s12_C.map (mkCut true s12_Z),RE,RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D3 : BTree StP := BL []
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := levelEmpty
noncomputable def s12_G4x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s12_D4:=(BL s12_G4x0)
theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchT s12_B s12_I4 5 (rfl)
def s13_T : Nat := 0xaee0aee0aee0aee0aee0aee0aee0aee0
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s13_B s5_B s5_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s13_D4:=(BL s13_G4x0)
theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchT s13_B s13_I4 5 (rfl)
def s14_T : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee0
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s9_B s9_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s14_D4:=(BL s14_G4x0)
theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchT s14_B s14_I4 5 (rfl)
def s15_T : Nat := 0x6eee60006eee60006eee60006eee60
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,6,[2,0,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[2,1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[4,2,0,1]),(0x55555555555555555555555555555555,5,[1,2,3,4]),(0x88888888888888888888888888888888,4,[3,2,4]),(0xff000000ff000000ff000000ff0000,4,[0,1,2]),(0xff000000ff000000ff000000ff,4,[2,0,1]),(0x22222222222222222222222222222222,4,[2,3,4]),(0xf0f00000f0f00000f0f00000f0f0,4,[3,0,1]),(0xf0f00000f0f00000f0f00000f0f00000,4,[0,1,3]),(0x3030303030303030303030303030303,4,[0,3,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xffff0000ffff0000ffff0000ffff,5,[3,2,0,1]),(0x33333333333333333333333333333333,5,[0,2,3,4]),(0x5050505050505050505050505050505,4,[1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s15_B s4_B s4_L rfl,mkSlice (w:=1) s15_B s4_B s4_L rfl,mkSlice (w:=4) s15_B s7_B s7_L rfl,mkSlice (w:=0) s15_B s10_B s10_L rfl,mkSlice (w:=0) s15_B s11_B s11_L rfl,mkSlice (w:=3) s15_B s2_B s2_L rfl,mkSlice (w:=16) s15_B s8_B s8_L rfl,mkSlice (w:=0) s15_B s9_B s9_L rfl,mkSlice (w:=1) s15_B s1_B s1_L rfl,mkSlice (w:=4) s15_B s5_B s5_L rfl,mkSlice (w:=20) s15_B s6_B s6_L rfl,mkSlice (w:=0) s15_B s9_B s9_L rfl,mkSlice (w:=16) s15_B s12_B s12_L rfl,mkSlice (w:=0) s15_B s13_B s13_L rfl,mkSlice (w:=0) s15_B s11_B s11_L rfl,mkSlice (w:=0) s15_B s9_B s9_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (15,[])) (RL (16,[]))) (RN (RL (8,[])) (RL (4,[(1,1,2)])))) (RN (RN (RL (3,[])) (RL (3,[(0,2,3)]))) (RN (RL (7,[])) (RL (0,[(2,0,2)]))))) (RN (RN (RN (RL (2,[])) (RL (0,[(3,2,3)]))) (RN (RL (4,[])) (RL (0,[(1,0,2)])))) (RN (RN (RL (10,[])) (RL (3,[(0,1,2)]))) (RN (RL (5,[])) (RL (1,[(3,2,3)])))))) (RN (RN (RN (RN (RL (12,[])) (RL (14,[]))) (RN (RL (0,[])) (RL (2,[(0,0,1)])))) (RN (RN (RL (13,[])) (RL (2,[(1,0,2)]))) (RN (RL (6,[])) (RL (1,[(1,2,3)]))))) (RN (RN (RN (RL (11,[])) (RL (0,[(1,2,3)]))) (RN (RL (1,[])) (RL (2,[(1,1,2)])))) (RN (RN (RL (9,[])) (RL (5,[(1,0,1)]))) (RL (1,[(1,0,2)]))))))
def s15_t : Tabs := (31,34,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RN (RL (6,7)) (RL (14,30))) (RL (21,25))) (RN (RL (10,8)) (RL (18,2)))) (RN (RN (RL (5,7)) (RL (19,27))) (RN (RL (5,4)) (RL (5,29))))) (RN (RN (RN (RL (5,1)) (RL (10,2))) (RN (RL (9,8)) (RL (19,3)))) (RN (RN (RL (6,4)) (RL (22,26))) (RN (RL (17,16)) (RL (21,23)))))) (RN (RN (RN (RN (RN (RL (11,3)) (RL (22,23))) (RL (11,7))) (RN (RL (17,25)) (RL (11,27)))) (RN (RN (RL (18,16)) (RL (13,29))) (RN (RL (9,25)) (RL (15,23))))) (RN (RN (RN (RL (17,1)) (RL (9,1))) (RN (RL (6,2)) (RL (21,29)))) (RN (RN (RL (19,23)) (RL (18,26))) (RN (RL (15,7)) (RL (22,30))))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D5 : BTree StP := BL []
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := levelEmpty
noncomputable def s15_G6x0:=[([w2,w0,w1,w3,w115],[35,48,2,1,38,41,46,44,37]),([w2,w0,w1,w3,w226,w4],[35,22,43,4,9,6,3,16,1,32,62,40,36,52,51]),([w24,w2,w0,w3,w115],[35,48,2,13,4,38,7,1,9,41,40,37]),([w2,w0,w1,w3,w80,w4],[5,12,4,6,28,50,14,45,16,51,9,27,56,52,44,40,36]),([w16,w36,w2,w0,w1,w3,w4],[8,7,13,3,2,14,15,6,20,26,10,4,1,5,11,18,29,45,49,53]),([w36,w2,w0,w1,w3,w4,w14],[3,8,21,14,13,7,11,10,26,9,1,5,15,17,30,2,4,45,49,54]),([w24,w2,w0,w3,w111],[35,47,2,13,4,38,7,1,6,42,36,37]),([w36,w2,w0,w3,w23,w4],[58,4,59,17,3,18,7,8,6,55,1,5,60,2,50]),([w2,w0,w1,w3,w111],[35,47,2,1,38,42,37,46,44,39])]
noncomputable def s15_D6:=(BL s15_G6x0)
set_option maxHeartbeats 0 in theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LL s15_B s15_W s15_I5 s15_C6x0)
noncomputable def s15_G7x0:=[([w26,w2,w0,w1,w3,w4],[35,5,4,3,39,24,6,8,46,19,49,45,43,9,23,36,40]),([w125,w2,w0,w1,w3,w4],[42,35,48,2,38,1,37,36,40]),([w31,w2,w0,w1,w3,w4],[38,1,27,8,43,39,15,3,10,20,44,11,17,36,40]),([w38,w2,w0,w1,w3,w4],[48,38,1,2,12,43,41,11,44,40]),([w24,w2,w0,w3,w4],[13,7,4,12,2,39,3,35,15,10,8,1,6,5,63,38,11,37,48,47,0]),([w36,w2,w0,w1,w3,w4],[49,35,3,4,10,16,8,9,6,14,1,5,46,45,55,0]),([w2,w0,w3,w23,w4],[13,7,25,37,18,39,4,12,23,3,1,41,5,17,42,2,61,50,36,0]),([w2,w54,w0,w1,w3,w4],[35,16,43,33,1,4,41,44,37,52,42,51,39,0]),([w2,w103,w0,w1,w3,w4],[38,47,34,21,8,43,42,11,44,36])]
noncomputable def s15_G7x1:=[([w16,w2,w0,w1,w3,w4],[48,42,12,11,9,1,2,5,3,19,20,14,39,53,36,65,0]),([w24,w2,w0,w1,w3,w4],[35,7,38,1,39,2,37,6,10,4,41,40,0]),([w22,w2,w0,w1,w3,w4],[38,16,22,45,5,6,10,57,37,46,9,41,42,0]),([w164,w2,w0,w1,w3,w4],[47,35,31,10,8,2,46,42,49,43,36,45]),([w124,w2,w0,w1,w3,w4],[48,35,5,2,3,41,46,9,43,49,40,45]),([w2,w0,w206,w1,w3,w4],[41,35,47,2,38,1,37,36]),([w2,w0,w1,w3,w4,w14],[47,41,11,1,10,12,3,24,7,5,14,36,54,39,64,40,0])]
noncomputable def s15_D7:=(BN (BL s15_G7x0) (BL s15_G7x1))
set_option maxHeartbeats 0 in theorem s15_C7x0 : K true s15_T s15_t 6 s15_D6 s15_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C7x1 : K true s15_T s15_t 6 s15_D6 s15_G7x1 = true := rfl
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := (LN (LL s15_B s15_W s15_I6 s15_C7x0) (LL s15_B s15_W s15_I6 s15_C7x1))
noncomputable def s15_G8x0:=[([w2,w0,w1,w3,w4],[13,7,12,19,25,10,14,3,11,37,9,1,46,8,44,15,6,39,18,0])]
noncomputable def s15_D8:=(BL s15_G8x0)
theorem s15_C8x0 : K true s15_T s15_t 7 s15_D7 s15_G8x0 = true := rfl
theorem s15_I8 : LevelNT true s15_T 8 s15_D8 := (LL s15_B s15_W s15_I7 s15_C8x0)
theorem s15_L : LowN true s15_R s15_T 9 := lowSearchT s15_B s15_I8 48 (rfl)
def s16_T : Nat := 0x2da02da02da02da02da02da02da02da
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,3,11)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2]),(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s5_B s5_L rfl,mkSlice (w:=0) s16_B s2_B s2_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[(3,0,1)]))) (RL (0,[])))
def s16_t : Tabs := (3,18,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RL (1,5)) (RL (9,8))) (RL (4,12))) (RN (RL (3,2)) (RL (6,12)))) (RN (RN (RL (9,11)) (RL (9,12))) (RN (RL (4,5)) (RL (7,15))))) (RN (RN (RN (RN (RL (7,5)) (RL (1,8))) (RL (4,0))) (RN (RL (1,0)) (RL (9,5)))) (RN (RN (RL (3,11)) (RL (7,2))) (RN (RL (4,2)) (RL (7,12)))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D1 : BTree StP := BL []
theorem s16_I1 : LevelNT true s16_T 1 s16_D1 := levelEmpty
noncomputable def s16_G2x0:=[([w32,w35,w1],[5,2,3,1,8])]
noncomputable def s16_D2:=(BL s16_G2x0)
theorem s16_C2x0 : K true s16_T s16_t 1 s16_D1 s16_G2x0 = true := rfl
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := (LL s16_B s16_W s16_I1 s16_C2x0)
noncomputable def s16_G3x0:=[([w2,w194,w1,w3],[6,1,4,8,13,3,19,20]),([w35,w2,w1,w220],[8,1,4,18,2,19]),([w61,w2,w1,w3],[2,5,3,1,7,4,9]),([w32,w2,w0,w1],[4,1,7,2,3,14,11,20,0]),([w35,w1,w11,w3],[4,3,2,6,8,1,14,5,0]),([w8,w35,w1,w3],[2,3,4,16,1])]
noncomputable def s16_D3:=(BL s16_G3x0)
set_option maxHeartbeats 0 in theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
noncomputable def s16_G4x0:=[([w35,w2,w1,w3],[8,4,1,13,3,2,5,21,19,0]),([w25,w2,w0,w1,w3],[2,9,4,6,1,7,10,5,12,3,19,0]),([w22,w2,w0,w1,w3],[2,15,3,4,6,7,1,5,11,10,17]),([w8,w2,w0,w1,w3],[3,4,9,2,7,6,1,10,12,0]),([w2,w0,w1,w11,w3],[2,4,9,7,1,11,6,3,10,19,20,0])]
noncomputable def s16_D4:=(BL s16_G4x0)
set_option maxHeartbeats 0 in theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
noncomputable def s16_G5x0:=[([w2,w0,w1,w3],[6,2,10,4,9,19,20,1,7,3,5,0])]
noncomputable def s16_D5:=(BL s16_G5x0)
theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_C5x0)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 5 (rfl)
def s17_T : Nat := 0x2ce02ce02ce02ce02ce02ce02ce02ce
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s3_B s3_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D2 : BTree StP := BL []
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := levelEmpty
noncomputable def s17_G3x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s17_D3:=(BL s17_G3x0)
theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_C3x0)
theorem s17_L : LowN true s17_R s17_T 4 := lowSearchT s17_B s17_I3 5 (rfl)
def s18_T : Nat := 0x8f2c80008f2c80008f2c80008f2c8
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,6,22)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0xffff0000ffff0000ffff0000ffff,5,[2,0,1,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,4,3]),(0xf0f00000f0f00000f0f00000f0f,4,[0,1,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc,3,[0,2,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s18_B s16_B s16_L rfl,mkSlice (w:=0) s18_B s13_B s13_L rfl,mkSlice (w:=1) s18_B s2_B s2_L rfl,mkSlice (w:=0) s18_B s9_B s9_L rfl,mkSlice (w:=2) s18_B s17_B s17_L rfl,mkSlice (w:=2) s18_B s3_B s3_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,2)]))) (RL (0,[(1,2,3)]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,1)]))) (RL (0,[(3,0,2)])))) (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,1),(1,0,2),(2,5,3)]))) (RL (0,[(1,0,3)]))) (RN (RN (RL (0,[(1,0,2),(2,4,1)])) (RL (1,[(3,0,1)]))) (RL (0,[(1,0,2),(2,4,3)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,1),(2,0,2)]))) (RL (0,[(2,0,3)]))) (RN (RN (RL (1,[])) (RL (0,[(2,0,1),(1,3,4)]))) (RL (0,[(2,0,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,1),(1,0,2)]))) (RL (0,[(3,0,2),(1,4,1)]))) (RN (RL (0,[(2,2,3)])) (RL (0,[(1,0,2)]))))))
def s18_t : Tabs := (23,28,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RL (9,8)) (RL (7,22))) (RN (RL (19,23)) (RL (14,4)))) (RN (RN (RL (19,18)) (RL (3,17))) (RL (6,22)))) (RN (RN (RN (RL (12,8)) (RL (19,27))) (RN (RL (3,2)) (RL (6,18)))) (RN (RN (RL (9,1)) (RL (14,30))) (RL (12,4))))) (RN (RN (RN (RN (RL (9,25)) (RL (6,5))) (RN (RL (19,17)) (RL (14,5)))) (RN (RN (RL (6,4)) (RL (14,10))) (RL (19,25)))) (RN (RN (RN (RL (9,11)) (RL (14,11))) (RN (RL (3,11)) (RL (19,26)))) (RN (RN (RL (6,2)) (RL (15,30))) (RL (19,22)))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0:=[([w143,w0,w1,w3,w4],[1,8,5,6,7,10,2,17,16,3,14]),([w0,w1,w211,w3,w4],[10,7,2,17,1,5,18,15,14,8]),([w31,w2,w1,w3,w69],[1,3,11,2,6,7,14,16,15,29,30]),([w47,w8,w0,w1,w3],[10,17,2,5,1,8,3,4,16]),([w38,w100,w1,w3,w4],[11,3,14,5,9,18,4,1,2,29]),([w8,w34,w0,w3,w4],[8,18,11,2,17,4,1,3,33]),([w47,w2,w0,w1,w23],[5,13,4,1,3,30,29,20,14]),([w85,w0,w1,w3,w4],[18,17,2,4,11,1,3,8,16]),([w162,w0,w1,w3,w4],[8,1,5,18,17,2,3,4,16]),([w2,w0,w1,w3,w232],[6,1,3,11,7,21,2,16,14,15,29]),([w2,w1,w3,w27,w69],[1,3,2,9,11,21,6,14,7,29])]
noncomputable def s18_G4x1:=[([w85,w34,w0,w3,w4],[18,2,17,4,1,5,8,3,33]),([w38,w34,w2,w3,w4],[8,1,14,10,5,6,4,3,2,29]),([w136,w0,w1,w3,w4],[18,7,10,2,17,1,16,11,3,8,14]),([w0,w1,w215,w3,w4],[4,17,2,18,1,5,16,20,8]),([w47,w33,w2,w1,w3],[1,6,2,4,11,3,29,21,47]),([w89,w0,w1,w4,w14],[1,8,6,14,5,11,3,16,24,2,29]),([w126,w2,w0,w1,w3],[11,3,1,6,15,12,21,16,30,31])]
noncomputable def s18_D4:=(BN (BL s18_G4x0) (BL s18_G4x1))
set_option maxHeartbeats 0 in theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C4x1 : K true s18_T s18_t 3 s18_D3 s18_G4x1 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LN (LL s18_B s18_W s18_I3 s18_C4x0) (LL s18_B s18_W s18_I3 s18_C4x1))
noncomputable def s18_G5x0:=[([w33,w2,w1,w3,w27,w4],[1,2,3,5,4,6,13,29,10,7,48,30,0]),([w38,w2,w1,w3,w27,w4],[1,3,14,2,11,8,10,9,29,4,6,5,7,34,0]),([w2,w0,w1,w3,w218,w4],[1,8,5,10,4,9,2,3,29,7]),([w33,w2,w0,w1,w3,w69],[1,7,11,12,3,6,30,9,15,50,31]),([w100,w0,w1,w3,w4],[29,1,2,13,18,4,8,9,12,15,5,19,0]),([w2,w0,w1,w3,w219,w4],[1,3,6,2,13,4,29,20,7,33,0]),([w89,w0,w1,w3,w4],[29,1,2,24,6,8,9,7,10,15,5,14,0]),([w58,w2,w0,w1,w3,w23],[11,21,1,6,3,15,30,20,4,9,29])]
noncomputable def s18_G5x1:=[([w34,w2,w0,w1,w3,w4],[1,12,2,13,15,4,6,35,31,0]),([w47,w2,w0,w1,w3,w4],[5,8,1,12,4,9,10,19,3,31]),([w119,w2,w0,w1,w3,w4],[1,8,11,3,2,7,10,9,6,12,29,5,14]),([w31,w33,w2,w1,w3,w4],[2,1,5,3,4,13,29,31,46,0]),([w2,w185,w0,w1,w3,w4],[1,3,13,2,7,29,20,6,14,10,33,30,0]),([w130,w2,w0,w1,w3,w4],[1,2,5,3,13,6,4,10,29,12,20,34,0]),([w38,w31,w2,w1,w3,w4],[1,3,9,11,4,2,29,8,5,31]),([w2,w0,w1,w3,w69],[1,6,9,3,15,12,13,2,11,21,30,0]),([w2,w104,w0,w1,w3,w4],[1,8,5,19,7,2,9,3,29,10])]
noncomputable def s18_G5x2:=[([w8,w0,w1,w3,w27,w4],[17,2,1,3,11,8,16,14,4,12,18,7,32,51,0]),([w2,w55,w0,w1,w4,w14],[1,8,23,2,11,22,6,14,28,16,4,12,29,0]),([w31,w2,w0,w1,w4,w14],[1,3,9,7,5,2,29,6,11,8]),([w10,w2,w0,w1,w23,w4],[1,2,5,3,13,10,6,29,4,7,20,12,19]),([w2,w0,w1,w212,w3,w4],[1,6,15,10,13,5,3,2,29,30,31,40,0]),([w31,w8,w0,w1,w3,w4],[2,17,1,11,8,3,18,12,16,7,4,26]),([w2,w0,w1,w216,w3,w4],[1,10,7,6,13,2,22,29,20,14,33,30,0]),([w34,w2,w0,w3,w4],[29,1,3,2,13,6,9,4,12,15,5,19,35,0]),([w58,w2,w0,w1,w3],[11,13,2,21,3,9,15,19,1,6,4,30])]
noncomputable def s18_G5x3:=[([w2,w0,w1,w27,w23,w4],[1,2,3,12,15,5,4,13,20,32,6,14,19,29,0]),([w47,w2,w0,w1,w3],[29,1,2,3,13,10,9,12,5,4,19,43,0]),([w2,w0,w1,w3,w4,w117],[1,8,5,6,7,10,9,29,3,14,23,34]),([w2,w0,w1,w3,w4,w234],[1,8,6,10,9,5,11,3,2,29,25,34,31]),([w8,w10,w0,w1,w3,w4],[17,2,11,1,3,8,16,4,7,18,12,26]),([w8,w55,w0,w1,w3,w4],[2,24,1,22,11,8,3,7,16,4,12,14,18,17,32,0])]
noncomputable def s18_D5:=(BN (BN (BL s18_G5x0) (BL s18_G5x1)) (BN (BL s18_G5x2) (BL s18_G5x3)))
set_option maxHeartbeats 0 in theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x1 : K true s18_T s18_t 4 s18_D4 s18_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x2 : K true s18_T s18_t 4 s18_D4 s18_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C5x3 : K true s18_T s18_t 4 s18_D4 s18_G5x3 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LN (LN (LL s18_B s18_W s18_I4 s18_C5x0) (LL s18_B s18_W s18_I4 s18_C5x1)) (LN (LL s18_B s18_W s18_I4 s18_C5x2) (LL s18_B s18_W s18_I4 s18_C5x3)))
noncomputable def s18_G6x0:=[([w86,w2,w0,w1,w3,w4],[29,1,2,32,6,4,8,30,3,16,5,15,27]),([w2,w55,w0,w1,w3,w4],[29,1,22,23,2,10,9,6,7,45,5,4,14,15,30,31,0]),([w31,w2,w0,w1,w3,w4],[29,1,3,2,9,13,4,7,42,6,5,25,15,30,31,0]),([w33,w2,w0,w1,w3,w4],[32,13,15,6,1,12,2,5,30,29,3,49,0]),([w38,w2,w0,w1,w3,w4],[30,5,19,8,1,3,10,38,12,7,11,29,9,2,0]),([w10,w2,w0,w1,w3,w4],[29,1,3,2,9,13,10,12,6,5,41,4,7,25,19,30,0]),([w18,w2,w0,w1,w3,w4],[29,1,3,30,10,4,9,36,2,5,19]),([w2,w0,w1,w3,w27,w4],[29,1,3,2,9,13,4,12,44,30,5,14,6,7,19,0])]
noncomputable def s18_G6x1:=[([w2,w0,w1,w43,w3,w4],[29,1,2,32,7,22,6,5,30,16,31,3,27]),([w8,w0,w1,w3,w4],[32,18,17,2,30,4,1,11,8,3,7,12,33,0]),([w2,w0,w1,w3,w4,w37],[29,1,3,30,7,9,10,23,39,31,2]),([w2,w0,w1,w3,w23,w4],[32,6,13,15,1,10,5,2,30,4,29,3,20,0]),([w2,w0,w1,w3,w4,w14],[30,6,5,4,9,3,1,19,11,2,37,29,8,10,0])]
noncomputable def s18_D6:=(BN (BL s18_G6x0) (BL s18_G6x1))
set_option maxHeartbeats 0 in theorem s18_C6x0 : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s18_C6x1 : K true s18_T s18_t 5 s18_D5 s18_G6x1 = true := rfl
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LN (LL s18_B s18_W s18_I5 s18_C6x0) (LL s18_B s18_W s18_I5 s18_C6x1))
noncomputable def s18_G7x0:=[([w2,w0,w1,w3,w4],[1,6,8,7,2,13,33,3,4,5,30,19,10,15,9,0])]
noncomputable def s18_D7:=(BL s18_G7x0)
theorem s18_C7x0 : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LL s18_B s18_W s18_I6 s18_C7x0)
theorem s18_L : LowN true s18_R s18_T 8 := lowSearchT s18_B s18_I7 48 (rfl)
def s19_T : Nat := 0xa325a000a325a000a325a000a325a
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4]),(0xffff0000ffff0000ffff0000ffff,6,[0,2,3,1]),(0xcc00cc00cc00cc00cc00cc00cc00cc,4,[0,4,2])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s16_B s16_L rfl,mkSlice (w:=0) s19_B s7_B s7_L rfl,mkSlice (w:=2) s19_B s2_B s2_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(2,0,1)]))) (RL (0,[(2,0,1)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(1,0,2)])))) (RN (RN (RL (0,[(2,0,2)])) (RL (0,[(2,0,1),(1,0,2),(2,5,3)]))) (RN (RL (2,[(1,0,1)])) (RL (1,[(1,0,2)]))))) (RN (RN (RN (RL (1,[])) (RL (0,[(3,1,2)]))) (RN (RL (2,[(3,1,2)])) (RL (1,[(1,0,1),(0,4,2)])))) (RN (RN (RL (0,[(3,0,2)])) (RL (0,[(1,1,2)]))) (RN (RL (1,[(1,0,1),(2,4,2)])) (RL (0,[(3,0,2),(1,4,1)])))))) (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,0,2),(0,4,1)]))) (RL (1,[(2,1,2)]))) (RN (RL (0,[(1,0,2),(2,4,3)])) (RL (1,[(1,0,1),(2,4,3)])))) (RN (RN (RL (0,[(0,0,2)])) (RL (1,[(1,1,2)]))) (RN (RL (0,[(2,0,1),(1,4,3)])) (RL (1,[(3,0,1)]))))) (RN (RN (RN (RL (0,[(1,0,2),(2,4,1)])) (RL (1,[(0,0,1)]))) (RN (RL (0,[(1,1,2),(2,4,3)])) (RL (0,[(1,0,1)])))) (RN (RN (RL (0,[(1,0,2),(2,0,1)])) (RL (1,[(2,0,2)]))) (RN (RL (1,[(2,2,3)])) (RL (0,[(2,0,2),(2,0,1)])))))))
def s19_t : Tabs := (34,40,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RN (RN (RL (12,14)) (RL (13,29))) (RL (17,16))) (RN (RL (4,0)) (RL (4,8)))) (RN (RN (RN (RL (3,11)) (RL (6,15))) (RL (17,25))) (RN (RL (13,7)) (RL (6,11))))) (RN (RN (RN (RN (RL (4,20)) (RL (1,16))) (RL (13,5))) (RN (RL (9,8)) (RL (3,7)))) (RN (RN (RN (RL (1,5)) (RL (1,2))) (RL (12,5))) (RN (RL (12,8)) (RL (3,2)))))) (RN (RN (RN (RN (RN (RL (9,25)) (RL (6,7))) (RL (19,25))) (RN (RL (6,20)) (RL (17,21)))) (RN (RN (RN (RL (4,5)) (RL (3,16))) (RL (13,28))) (RN (RL (17,20)) (RL (17,5))))) (RN (RN (RN (RN (RL (9,11)) (RL (3,15))) (RL (9,5))) (RN (RL (1,0)) (RL (13,15)))) (RN (RN (RN (RL (6,14)) (RL (12,28))) (RL (6,5))) (RN (RL (13,8)) (RL (6,2))))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0:=[([w21,w26,w24,w0],[11,6,1,17,3,24,29,7,41])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
noncomputable def s19_G4x0:=[([w128,w2,w0,w1,w3],[6,3,5,4,2,1,11,13,25,7,41]),([w8,w0,w107,w3,w4],[1,5,22,4,2,12,14,11,18,10,16,9,3]),([w8,w0,w1,w3,w68],[1,8,6,2,4,14,35,11,18,24,9,16]),([w21,w26,w0,w1,w3],[11,1,7,6,8,17,22,24,23,4,41,61,0]),([w2,w0,w1,w3,w233],[12,1,9,5,3,2,4,14,11,18,25,41]),([w21,w61,w2,w1,w3],[1,3,6,2,5,4,8,13,14,7,41]),([w21,w24,w2,w0,w3],[2,17,1,3,6,5,27,7,20,4,18,41,0]),([w21,w2,w0,w1,w109],[17,3,4,2,8,1,5,6,13,41]),([w21,w32,w2,w0,w1],[2,5,1,3,8,4,14,10,13,6,7]),([w96,w2,w0,w3,w4],[9,5,3,1,14,16,20,30,4,13,10,2,41]),([w21,w10,w2,w1,w3],[2,3,17,1,4,5,8,6,13]),([w26,w24,w0,w11,w4],[1,3,6,21,29,11,24,12,7,9,22,10,41,0])]
noncomputable def s19_G4x1:=[([w32,w61,w2,w1,w4],[6,7,5,3,1,2,4,13,20,10,14,41]),([w32,w2,w190,w1,w4],[6,7,3,2,15,39,1,4,41,42]),([w32,w10,w2,w1,w4],[6,7,3,2,5,4,1,13,9,14,41])]
noncomputable def s19_G4x2:=[([w21,w2,w0,w3,w23],[17,3,4,6,8,26,27,2,1,23,13,5,41]),([w21,w0,w1,w3,w30],[11,4,17,23,34,5,22,1,8,41]),([w25,w99,w0,w3,w4],[4,3,2,5,1,14,9,25,12,11,18,10]),([w2,w184,w1,w3,w4],[4,6,3,2,11,5,1,15,7,41]),([w21,w22,w2,w0,w3],[9,1,5,28,2,7,30,10,6,20,14,29,13]),([w21,w8,w2,w0,w3],[9,1,2,5,4,8,10,14,13])]
noncomputable def s19_G4x3:=[([w0,w1,w11,w3,w68],[4,8,6,21,11,1,2,35,38,24,9]),([w96,w0,w1,w3,w4],[12,4,5,3,16,14,11,17,1,13,10,2,41]),([w127,w2,w0,w1,w3],[12,2,1,8,15,11,4,41,14,18,25]),([w122,w21,w2,w1,w3],[5,17,6,26,7,18,8,1,13,42]),([w2,w0,w1,w3,w231],[1,9,6,8,3,4,11,13,15,5,43,41]),([w10,w2,w1,w80,w4],[12,2,3,9,4,1,5,18,14,6,41])]
noncomputable def s19_D4:=(BN (BN (BN (BL s19_G4x0) (BL s19_G4x1)) (BL s19_G4x2)) (BL s19_G4x3))
set_option maxHeartbeats 0 in theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s19_C4x1 : K true s19_T s19_t 3 s19_D3 s19_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s19_C4x2 : K true s19_T s19_t 3 s19_D3 s19_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s19_C4x3 : K true s19_T s19_t 3 s19_D3 s19_G4x3 = true := rfl
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LN (LN (LN (LL s19_B s19_W s19_I3 s19_C4x0) (LL s19_B s19_W s19_I3 s19_C4x1)) (LL s19_B s19_W s19_I3 s19_C4x2)) (LL s19_B s19_W s19_I3 s19_C4x3))
noncomputable def s19_G5x0:=[([w61,w2,w1,w11,w3,w4],[5,3,1,2,4,8,13,10,14,6,7,31,32,42,41,66,0]),([w2,w0,w11,w3,w23,w4],[1,3,6,15,7,8,2,4,12,23,14,41,13,27,10,5,26,0]),([w24,w2,w0,w11,w3,w4],[3,4,6,2,5,15,7,14,27,9,20,1,12,18,10,41,0]),([w24,w25,w2,w0,w3,w4],[3,4,2,7,5,1,12,15,27,20,6,11,18,10,41,0]),([w10,w2,w1,w11,w3,w4],[2,3,1,5,4,8,13,14,6,7,12,9,41,56,0]),([w25,w2,w0,w3,w23,w4],[4,2,20,3,8,1,7,6,9,12,11,27,10,5,26]),([w26,w2,w0,w1,w30,w4],[1,9,3,7,2,4,41,21,5,48]),([w58,w2,w0,w1,w3,w23],[12,1,6,3,2,4,8,51,11,13,15,21,43,52])]
noncomputable def s19_G5x1:=[([w21,w2,w0,w1,w3],[17,2,1,26,21,8,3,4,6,50,7,41,0]),([w26,w0,w1,w11,w3,w4],[1,22,7,8,6,11,24,14,12,23,4,10,9,2,3,41,48,0]),([w2,w0,w1,w3,w230,w4],[1,3,6,5,7,2,4,11,12,13,10,25,9,44,41,43,0]),([w2,w0,w1,w3,w223,w4],[12,1,7,3,15,11,2,4,8,10,5,71,41,43,0]),([w2,w0,w1,w109,w11,w4],[1,3,8,2,4,5,14,6,7,12,13,10,9,74,41,44,67,0]),([w2,w0,w1,w208,w3,w4],[1,6,3,8,2,4,11,13,10,9,7,36,41,44])]
noncomputable def s19_G5x2:=[([w32,w2,w0,w1,w4],[11,5,1,15,2,3,6,19,4,7,55,44,10,41,0]),([w32,w2,w0,w1,w11,w4],[1,3,8,2,5,4,6,13,14,7,11,10,15,41,44,55,0]),([w24,w2,w0,w1,w23,w4],[12,1,2,6,3,4,41,21,13,5]),([w25,w22,w2,w0,w3,w4],[4,5,3,2,1,7,14,9,25,16,28,20,30,12,11,13,10,42])]
noncomputable def s19_G5x3:=[([w8,w25,w2,w0,w3,w4],[1,5,2,3,4,8,12,6,13,10,0]),([w8,w22,w0,w1,w3,w4],[1,5,3,2,4,6,12,14,11,24,16,23,22,13,10,25,9,42]),([w2,w172,w0,w1,w3,w4],[1,7,5,2,4,40,6,12,14,37,3,9,13,10,20,41,44]),([w0,w1,w11,w3,w30,w4],[4,22,11,7,23,6,5,3,1,41,34,10,9,14,2,8,0]),([w10,w25,w2,w1,w3,w4],[2,3,1,4,8,5,13,6,9,12,7,16]),([w22,w2,w0,w11,w3,w4],[1,5,3,28,2,9,7,6,20,30,12,14,29,32,13,10,15,0]),([w8,w2,w0,w11,w3,w4],[1,5,2,3,4,8,9,14,16,32,13,10,15,42,0]),([w25,w0,w1,w11,w3,w4],[4,8,3,2,1,5,12,14,31,13,10,16,11,17,42])]
noncomputable def s19_G5x4:=[([w2,w0,w107,w1,w3,w4],[12,1,5,3,2,4,8,6,7,18,10,9,41,0]),([w156,w2,w0,w1,w3,w4],[7,8,3,1,2,5,4,15,6,13,10]),([w132,w2,w0,w1,w3,w4],[3,1,2,12,7,5,4,6,9,8,16,11,13,10,20,42,41]),([w32,w2,w0,w1,w3,w4],[6,7,3,4,2,11,15,1,5,10,44,41,0]),([w21,w2,w0,w1,w11,w3],[1,8,3,2,4,5,6,10,14,7,17,50,43,0])]
noncomputable def s19_G5x5:=[([w26,w24,w2,w0,w1,w4],[1,3,5,11,2,15,8,21,41,36,37,44,48,0]),([w8,w25,w0,w1,w3,w4],[1,8,3,2,4,5,7,9,13,10,0]),([w8,w0,w1,w3,w30,w4],[1,2,3,23,5,4,6,7,12,34,10,9,16,8]),([w26,w2,w0,w1,w3,w68],[1,9,7,8,11,53,2,21,15,54,43]),([w2,w0,w1,w3,w80,w4],[12,1,9,3,2,11,15,4,14,13,10,5,42,41,0]),([w2,w0,w1,w3,w68],[53,11,9,2,7,8,21,1,4,3,54,0]),([w2,w0,w1,w3,w79,w4],[1,9,6,3,2,11,15,4,18,5,10,19,42,41]),([w26,w8,w0,w1,w3,w4],[1,22,6,8,9,11,4,2,24,23,7,10,16,3,41,72,0]),([w10,w22,w2,w1,w3,w4],[2,3,28,5,1,9,33,12,15,13,6,7,14,11,41,0]),([w58,w2,w0,w1,w3],[51,11,2,15,1,19,12,6,3,21,26,8,52])]
noncomputable def s19_G5x6:=[([w22,w0,w1,w11,w3,w4],[1,5,3,19,12,2,6,4,24,7,22,31,10,9,11,17,0]),([w129,w2,w0,w1,w3,w4],[3,1,9,6,8,2,4,11,12,7,5,13,10,15,42,41,43,0]),([w163,w2,w0,w1,w3,w4],[9,19,2,1,3,8,4,6,7,12,14,10,15,41]),([w2,w0,w205,w1,w3,w4],[12,1,5,3,4,19,33,9,6,14,11,10,7,2,41]),([w133,w2,w0,w1,w3,w4],[3,1,12,9,5,2,4,6,7,19,14,11,18,10,25,42,41,43,0]),([w99,w2,w0,w1,w3,w4],[9,5,2,1,3,4,8,12,7,6,18,10,41,0]),([w139,w2,w0,w1,w3,w4],[6,5,2,4,3,19,1,11,7,10]),([w8,w10,w2,w1,w3,w4],[3,2,4,1,5,8,12,7,13,9,6,16])]
noncomputable def s19_D5:=(BN (BN (BN (BN (BL s19_G5x0) (BL s19_G5x1)) (BL s19_G5x2)) (BN (BL s19_G5x3) (BL s19_G5x4))) (BN (BL s19_G5x5) (BL s19_G5x6)))
set_option maxHeartbeats 0 in theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s19_C5x1 : K true s19_T s19_t 4 s19_D4 s19_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s19_C5x2 : K true s19_T s19_t 4 s19_D4 s19_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s19_C5x3 : K true s19_T s19_t 4 s19_D4 s19_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s19_C5x4 : K true s19_T s19_t 4 s19_D4 s19_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s19_C5x5 : K true s19_T s19_t 4 s19_D4 s19_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s19_C5x6 : K true s19_T s19_t 4 s19_D4 s19_G5x6 = true := rfl
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LN (LN (LN (LN (LL s19_B s19_W s19_I4 s19_C5x0) (LL s19_B s19_W s19_I4 s19_C5x1)) (LL s19_B s19_W s19_I4 s19_C5x2)) (LN (LL s19_B s19_W s19_I4 s19_C5x3) (LL s19_B s19_W s19_I4 s19_C5x4))) (LN (LL s19_B s19_W s19_I4 s19_C5x5) (LL s19_B s19_W s19_I4 s19_C5x6)))
noncomputable def s19_G6x0:=[([w26,w2,w0,w1,w3,w4],[41,2,15,11,1,7,3,64,8,57,5,0]),([w2,w0,w1,w11,w3,w4],[1,8,3,6,7,2,65,5,49,4,41,14,12,10,9,47,45,0]),([w2,w0,w1,w3,w30,w4],[41,2,9,3,1,7,11,5,69,19,4,8,68,0]),([w10,w2,w1,w3,w4],[41,2,11,56,6,3,4,1,5,8,9,7,42,0]),([w24,w2,w0,w1,w3,w4],[41,2,11,3,6,1,15,58,5,59,19,0]),([w25,w2,w0,w1,w3,w4],[4,5,2,3,1,8,12,7,47,70,11,6,9,16,10,41,49,46,0]),([w22,w2,w0,w1,w3,w4],[1,5,3,19,33,9,12,28,60,46,8,11,4,15,2,6,7,14,10,41,45,47,0]),([w8,w2,w0,w1,w3,w4],[1,19,3,2,4,5,6,9,73,45,8,15,12,7,16,10,41,46,49,0]),([w2,w0,w1,w3,w23,w4],[41,11,2,15,1,17,3,62,6,4,19,8,5,63,0])]
noncomputable def s19_D6:=(BL s19_G6x0)
set_option maxHeartbeats 0 in theorem s19_C6x0 : K true s19_T s19_t 5 s19_D5 s19_G6x0 = true := rfl
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := (LL s19_B s19_W s19_I5 s19_C6x0)
noncomputable def s19_G7x0:=[([w2,w0,w1,w3,w4],[12,1,9,8,2,42,3,43,5,4,6,7,11,15,41,10,0])]
noncomputable def s19_D7:=(BL s19_G7x0)
theorem s19_C7x0 : K true s19_T s19_t 6 s19_D6 s19_G7x0 = true := rfl
theorem s19_I7 : LevelNT true s19_T 7 s19_D7 := (LL s19_B s19_W s19_I6 s19_C7x0)
theorem s19_L : LowN true s19_R s19_T 8 := lowSearchT s19_B s19_I7 48 (rfl)
def s20_T : Nat := 0xf7272000f7272000f7272000f7272
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,4,2])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s4_B s4_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D5 : BTree StP := BL []
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := levelEmpty
noncomputable def s20_G6x0:=[([w2,w0,w1,w3,w4],[1])]
noncomputable def s20_D6:=(BL s20_G6x0)
theorem s20_C6x0 : K true s20_T s20_t 5 s20_D5 s20_G6x0 = true := rfl
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := (LL s20_B s20_W s20_I5 s20_C6x0)
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchT s20_B s20_I6 48 (rfl)
def s21_T : Nat := 0x25e025e025e025e025e025e025e025e
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s1_B s1_L rfl,mkSlice (w:=0) s21_B s2_B s2_L rfl,mkSlice (w:=0) s21_B s3_B s3_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (0,[]))) (RN (RL (1,[])) (RL (0,[(1,0,2)]))))
def s21_t : Tabs := (4,16,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RL (2,0)) (RL (1,0))) (RN (RL (4,0)) (RL (9,8)))) (RN (RN (RL (3,11)) (RL (9,5))) (RN (RL (1,5)) (RL (9,13))))) (RN (RN (RN (RL (9,11)) (RL (6,5))) (RN (RL (4,5)) (RL (6,10)))) (RN (RN (RL (2,10)) (RL (4,8))) (RN (RL (3,5)) (RL (4,12)))))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0:=[([w8,w2,w43,w3],[2,1,4,3,17]),([w135,w2,w1,w43],[9,10,15,17,18,19])]
noncomputable def s21_D3:=(BL s21_G3x0)
theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
noncomputable def s21_G4x0:=[([w2,w1,w43,w3],[10,13,4,8,1,2,3,17,14,18,20,0]),([w8,w2,w0,w1,w3],[2,4,1,3,5,7,6,12,17,0]),([w2,w0,w1,w11,w3],[1,3,2,4,7,6,8,5,11,17])]
noncomputable def s21_D4:=(BL s21_G4x0)
set_option maxHeartbeats 0 in theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
noncomputable def s21_G5x0:=[([w2,w0,w1,w3],[9,1,5,4,18,19,6,2,7,3,16,8,17,0])]
noncomputable def s21_D5:=(BL s21_G5x0)
theorem s21_C5x0 : K true s21_T s21_t 4 s21_D4 s21_G5x0 = true := rfl
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := (LL s21_B s21_W s21_I4 s21_C5x0)
theorem s21_L : LowN true s21_R s21_T 6 := lowSearchT s21_B s21_I5 5 (rfl)
def s22_T : Nat := 0x3aacc8803aacc8803aacc8803aacc88
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,2,10),(4,1,17)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,3,1,4])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s10_B s10_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D5 : BTree StP := BL []
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := levelEmpty
noncomputable def s22_G6x0:=[([w2,w0,w1,w3,w4],[1])]
noncomputable def s22_D6:=(BL s22_G6x0)
theorem s22_C6x0 : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LL s22_B s22_W s22_I5 s22_C6x0)
theorem s22_L : LowN true s22_R s22_T 7 := lowSearchT s22_B s22_I6 48 (rfl)
def s23_T : Nat := 0xa535a000a535a000a535a000a535a
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s21_B s21_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D5 : BTree StP := BL []
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := levelEmpty
noncomputable def s23_G6x0:=[([w2,w0,w1,w3,w4],[1])]
noncomputable def s23_D6:=(BL s23_G6x0)
theorem s23_C6x0 : K true s23_T s23_t 5 s23_D5 s23_G6x0 = true := rfl
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := (LL s23_B s23_W s23_I5 s23_C6x0)
theorem s23_L : LowN true s23_R s23_T 7 := lowSearchT s23_B s23_I6 48 (rfl)
def s24_T : Nat := 0x2880288028802880288028802880288
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s24_B s2_B s2_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D3 : BTree StP := BL []
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := levelEmpty
noncomputable def s24_G4x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s24_D4:=(BL s24_G4x0)
theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchT s24_B s24_I4 5 (rfl)
def s25_T : Nat := 0x822a8000822a8000822a8000822a8
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,5,21)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s25_B s21_B s21_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s25_t : Tabs := (1,0,s25_C.map (mkCut true s25_Z),RE,RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D5 : BTree StP := BL []
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := levelEmpty
noncomputable def s25_G6x0:=[([w2,w0,w1,w3,w4],[1])]
noncomputable def s25_D6:=(BL s25_G6x0)
theorem s25_C6x0 : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := rfl
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LL s25_B s25_W s25_I5 s25_C6x0)
theorem s25_L : LowN true s25_R s25_T 7 := lowSearchT s25_B s25_I6 48 (rfl)
def s26_T : Nat := 0xac80ac80ac80ac80ac80ac80ac80ac8
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,3,2]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s26_B s3_B s3_L rfl,mkSlice (w:=2) s26_B s3_B s3_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s26_t : Tabs := (2,11,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RL (9,8)) (RL (7,12))) (RL (9,1))) (RN (RN (RL (6,2)) (RL (6,14))) (RL (6,5)))) (RN (RN (RN (RL (3,2)) (RL (7,10))) (RL (9,13))) (RN (RL (3,1)) (RL (6,4))))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D2 : BTree StP := BL []
theorem s26_I2 : LevelNT true s26_T 2 s26_D2 := levelEmpty
noncomputable def s26_G3x0:=[([w31,w2,w1,w3],[1,3,6,2,13]),([w8,w0,w1,w3],[7,5,4,2,1,9,10,3,12])]
noncomputable def s26_D3:=(BL s26_G3x0)
theorem s26_C3x0 : K true s26_T s26_t 2 s26_D2 s26_G3x0 = true := rfl
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := (LL s26_B s26_W s26_I2 s26_C3x0)
noncomputable def s26_G4x0:=[([w2,w0,w1,w3],[1,8,3,6,5,11,2,4,12,13,0])]
noncomputable def s26_D4:=(BL s26_G4x0)
theorem s26_C4x0 : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_C4x0)
theorem s26_L : LowN true s26_R s26_T 5 := lowSearchT s26_B s26_I4 5 (rfl)
def s27_T : Nat := 0xac800000ac800000ac800000ac8
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,3,19)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s27_B s26_B s26_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D4 : BTree StP := BL []
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := levelEmpty
noncomputable def s27_G5x0:=[([w2,w0,w1,w3,w4],[1])]
noncomputable def s27_D5:=(BL s27_G5x0)
theorem s27_C5x0 : K true s27_T s27_t 4 s27_D4 s27_G5x0 = true := rfl
theorem s27_I5 : LevelNT true s27_T 5 s27_D5 := (LL s27_B s27_W s27_I4 s27_C5x0)
theorem s27_L : LowN true s27_R s27_T 6 := lowSearchT s27_B s27_I5 48 (rfl)
def s28_T : Nat := 0x2460246024602460246024602460246
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s28_B s2_B s2_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s28_t : Tabs := (1,0,s28_C.map (mkCut true s28_Z),RE,RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D3 : BTree StP := BL []
theorem s28_I3 : LevelNT true s28_T 3 s28_D3 := levelEmpty
noncomputable def s28_G4x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s28_D4:=(BL s28_G4x0)
theorem s28_C4x0 : K true s28_T s28_t 3 s28_D3 s28_G4x0 = true := rfl
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := (LL s28_B s28_W s28_I3 s28_C4x0)
theorem s28_L : LowN true s28_R s28_T 5 := lowSearchT s28_B s28_I4 5 (rfl)
def s29_T : Nat := 0x3ee03ee03ee03ee03ee03ee03ee03ee
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s29_B s2_B s2_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s29_t : Tabs := (1,0,s29_C.map (mkCut true s29_Z),RE,RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D3 : BTree StP := BL []
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := levelEmpty
noncomputable def s29_G4x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s29_D4:=(BL s29_G4x0)
theorem s29_C4x0 : K true s29_T s29_t 3 s29_D3 s29_G4x0 = true := rfl
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := (LL s29_B s29_W s29_I3 s29_C4x0)
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchT s29_B s29_I4 5 (rfl)
def s30_T : Nat := 0x2e002e002e002e002e002e002e002e
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := []
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  intro s hs; cases hs
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s30_t : Tabs := (0,8,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (5,4)) (RL (5,9)))) (RN (RN (RL (2,0)) (RL (1,9))) (RN (RL (2,10)) (RL (2,6))))),RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D2 : BTree StP := BL []
theorem s30_I2 : LevelNT true s30_T 2 s30_D2 := levelEmpty
noncomputable def s30_G3x0:=[([w2,w0,w1,w3],[1,2,4,5,3,6,7,8])]
noncomputable def s30_D3:=(BL s30_G3x0)
theorem s30_C3x0 : K true s30_T s30_t 2 s30_D2 s30_G3x0 = true := rfl
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := (LL s30_B s30_W s30_I2 s30_C3x0)
theorem s30_L : LowN true s30_R s30_T 4 := lowSearchT s30_B s30_I3 5 (rfl)
def s31_T : Nat := 0x3aa03aa03aa03aa03aa03aa03aa03aa
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s31_B s3_B s3_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s31_t : Tabs := (1,0,s31_C.map (mkCut true s31_Z),RE,RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D2 : BTree StP := BL []
theorem s31_I2 : LevelNT true s31_T 2 s31_D2 := levelEmpty
noncomputable def s31_G3x0:=[([w2,w0,w1,w3],[1])]
noncomputable def s31_D3:=(BL s31_G3x0)
theorem s31_C3x0 : K true s31_T s31_t 2 s31_D2 s31_G3x0 = true := rfl
theorem s31_I3 : LevelNT true s31_T 3 s31_D3 := (LL s31_B s31_W s31_I2 s31_C3x0)
theorem s31_L : LowN true s31_R s31_T 4 := lowSearchT s31_B s31_I3 5 (rfl)
def s32_T : Nat := 0x1afa00001afa00001afa00001afa
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13),(4,1,17)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4])]
theorem s32_Y : ∀ s ∈ s32_Z, SliceN true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s32_B s12_B s12_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s32_t : Tabs := (1,0,s32_C.map (mkCut true s32_Z),RE,RE)
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s32_D4 : BTree StP := BL []
theorem s32_I4 : LevelNT true s32_T 4 s32_D4 := levelEmpty
noncomputable def s32_G5x0:=[([w2,w0,w1,w3,w4],[1])]
noncomputable def s32_D5:=(BL s32_G5x0)
theorem s32_C5x0 : K true s32_T s32_t 4 s32_D4 s32_G5x0 = true := rfl
theorem s32_I5 : LevelNT true s32_T 5 s32_D5 := (LL s32_B s32_W s32_I4 s32_C5x0)
theorem s32_L : LowN true s32_R s32_T 6 := lowSearchT s32_B s32_I5 48 (rfl)
def stop_T : Nat := 0x4370700262626000437070026262600
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,10,14),(3,1,9),(4,1,17),(5,8,40)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[3,4,5,1,0]),(0x55555555555555555555555555555555,8,[5,4,1,3,2]),(0xffffffff00000000ffffffff00000000,8,[4,0,3,1,2]),(0xffff0000ffff0000ffff0000ffff0000,7,[5,3,0,2,1]),(0xff000000ff000000ff000000ff00,6,[0,5,1,2]),(0x33333333333333333333333333333333,7,[0,4,2,5,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,4,1,5,2]),(0xff00ff0000000000ff00ff,5,[4,0,2,1]),(0xffff0000ffff0000ffff0000ffff,7,[3,0,5,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,4,5,3,1]),(0x11111111111111111111111111111111,5,[5,4,2,3]),(0x22222222000000002222222200000000,4,[4,2,3]),(0xf000f000f000f000f000f000f000f00,6,[5,4,1,0]),(0xff00000000000000ff00,4,[0,2,1]),(0xff00000000000000ff000000,4,[0,2,1]),(0xf0f00000f0f00000f0f00000f0f,5,[3,5,0,1]),(0xff00000000000000ff0000,4,[0,2,1]),(0x55555555000000005555555500000000,6,[4,1,3,2]),(0x30300000303000003030000030300000,3,[0,5,3]),(0xff000000ff000000ff000000ff000000,5,[0,1,5,2]),(0xff000000ff000000ff000000ff0000,5,[5,0,2,1]),(0x11111111000000001111111100000000,4,[4,2,3]),(0xf0f00000f0f00000f0f00000f0f00000,4,[0,5,3,1]),(0x33003300330033003300330033003300,4,[0,2,4,5]),(0x30303030303030303030303030303030,5,[0,4,5,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[4,2,3,5,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSlice (w:=32) stop_B s19_B s19_L rfl,mkSlice (w:=16) stop_B s20_B s20_L rfl,mkSlice (w:=8) stop_B s21_B s21_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=8) stop_B s23_B s23_L rfl,mkSlice (w:=0) stop_B s24_B s24_L rfl,mkSlice (w:=0) stop_B s25_B s25_L rfl,mkSlice (w:=4) stop_B s27_B s27_L rfl,mkSlice (w:=0) stop_B s24_B s24_L rfl,mkSlice (w:=33) stop_B s2_B s2_L rfl,mkSlice (w:=8) stop_B s4_B s4_L rfl,mkSlice (w:=8) stop_B s2_B s2_L rfl,mkSlice (w:=24) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s11_B s11_L rfl,mkSlice (w:=16) stop_B s2_B s2_L rfl,mkSlice (w:=32) stop_B s16_B s16_L rfl,mkSlice (w:=20) stop_B s3_B s3_L rfl,mkSlice (w:=24) stop_B s28_B s28_L rfl,mkSlice (w:=16) stop_B s29_B s29_L rfl,mkSlice (w:=32) stop_B s2_B s2_L rfl,mkSlice (w:=20) stop_B s30_B s30_L rfl,mkSlice (w:=8) stop_B s31_B s31_L rfl,mkSlice (w:=4) stop_B s26_B s26_L rfl,mkSlice (w:=1) stop_B s32_B s32_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (1,[(3,2,3),(1,1,3)]))) (RL (0,[(1,0,1),(0,0,2),(1,6,3)]))) (RN (RL (0,[(2,0,3),(1,2,3),(1,0,1),(0,6,7)])) (RL (0,[(2,0,4)])))) (RN (RN (RL (2,[(2,0,2)])) (RL (1,[(0,1,3),(3,5,0),(1,2,6)]))) (RN (RL (8,[(3,1,3)])) (RL (0,[(1,1,3),(0,5,0)]))))) (RN (RN (RN (RL (2,[])) (RL (12,[(1,0,2)]))) (RN (RL (1,[(1,1,3),(2,5,2),(3,0,6)])) (RL (5,[(1,1,4)])))) (RN (RN (RL (0,[(1,3,4)])) (RL (0,[(2,3,4),(3,5,0)]))) (RN (RL (1,[(1,0,2),(2,1,3)])) (RL (0,[(1,1,4)])))))) (RN (RN (RN (RN (RL (23,[])) (RL (0,[(0,1,2)]))) (RN (RL (1,[(1,1,3),(2,5,4)])) (RL (8,[(1,0,3),(2,5,4)])))) (RN (RN (RL (0,[(2,2,3),(1,5,4)])) (RL (1,[(2,0,1),(1,5,2)]))) (RN (RL (1,[(2,0,2),(3,1,3)])) (RL (0,[(1,2,3)]))))) (RN (RN (RN (RL (4,[(1,0,2)])) (RL (0,[(2,2,3),(3,0,2)]))) (RN (RL (1,[(1,2,3)])) (RL (0,[(2,1,3)])))) (RN (RN (RL (1,[(3,1,3)])) (RL (0,[(3,0,1),(2,3,4)]))) (RN (RL (0,[(2,2,3),(0,1,5)])) (RL (0,[(0,0,3)]))))))) (RN (RN (RN (RN (RN (RL (20,[])) (RL (0,[(3,1,2),(3,5,0)]))) (RN (RL (1,[(1,1,3)])) (RL (9,[(1,0,4)])))) (RN (RN (RL (5,[(0,1,4)])) (RL (3,[(3,3,4)]))) (RN (RL (0,[(2,2,3),(2,0,1)])) (RL (1,[(2,1,2)]))))) (RN (RN (RN (RL (6,[])) (RL (1,[(2,1,3),(2,0,1)]))) (RN (RL (0,[(2,0,3),(1,2,3),(2,0,1)])) (RL (0,[(1,0,1),(2,5,3),(3,3,4)])))) (RN (RN (RL (0,[(2,2,3)])) (RL (2,[(3,1,3),(1,0,2),(2,6,3)]))) (RN (RL (2,[(2,0,2),(1,5,3)])) (RL (0,[(2,1,4)])))))) (RN (RN (RN (RN (RL (25,[])) (RL (1,[(2,1,3),(1,5,2)]))) (RN (RL (2,[(3,1,3),(3,0,2)])) (RL (0,[(1,3,4),(3,5,0)])))) (RN (RN (RL (2,[(1,0,2)])) (RL (0,[(2,3,4),(1,0,1),(0,6,2),(1,5,7)]))) (RN (RL (0,[(2,2,3),(3,0,1)])) (RL (2,[(0,0,2),(1,5,3)]))))) (RN (RN (RN (RL (3,[(1,0,4)])) (RL (1,[(2,0,1),(1,5,2),(3,4,6)]))) (RN (RL (1,[(1,1,3),(0,5,0),(1,2,6)])) (RL (2,[(1,0,3),(0,5,2)])))) (RN (RN (RL (0,[(0,0,2),(1,5,3)])) (RL (0,[(0,1,2),(2,3,4)]))) (RN (RL (0,[(2,2,3),(3,0,5)])) (RL (0,[(2,0,3),(0,5,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (0,[(0,1,3)]))) (RL (0,[(1,0,1),(0,5,2),(1,4,6)]))) (RN (RL (6,[(1,2,3),(2,5,4)])) (RL (0,[(1,3,4),(0,5,2)])))) (RN (RN (RL (2,[(0,0,2)])) (RL (1,[(0,1,3),(3,5,0)]))) (RN (RL (2,[(3,1,3),(0,0,2)])) (RL (0,[(3,1,3)]))))) (RN (RN (RN (RL (0,[])) (RL (0,[(3,0,1),(3,1,2),(1,6,3)]))) (RN (RL (1,[(1,1,3),(2,5,2),(0,0,6)])) (RL (0,[(1,3,4),(1,0,1),(2,6,3)])))) (RN (RN (RL (1,[(1,1,3),(2,5,2)])) (RL (2,[(3,1,3),(1,0,2),(3,5,6)]))) (RN (RL (0,[(1,2,3),(1,0,1),(0,5,6)])) (RL (0,[(1,1,4),(2,2,3)])))))) (RN (RN (RN (RN (RL (3,[])) (RL (2,[(3,0,2),(1,2,3)]))) (RN (RL (1,[(2,1,2),(1,5,4)])) (RL (0,[(1,3,4),(2,0,3)])))) (RN (RN (RL (3,[(1,2,4)])) (RL (6,[(2,0,2)]))) (RN (RL (0,[(2,2,3),(1,5,4),(0,0,5),(2,6,7)])) (RL (0,[(1,2,3),(0,0,1)]))))) (RN (RN (RN (RL (4,[(1,1,2)])) (RL (0,[(2,2,3),(0,1,2)]))) (RN (RL (0,[(1,0,1),(2,5,3),(0,4,6)])) (RL (2,[(1,0,3),(2,0,2)])))) (RN (RN (RL (4,[(1,1,2),(3,3,4)])) (RL (0,[(2,3,4),(0,0,2),(1,5,6)]))) (RN (RL (1,[(1,0,2),(3,1,3)])) (RL (0,[(1,0,3),(1,2,3)]))))))) (RN (RN (RN (RN (RN (RL (24,[])) (RL (1,[(3,1,3),(0,0,3)]))) (RN (RL (0,[(1,3,4),(1,0,1),(0,6,2)])) (RL (0,[(1,0,3),(2,4,5)])))) (RN (RN (RL (13,[(3,1,2)])) (RL (0,[(1,0,1),(2,5,3),(0,2,6)]))) (RN (RL (0,[(2,2,3),(1,5,4),(0,0,5)])) (RL (0,[(2,1,3),(1,2,3)]))))) (RN (RN (RN (RL (19,[])) (RL (0,[(0,0,1),(3,5,2),(1,3,6)]))) (RN (RL (1,[(1,0,2),(1,1,3),(2,6,2)])) (RL (10,[(0,0,3)])))) (RN (RN (RL (11,[(1,0,1)])) (RL (0,[(2,3,4),(1,0,1)]))) (RN (RL (1,[(2,0,2),(2,0,1),(1,6,2),(3,4,7)])) (RL (0,[(2,2,4),(0,0,2)])))))) (RN (RN (RN (RN (RL (21,[])) (RL (2,[(1,2,3),(3,5,0)]))) (RN (RL (9,[(2,1,3)])) (RL (0,[(1,3,4),(3,5,2)])))) (RN (RN (RL (22,[])) (RL (10,[(2,0,1)]))) (RN (RL (0,[(0,0,2),(1,5,4)])) (RL (0,[(1,0,3)]))))) (RN (RN (RN (RL (6,[(1,0,2)])) (RL (1,[(0,1,3),(1,5,2)]))) (RN (RL (0,[(2,2,3),(0,0,2),(1,6,3)])) (RL (0,[(1,1,3),(3,0,1)])))) (RN (RN (RL (14,[])) (RL (0,[(1,0,4),(1,2,3)]))) (RN (RL (0,[(2,2,3),(0,0,5)])) (RL (0,[(2,0,3),(1,2,3),(1,0,1)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(3,2,3),(3,1,3)]))) (RL (0,[(0,1,2),(1,5,3)]))) (RN (RL (0,[(2,0,3)])) (RL (0,[(2,0,4),(1,2,3)])))) (RN (RN (RL (4,[(3,0,2)])) (RL (0,[(2,2,3),(1,5,4),(0,0,2),(2,6,7)]))) (RN (RL (2,[(2,0,3),(1,5,4)])) (RL (0,[(1,1,3),(0,5,2)]))))) (RN (RN (RN (RL (17,[])) (RL (1,[(2,1,3),(2,0,1),(1,6,2)]))) (RN (RL (0,[(1,3,4),(0,0,2)])) (RL (0,[(1,3,4),(1,0,1)])))) (RN (RN (RL (2,[(3,1,3)])) (RL (0,[(0,0,1),(2,3,4)]))) (RN (RL (1,[(2,0,2),(1,1,3),(0,5,6)])) (RL (0,[(1,1,4),(2,5,3)])))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(0,0,2),(2,3,5)]))) (RN (RL (4,[(3,0,2),(1,4,1)])) (RL (3,[(1,1,4),(2,5,3)])))) (RN (RN (RL (0,[(1,3,4),(1,2,3)])) (RL (0,[(1,0,1),(2,5,3),(3,2,6)]))) (RN (RL (0,[(2,2,3),(2,4,5)])) (RL (1,[(1,0,2),(0,1,3)]))))) (RN (RN (RN (RL (7,[(3,2,3)])) (RL (1,[(2,0,1),(3,5,3)]))) (RN (RL (1,[(1,2,3),(2,5,4)])) (RL (0,[(1,2,3),(3,0,1),(1,1,3)])))) (RN (RN (RL (15,[])) (RL (0,[(0,0,2),(2,3,4)]))) (RN (RL (0,[(1,2,3),(3,0,1),(1,6,3)])) (RL (0,[(1,2,3),(1,0,1),(2,6,3)]))))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,1)]))) (RN (RL (1,[(2,1,3)])) (RL (0,[(1,0,3),(1,4,5)])))) (RN (RN (RL (2,[(1,2,3)])) (RL (2,[(1,0,2),(2,5,3),(1,1,6)]))) (RN (RL (1,[(2,0,2),(1,1,3)])) (RL (1,[(2,1,2),(1,0,2)]))))) (RN (RN (RN (RL (9,[])) (RL (0,[(0,0,2)]))) (RN (RL (1,[(2,0,2),(1,1,3),(2,6,2)])) (RL (7,[(2,0,2)])))) (RN (RN (RL (2,[(2,0,3)])) (RL (0,[(2,3,4),(1,0,1),(2,6,3)]))) (RN (RL (1,[(2,0,2),(0,1,3)])) (RL (0,[(2,2,4)])))))) (RN (RN (RN (RN (RL (1,[])) (RL (1,[(2,1,3),(3,5,0)]))) (RN (RL (2,[(3,1,3),(2,0,2)])) (RL (3,[(2,0,4)])))) (RN (RN (RL (2,[(2,2,3)])) (RL (0,[(1,3,4),(3,0,1)]))) (RN (RL (0,[(2,2,3),(1,5,4),(0,0,2)])) (RL (1,[(1,0,2),(1,1,3)]))))) (RN (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,1)]))) (RN (RL (0,[(2,3,4),(3,5,2),(1,4,6)])) (RL (1,[(1,1,2),(2,1,3)])))) (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(1,0,4)]))) (RN (RL (1,[(1,0,2),(1,1,3),(0,5,6)])) (RL (0,[(2,0,3),(3,5,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (1,[(1,1,2)]))) (RL (2,[(1,0,3),(1,5,2)]))) (RN (RL (2,[(3,1,3),(1,0,2)])) (RL (0,[(1,3,4),(1,0,3)])))) (RN (RN (RL (2,[(3,0,2)])) (RL (0,[(0,0,1),(3,5,2)]))) (RN (RL (0,[(2,2,3),(1,5,4),(0,0,2),(1,7,3)])) (RL (0,[(1,1,3)]))))) (RN (RN (RN (RL (8,[])) (RL (0,[(3,0,1),(3,1,2)]))) (RN (RL (0,[(2,2,3),(1,0,1),(0,5,6)])) (RL (7,[(2,0,3)])))) (RN (RN (RL (0,[(1,0,1),(0,5,2),(1,3,6)])) (RL (0,[(2,3,4),(1,0,1),(3,5,6)]))) (RN (RL (0,[(2,2,3),(0,0,1)])) (RL (0,[(1,1,4),(0,5,0)])))))) (RN (RN (RN (RN (RL (18,[])) (RL (2,[(1,0,2),(1,2,3)]))) (RN (RL (0,[(2,2,3),(3,0,2),(1,6,3)])) (RL (0,[(1,3,4),(0,5,0)])))) (RN (RN (RL (2,[(1,2,3),(2,5,4)])) (RL (1,[(1,1,3),(0,0,3)]))) (RN (RL (1,[(2,0,2),(2,1,3)])) (RL (0,[(1,2,3),(0,0,1),(1,6,3)]))))) (RN (RN (RN (RL (0,[(1,3,4),(2,2,3)])) (RL (0,[(3,1,2)]))) (RN (RL (1,[(0,0,3),(1,5,2),(3,4,6)])) (RL (0,[(1,2,3),(1,1,3),(0,6,0)])))) (RN (RN (RL (2,[(1,0,3)])) (RL (0,[(3,0,2),(2,3,4)]))) (RN (RL (1,[(2,0,2),(0,0,3),(1,6,2),(3,4,7)])) (RL (1,[(3,2,3)]))))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,0,1),(0,0,2)]))) (RN (RL (2,[(1,0,2),(2,5,4)])) (RL (5,[(3,2,4)])))) (RN (RN (RL (6,[(1,2,3)])) (RL (0,[(3,1,2),(1,5,3)]))) (RN (RL (0,[(2,2,3),(1,0,1),(2,6,3)])) (RL (0,[(0,2,3)]))))) (RN (RN (RN (RL (2,[(1,0,2),(2,5,3)])) (RL (0,[(2,2,3),(0,0,2)]))) (RN (RL (0,[(1,1,4),(2,5,3),(1,2,3)])) (RL (5,[(3,1,4)])))) (RN (RN (RL (1,[(0,1,3)])) (RL (0,[(1,3,4),(2,0,1)]))) (RN (RL (0,[(2,2,3),(3,1,2),(1,6,3)])) (RL (0,[(2,2,4),(0,0,2),(1,6,3)])))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(3,0,1),(3,5,2),(1,3,6)]))) (RN (RL (0,[(2,2,3),(0,1,2),(1,6,3)])) (RL (0,[(1,3,4),(0,0,1)])))) (RN (RN (RL (1,[(1,1,3),(0,5,0)])) (RL (0,[(2,3,4)]))) (RN (RL (0,[(1,2,3),(3,0,1)])) (RL (0,[(2,0,4),(2,2,3)]))))) (RN (RN (RN (RL (8,[(1,2,3)])) (RL (0,[(0,0,1),(1,5,3)]))) (RN (RL (11,[(3,1,2)])) (RL (1,[(1,1,2),(0,5,3)])))) (RN (RN (RL (3,[(3,2,4)])) (RL (0,[(2,0,4),(1,5,3)]))) (RN (RL (0,[(2,0,1),(0,0,2),(1,6,3)])) (RL (2,[(2,2,3),(1,0,2)]))))))))))
def stop_t : Tabs := (260,79,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (9,1)) (RL (18,0))) (RL (18,16))) (RN (RL (42,43)) (RL (58,56)))) (RN (RN (RN (RL (10,14)) (RL (17,16))) (RL (25,27))) (RN (RL (25,57)) (RL (26,27))))) (RN (RN (RN (RN (RL (18,22)) (RL (17,0))) (RL (48,32))) (RN (RL (17,19)) (RL (13,15)))) (RN (RN (RN (RL (9,11)) (RL (10,3))) (RL (50,51))) (RN (RL (21,5)) (RL (48,0)))))) (RN (RN (RN (RN (RN (RL (13,45)) (RL (10,0))) (RL (13,5))) (RN (RL (21,23)) (RL (26,30)))) (RN (RN (RN (RL (10,2)) (RL (9,0))) (RL (40,43))) (RN (RL (49,57)) (RL (13,44))))) (RN (RN (RN (RN (RL (9,8)) (RL (25,24))) (RL (48,36))) (RN (RL (21,20)) (RL (13,11)))) (RN (RN (RN (RL (41,11)) (RL (29,28))) (RL (50,54))) (RN (RL (42,34)) (RL (9,33))))))) (RN (RN (RN (RN (RN (RN (RL (41,45)) (RL (17,3))) (RL (52,54))) (RN (RL (48,16)) (RL (42,11)))) (RN (RN (RN (RL (40,56)) (RL (18,3))) (RL (40,32))) (RN (RL (40,44)) (RL (41,8))))) (RN (RN (RN (RN (RL (52,60)) (RL (13,33))) (RL (48,20))) (RN (RL (17,1)) (RL (53,22)))) (RN (RN (RN (RL (18,19)) (RL (29,30))) (RL (13,12))) (RN (RL (41,57)) (RL (17,33)))))) (RN (RN (RN (RN (RN (RL (18,2)) (RL (9,3))) (RL (21,22))) (RN (RL (41,43)) (RL (49,51)))) (RN (RN (RN (RL (10,8)) (RL (53,23))) (RL (26,56))) (RN (RL (52,22)) (RL (26,24))))) (RN (RN (RN (RN (RL (10,11)) (RL (58,34))) (RL (25,1))) (RN (RL (49,19)) (RL (40,0)))) (RN (RN (RL (40,8)) (RL (52,20))) (RN (RL (52,44)) (RL (50,34)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0:=[([w62,w13,w1,w3,w4,w17],[9,1,10,4,2,7,12,6,17,36,21,14,5,80,93]),([w62,w2,w1,w3,w4,w45],[9,14,12,1,10,3,6,2,82,8,5,4,91,83]),([w29,w19,w0,w3,w20,w4],[7,14,1,4,11,39,15,25,19,10,80,81]),([w62,w2,w1,w3,w4,w28],[9,14,12,1,4,3,6,22,2,5,88,81]),([w98,w19,w0,w214,w3,w4],[12,11,4,1,39,13,38,25,10,81,80]),([w84,w19,w0,w209,w3,w4],[12,11,4,1,39,13,38,25,10,81,80])]
noncomputable def stop_D5:=(BL stop_G5x0)
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LL stop_B stop_W stop_I4 stop_C5x0)
noncomputable def stop_G6x0:=[([w16,w93,w2,w0,w1,w3,w5],[21,2,10,17,20,4,11,7,9,91,31,80,1,158,99]),([w2,w0,w1,w3,w4,w17,w82],[13,17,11,2,4,5,7,1,20,10,6,91,150,85]),([w2,w0,w1,w3,w4,w45,w241],[28,2,1,6,15,25,8,5,3,14,91,59,7,13,82,144,83,93,0]),([w16,w48,w2,w0,w42,w3,w5],[7,38,14,4,11,2,91,25,105,15,95,138])]
noncomputable def stop_G6x1:=[([w13,w0,w1,w3,w4,w17,w83],[2,5,4,10,1,11,17,13,6,81,12,15,80,88,93,0]),([w2,w0,w1,w3,w4,w28,w118],[2,1,8,5,25,28,15,6,3,14,59,7,13,91,82,131,81,93,0]),([w95,w2,w0,w1,w3,w4,w28],[2,11,22,1,4,5,15,28,25,8,7,58,13,3,6,93]),([w2,w0,w1,w3,w4,w17,w118],[2,1,10,5,8,13,6,4,17,36,14,7,21,15,12,126,85,80,150,81,89]),([w10,w2,w0,w1,w4,w45],[91,8,1,9,83,7,10,2,22,106,24,28,89,80,144,88]),([w40,w41,w2,w0,w1,w3,w4],[2,1,5,16,8,91,13,21,82,12,26,15,80,14,81]),([w2,w0,w1,w3,w4,w83,w28],[2,6,34,25,50,15,1,9,83,3,59,88,82,93,0]),([w62,w2,w0,w1,w3,w4,w17],[8,2,5,1,4,10,11,12,17,6,88,13,14,80,81,93,0]),([w95,w2,w0,w1,w3,w4,w17],[13,34,2,5,11,22,10,1,7,6,8,92,58,88,81])]
noncomputable def stop_G6x2:=[([w2,w0,w7,w1,w3,w4,w28],[2,1,4,16,5,11,10,8,26,22,88,92,28,13,81,86]),([w2,w0,w1,w3,w4,w82],[91,17,11,13,28,23,9,1,4,29,88,2,93,92,252]),([w2,w165,w0,w1,w3,w4,w17],[13,1,2,5,8,91,21,80,14,89,12,85,15,88,95,84]),([w41,w2,w0,w7,w1,w3,w4],[9,1,10,6,2,4,3,18,8,13,26,15,36,7,14,12,21,5]),([w121,w2,w0,w1,w3,w4,w17],[13,2,5,8,1,6,4,17,20,21,36,14,18,16,126,85,92]),([w12,w2,w7,w1,w3,w4,w9],[9,15,10,3,6,18,11,14,4,26,8,89,2,13,7,5]),([w57,w40,w12,w2,w1,w3,w4],[11,2,4,3,18,5,91,8,13,88,26,14,82,97,83]),([w29,w2,w0,w20,w4,w14,w5],[7,38,1,14,31,20,118,49,50,91,4,84,138,88,95])]
noncomputable def stop_G6x3:=[([w158,w2,w0,w1,w3,w4,w45],[2,15,6,1,28,22,10,5,25,8,7,58,13,3,93]),([w29,w53,w2,w0,w3,w20,w4],[31,4,1,39,7,14,38,15,25,50,44,19,10,81,94,146])]
noncomputable def stop_G6x4:=[([w40,w12,w2,w1,w3,w4,w9],[2,16,4,11,5,3,91,8,88,26,13,14,18,97,83,82,80]),([w57,w12,w2,w7,w1,w3,w4],[11,9,4,8,3,18,15,6,26,10,14,13,88,28,2,5]),([w60,w2,w0,w3,w4,w28,w5],[8,11,4,20,22,1,7,91,17,6,105,10,88,98]),([w48,w6,w2,w42,w3,w4],[91,15,8,11,105,22,38,19,12,198,1,80,83,86]),([w18,w2,w0,w1,w56,w4,w5],[13,2,7,27,5,18,21,1,17,22,4,20,94,37,88,91]),([w12,w6,w2,w7,w1,w3,w4],[13,3,11,18,2,10,6,8,26,4,14,5,89,7,80]),([w40,w12,w6,w2,w1,w3,w4],[16,2,11,6,5,8,13,3,91,21,26,14,82,97,80]),([w2,w0,w7,w1,w3,w4,w45],[2,1,10,16,6,15,22,26,8,24,5,54,7,92,28,13,86])]
noncomputable def stop_G6x5:=[([w2,w0,w1,w3,w222,w4,w5],[13,17,2,11,22,18,5,10,1,7,20,88,4,98,101]),([w137,w2,w0,w105,w3,w4,w5],[7,1,4,31,17,22,2,20,105,37,32,86,98]),([w60,w2,w0,w3,w4,w17,w28],[8,11,4,22,6,7,105,17,20,10,1,91,88,95]),([w19,w0,w1,w3,w20,w4],[80,9,83,8,23,3,10,179,82,81,0]),([w2,w0,w1,w56,w4,w14,w5],[13,17,2,27,18,30,11,5,35,7,20,10,21,4,153,94,126]),([w40,w41,w12,w2,w1,w3,w4],[2,11,6,5,16,8,91,3,13,21,12,26,14,82,80]),([w87,w2,w0,w3,w56,w4,w5],[1,4,7,13,31,17,22,20,38,10,9,3,94,98,86]),([w18,w29,w2,w0,w20,w4,w5],[14,7,1,31,4,39,2,20,105,17,10,91,95]),([w140,w2,w0,w3,w114,w4,w5],[7,1,4,31,17,22,20,105,10,88,86,98]),([w87,w2,w0,w15,w3,w4,w5],[7,13,22,10,17,20,11,1,38,80,81,4,6,3,70]),([w29,w6,w2,w0,w3,w20,w4],[7,1,4,39,14,11,38,88,81,15,70,3,19,10,107,86,0]),([w16,w48,w2,w0,w3,w5],[105,17,20,39,2,138,7,38,4,22,9,34,3,126,158])]
noncomputable def stop_G6x6:=[([w60,w2,w0,w3,w4,w17],[91,8,11,2,3,20,48,19,4,9,14,1,22,17,10,6,34,84]),([w98,w19,w0,w1,w3,w4],[80,9,83,13,3,12,10,186,82,81,0]),([w29,w6,w2,w3,w20,w4],[118,14,38,15,7,1,39,11,10,19,203,12,22,80,179]),([w41,w12,w2,w7,w1,w3,w4],[11,2,10,6,8,4,5,3,16,13,14,26,88,12,80]),([w141,w2,w0,w3,w4,w45],[91,8,15,1,3,28,6,2,48,10,22,14,7,9,19,83,144,118]),([w60,w2,w0,w3,w4,w28],[91,8,11,4,1,22,48,3,2,9,15,28,14,7,19,10,131,105]),([w2,w0,w1,w3,w4,w82,w5],[13,17,11,2,4,5,7,91,1,20,6,10,98,96]),([w84,w19,w0,w1,w3,w4],[80,9,83,13,3,12,10,241,82,81,0]),([w153,w2,w0,w1,w3,w4,w5],[7,13,2,11,22,5,17,37,1,20,31,4,32,92,81,98,101]),([w2,w7,w1,w3,w66,w4,w9],[2,16,1,37,41,5,42,4,8,26,11,7,14,89,80,3,32])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2)) (BL stop_G6x3)) (BL stop_G6x4)) (BN (BL stop_G6x5) (BL stop_G6x6)))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LL stop_B stop_W stop_I5 stop_C6x2)) (LL stop_B stop_W stop_I5 stop_C6x3)) (LL stop_B stop_W stop_I5 stop_C6x4)) (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)))
noncomputable def stop_G7x0:=[([w6,w2,w42,w1,w3,w4],[83,2,8,12,15,18,199,19,6,1,7,9,82,91,80,94,0]),([w2,w0,w1,w3,w4,w17,w83],[83,2,12,17,9,1,10,13,3,210,82,127,15,81,88,80,0]),([w6,w150,w2,w0,w1,w3],[80,82,1,19,6,12,3,7,83,16,15,94,81]),([w2,w0,w1,w3,w4,w17,w28],[82,2,17,1,10,34,6,7,9,131,83,20,91,172,81,0]),([w16,w2,w0,w1,w3,w37,w9],[83,2,7,16,88,3,9,8,10,24,28,11,1,297,4,22,30,298,89,91,82])]
noncomputable def stop_G7x1:=[([w2,w180,w0,w1,w3,w4,w5],[88,5,4,23,13,2,3,11,6,130,7,143,259,258,15,81,92,96]),([w2,w0,w75,w1,w3,w4,w9],[83,2,7,16,88,4,3,9,8,11,1,24,28,111,201,196]),([w2,w0,w1,w3,w4,w28],[131,7,14,1,22,28,82,11,4,5,2,91,81,15,172,92,88,101,0]),([w120,w2,w0,w1,w3,w4,w17],[91,82,34,2,9,83,8,80,88,20,89,127,81,108,0]),([w34,w2,w0,w7,w3,w4,w5],[9,11,4,16,6,8,39,13,3,2,14,19,169,5,38,20,279,110,89,276,17,280,281,105,123,277,278]),([w2,w0,w7,w1,w3,w4,w17],[2,1,4,18,6,5,13,8,10,127,21,150,14,20,88,80,11,26,81,17,85,90,0]),([w13,w2,w0,w1,w3,w4,w17],[91,9,7,1,13,4,6,2,10,127,88,20,8,81,21,5,110,92,0]),([w12,w2,w0,w1,w3,w4,w9],[91,8,11,9,30,3,4,88,103,27,82,166,2,7,5,80,95,84,0]),([w6,w2,w0,w1,w3,w20,w4],[80,82,9,10,1,7,8,174,83,18,15,81,86,0]),([w41,w2,w0,w1,w3,w4],[82,163,1,2,83,7,8,9,12,13,108,99,193,92,93,81,84,88,0])]
noncomputable def stop_G7x2:=[([w16,w2,w0,w7,w1,w3,w4,w9],[2,3,18,5,24,8,15,14,42,10,26,1,30,6,4,54,7,28,13,40,89,80]),([w29,w2,w0,w3,w4,w5],[86,8,11,4,123,14,19,118,38,3,6,20,1,22,34,105,146,126,93,92,84,95]),([w16,w2,w0,w7,w1,w3,w37,w5],[2,3,5,18,11,4,1,8,21,10,30,26,42,89,6,22,36,7,14,33,13,24]),([w2,w0,w7,w1,w3,w4,w14,w9],[2,16,8,15,6,10,3,27,26,30,24,5,18,80,54,7,89,28,13,32,1,4,121,86,0]),([w18,w2,w0,w7,w1,w15,w4,w5],[2,5,1,4,27,14,13,17,37,20,26,6,80,21,81,10,36,7,12,72,3,115,85]),([w18,w13,w2,w0,w1,w15,w4,w5],[2,5,1,22,27,13,7,4,156,81,21,8,12,43,6,20,72,88,85,94,0]),([w2,w0,w1,w3,w56,w4,w5],[80,5,4,7,13,1,18,2,266,17,22,19,20,10,153,94,84,101,0]),([w34,w6,w2,w0,w3,w4],[82,86,11,14,16,4,13,3,6,15,12,35,22,80,81,97,102]),([w49,w2,w0,w3,w4,w9],[86,8,151,35,29,9,15,28,14,16,5,83,6,10,3,82,80]),([w146,w6,w2,w0,w1,w4],[80,82,1,19,6,12,3,7,83,16,15,94,84]),([w16,w2,w0,w42,w1,w3,w5],[102,81,2,17,7,20,30,84,9,25,226,225,111,90,0])]
noncomputable def stop_G7x3:=[([w6,w2,w0,w7,w1,w3,w4,w14],[2,3,8,18,13,27,10,6,26,30,21,5,80,15,36,7,89,12,32,1,4,107,86,0]),([w12,w2,w0,w7,w1,w3,w4,w5],[9,6,4,16,11,8,26,88,3,14,13,2,5,18,80,93,292,85,90,0]),([w10,w2,w0,w7,w1,w4,w14,w5],[18,2,10,8,3,11,5,27,21,6,30,26,104,1,36,7,80,33,24,4,89,86]),([w16,w6,w2,w0,w7,w1,w3,w4],[2,5,3,18,21,8,13,14,1,10,26,42,30,6,4,15,36,7,12,40,80,89]),([w2,w0,w75,w7,w1,w3,w4,w5],[2,1,4,18,3,5,10,11,8,88,26,14,13,33,21,24,42,92,93]),([w40,w12,w2,w1,w3,w4,w5],[104,5,3,19,14,26,11,16,6,4,10,130,13,91,2,80,17,170,82,103,122,0])]
noncomputable def stop_G7x4:=[([w49,w2,w0,w7,w3,w4,w5],[86,27,10,16,29,8,13,2,6,3,5,35,14,21,18,17,20,110,152,89,85,90,293,151]),([w6,w2,w1,w3,w20,w4],[82,23,174,19,15,48,10,8,83,2,12,94,81,80,0]),([w10,w2,w0,w1,w4,w14,w9],[91,8,9,16,83,11,7,2,10,106,3,1,24,28,80,88,335,86,81,0]),([w93,w2,w0,w1,w3,w4,w5],[91,94,17,5,1,13,4,7,21,20,2,18,25,100,84,80,98,101,99,0]),([w12,w2,w1,w3,w4,w9],[103,7,329,14,15,11,9,4,3,83,27,30,2,82,5,166,84,88,0]),([w6,w2,w0,w207,w3,w4],[82,86,16,1,6,8,13,83,3,15,12,55,102,80,97]),([w39,w16,w2,w0,w7,w1,w3,w5],[2,5,1,25,8,20,21,18,30,10,14,4,26,37,31,3,6,36,7,12,254,81,85]),([w39,w16,w13,w2,w0,w1,w3,w5],[2,31,9,1,4,25,30,20,7,21,18,91,37,10,3,8,12,43,81,80,112,0]),([w34,w2,w0,w3,w4,w9],[86,4,8,11,16,119,123,9,14,15,28,22,35,3,91,82,80,83]),([w57,w12,w2,w1,w3,w4],[249,8,11,4,3,28,83,15,9,27,30,103,88,16,2,5,82,84,160,0]),([w49,w10,w2,w0,w4,w5],[83,86,17,27,16,9,6,85,21,84,3,33,24,95,89]),([w12,w6,w2,w1,w3,w4],[82,183,3,11,4,8,7,9,2,83,12,16,103,165,80,84,88,0])]
noncomputable def stop_G7x5:=[([w49,w6,w2,w0,w3,w4],[82,86,16,10,12,6,8,83,3,55,15,13,32,80,84,97]),([w18,w2,w0,w1,w20,w4,w5],[82,23,49,6,2,8,84,9,27,218,20,10,1,207,81,0]),([w12,w2,w7,w1,w3,w4,w5],[13,9,11,4,16,6,8,10,3,26,110,290,14,2,21,30,17,5,18,93,88,80,27,85,90,291,103,170,0]),([w12,w13,w2,w1,w3,w4,w5],[88,4,5,23,2,11,27,16,13,30,3,7,143,261,260,12,8,93,82,80,110,103]),([w57,w12,w2,w0,w1,w3,w4],[91,8,11,16,2,4,5,30,88,7,3,27,82,103,160,84,80,0]),([w29,w2,w0,w15,w3,w20,w4,w5],[7,4,17,11,39,1,38,20,105,10,123,14,94,95,86,146]),([w12,w2,w181,w1,w3,w4,w5],[91,11,7,9,4,88,130,13,27,3,2,245,8,5,82,80,103]),([w6,w2,w0,w42,w1,w3,w4],[91,82,80,9,1,8,83,25,18,15,81,107,86]),([w12,w6,w2,w0,w1,w3,w4],[91,82,11,2,9,3,8,83,16,97,80,103,84,165,0]),([w2,w0,w1,w3,w4,w45],[106,14,5,194,7,28,1,22,2,6,205,15,83,108,92,88,101,0]),([w40,w12,w2,w0,w1,w3,w4,w5],[16,9,4,11,6,8,88,3,14,91,13,5,250,95,85,80,0]),([w48,w2,w0,w42,w3,w4,w5],[91,8,11,4,20,25,22,38,105,134,17,94,14,3,64,236,118,98,81,86,0])]
noncomputable def stop_G7x6:=[([w6,w2,w0,w1,w228,w4],[80,82,11,19,12,6,3,7,83,16,15,94,102]),([w18,w10,w2,w0,w7,w1,w4,w5],[18,2,3,5,11,4,27,8,21,6,37,14,26,10,13,40,36,7,33,24,87,81,85]),([w2,w0,w1,w15,w3,w56,w4,w5],[7,13,9,4,80,17,20,10,5,2,21,1,85,94,161,88,84,0]),([w90,w2,w1,w3,w4,w9],[80,9,108,11,12,8,167,15,5,3,14,4,30,84,87,81]),([w41,w12,w2,w1,w3,w4],[82,19,246,3,11,4,12,9,2,83,16,8,7,103,84,162,88,0]),([w29,w2,w0,w15,w3,w4,w5],[118,39,17,20,1,7,11,4,38,175,10,123,34,171,14,3,140])]
noncomputable def stop_G7x7:=[([w18,w6,w2,w0,w7,w1,w3,w4],[5,2,18,3,13,8,21,14,27,37,26,6,4,1,10,15,36,7,12,40,80,89]),([w2,w0,w7,w1,w3,w66,w4,w5],[2,1,22,3,5,31,4,8,37,16,41,26,25,78,7,93,92,60,13,32,81,85,0]),([w2,w0,w65,w3,w4,w9],[106,86,14,11,4,38,177,15,28,3,1,6,134,97,82,137]),([w6,w2,w0,w64,w1,w3,w4],[80,82,9,1,88,8,83,3,155,16,24,81]),([w6,w52,w0,w1,w3,w4],[80,82,19,1,6,12,16,8,83,15,86,92,84]),([w2,w0,w1,w3,w114,w4,w5],[82,23,2,8,10,1,49,222,9,84,223,20,93,92,81,101,0]),([w50,w2,w0,w64,w1,w3,w4],[82,23,2,8,9,83,3,88,16,24,28,48,81,80,18,119,102]),([w2,w0,w7,w1,w77,w3,w4,w5],[2,22,3,1,8,21,18,9,14,41,26,5,25,85,36,7,33,4,24,11,10,32,89,92,81,90]),([w2,w0,w7,w1,w3,w78,w4,w5],[2,1,4,5,10,31,8,13,17,20,26,81,36,14,12,88,112,92,100,89]),([w2,w0,w7,w1,w76,w3,w4,w5],[2,25,4,31,8,13,18,9,14,21,37,26,5,36,7,12,20,81,1,32,80,89,85,88]),([w13,w2,w0,w1,w3,w78,w4,w5],[9,11,22,2,13,7,157,1,4,88,5,8,12,43,20,81,93,92,0]),([w13,w2,w0,w1,w76,w3,w4,w5],[2,25,4,5,31,13,7,23,18,21,37,91,8,12,9,43,20,81,102,114,88])]
noncomputable def stop_G7x8:=[([w18,w2,w0,w7,w1,w3,w4,w9],[5,18,3,2,15,8,24,14,27,37,26,6,4,1,10,54,7,28,13,40,89,80]),([w50,w2,w19,w0,w1,w3,w4],[80,82,19,10,12,9,81,2,18,16,15,3,25,94,48,83]),([w29,w2,w0,w3,w20,w4,w5],[7,1,39,38,14,4,11,49,123,118,224,175,20,84,171,10,140,105,126,138,0]),([w6,w2,w0,w1,w3,w4,w81],[80,82,1,9,6,7,8,159,3,2,83,16,24,81]),([w19,w74,w0,w1,w3,w4],[82,80,23,19,6,8,10,12,83,1,25,3,81])]
noncomputable def stop_G7x9:=[([w19,w0,w1,w15,w3,w4],[82,23,189,10,17,2,20,81,9,80,12,83,0]),([w2,w19,w0,w1,w15,w3,w4],[80,82,19,10,9,48,81,97,2,13,16,15,3,25,83,95]),([w2,w0,w1,w20,w4,w14,w5],[82,2,23,8,11,49,6,35,9,27,219,84,20,208,81,106,0]),([w6,w2,w0,w7,w1,w44,w3,w4],[2,3,8,1,37,51,18,13,41,42,25,26,4,15,80,36,7,89,14,12,21,5,6,10,32])]
noncomputable def stop_G7x10:=[([w2,w0,w7,w1,w15,w4,w14,w5],[2,30,18,8,13,11,27,5,6,10,35,20,26,104,36,17,12,21,31,4,88,80,81,294,103]),([w13,w2,w0,w1,w15,w4,w14,w5],[9,30,2,11,18,27,35,13,7,20,113,8,12,43,6,10,147,21,5,31,4,84,81,0]),([w50,w19,w0,w1,w3,w4],[82,23,182,10,2,8,81,9,12,13,80,83,16,15,0]),([w6,w101,w0,w1,w3,w4],[80,83,1,8,12,19,10,82,81,15,86,92,93]),([w6,w178,w0,w1,w3,w4],[80,82,1,19,12,6,8,83,15,81,86,92,93]),([w6,w2,w1,w3,w4,w81],[82,23,159,6,1,24,16,2,8,9,94,80,83]),([w41,w12,w2,w0,w1,w3,w4],[91,82,11,2,9,3,8,83,16,108,162,84,0]),([w6,w2,w0,w65,w3,w4],[82,86,4,14,16,11,13,3,6,15,1,39,12,29,80,97,83]),([w6,w2,w0,w213,w3,w4],[82,86,16,1,6,8,39,13,3,83,15,12,55,80,81,97])]
noncomputable def stop_G7x11:=[([w6,w170,w0,w1,w3,w4],[80,83,1,8,12,19,10,82,81,15,86,92,93]),([w6,w2,w64,w1,w3,w4],[82,23,155,24,16,10,8,2,83,9,12,80,81,94]),([w6,w2,w0,w1,w3,w239],[80,82,4,19,12,6,25,18,7,24,1,81,94,86]),([w6,w166,w0,w1,w3,w4],[80,83,8,1,12,6,19,82,15,81,86,92,93])]
noncomputable def stop_G7x12:=[([w2,w0,w7,w1,w3,w4,w17,w5],[2,1,10,5,6,4,8,13,17,20,26,81,36,14,12,21,88,103,92,89]),([w13,w2,w0,w1,w3,w4,w17,w5],[9,11,4,2,13,7,91,147,8,12,88,43,1,20,5,81,92,93,0]),([w101,w0,w1,w3,w4,w5],[80,82,19,1,12,84,20,10,93,98,101,81]),([w48,w2,w0,w3,w4,w5],[86,8,11,4,244,3,38,134,20,14,19,17,105,34,118,93,87,137,0]),([w2,w0,w1,w3,w4,w236,w5],[80,113,5,34,3,1,6,2,13,16,4,91,7,29,98]),([w2,w0,w1,w3,w4,w28,w5],[82,34,2,1,7,8,83,9,211,20,131,81,93,92,101,0])]
noncomputable def stop_G7x13:=[([w2,w0,w7,w1,w44,w3,w4,w9],[2,16,8,15,1,4,25,51,42,37,26,80,54,7,89,14,3,28,11,13,5,6,10,32,0]),([w2,w0,w1,w110,w3,w4,w9],[80,81,9,3,15,4,28,11,16,29,91,2,5,14,82,32,89,121,88]),([w53,w2,w0,w1,w3,w20,w4],[80,82,10,9,18,7,327,8,83,94,50,44,3,81,0]),([w18,w10,w2,w0,w1,w4,w9],[91,8,106,7,24,9,2,83,16,3,27,6,28,88,164]),([w2,w0,w1,w77,w3,w4,w9],[83,8,9,4,44,16,7,2,1,3,29,299,24,42,80,32,116,300,91,97,88,102]),([w52,w0,w1,w3,w4,w9],[80,9,8,1,22,6,83,15,3,28,29,82,14,7,95,88,86]),([w2,w0,w7,w65,w3,w4,w5],[134,11,104,16,4,3,86,8,13,6,55,15,39,154,89]),([w10,w52,w0,w1,w4,w5],[80,83,17,1,9,7,95,3,2,24,90,84,85]),([w2,w0,w1,w3,w66,w4,w9],[7,9,11,4,14,16,1,22,2,44,81,315,3,5,80,91,82,316,32,97,88,116,0]),([w2,w187,w0,w1,w3,w4],[82,80,19,6,12,10,7,83,84,32,94,99,93,92,96])]
noncomputable def stop_G7x14:=[([w71,w2,w0,w7,w1,w3,w4,w5],[9,1,4,25,20,8,37,26,31,13,17,5,81,2,3,36,7,14,12,32,92,89,85,114]),([w71,w13,w2,w0,w1,w3,w4,w5],[9,1,22,2,31,25,4,20,7,13,5,178,81,3,8,12,43,32,92,93,0]),([w152,w2,w0,w1,w3,w4,w5],[94,113,5,34,29,3,2,1,13,16,4,88,80,35,101,98,84]),([w2,w0,w105,w1,w3,w4,w5],[82,23,17,34,2,1,25,230,31,102,20,9,111,240,32,92,81,101,0]),([w73,w19,w0,w1,w3,w4],[80,81,20,4,1,5,7,2,6,173,14,19,93])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BL stop_G7x4) (BL stop_G7x5))) (BN (BN (BN (BN (BL stop_G7x6) (BL stop_G7x7)) (BL stop_G7x8)) (BL stop_G7x9)) (BN (BN (BL stop_G7x10) (BL stop_G7x11)) (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BL stop_G7x14)))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7)) (LL stop_B stop_W stop_I6 stop_C7x8)) (LL stop_B stop_W stop_I6 stop_C7x9)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)) (LL stop_B stop_W stop_I6 stop_C7x14)))))
noncomputable def stop_G8x0:=[([w2,w0,w7,w1,w15,w3,w4,w5],[80,9,4,10,8,13,161,94,18,5,20,21,1,26,104,36,7,17,12,122,81,96,0]),([w13,w2,w0,w1,w15,w3,w4,w5],[80,9,4,7,13,10,265,18,5,20,21,1,113,2,84,94,8,12,43,129,91,100,81,0]),([w2,w174,w0,w1,w3,w4,w5],[80,82,4,20,1,5,23,8,19,50,16,29,10,93,81,100,92]),([w6,w2,w74,w0,w1,w3,w4],[82,80,19,6,12,10,18,81,7,24,56,1,94,83,100,0])]
noncomputable def stop_G8x1:=[([w2,w73,w0,w1,w3,w4,w5],[80,82,4,20,1,5,6,8,19,109,50,86,120]),([w91,w2,w0,w1,w3,w4,w5],[80,83,17,20,1,6,85,19,12,81,94]),([w2,w0,w1,w3,w20,w4,w5],[117,7,9,4,1,140,22,84,8,106,18,11,2,10,80,49,20,5,94,0]),([w2,w0,w189,w1,w3,w4,w5],[83,17,2,20,1,9,25,94,31,7,85,12,91,19,6,133,80,101,98]),([w2,w0,w202,w1,w3,w4,w5],[80,81,17,20,1,4,5,2,6,274,7,19,89,92]),([w6,w2,w0,w1,w3,w4,w37],[83,2,7,11,3,87,9,4,16,21,6,1,33,86,24,84,80,19,89,82,107]),([w51,w2,w0,w1,w3,w4,w9],[106,23,5,310,6,8,1,80,4,3,87,133,24,15,309,11,90,82,0]),([w2,w0,w1,w3,w4,w17],[95,85,14,21,5,2,1,17,20,6,7,127,90,81,11,92,87,0]),([w2,w0,w1,w3,w4,w237,w5],[80,82,20,1,23,19,8,90,16,50,81,99,93])]
noncomputable def stop_G8x2:=[([w34,w2,w0,w3,w4,w5],[95,22,14,3,85,12,35,2,9,11,123,7,4,13,169,17,82,15,6,39,86,0]),([w2,w0,w1,w3,w4,w116,w5],[80,82,45,34,1,90,12,81,19,94]),([w51,w2,w0,w7,w1,w3,w4,w5],[80,104,18,5,6,11,3,89,53,4,21,86,8,12,13,15,128,87,0]),([w2,w74,w0,w1,w3,w4,w5],[82,80,19,18,6,17,10,12,84,1,24,56,94,81,90,99,96,87]),([w2,w0,w1,w3,w4,w14,w9],[106,14,5,28,124,15,2,91,30,27,3,317,7,334,108,32,1,4,83,80,97,87,121,86,95,84,0]),([w6,w2,w0,w1,w15,w3,w4],[82,2,10,23,17,18,19,231,81,97,80,100,9,83,87,0]),([w18,w2,w0,w1,w15,w4,w5],[84,2,17,20,81,215,85,27,23,9,12,214,115,100,0]),([w2,w0,w7,w1,w3,w4,w37,w5],[80,9,11,122,3,89,19,4,5,41,2,6,1,18,8,33,24,86,104,87,128,0]),([w16,w6,w2,w0,w1,w3,w4],[82,23,188,3,83,8,2,9,84,16,12,13,6,15,1,10,40,88,81,112,187,0]),([w39,w6,w2,w0,w1,w3,w4],[83,2,17,1,13,25,9,6,80,97,31,7,19,91,99,18,82,87,86,107,0]),([w10,w2,w0,w1,w4,w14,w5],[83,2,7,3,95,11,17,27,9,85,33,21,336,84,1,24,31,80,88,87,81,0]),([w12,w2,w1,w3,w4,w5],[95,85,21,14,3,11,2,9,6,130,7,17,90,103,82,27,96,0])]
noncomputable def stop_G8x3:=[([w2,w0,w1,w3,w4,w37,w9],[108,2,7,1,3,87,139,5,24,6,44,4,16,86,83,106,28,80,89,121,0]),([w16,w2,w0,w7,w1,w3,w4,w5],[104,5,18,14,21,26,3,1,30,149,253,20,42,10,80,88,6,4,2,17,11,40,89,81,112,0]),([w39,w2,w0,w7,w1,w3,w4,w5],[94,9,1,122,20,17,18,19,4,25,2,5,80,31,6,3,36,7,12,29,48,128,86,110,0]),([w16,w13,w2,w0,w1,w3,w4,w5],[88,5,18,176,21,149,1,2,264,30,7,157,84,13,4,8,82,3,15,40,92,91,112,0]),([w39,w13,w2,w0,w1,w3,w4,w5],[91,80,9,31,4,20,25,18,21,2,5,3,8,12,81,43,94,88,85,96,0]),([w134,w2,w0,w1,w15,w3,w4,w5],[80,84,9,17,20,10,81,217,8,117,7,1,88,85,86])]
noncomputable def stop_G8x4:=[([w49,w2,w0,w3,w4,w5],[95,85,14,21,18,2,9,27,7,17,35,152,90,3,151,82,15,86,0]),([w2,w0,w1,w15,w3,w113,w4,w5],[80,84,9,20,17,12,10,190,81,97,2,3,1,85]),([w2,w0,w7,w1,w3,w4,w14,w5],[104,18,2,14,21,3,9,6,289,148,122,20,80,26,27,288,17,32,1,4,89,81,103,110,0]),([w13,w2,w0,w1,w3,w4,w14,w5],[88,5,23,113,18,19,2,148,262,27,147,80,8,3,15,32,1,4,84,82,124,143,86,0]),([w2,w0,w1,w3,w225,w4,w5],[80,85,5,23,19,17,20,29,1,81,4,100]),([w2,w0,w1,w3,w229,w4,w5],[83,95,17,2,12,117,9,7,80,13,81,85,1,93,90]),([w2,w0,w1,w3,w112,w4,w5],[80,83,17,20,1,85,55,95,81,87,94])]
noncomputable def stop_G8x5:=[([w2,w168,w0,w1,w3,w4,w5],[80,85,5,23,19,17,20,1,29,6,81,4]),([w6,w97,w0,w1,w3,w4],[9,1,4,185,6,19,12,83,10,7,48,109,16,2,23,11,97,82,3,5,120,96])]
noncomputable def stop_G8x6:=[([w16,w2,w0,w1,w3,w37,w5],[83,2,7,3,302,1,17,85,9,33,21,30,84,301,22,24,90,88,0]),([w16,w2,w0,w1,w3,w4,w9],[111,14,5,119,24,23,191,112,28,1,192,2,30,3,6,4,11,40,80,83,84,88,0]),([w6,w2,w186,w0,w1,w3,w4],[82,80,19,1,6,12,83,3,7,16,15,61,94,90,81,0]),([w51,w6,w2,w0,w1,w3,w4],[82,23,1,5,3,87,6,8,16,4,80,13,90,86,15,12,53,11,107,89,83,0]),([w50,w6,w2,w0,w1,w3,w4],[82,2,10,23,19,206,18,1,12,94,81,8,24,63,9,83,100,80,109,125,0]),([w39,w16,w2,w0,w1,w3,w5],[84,17,20,2,25,81,227,30,9,31,7,85,12,228,37,90,112,0]),([w6,w19,w0,w1,w3,w4,w5],[80,83,1,9,7,12,6,19,129,81,3,82,93,86])]
noncomputable def stop_G8x7:=[([w92,w2,w0,w1,w3,w4,w5],[80,82,45,34,1,6,12,81,83,19,94,87]),([w50,w2,w0,w1,w3,w4,w5],[82,332,23,10,19,1,2,125,12,94,81,8,84,20,3,9,93,92,117,0]),([w123,w6,w2,w0,w1,w3,w4],[82,2,1,19,6,12,9,91,25,8,83,42,18,80,24,61,109,99,81,86,107,108,94,0]),([w6,w2,w0,w1,w3,w4,w14],[82,19,3,12,2,6,10,9,7,91,83,16,8,15,181,32,1,84,163,80,124,109,87,107,86,81,0]),([w12,w2,w0,w1,w3,w4,w5],[95,85,14,3,5,7,11,27,2,90,130,103,82,17,92,88,96,0]),([w2,w0,w75,w1,w3,w4,w5],[83,95,4,2,7,3,17,9,33,21,84,220,99,24,87,88,92,0]),([w2,w0,w42,w1,w3,w4,w5],[133,7,9,1,90,247,14,11,80,25,20,248,84,2,4,102,5,111,0])]
noncomputable def stop_G8x8:=[([w145,w2,w0,w1,w3,w4,w5],[82,84,3,2,9,17,87,10,13,16,86,81,12,19,15,89,80]),([w6,w97,w0,w1,w3,w4,w5],[80,82,1,19,23,6,12,81,83,120,97,96,89]),([w10,w2,w0,w1,w3,w4,w9],[7,9,4,14,80,3,83,11,10,2,106,24,125,86,28,5,89,84,121,108,95,87,88,0]),([w2,w0,w1,w3,w224,w4,w5],[80,142,11,9,12,16,19,35,27,85,92,79,15,137,101,102,93])]
noncomputable def stop_G8x9:=[([w2,w0,w7,w1,w3,w27,w4,w5],[80,104,18,5,4,3,275,11,41,22,168,21,15,26,89,87,110,0]),([w6,w2,w0,w7,w1,w3,w4],[80,9,4,6,16,107,10,8,19,1,13,5,89,18,92,15,12,87,0]),([w2,w0,w1,w3,w66,w4,w5],[142,2,1,7,3,5,4,31,239,17,60,41,85,238,102,44,32,116,92,0])]
noncomputable def stop_G8x10:=[([w2,w0,w7,w1,w44,w3,w4,w5],[104,51,25,57,41,1,26,135,4,287,42,37,16,20,11,116,2,17,5,6,10,80,32,89,81,114,0]),([w2,w0,w7,w1,w3,w67,w4,w5],[80,104,5,52,6,1,16,3,94,19,47,4,36,8,7,12,29,18,128,86]),([w13,w2,w0,w1,w44,w3,w4,w5],[116,9,176,71,25,1,41,4,135,257,2,5,18,178,21,81,8,102,23,15,51,6,32,88,114,136,0]),([w13,w2,w0,w1,w3,w67,w4,w5],[80,113,5,3,4,52,6,1,268,7,8,12,13,43,16,81,96,94,86,91,0]),([w46,w2,w0,w1,w3,w4,w9],[80,9,10,16,44,273,15,35,3,14,5,27,81,141,7,28,119,84,108,111]),([w2,w0,w1,w110,w3,w4,w5],[81,102,135,13,3,323,9,23,11,85,14,19,15,84,80,90,0]),([w18,w10,w2,w0,w1,w4,w5],[84,7,3,2,81,85,9,27,33,19,91,17,337,95,24,0]),([w147,w2,w0,w1,w4,w5],[85,21,5,14,18,80,3,4,87,1,86,17,20,12,2,19,89,100,81]),([w2,w0,w1,w77,w3,w4,w5],[84,8,9,3,81,304,85,23,2,33,21,303,17,24,90,102,1,116,0]),([w2,w0,w1,w217,w3,w4,w5],[102,81,2,17,87,9,3,21,85,16,11,86,33,84,19,24,90,89,80]),([w52,w0,w1,w3,w4,w5],[95,85,21,8,80,9,16,6,1,12,2,20,90,96,87,92,0]),([w2,w0,w1,w3,w78,w4,w5],[81,95,17,20,2,84,9,7,112,12,221,99,92,87,0]),([w2,w0,w1,w76,w3,w4,w5],[84,7,12,9,114,212,2,85,8,13,25,233,102,90,31,81,0])]
noncomputable def stop_G8x11:=[([w2,w0,w7,w1,w3,w4,w9],[80,9,4,3,6,18,121,10,76,8,15,5,89,1,28,13,87,0]),([w6,w46,w2,w0,w1,w3,w4],[80,9,81,10,12,19,319,16,35,5,92,15,82,14,75,27,89,285]),([w18,w2,w0,w1,w3,w4,w9],[106,14,5,24,115,28,108,91,2,3,27,202,7,1,10,4,40,81,164,95,84,0]),([w6,w2,w19,w0,w1,w3,w4],[80,9,11,4,13,83,6,25,109,29,3,82,10,19,97,107,86,0]),([w10,w46,w2,w0,w1,w4,w5],[80,84,9,16,10,33,35,11,14,1,23,3,4,19,24,29,93,100,87,86]),([w2,w0,w191,w1,w3,w4,w5],[82,47,17,23,10,1,333,3,19,80,125,12,81,93,83,90,99,84]),([w2,w167,w0,w1,w3,w4,w5],[80,5,19,10,16,90,8,1,13,2,89,86,92,15,22,87,84,93,102]),([w2,w104,w1,w3,w4,w5],[95,85,14,21,5,87,2,17,1,6,80,3,90,89,96,93]),([w2,w0,w1,w3,w4,w116],[87,8,9,4,3,1,6,90,13,2,34,81,80,45,89,86,10,84,98,102]),([w2,w173,w0,w1,w3,w4,w5],[80,83,9,12,16,95,22,92,15,99,93,84]),([w2,w169,w0,w1,w3,w4,w5],[80,9,11,4,12,90,18,19,3,6,17,84,102,29,30,97,98,101])]
noncomputable def stop_G8x12:=[([w2,w0,w201,w1,w3,w4,w5],[80,85,19,5,16,12,6,1,89,22,92,15,86]),([w2,w0,w203,w1,w3,w4,w5],[89,97,1,2,5,4,92,19,6,12,82,16,10,18,86,83]),([w2,w0,w1,w227,w4,w5],[95,87,99,14,5,18,6,2,1,41,17,80,3,20,12,21,22,89]),([w154,w2,w0,w1,w3,w4,w5],[80,82,49,10,19,1,26,23,18,84,17,16,7,81,92,101,98,94]),([w52,w2,w0,w1,w3,w4,w5],[80,95,21,9,16,12,6,1,90,92,15,85]),([w51,w2,w0,w1,w3,w70,w5],[80,85,12,11,9,3,16,53,29,6,22,14,15,4,93,90,89,91,86]),([w2,w0,w1,w3,w4,w240,w5],[82,47,23,17,1,19,6,305,3,80,139,12,90,94,81]),([w2,w73,w0,w1,w3,w4],[109,2,1,5,20,10,3,82,6,19,87,14,81,86,84,173,8,90,0]),([w151,w2,w0,w1,w3,w5],[85,14,5,19,87,2,4,3,1,16,6,80,20,17,86,12,96,89,81]),([w91,w2,w0,w1,w3,w4],[85,14,19,5,80,20,4,86,17,1,2,6,12,87,89,92,98,81,96]),([w2,w0,w1,w15,w3,w20,w4,w5],[82,2,23,17,10,49,1,140,117,84,9,20,94,81,80,119,0])]
noncomputable def stop_G8x13:=[([w63,w2,w0,w1,w3,w4,w9],[80,106,5,18,28,6,3,15,1,14,7,46,69,29,22,86,121,89,82]),([w6,w19,w0,w1,w3,w4],[9,1,4,10,120,83,12,7,6,2,11,25,80,13,3,14,82,109,15,5,129,0]),([w88,w6,w2,w0,w1,w3,w4],[94,82,1,19,12,6,80,83,97,58,81,120,92]),([w2,w0,w1,w15,w4,w14,w5],[82,95,17,20,2,1,9,27,11,84,7,12,124,251,85,35,31,81,0]),([w10,w6,w2,w0,w1,w3,w4],[83,2,7,10,3,87,4,9,11,16,21,86,33,80,84,24,19,89,82,107]),([w149,w6,w2,w0,w1,w3,w4],[82,1,200,6,19,23,3,80,12,16,8,9,83,15,62,109,90,81,111,0]),([w6,w63,w2,w0,w1,w3,w4],[80,82,5,33,6,18,1,19,29,92,15,14,8,46,69,22,86,107,89]),([w6,w53,w2,w0,w1,w3,w4],[80,82,97,1,19,6,12,83,92,81,96])]
noncomputable def stop_G8x14:=[([w6,w2,w0,w1,w3,w221,w4],[82,80,19,81,10,12,3,7,16,15,63,1,94,83,84]),([w6,w2,w0,w1,w44,w3,w4],[82,23,195,3,41,57,1,142,2,9,81,16,12,15,102,6,10,32,116,114,84,197,0]),([w6,w2,w0,w1,w3,w67,w4],[82,45,47,3,19,1,234,6,23,80,97,90,16,83,87,0]),([w6,w2,w0,w1,w3,w4,w70],[80,9,11,322,16,12,19,6,14,5,22,82,30,84,15,74,89,92,81]),([w53,w2,w0,w1,w15,w3,w4],[82,97,19,326,10,23,81,2,20,92,8,9,83,96,84,100,80,0]),([w6,w2,w0,w1,w3,w27,w4],[82,23,4,5,3,18,87,8,11,22,13,2,86,15,12,80,53,10,89,107,81,0]),([w6,w2,w0,w1,w3,w30,w4],[80,82,4,5,33,1,18,19,92,15,7,46,77,35,29,10,81,107,86,89]),([w92,w2,w0,w1,w3,w4],[3,45,34,13,80,9,4,7,1,6,84,82,10,86,2,87,89,5,98]),([w131,w6,w2,w0,w1,w3,w4],[82,37,204,23,19,3,1,80,12,10,16,8,9,83,15,56,109,84,81,117,0]),([w18,w6,w2,w0,w1,w3,w4],[82,180,3,83,7,8,2,9,16,84,12,13,1,10,15,6,40,91,81,115,184,0]),([w59,w6,w2,w0,w1,w3,w4],[82,45,47,37,3,19,232,80,23,10,97,16,1,56,81,87,84,83,0])]
noncomputable def stop_G8x15:=[([w2,w0,w1,w3,w30,w4,w9],[80,5,4,3,18,28,15,9,270,10,7,1,27,141,82,14,111,108]),([w2,w102,w0,w1,w3,w4,w5],[80,9,11,4,33,16,84,13,7,35,29,10,18,113,3,27,46,19,15,98,101]),([w2,w179,w0,w1,w3,w4,w5],[80,85,5,19,11,16,12,4,71,6,92,15,29,91,98,101]),([w19,w0,w1,w3,w4,w5],[129,9,11,4,6,12,120,10,83,3,2,82,14,5,25,97,0]),([w2,w19,w0,w1,w3,w4,w5],[80,9,11,4,19,25,12,6,83,29,109,82,3,10,97,98,101,0]),([w2,w0,w1,w3,w4,w17,w5],[81,95,17,20,2,90,9,7,124,12,127,85,1,92,87,0]),([w2,w0,w1,w3,w4,w81,w5],[85,23,5,139,209,8,11,80,34,16,4,52,2,1,94,3,6,108,0])]
noncomputable def stop_G8x16:=[([w63,w2,w0,w1,w3,w37,w5],[80,5,85,18,6,7,22,90,19,4,29,3,8,46,21,24,1,87,86,89]),([w2,w0,w1,w44,w3,w4,w9],[111,57,51,23,314,1,11,44,114,22,81,2,3,15,313,119,4,5,6,32,116,80,115,102,0]),([w2,w0,w1,w3,w4,w238,w5],[80,85,5,19,16,4,12,3,11,6,97,29,98,101])]
noncomputable def stop_G8x17:=[([w10,w2,w0,w7,w1,w3,w4,w5],[80,9,4,18,10,3,89,5,11,2,21,282,104,8,33,24,122,87,0]),([w142,w2,w0,w1,w3,w4,w5],[80,81,26,10,13,16,284,33,5,8,35,7,92,12,23,15,27,89,90,99]),([w88,w2,w0,w1,w3,w4,w5],[80,81,26,20,17,286,6,1,23,19,5,34,90,99,120,89]),([w2,w177,w0,w1,w3,w4,w5],[81,2,10,7,13,84,3,87,256,9,33,16,92,15,11,93]),([w10,w2,w0,w1,w30,w4,w5],[80,4,5,85,7,17,1,3,2,11,35,10,19,84,46,21,24,29,16,31,88,89,87,86]),([w148,w2,w0,w1,w3,w4,w5],[80,85,5,18,14,46,4,3,34,33,1,35,29,100,98,101,87]),([w2,w0,w195,w1,w3,w4,w5],[80,9,11,4,8,3,23,271,84,12,16,10,5,27,44,87,99]),([w46,w2,w0,w1,w27,w4,w5],[80,85,12,9,4,16,3,53,1,29,23,35,11,10,14,15,84,86,89]),([w90,w2,w0,w1,w3,w4,w5],[80,9,11,4,16,90,8,23,321,3,12,5,84,30,100,0]),([w2,w0,w1,w3,w4,w70,w9],[80,9,11,16,28,5,14,29,15,91,30,3,141,7,12,167,111,84,87,86,119,0]),([w2,w0,w196,w1,w3,w4,w5],[80,85,5,14,18,46,11,3,4,34,33,6,29,101,98]),([w155,w2,w0,w1,w3,w4,w5],[80,85,5,19,16,4,12,3,1,73,23,15,35,29,100,93,101,98]),([w2,w0,w1,w3,w27,w4,w9],[106,23,5,18,330,4,8,80,11,22,3,87,117,15,44,24,89,119,82,0]),([w157,w2,w0,w1,w3,w4,w5],[80,9,11,4,18,90,33,3,19,6,84,7,102,46,15,29,30,101,98]),([w2,w0,w65,w3,w4,w5],[85,14,5,2,12,86,11,4,17,6,13,3,39,154,137,177,1,29,15,82,101,0])]
noncomputable def stop_G8x18:=[([w2,w0,w200,w1,w3,w4,w5],[80,5,4,19,6,16,1,104,84,8,13,86,92,15,2,87,110,89,93]),([w2,w171,w0,w1,w3,w4,w5],[80,95,21,5,4,12,89,1,85,92,15]),([w6,w2,w0,w1,w3,w4,w235],[82,80,19,1,6,12,83,25,7,18,24,62,94,99,81]),([w2,w0,w1,w3,w113,w4,w5],[80,9,4,19,18,12,3,5,1,97,84,10,35,29,27,82,98,101])]
noncomputable def stop_G8x19:=[([w18,w2,w0,w7,w1,w3,w4,w5],[104,18,14,21,2,3,122,9,6,27,26,136,20,263,1,10,295,17,4,40,81,115,0]),([w59,w2,w0,w7,w1,w3,w4,w5],[80,104,47,4,16,3,52,94,1,37,19,18,36,8,12,35,29,88,128,86,110]),([w18,w13,w2,w0,w1,w3,w4,w5],[91,113,5,21,2,18,3,136,27,4,81,1,8,156,7,15,40,90,88,115,0]),([w59,w13,w2,w0,w1,w3,w4,w5],[80,113,47,4,3,52,267,37,7,1,13,18,8,12,43,16,81,94,88,96,0]),([w2,w0,w1,w3,w117,w5],[87,8,9,90,3,1,6,2,81,41,34,16,80,7,17,86,85,89,84,98]),([w2,w0,w1,w3,w112,w4],[95,85,14,21,5,87,4,2,17,1,80,20,12,89,92,96,90]),([w71,w2,w0,w1,w3,w4,w5],[81,85,17,20,2,23,243,25,9,1,242,102,114,32,92,87,0]),([w2,w175,w0,w1,w3,w4,w5],[80,95,4,9,21,16,12,5,85,97,92,1]),([w2,w0,w64,w1,w3,w4,w5],[95,125,14,4,85,5,7,2,16,80,34,52,11,94,3,88,90,84,0])]
noncomputable def stop_G8x20:=[([w2,w0,w199,w1,w3,w4,w5],[81,89,2,13,3,8,283,18,33,5,23,6,42,15,90,99,92]),([w10,w2,w102,w0,w1,w3,w4,w5],[80,84,9,3,4,21,7,18,11,33,88,13,46,19,24,29,93,95,86])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL stop_G8x2)) (BN (BN (BN (BL stop_G8x3) (BL stop_G8x4)) (BL stop_G8x5)) (BN (BL stop_G8x6) (BL stop_G8x7)))) (BN (BN (BN (BN (BL stop_G8x8) (BN (BL stop_G8x9) (BL stop_G8x10))) (BL stop_G8x11)) (BL stop_G8x12)) (BN (BN (BL stop_G8x13) (BL stop_G8x14)) (BN (BN (BL stop_G8x15) (BN (BL stop_G8x16) (BL stop_G8x17))) (BN (BN (BL stop_G8x18) (BL stop_G8x19)) (BL stop_G8x20))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LL stop_B stop_W stop_I7 stop_C8x2)) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4)) (LL stop_B stop_W stop_I7 stop_C8x5)) (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LN (LL stop_B stop_W stop_I7 stop_C8x9) (LL stop_B stop_W stop_I7 stop_C8x10))) (LL stop_B stop_W stop_I7 stop_C8x11)) (LL stop_B stop_W stop_I7 stop_C8x12)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x13) (LL stop_B stop_W stop_I7 stop_C8x14)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x15) (LN (LL stop_B stop_W stop_I7 stop_C8x16) (LL stop_B stop_W stop_I7 stop_C8x17))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x18) (LL stop_B stop_W stop_I7 stop_C8x19)) (LL stop_B stop_W stop_I7 stop_C8x20))))))
noncomputable def stop_G9x0:=[([w51,w2,w0,w1,w3,w4,w5],[85,23,18,5,296,6,17,11,12,2,4,133,13,3,87,308,1,65,15,90,82,0]),([w6,w2,w0,w1,w3,w4,w5],[7,2,5,1,4,80,13,6,83,96,132,10,14,11,109,87,100,99,90,82,93,0]),([w2,w0,w1,w3,w4,w37,w5],[90,7,2,1,3,5,33,307,17,11,4,83,139,85,21,339,87,66,24,6,84,0]),([w16,w2,w0,w1,w3,w4,w5],[95,14,21,18,99,5,2,112,7,1,3,149,30,4,82,11,15,40,87,90,0]),([w2,w0,w1,w15,w3,w4,w5],[7,13,2,5,22,96,229,10,84,1,17,11,85,20,4,97,18,87,90,0]),([w39,w2,w0,w1,w3,w4,w5],[90,17,20,2,31,5,96,235,1,7,22,18,12,84,85,4,97,25,87,0]),([w2,w0,w1,w3,w4,w14,w5],[85,14,21,5,18,95,2,27,124,7,3,148,90,82,15,32,4,93,87,98,99,96,0])]
noncomputable def stop_G9x1:=[([w38,w2,w0,w1,w3,w4,w5],[87,8,9,11,90,3,306,80,21,17,34,84,22,10,6,85,4,2,1,65,96,89,93,0]),([w2,w0,w1,w3,w4,w9],[7,2,1,22,312,96,15,5,23,24,6,3,4,8,18,97,11,10,87,12,132,0]),([w2,w0,w1,w3,w4,w70,w5],[90,9,11,12,16,80,14,19,320,3,93,22,20,23,5,85,84,1,45,30,6,87,96,0]),([w2,w0,w1,w3,w27,w4,w5],[85,23,18,5,318,22,17,12,2,11,4,117,13,3,87,168,68,21,15,82,100,145,0]),([w2,w103,w0,w1,w3,w4,w5],[85,14,5,18,87,338,11,2,13,17,6,80,3,20,12,4,66,22,96,93,89,90,0]),([w2,w188,w0,w1,w3,w4,w5],[87,17,47,31,64,96,311,14,2,3,18,13,83,6,80,10,97,100,90,99,132,0]),([w2,w0,w1,w3,w30,w4,w5],[85,33,5,18,93,2,22,269,20,1,8,4,17,80,7,14,100,87,96,0]),([w63,w2,w0,w1,w3,w4,w5],[85,33,5,18,93,2,1,324,6,20,8,22,17,80,7,11,90,87,96,0]),([w53,w2,w0,w1,w3,w4,w5],[97,1,12,2,4,5,34,325,8,10,3,83,7,11,6,82,14,25,96,87,100,99,90,93,0]),([w2,w0,w1,w44,w3,w4,w5],[85,23,41,51,25,237,1,17,2,31,22,135,114,57,81,4,15,5,32,87,90,100,0]),([w2,w0,w1,w3,w67,w4,w5],[85,45,34,47,96,13,1,23,216,6,22,3,2,4,97,16,11,87,90,0])]
noncomputable def stop_G9x2:=[([w10,w2,w0,w1,w3,w4,w5],[7,2,5,4,18,3,14,10,145,85,21,11,84,125,331,87,22,81,67,24,90,0]),([w2,w55,w0,w1,w3,w4,w5],[87,8,9,4,3,18,328,6,1,84,80,21,34,85,17,2,14,11,68,5,100,96,93,145,90,0]),([w31,w2,w0,w1,w3,w4,w5],[95,14,4,87,5,85,18,2,13,17,80,3,20,21,11,12,67,1,6,96,93,0]),([w46,w2,w0,w1,w3,w4,w5],[13,9,4,3,80,14,272,10,84,12,16,1,85,2,20,27,93,5,23,22,45,21,87,90,96,0]),([w2,w0,w7,w1,w3,w4,w5],[2,1,4,16,93,128,10,6,13,3,80,5,21,8,18,14,20,11,26,89,87,17,100,99,90,96,0]),([w13,w2,w0,w1,w3,w4,w5],[87,9,11,4,93,3,255,6,23,13,10,7,18,5,129,21,8,15,100,90,99,96,0]),([w18,w2,w0,w1,w3,w4,w5],[85,23,21,5,18,213,17,2,90,27,136,3,115,81,15,4,40,99,100,0]),([w59,w2,w0,w1,w3,w4,w5],[95,34,45,85,47,96,37,7,13,2,1,3,22,11,18,97,16,4,87,0]),([w6,w2,w0,w1,w3,w4],[7,9,1,4,132,6,10,14,3,18,13,2,21,109,5,22,11,87,96,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BN (BL stop_G9x1) (BL stop_G9x2)))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LN (LL stop_B stop_W stop_I8 stop_C9x1) (LL stop_B stop_W stop_I8 stop_C9x2)))
noncomputable def stop_G10x0:=[([w2,w0,w1,w3,w4,w5],[7,12,2,5,1,22,3,6,18,21,98,14,10,96,93,11,4,15,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (303719197092226560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 5602630299032853577463909933778347520
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨48, by omega⟩ ⟨56, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨56, by omega⟩ ⟨58, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨58, by omega⟩ ⟨59, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨48, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨56, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨58, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨59, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127433__k13

theorem PEqualNP.Outside.V_meta_127433__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (303719197092226560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (303719197092226560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127433__k13.Main.upper, PEqualNP.Outside.V_meta_127433__k13.LB.lower⟩
