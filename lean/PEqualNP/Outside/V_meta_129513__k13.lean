import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129513__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 64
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
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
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
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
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
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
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
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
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
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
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
    have := congrArg (bit ⟨63, by omega⟩) h_eq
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
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x0000000000f0f0f0
def w1 : Nat := 0x00000000aaaaaaaa
def w2 : Nat := 0x00000000cccccccc
def w3 : Nat := 0x00000000f0f0f0f0
def w4 : Nat := 0x00000000ffcccccc
def w5 : Nat := 0x00000000ffff0000
def w6 : Nat := 0x00000000ffffcccc
def w7 : Nat := 0x0000cccc0000cccc
def w8 : Nat := 0x0000f0f0f0f0f0f0
def w9 : Nat := 0x0000ff000000ff00
def w10 : Nat := 0x0000ffff00000000
def w11 : Nat := 0x0000ffffffff0000
def w12 : Nat := 0x0044004400440044
def w13 : Nat := 0x00aaaaaa00aaaaaa
def w14 : Nat := 0x00cc00cc00cc00cc
def w15 : Nat := 0x00f000f000f000f0
def w16 : Nat := 0x00f0f0f000000000
def w17 : Nat := 0x00f0f0f000f0f0f0
def w18 : Nat := 0x00ffffff00000000
def w19 : Nat := 0x00ffffff00cccccc
def w20 : Nat := 0x0c0c0c0c0c0c0c0c
def w21 : Nat := 0x0c4c0c4c0c4c0c4c
def w22 : Nat := 0x0f000f000f000f00
def w23 : Nat := 0x0f0a0f0a0f0a0f0a
def w24 : Nat := 0x0f0f0000afaf0000
def w25 : Nat := 0x0f0f0000ffff0000
def w26 : Nat := 0x2020a0a02020a0a0
def w27 : Nat := 0x2222222222222222
def w28 : Nat := 0x2222aaaa2222aaaa
def w29 : Nat := 0x2323afaf00000000
def w30 : Nat := 0x2323afaf00008c8c
def w31 : Nat := 0x3030303030303030
def w32 : Nat := 0x30303030f0f0f0f0
def w33 : Nat := 0x3030f0f03030f0f0
def w34 : Nat := 0x30f030f030f030f0
def w35 : Nat := 0x3300330033003300
def w36 : Nat := 0x3333000033330000
def w37 : Nat := 0x3333333300000000
def w38 : Nat := 0x3333333333000000
def w39 : Nat := 0x4444444444444444
def w40 : Nat := 0x5050505050505050
def w41 : Nat := 0x5054505450545054
def w42 : Nat := 0x5500550055005500
def w43 : Nat := 0x5555000055550000
def w44 : Nat := 0x8888888888888888
def w45 : Nat := 0x88cc88cc88cc88cc
def w46 : Nat := 0x8c8c8c8c8c8c8c8c
def w47 : Nat := 0xa0a0a0a0a0a0a0a0
def w48 : Nat := 0xaaaa0000aaaa0000
def w49 : Nat := 0xaaaaaaaa00000000
def w50 : Nat := 0xaaaaaaaaaaaaaaaa
def w51 : Nat := 0xaaeeaaeeaaeeaaee
def w52 : Nat := 0xaeaeaeaeaeaeaeae
def w53 : Nat := 0xb0b0b0b0b0b0b0b0
def w54 : Nat := 0xbafabafabafabafa
def w55 : Nat := 0xc0c0c0c0c0c0c0c0
def w56 : Nat := 0xc0c0c0c0f0f0f0f0
def w57 : Nat := 0xc8c8c8c8c8c8c8c8
def w58 : Nat := 0xcc00cc00cc00cc00
def w59 : Nat := 0xcc88cc88cc88cc88
def w60 : Nat := 0xcccc0000cccc0000
def w61 : Nat := 0xcccc0000cccccccc
def w62 : Nat := 0xcccc0000ffff0000
def w63 : Nat := 0xcccccccc00000000
def w64 : Nat := 0xcccccccccccccccc
def w65 : Nat := 0xccccccccffffcccc
def w66 : Nat := 0xccccffffcccccccc
def w67 : Nat := 0xccffffffcccccccc
def w68 : Nat := 0xcfcf0000cfcf0000
def w69 : Nat := 0xcfcfcfcf00000000
def w70 : Nat := 0xdc50dc50dc50dc50
def w71 : Nat := 0xdcdc5050dcdc5050
def w72 : Nat := 0xdddd0000dddd0000
def w73 : Nat := 0xdddddddd00000000
def w74 : Nat := 0xdfdf5f5f00000000
def w75 : Nat := 0xeaeaeaeaeaeaeaea
def w76 : Nat := 0xeeaaeeaaeeaaeeaa
def w77 : Nat := 0xf0000000f0f0f0f0
def w78 : Nat := 0xf000f000f000f000
def w79 : Nat := 0xf030f030f030f030
def w80 : Nat := 0xf0a0f0a0f0a0f0a0
def w81 : Nat := 0xf0c0c0c0f0c0c0c0
def w82 : Nat := 0xf0f00000f0f00000
def w83 : Nat := 0xf0f00000f0f0f0f0
def w84 : Nat := 0xf0f0c0c0f0f0c0c0
def w85 : Nat := 0xf0f0f0f000000000
def w86 : Nat := 0xf0f0f0f00000f0f0
def w87 : Nat := 0xf0f0f0f030303030
def w88 : Nat := 0xf0f0f0f050505050
def w89 : Nat := 0xf0f0f0f0c0c0c0c0
def w90 : Nat := 0xf0f0f0f0f0000000
def w91 : Nat := 0xf0f0f0f0f0f00000
def w92 : Nat := 0xf0f0f0f0f0f0f0f0
def w93 : Nat := 0xf0fcf0fcf0fcf0fc
def w94 : Nat := 0xf300f300f300f300
def w95 : Nat := 0xf4f4f4f4f4f4f4f4
def w96 : Nat := 0xfa00fa00fa00fa00
def w97 : Nat := 0xfafafafafafafafa
def w98 : Nat := 0xfcf0fcf0fcf0fcf0
def w99 : Nat := 0xfcfcf0f0cccc0000
def w100 : Nat := 0xfcfcf0f0dcdc5050
def w101 : Nat := 0xfcfcfcfcfcfcfcfc
def w102 : Nat := 0xff000000ff000000
def w103 : Nat := 0xff000000ff00ff00
def w104 : Nat := 0xff000000ffaaaaaa
def w105 : Nat := 0xff000000fff0f0f0
def w106 : Nat := 0xff003300ff003300
def w107 : Nat := 0xff00cc00ff00cc00
def w108 : Nat := 0xff00f000ff000000
def w109 : Nat := 0xff00ff0033003300
def w110 : Nat := 0xff00ff00ff000000
def w111 : Nat := 0xff00ff00ff00ff00
def w112 : Nat := 0xff0f0f0f00000000
def w113 : Nat := 0xff333333ff000000
def w114 : Nat := 0xff5f5f5f50505050
def w115 : Nat := 0xffaaaaaaff000000
def w116 : Nat := 0xffaaffaaffaaffaa
def w117 : Nat := 0xffccccccffcccccc
def w118 : Nat := 0xfff0f0f0ff000000
def w119 : Nat := 0xfff0f0f0ffc0c0c0
def w120 : Nat := 0xfff0fff0fff0fff0
def w121 : Nat := 0xffff000000000000
def w122 : Nat := 0xffff0000cccc0000
def w123 : Nat := 0xffff0000ffff0000
def w124 : Nat := 0xffffaaaaffffaaaa
def w125 : Nat := 0xffffccccffffcccc
def w126 : Nat := 0xfffff0f0ffff0000
def w127 : Nat := 0xffffffff00000000
def w128 : Nat := 0xffffffff0000cccc
def w129 : Nat := 0xffffffff00f0f0f0
def w130 : Nat := 0xffffffff22222222
def w131 : Nat := 0xffffffff30303030
def w132 : Nat := 0xffffffffcccc0000
def w133 : Nat := 0xffffffffcccccccc
def w134 : Nat := 0xffffffffdcdc5050
def w135 : Nat := 0xffffffffff000000
def w136 : Nat := 0xffffffffffcccccc
def w137 : Nat := 0xffffffffffff0000
def s0_T : Nat := 0xe8e8e8e8e8e8e8e8
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,6,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RL (3,1)) (RL (6,2))) (RL (5,1))) (RN (RN (RL (3,2)) (RL (6,4))) (RL (5,4)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D2 : BTree StP := BL []
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := levelEmpty
noncomputable def s0_G3x0 : List StP := [([w50,w64,w92],[4,2,6,1,5,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G3x0_ok : K true s0_T s0_t 2 s0_D2 s0_G3x0 = true := rfl
noncomputable def s0_D3 : BTree StP := (BL s0_G3x0)
theorem s0_I3 : LevelNT true s0_T 3 s0_D3 := (LL s0_B s0_W s0_I2 s0_G3x0_ok)
theorem s0_L : LowN true s0_R s0_T 4 := lowSearchT s0_B s0_I3 0 rfl
def s1_T : Nat := 0xe8aae8aae8aae8aa
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := [(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_Y : ∀ q ∈ s1_Z, SliceN true s1_R s1_T q := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 8) s1_B s0_B s0_L rfl,by simp⟩
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s1_t : Tabs := (1,26,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RN (RL (1,9)) (RL (1,2))) (RN (RL (14,2)) (RL (7,6)))) (RN (RN (RL (14,10)) (RL (3,6))) (RL (3,2)))) (RN (RN (RN (RL (11,9)) (RL (14,0))) (RL (14,8))) (RN (RN (RL (14,12)) (RL (5,9))) (RL (5,4))))) (RN (RN (RN (RN (RL (1,0)) (RL (13,4))) (RN (RL (14,4)) (RL (11,0)))) (RN (RN (RL (14,6)) (RL (3,9))) (RL (5,0)))) (RN (RN (RN (RL (13,9)) (RL (3,4))) (RL (11,2))) (RN (RN (RL (3,0)) (RL (7,2))) (RL (1,4)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0 : List StP := [([w50,w64,0xf8f8f8f8f8f8f8f8,w111],[2,4,1,6,5,17,20]),([0x7070707070707070,w50,w64,w111],[2,3,5,1,4,9,8,12,10]),([0x7700770077007700,w50,w64,w92],[2,1,4,5,18,22,10,9,17,8]),([w50,w64,0xe0e0e0e0e0e0e0e0,w111],[2,3,5,1,6,4,8]),([0x0e0e0e0e0e0e0e0e,w50,w64,w111],[14,4,3,1,13,11,9,12,19]),([w50,w64,0xee00ee00ee00ee00,w92],[2,1,3,5,4,8,12,10,9]),([w50,0xecececececececec,w92,w111],[2,3,5,1,8,16,12,4,10,9]),([0x4c4c4c4c4c4c4c4c,w50,w92,w111],[2,3,5,1,4,8,10,12,9]),([0x5f005f005f005f00,w50,w64,w92],[2,1,3,5,12,10,9,8,16,11]),([w50,w57,w92,w111],[2,3,1,6,7,16,14]),([0x3232323232323232,w50,w92,w111],[8,3,4,1,15,11,10,26,19]),([w50,w64,w92,w96],[2,1,3,7,16,14,12,10,23,9]),([w50,w55,w101,w111],[2,1,6,21,24,17,8,11]),([w50,w64,w92,w94],[2,4,7,1,17,14,18,11,10,9]),([w50,w64,0xcf00cf00cf00cf00,w92],[2,1,3,5,8,12,16,10,11,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G3x0_ok : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
noncomputable def s1_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s1_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LN (LN (LN (LN (LN (LN (LL s1_B s1_W s1_I2 s1_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s1_G4x0 : List StP := [([w44,w50,w64,w92,w111],[4,1,7,2,13,3,17,14,18,11,10,9,27,0]),([w50,w64,0xeeeeeeeeeeeeeeee,w92,w111],[1,5,6,4,17,13,3,2,7,27,0]),([w27,w50,w64,w92,w111],[5,6,1,4,2,3,7,13,8]),([w39,w50,w64,w92,w111],[4,1,6,5,13,7,2,3,8]),([w47,w50,w64,w92,w111],[3,1,2,5,15,4,8,16,12,11,10,9,27,0]),([w50,w64,w92,w97,w111],[1,7,6,3,15,16,4,2,5,27,0]),([0x0a0a0a0a0a0a0a0a,w50,w64,w92,w111],[7,6,1,3,2,4,5,15,14]),([w40,w50,w64,w92,w111],[3,1,6,7,15,5,2,4,14]),([w50,w55,w64,w92,w111],[2,1,6,25,7,5,4,3,0]),([w50,w64,w92,w101,w111],[2,1,6,13,15,7,5,3,4,0]),([w20,w50,w64,w92,w111],[2,1,6,13,4,3,5,14,7,11,27,0]),([w31,w50,w64,w92,w111],[2,1,6,15,3,7,4,8,5,11,27,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G4x0_ok : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
noncomputable def s1_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s1_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LN (LN (LN (LN (LN (LN (LL s1_B s1_W s1_I3 s1_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s1_G5x0 : List StP := [([w50,w64,w92,w111],[2,7,3,5,4,6,1,13,15,27,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G5x0_ok : K true s1_T s1_t 4 s1_D4 s1_G5x0 = true := rfl
noncomputable def s1_D5 : BTree StP := (BL s1_G5x0)
theorem s1_I5 : LevelNT true s1_T 5 s1_D5 := (LL s1_B s1_W s1_I4 s1_G5x0_ok)
theorem s1_L : LowN true s1_R s1_T 6 := lowSearchT s1_B s1_I5 0 rfl
def s2_T : Nat := 0xe888f000e888f000
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x00000000f0f0f0f0,6,[3,0,1,4]) := mkSlice (w := 4) s2_B s1_B s1_L rfl
theorem s2_L : LowN true s2_R s2_T 7 := lowProjected (k := 6) s2_B s2_slice (by decide)
def s3_T : Nat := 0x6666666666666666
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  intro q h; cases h
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0 : List StP := [([w50,w64],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G2x0_ok : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
noncomputable def s3_D2 : BTree StP := (BL s3_G2x0)
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_G2x0_ok)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 0 rfl
def s4_T : Nat := 0x0606060606060606
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x000000000000000f,3,[0,1]) := mkSlice (w := 0) s4_B s3_B s3_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x3e3e3e3e3e3e3e3e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s5_B s3_B s3_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x9a9a9a9a9a9a9a9a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s6_B s3_B s3_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0x889a889a889a889a
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x000000000000f0f0,4,[3,0,1]),(0x00000000000000ff,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s7_B s4_B s4_L rfl,phaseSlice (w := 4) (flip := true) s5_B s5_L rfl,mkSlice (w := 0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s7_t : Tabs := (3,8,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,0)) (RL (4,6))) (RN (RL (1,9)) (RL (11,9)))) (RN (RN (RL (1,5)) (RL (4,12))) (RN (RL (4,0)) (RL (11,10))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D4 : BTree StP := BL []
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := levelEmpty
noncomputable def s7_G5x0 : List StP := [([w50,w64,w92,w111],[1,3,7,5,8,4,2,6,10,9,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x0_ok : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
noncomputable def s7_D5 : BTree StP := (BL s7_G5x0)
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_G5x0_ok)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 0 rfl
def s8_T : Nat := 0xbebebebebebebebe
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s8_B s3_B s3_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x1a1a1a1a1a1a1a1a
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s9_B s3_B s3_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0xadf8adf8adf8adf8
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x000000000000cccc,4,[0,2,3]),(0x0000000000001111,3,[2,3]),(0x000000000000ff00,4,[2,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s10_B s8_B s8_L rfl,mkSlice (w := 0) s10_B s3_B s3_L rfl,phaseSlice (w := 8) (flip := true) s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s10_t : Tabs := (3,7,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (3,1)) (RL (8,0))) (RN (RL (6,2)) (RL (13,12)))) (RN (RN (RL (3,2)) (RL (8,9))) (RL (6,14)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D4 : BTree StP := BL []
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := levelEmpty
noncomputable def s10_G5x0 : List StP := [([w50,w64,w92,w111],[6,3,4,2,7,1,5,9,10,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G5x0_ok : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
noncomputable def s10_D5 : BTree StP := (BL s10_G5x0)
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_G5x0_ok)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 0 rfl
def s11_T : Nat := 0x2828282828282828
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s11_B s3_B s3_L rfl
theorem s11_L : LowN true s11_R s11_T 4 := lowProjected (k := 3) s11_B s11_slice (by decide)
def s12_T : Nat := 0xacacacacacacacac
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  intro q h; cases h
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,5,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D1 : BTree StP := BL []
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := levelEmpty
noncomputable def s12_G2x0 : List StP := [([w50,w64,w92],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G2x0_ok : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
noncomputable def s12_D2 : BTree StP := (BL s12_G2x0)
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_G2x0_ok)
theorem s12_L : LowN true s12_R s12_T 3 := lowSearchT s12_B s12_I2 0 rfl
def s13_T : Nat := 0xace8ace8ace8ace8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x0000000000005555,4,[1,2,3]),(0x000000000000cccc,4,[0,2,3]),(0x00000000000000ff,4,[0,1,2]),(0x000000000000ff00,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s13_B s11_B s11_L rfl,mkSlice (w := 2) s13_B s8_B s8_L rfl,mkSlice (w := 0) s13_B s0_B s0_L rfl,mkSlice (w := 8) s13_B s12_B s12_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,2),(2,0,1)]))) (RN (RL (0,[(2,0,2)])) (RL (1,[(1,0,1)])))) (RN (RN (RL (2,[])) (RL (1,[(3,0,1)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(0,0,1)]))))) (RN (RN (RN (RL (1,[])) (RL (1,[(3,0,2)]))) (RN (RL (1,[(1,0,2)])) (RL (1,[(3,0,2),(1,0,1)])))) (RN (RN (RL (3,[])) (RL (0,[(2,0,1)]))) (RN (RL (1,[(1,0,2),(3,0,1)])) (RL (0,[(0,0,1),(0,0,2)]))))))
def s13_t : Tabs := (16,39,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RN (RL (3,2)) (RL (5,8))) (RL (15,14))) (RN (RL (10,0)) (RL (5,9)))) (RN (RN (RN (RL (5,1)) (RL (13,0))) (RL (3,14))) (RN (RL (10,14)) (RL (11,0))))) (RN (RN (RN (RN (RL (3,1)) (RL (10,4))) (RL (11,1))) (RN (RL (5,0)) (RL (6,12)))) (RN (RN (RN (RL (6,4)) (RL (13,14))) (RL (13,12))) (RN (RL (7,14)) (RL (13,1)))))) (RN (RN (RN (RN (RN (RL (6,14)) (RL (10,1))) (RL (10,12))) (RN (RL (5,12)) (RL (5,14)))) (RN (RN (RN (RL (6,2)) (RL (13,4))) (RL (13,9))) (RN (RL (6,0)) (RL (11,9))))) (RN (RN (RN (RN (RL (5,4)) (RL (11,2))) (RL (11,14))) (RN (RL (10,8)) (RL (7,4)))) (RN (RN (RL (10,2)) (RL (7,2))) (RN (RL (3,0)) (RL (3,8))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP := [([w12,w40,w64,w92],[1,2,16,7,28,4,21,11,47]),([w12,w20,w50,w92],[3,8,7,4,1,16,6,11,48]),([w50,w57,w58,w92],[4,3,2,9,7,15,20,11]),([w51,w64,w92,w97],[4,8,3,9,5,6,53]),([w14,w46,w50,w92],[7,1,4,8,5,6,9]),([w40,w59,w64,w92],[1,2,7,4,15,21,16,11,47]),([w40,w64,w80,w116],[3,6,10,7,5,11,47]),([w23,w40,w64,w116],[3,7,11,21,1,4,6]),([w40,w64,w76,w92],[3,7,1,2,21]),([w50,w55,w59,w92],[4,3,2,15,11,14,55]),([w52,w64,w92,w116],[10,3,7,5,2,1,21]),([w21,w50,w92,w116],[3,7,6,5,1]),([w21,w50,w92,w111],[4,3,6,8,5,16,9,10,25]),([w20,w45,w50,w92],[7,4,1,8,6]),([w42,w64,w75,w92],[3,2,1,8,4,26,18,5]),([w20,w50,w51,w92],[9,3,5,6,4,1,8,14,48]),([w14,w20,w50,w93],[6,1,9,4,14,11,48]),([w14,w20,w50,w79],[1,4,14,6,3,7,35]),([w14,w41,w64,w92],[4,1,11,6,16]),([w41,w64,w92,w111],[16,1,2,4,6,10,11,9,37])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G3x0_ok : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
noncomputable def s13_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s13_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LN (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I2 s13_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s13_G4x0 : List StP := [([0x4040404040404040,w50,w64,w92,w111],[8,4,2,3,1,17,7,6,10,18,5,9]),([w50,w64,w92,w95,w111],[4,3,2,7,6,24,1,10,19,5,8,41,42,43]),([0x0404040404040404,w50,w64,w92,w111],[2,4,8,3,7,1,12,6,20,11,10,19]),([w50,w53,w64,w92,w111],[1,2,4,3,6,10,7,5,14,9,8,40,43,42]),([0x4400440044004400,w39,w50,w64,w92],[5,6,2,8,1,7,4,3,16,44,45]),([w12,w50,w64,w92],[5,6,4,9,3,8,2,15,1,7,43,44,45,0]),([w12,w39,w50,w64,w92],[5,6,15,9,4,3,16,49,46]),([w39,w40,w64,w92,w111],[2,1,16,8,4,11,7,24,28,6,29,50,0]),([w20,w39,w50,w92,w111],[2,3,5,7,4,8,16,6,1,14,10,51,0]),([w40,w64,w92,w97,w111],[3,2,8,7,12,20,11,42]),([w50,w57,w64,w92,w111],[4,5,17,8,2,12,20,3,6,18,40,0]),([w50,w58,w64,w92,w97],[2,3,7,8,4,15,20,5,1,9,6,41,0]),([w14,w50,w64,w92,w97],[2,9,8,19,4,5,3,20,1,6,52,0]),([w46,w50,w64,w92,w111],[4,5,2,1,8,7,3,6,10,14,40,0]),([w40,w64,w92,w116],[3,7,1,2,10,5,15,21,40,42,47,0]),([w40,w64,w92,w111,w116],[3,7,23,5,1,6,10,32,34,33,31,11,2,42]),([w40,w50,w58,w64,w92],[8,3,7,2,1,4,6,5,11,9,0]),([w14,w40,w50,w64,w92],[8,9,2,1,5,3,4,6,29,11,50,0]),([w50,w55,w64,w92,w116],[10,8,15,2,5,3,1,7,6,18,54,0]),([w20,w50,w64,w92,w116],[10,2,8,7,5,3,6,26,1,14,51,0]),([w50,w59,w64,w92],[4,6,15,5,2,7,8,13,3,46,43,45,0]),([w50,w59,w64,w92,w116],[5,13,10,15,6,4,3,2,27,7,43]),([w50,w64,w80,w92,w116],[3,7,10,6,1,5,2,8,40,42,45,43,0]),([w23,w50,w64,w92,w116],[7,3,10,6,5,8,4,2,42,40,43,0]),([w50,w59,w64,w92,w111],[4,6,17,13,5,2,7,43,42]),([w50,w64,w80,w92,w111],[7,1,23,8,3,2,6,43,41,0]),([w23,w50,w64,w92,w111],[4,7,2,3,6,1,8,11,43,42]),([w45,w50,w64,w92],[4,1,5,6,2,9,8,3,44,42,49,0]),([w42,w50,w55,w64,w92],[8,1,2,4,3,10,9,7,6,18,5,40,0]),([w20,w42,w50,w64,w92],[2,4,1,8,7,3,6,10,5,14,0]),([w50,w64,w75,w92,w111],[12,5,3,2,8,17,1,20,18,6,54,0]),([w20,w50,w55,w92,w111],[4,2,8,1,18,39,7,10,14,42]),([w50,w52,w64,w92,w111],[7,5,2,3,8,1,4,24,6,19,51,0]),([w14,w20,w50,w92],[7,4,1,8,9,5,19,6,42,41,48,0]),([w14,w20,w50,w92,w111],[1,4,7,5,12,14,27,6,9,10,38,25,31,42]),([w50,w64,w76,w92],[7,3,6,5,15,2,8,1,46,45,42,0]),([w50,w51,w64,w92],[9,6,3,5,2,1,8,13,4,49,44,43,0]),([w14,w50,w51,w64,w92],[5,6,9,19,13,36,1,2,3,4,43]),([w14,w50,w64,w92,w93],[4,1,9,6,7,2,8,5,43,44,41,42,0]),([w14,w50,w64,w79,w92],[4,1,9,6,3,2,8,5,43,41,42,0]),([w50,w51,w64,w92,w111],[12,5,13,3,1,2,43,42]),([w50,w64,w92,w93,w111],[4,2,12,7,1,6,8,43,40,0]),([w50,w64,w79,w92,w111],[4,3,8,1,6,7,14,2,43,42]),([0x5550555055505550,w50,w64,w92,w111],[3,5,13,12,2,4,8,1,42,43]),([w50,0xccc0ccc0ccc0ccc0,w64,w92,w111],[1,5,13,2,17,4,7,8,3,42,43]),([w50,0xaafaaafaaafaaafa,w64,w92,w111],[3,13,5,12,8,1,4,2,43,42]),([w50,0xcc0ccc0ccc0ccc0c,w64,w92,w111],[4,8,1,5,13,7,43,42])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
noncomputable def s13_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s13_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LN (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I3 s13_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s13_G5x0 : List StP := [([w39,w50,w64,w92,w111],[5,13,2,4,3,23,30,8,41,40,42,43,0]),([w50,w64,w92,w97,w111],[7,2,12,4,8,17,5,22,1,40,52,42,43,0]),([w40,w50,w64,w92,w111],[3,8,7,2,1,5,12,22,4,40,50,42,43,0]),([w50,w64,w92,w116],[7,3,6,5,2,10,8,1,40,45,43,42,0]),([w50,w64,w92,w111,w116],[7,6,3,5,23,17,2,43,42,40,45,0]),([w42,w50,w64,w92],[3,5,13,12,2,4,1,7,10,8,42,40,49,0]),([w50,w55,w64,w92,w111],[1,2,17,12,8,3,5,22,7,41,54,42,43,0]),([w20,w50,w64,w92,w111],[4,2,1,8,7,5,23,22,3,41,51,42,43,0]),([w50,w58,w64,w92],[1,6,17,7,3,2,5,8,9,42,41,46,0]),([w14,w50,w64,w92],[4,1,5,6,2,8,9,3,19,41,44,43,42,0]),([w14,w50,w64,w92,w111],[4,5,1,6,12,30,2,43,42,40,41,0]),([w50,w64,w92,w111,w120],[4,7,3,1,2,13,22,8,43,42,40,41,0]),([w15,w50,w64,w92,w111],[1,3,4,7,8,13,22,2,43,42,40,41,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
noncomputable def s13_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s13_G5x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LN (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I4 s13_G5x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s13_G6x0 : List StP := [([w50,w64,w92,w111],[4,7,6,2,3,1,5,23,12,8,13,40,41,42,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x0_ok : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
noncomputable def s13_D6 : BTree StP := (BL s13_G6x0)
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LL s13_B s13_W s13_I5 s13_G6x0_ok)
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchT s13_B s13_I6 0 rfl
def s14_T : Nat := 0x2e2e2e2e2e2e2e2e
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  intro q h; cases h
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,6,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D1 : BTree StP := BL []
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := levelEmpty
noncomputable def s14_G2x0 : List StP := [([w50,w64,w92],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G2x0_ok : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := rfl
noncomputable def s14_D2 : BTree StP := (BL s14_G2x0)
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_G2x0_ok)
theorem s14_L : LowN true s14_R s14_T 3 := lowSearchT s14_B s14_I2 0 rfl
def s15_T : Nat := 0x88b088b088b088b0
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x000000000000aaaa,3,[1,2,3]),(0x000000000000f0f0,3,[3,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s15_B s12_B s12_L rfl,phaseSlice (w := 4) (flip := true) s14_B s14_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s15_t : Tabs := (2,14,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (4,0)) (RL (5,0))) (RN (RL (7,3)) (RL (11,9)))) (RN (RN (RL (4,6)) (RL (11,1))) (RL (11,8)))) (RN (RN (RN (RL (11,3)) (RL (7,1))) (RN (RL (7,6)) (RL (11,10)))) (RN (RN (RL (4,12)) (RL (11,2))) (RL (4,8))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0 : List StP := [([w44,w64,w92,w111],[1,4,2,5,7]),([w15,w50,w64,w111],[3,6,1,2,9,10,8,7,12,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G3x0_ok : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
noncomputable def s15_D3 : BTree StP := (BL s15_G3x0)
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_G3x0_ok)
noncomputable def s15_G4x0 : List StP := [([w50,w64,w92,w111],[3,13,6,1,4,2,14,5,15,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G4x0_ok : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
noncomputable def s15_D4 : BTree StP := (BL s15_G4x0)
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_G4x0_ok)
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchT s15_B s15_I4 0 rfl
def s16_T : Nat := 0x0bb00bb00bb00bb0
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x0000000000005555,4,[2,3,1]) := mkSlice (w := 0) s16_B s4_B s4_L rfl
theorem s16_L : LowN true s16_R s16_T 5 := lowProjected (k := 4) s16_B s16_slice (by decide)
def s17_T : Nat := 0x07f207f207f207f2
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x000000000000cccc,4,[2,0,3]),(0x0000000000000f0f,3,[3,0,1]),(0x0000000000003333,4,[0,2,3]),(0x000000000000aaaa,3,[3,1,2]),(0x0000000000001111,3,[2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_Y : ∀ q ∈ s17_Z, SliceN true s17_R s17_T q := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s17_B s9_B s9_L rfl,mkSlice (w := 0) s17_B s14_B s14_L rfl,mkSlice (w := 0) s17_B s5_B s5_L rfl,phaseSlice (w := 1) (flip := true) s12_B s12_L rfl,mkSlice (w := 0) s17_B s3_B s3_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (2,[(2,0,1)]))) (RN (RL (0,[(1,0,1)])) (RL (4,[])))) (RN (RN (RL (1,[])) (RL (3,[]))) (RL (2,[(1,0,1)]))))
def s17_t : Tabs := (7,16,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,3))) (RN (RL (10,11)) (RL (6,14)))) (RN (RN (RL (8,0)) (RL (1,13))) (RN (RL (4,12)) (RL (7,11))))) (RN (RN (RN (RL (1,3)) (RL (9,12))) (RN (RL (4,0)) (RL (7,3)))) (RN (RN (RL (9,11)) (RL (4,2))) (RN (RL (8,12)) (RL (10,12)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0 : List StP := [([w64,w92,w97,w111],[2,7,3,10,1,9,5,4,6,19,20,21,22]),([w50,w64,w92,w111,w120],[1,2,5,4,8,10,7,16,15,6,3]),([w22,w50,w64,w92,w111],[1,2,5,4,6,8,3,9,12,7,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G4x0_ok : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
noncomputable def s17_D4 : BTree StP := (BL s17_G4x0)
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_G4x0_ok)
noncomputable def s17_G5x0 : List StP := [([w50,w64,w92,w111],[14,1,13,5,3,2,8,4,23,18,17,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G5x0_ok : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
noncomputable def s17_D5 : BTree StP := (BL s17_G5x0)
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_G5x0_ok)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 0 rfl
def s18_T : Nat := 0xaac5ef80aac5ef80
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x0000000033333333,6,[3,0,4,2]),(0x00000000cccccccc,6,[0,2,3,4]),(0x00000000f0f0f0f0,7,[0,1,3,4]),(0x0000000000ff00ff,5,[1,2,4,0]),(0x0000000055555555,5,[1,2,3,4]),(0x0000000003030303,4,[3,0,4]),(0x000000000000ffff,6,[3,0,1,2]),(0x00000000ffff0000,6,[2,1,3,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s18_B s7_B s7_L rfl,mkSlice (w := 2) s18_B s10_B s10_L rfl,mkSlice (w := 4) s18_B s13_B s13_L rfl,mkSlice (w := 0) s18_B s15_B s15_L rfl,mkSlice (w := 0) s18_B s16_B s16_L rfl,mkSlice (w := 0) s18_B s6_B s6_L rfl,mkSlice (w := 0) s18_B s1_B s1_L rfl,phaseSlice (w := 16) (flip := true) s17_B s17_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,1)]))) (RL (2,[(1,0,2)]))) (RN (RN (RL (7,[(0,2,3),(3,4,0)])) (RL (2,[(1,0,3)]))) (RL (2,[(3,0,3),(1,0,2)])))) (RN (RN (RN (RL (2,[(2,0,2)])) (RL (7,[(2,2,3)]))) (RL (0,[(1,1,2)]))) (RN (RL (0,[(0,0,1)])) (RL (1,[(2,0,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (2,[(3,0,2),(1,0,3)]))) (RL (6,[(1,0,1)]))) (RN (RL (7,[])) (RL (0,[(3,1,2)])))) (RN (RN (RN (RL (5,[])) (RL (2,[(3,0,3),(3,0,2)]))) (RL (7,[(1,2,3)]))) (RN (RL (0,[(1,0,1)])) (RL (6,[(3,0,1)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(3,0,2)]))) (RL (3,[(1,2,3)]))) (RN (RN (RL (2,[(0,0,2)])) (RL (2,[(3,0,3)]))) (RL (3,[(2,2,3)])))) (RN (RN (RN (RL (4,[])) (RL (1,[(3,0,3)]))) (RL (1,[(1,0,3)]))) (RN (RL (1,[(0,0,2)])) (RL (7,[(3,2,3)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (6,[(2,0,1)]))) (RL (2,[(1,0,2),(1,0,3)]))) (RN (RL (6,[])) (RL (0,[(3,0,1)])))) (RN (RN (RN (RL (6,[(0,0,1),(3,4,3)])) (RL (0,[(2,0,1),(3,1,2)]))) (RL (1,[(3,0,3),(1,0,2)]))) (RN (RL (1,[(1,0,2)])) (RL (2,[(3,0,2)])))))))
def s18_t : Tabs := (42,29,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RL (7,3)) (RL (14,30))) (RN (RL (7,6)) (RL (11,26)))) (RN (RN (RL (9,1)) (RL (16,24))) (RN (RL (22,20)) (RL (25,24))))) (RN (RN (RN (RL (14,12)) (RL (8,1))) (RN (RL (9,24)) (RL (14,6)))) (RN (RN (RL (8,24)) (RL (7,21))) (RL (11,3))))) (RN (RN (RN (RN (RL (8,12)) (RL (16,17))) (RN (RL (8,0)) (RL (13,5)))) (RN (RN (RL (16,0)) (RL (27,26))) (RL (10,26)))) (RN (RN (RN (RL (7,5)) (RL (9,0))) (RN (RL (16,20)) (RL (18,3)))) (RN (RN (RL (13,12)) (RL (10,2))) (RL (16,1)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D5 : BTree StP := BL []
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := levelEmpty
noncomputable def s18_G6x0 : List StP := [([0x50f050f050f050f0,w50,w64,w111,w123],[9,27,17,29,2,1,6,4,21,3,36,35,38,37]),([w50,w64,w92,w111,w116,w124],[3,2,1,7,4,5,6,11,13,15,12,25,16,8,14,49,35,52,47,50,51]),([w43,w50,w64,w92,w111,w116],[4,1,12,7,13,5,6,8,15,3,11,9,2,54,35,48,53,55,56]),([w42,w50,w64,w92,w111,w124],[4,1,2,3,6,17,5,16,28,11,9,15,47,64,35,66,51,50]),([w42,w43,w50,w64,w92,w111],[4,1,2,6,17,3,5,9,8,16,15,55,65,68,35,69,67])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G6x0_ok : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
noncomputable def s18_D6 : BTree StP := (BL s18_G6x0)
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LL s18_B s18_W s18_I5 s18_G6x0_ok)
noncomputable def s18_G7x0 : List StP := [([0xaa00aa00aa00aa00,w50,w64,w92,w111,w123],[7,3,18,9,2,14,1,10,13,8,5,19,12,21,33,39,35,43,42,40,41,31,30,0]),([w50,w64,w92,w111,w116,w123],[3,2,7,13,22,5,6,8,12,4,1,19,46,45,35,33,52,44,48,0]),([0x00aa00aa00aa00aa,w50,w64,w92,w111,w123],[4,1,7,10,8,3,2,14,6,5,22,20,35,34,59,58,33,57,41,46,40,60]),([w42,w50,w64,w92,w111,w123],[3,2,7,18,9,5,1,14,4,8,10,20,33,61,66,63,62,65,46,35,0]),([w50,w64,w92,w111,w124],[3,2,1,10,4,26,11,16,7,9,6,70,40,51,50,35,71,0]),([w43,w50,w64,w92,w111],[4,1,10,13,7,12,8,9,24,6,5,3,11,2,71,41,67,56,35,70,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G7x0_ok : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
noncomputable def s18_D7 : BTree StP := (BL s18_G7x0)
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LL s18_B s18_W s18_I6 s18_G7x0_ok)
noncomputable def s18_G8x0 : List StP := [([w50,w64,w92,w111,w123],[8,3,2,10,7,18,4,1,6,5,23,32,31,40,30,41,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G8x0_ok : K true s18_T s18_t 7 s18_D7 s18_G8x0 = true := rfl
noncomputable def s18_D8 : BTree StP := (BL s18_G8x0)
theorem s18_I8 : LevelNT true s18_T 8 s18_D8 := (LL s18_B s18_W s18_I7 s18_G8x0_ok)
theorem s18_L : LowN true s18_R s18_T 9 := lowSearchT s18_B s18_I8 0 rfl
def s19_T : Nat := 0x88e8f0a088e8f0a0
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,4,12),(4,3,19)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x00000000cccccccc,7,[0,2,4,3]) := mkSlice (w := 2) s19_B s13_B s13_L rfl
theorem s19_L : LowN true s19_R s19_T 8 := lowProjected (k := 7) s19_B s19_slice (by decide)
def s20_T : Nat := 0x2c2c2c2c2c2c2c2c
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s20_B s3_B s3_L rfl
theorem s20_L : LowN true s20_R s20_T 4 := lowProjected (k := 3) s20_B s20_slice (by decide)
def s21_T : Nat := 0x8e8e8e8e8e8e8e8e
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_Y : ∀ q ∈ s21_Z, SliceN true s21_R s21_T q := by
  intro q h; cases h
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s21_t : Tabs := (0,6,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RL (1,0)) (RL (7,5))) (RL (2,0))) (RN (RN (RL (1,5)) (RL (7,6))) (RL (2,6)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0 : List StP := [([w50,w64,w92],[1,6,3,5,4,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G3x0_ok : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
noncomputable def s21_D3 : BTree StP := (BL s21_G3x0)
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_G3x0_ok)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchT s21_B s21_I3 0 rfl
def s22_T : Nat := 0x8efa8efa8efa8efa
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x0000000000005555,4,[1,2,3]),(0x000000000000cccc,4,[0,2,3]),(0x0000000000003333,3,[0,2,3]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_Y : ∀ q ∈ s22_Z, SliceN true s22_R s22_T q := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s22_B s20_B s20_L rfl,mkSlice (w := 2) s22_B s8_B s8_L rfl,mkSlice (w := 0) s22_B s14_B s14_L rfl,mkSlice (w := 8) s22_B s21_B s21_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,0,1)]))) (RL (0,[(3,0,2)]))) (RN (RN (RL (2,[])) (RL (0,[(0,0,2)]))) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(3,0,2)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (3,[])) (RL (1,[(1,0,2)]))) (RL (1,[(3,0,1)])))))
def s22_t : Tabs := (12,37,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (5,12))) (RL (4,2))) (RN (RL (5,13)) (RL (6,2)))) (RN (RN (RN (RL (15,13)) (RL (11,12))) (RL (1,8))) (RN (RL (1,13)) (RL (3,0))))) (RN (RN (RN (RN (RL (4,12)) (RL (3,13))) (RL (6,0))) (RN (RL (10,14)) (RL (3,2)))) (RN (RN (RL (15,14)) (RL (4,8))) (RN (RL (9,12)) (RL (10,12)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (9,0))) (RL (15,12))) (RN (RL (4,14)) (RL (1,12)))) (RN (RN (RL (9,13)) (RL (5,0))) (RN (RL (9,8)) (RL (6,12))))) (RN (RN (RN (RN (RL (10,8)) (RL (5,14))) (RL (11,13))) (RN (RL (10,0)) (RL (6,14)))) (RN (RN (RL (10,2)) (RL (4,13))) (RN (RL (1,2)) (RL (11,14))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s22_D1 : BTree StP := BL []
theorem s22_I1 : LevelNT true s22_T 1 s22_D1 := levelEmpty
noncomputable def s22_G2x0 : List StP := [([w50,w70,w78],[1,18,13,3]),([w54,w58,w78],[1,18,12,26,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G2x0_ok : K true s22_T s22_t 1 s22_D1 s22_G2x0 = true := rfl
noncomputable def s22_D2 : BTree StP := (BL s22_G2x0)
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := (LL s22_B s22_W s22_I1 s22_G2x0_ok)
noncomputable def s22_G3x0 : List StP := [([w50,w64,w92,0xf400f400f400f400],[1,7,2,3,17,19,30,10,13]),([w46,w92,w97,w111],[4,3,8,15,37,16,1,2]),([w35,w42,w92,w97],[24,4,10,12,2]),([w42,w64,w78,w97],[7,4,8,18,13,1,35,16,11]),([w50,w58,w78,w97],[12,5,26,3,13,1,11]),([w50,w58,w92,w96],[1,5,12,2,3,15,33,13]),([0x7300730073007300,w50,w92,w111],[1,2,6,14,3]),([w50,w70,w92,w111],[1,18,6,9,31,3,0]),([w40,w50,w58,w78],[12,3,13,5,7,2,0]),([0x7350735073507350,w50,w92,w111],[1,4,6,14,12,3,2,22]),([w50,w58,w78,w98],[1,7,5,3,10,12,13]),([w54,w58,w92,w111],[1,15,18,4,2,21,34,12,26,0]),([w34,w50,w58,w78],[1,3,11,7,2,5,0]),([w50,w64,w78,w98],[1,7,3,2,30,10,17,19,13]),([w54,w64,w92,w111],[1,15,3,8,11,16,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G3x0_ok : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
noncomputable def s22_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s22_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LN (LN (LN (LN (LN (LN (LL s22_B s22_W s22_I2 s22_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s22_G4x0 : List StP := [([w50,w64,w92,w95,w111],[1,7,5,3,8,17,25,4,2,38,41,0]),([w50,w53,w64,w92,w111],[1,3,4,5,8,7,32,25,21,2,39]),([w50,0xbb00bb00bb00bb00,w64,w92,w111],[1,2,5,6,14,3,19,42,40]),([w39,w64,w92,w97,w111],[3,8,15,1,7,18,4,32,29,2,43]),([w40,w64,w92,w97,w111],[4,3,8,18,15,20,6,16,1,22,38,0]),([w42,w64,w92,w97,w111],[5,4,24,7,6,1,15,3,2,34,41,0]),([w50,w58,w92,w97,w111],[4,5,3,7,6,15,1,24,10,2,41,0]),([w35,w50,w92,w97,w111],[4,5,10,12,7,3,15,6,1,2,0]),([w50,w64,w78,w97,w111],[4,5,8,7,15,6,1,11,13,23,2,0]),([w22,w50,w64,w97,w111],[4,7,2,6,13,15,20,8,18,1,26,17,10,41]),([w50,w64,w92,w96,w111],[1,7,2,4,6,5,12,3,0]),([0x0500050005000500,w50,w64,w92,w111],[5,4,3,1,2,14,11,8,15,33,10,13]),([w40,w50,0xdcdcdcdcdcdcdcdc,w92,w111],[9,3,6,1,4,18,17,16,22,20,8,44]),([w46,w50,w92,w111],[1,4,2,3,5,8,6,9,27,14,40,44,0]),([w40,w46,w50,w92,w111],[9,8,4,3,1,6,2,16,20,22,46,0]),([0x5000500050005000,w50,w64,w92,w111],[4,1,6,2,9,7,11,3,16,24,17,12,39,40]),([w50,0xaf00af00af00af00,w64,w92,w111],[1,6,4,2,14,16,9,17,3,10,40,39]),([w40,w50,w58,w92,w111],[4,9,3,5,6,7,2,1,22,10,40,0]),([w35,w40,w50,w92,w111],[4,12,10,14,1,6,20,3,7,2,22,39,0]),([w40,w50,w64,w78,w111],[4,2,1,6,8,7,17,23,16,21,20,13,38,0]),([w22,w40,w50,w64,w111],[4,1,14,2,3,11,6,20,8,7,17,13,16,10]),([w50,w64,w92,0xf5f0f5f0f5f0f5f0,w111],[1,7,4,3,5,10,2,23,11,8,40,39,38]),([0xa0f0a0f0a0f0a0f0,w50,w64,w92,w111],[1,4,8,9,5,7,2,15,11,41]),([w35,w42,w50,w92],[9,4,2,6,10,1,12,11,36,42,47,41,0]),([w42,w50,w64,w78,w92],[5,4,8,1,2,9,21,23,24,13,38,0]),([w50,w64,w75,w92,w111],[4,2,6,5,3,9,1,28]),([0x3f003f003f003f00,w50,w64,w92,w111],[1,4,2,6,14,5,3,16,17,10,42,40]),([w50,w52,w64,w92,w111],[5,6,2,9,3,1,19,10,44]),([w50,w64,w92,w94,w111],[1,2,5,6,14,29,19,4,12,3,42,40]),([w50,w58,w76,w92,w111],[2,6,3,9,5,7,1,4,11,48,49]),([w50,w58,w92,w98,w111],[1,7,3,11,5,31,4,10,2,39,41,0]),([w34,w50,w58,w92,w111],[1,7,3,11,5,2,4,12,48,39,41,40,0]),([w50,w58,w78,w92],[1,7,12,5,3,2,9,13,39,41,0]),([w50,w64,w76,w92,w111],[5,2,6,3,9,1,19,48,49]),([w50,w64,w92,w98,w111],[1,7,5,3,11,31,4,10,2,8,41,39,0]),([w34,w50,w64,w92,w111],[1,4,8,3,11,5,2,16,32,21,40,38,0]),([w50,w58,w64,w78,w92],[1,7,3,2,8,12,30,17,19,13,39,0]),([w50,w64,w92,0xfaaafaaafaaafaaa,w111],[4,2,6,5,8,9,1]),([w22,w50,w64,w78,w92],[1,5,7,8,21,12,23,3,10,2,19,13,38]),([w50,0xafaaafaaafaaafaa,w64,w92,w111],[5,6,2,9,3,4,1,10,40,39])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x0_ok : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
noncomputable def s22_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s22_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LN (LN (LN (LN (LN (LN (LL s22_B s22_W s22_I3 s22_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s22_G5x0 : List StP := [([w39,w50,w64,w92,w111],[2,3,8,25,1,5,6,14,27,38,40,39,41,0]),([w50,w64,w92,w97,w111],[4,3,5,8,7,6,1,9,38,43,40,41,0]),([w40,w50,w64,w92,w111],[4,9,28,5,6,1,8,7,14,38,45,40,41,39,0]),([w42,w50,w64,w92,w111],[5,2,4,11,1,9,6,27,41,38,47,40,0]),([w50,w55,w64,w92,w111],[1,7,3,28,2,4,6,9,8,5,40,39,38,41,0]),([w20,w50,w64,w92,w111],[1,3,8,7,5,2,6,27,9,4,40,39,38,41,0]),([w50,w58,w92,w111],[1,7,2,11,4,5,6,3,9,10,41,48,40,39,0]),([w50,w58,w64,w92,w111],[1,7,2,11,3,6,9,4,40,39,38,41,0]),([w35,w50,w92,w111],[1,2,6,14,4,5,7,10,3,12,39,41,42,0]),([w50,w64,w78,w92,w111],[1,7,4,5,8,2,25,3,41,38,40,39,0]),([w22,w50,w64,w92,w111],[1,5,4,7,3,2,14,25,28,8,9,41,38,40,39,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x0_ok : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
noncomputable def s22_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s22_G5x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LN (LN (LN (LN (LN (LN (LL s22_B s22_W s22_I4 s22_G5x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s22_G6x0 : List StP := [([w50,w64,w92,w111],[1,7,4,2,3,8,5,6,9,39,38,41,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x0_ok : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
noncomputable def s22_D6 : BTree StP := (BL s22_G6x0)
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LL s22_B s22_W s22_I5 s22_G6x0_ok)
theorem s22_L : LowN true s22_R s22_T 7 := lowSearchT s22_B s22_I6 0 rfl
def s23_T : Nat := 0x8888e8aa8888e8aa
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,1,17)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x000000000000ffff,6,[0,1,2,3]) := mkSlice (w := 0) s23_B s1_B s1_L rfl
theorem s23_L : LowN true s23_R s23_T 7 := lowProjected (k := 6) s23_B s23_slice (by decide)
def s24_T : Nat := 0x88eaf3c088eaf3c0
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x00000000f0f0f0f0,7,[1,0,3,4]) := mkSlice (w := 4) s24_B s22_B s22_L rfl
theorem s24_L : LowN true s24_R s24_T 8 := lowProjected (k := 7) s24_B s24_slice (by decide)
def s25_T : Nat := 0x8080838880808388
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,3,19)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x00000000aaaaaaaa,6,[1,2,3,4]) := mkSlice (w := 1) s25_B s7_B s7_L rfl
theorem s25_L : LowN true s25_R s25_T 7 := lowProjected (k := 6) s25_B s25_slice (by decide)
def s26_T : Nat := 0x002c002c002c002c
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s26_B s20_B s20_L rfl
theorem s26_L : LowN true s26_R s26_T 5 := lowProjected (k := 4) s26_B s26_slice (by decide)
def s27_T : Nat := 0x008acf00008acf00
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,8,12),(3,0,8),(4,1,17)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x0000000033333333,5,[0,3,4,2]) := mkSlice (w := 0) s27_B s26_B s26_L rfl
theorem s27_L : LowN true s27_R s27_T 6 := lowProjected (k := 5) s27_B s27_slice (by decide)
def s28_T : Nat := 0x07f2f7f207f2f7f2
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,12,28)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x00000000ffff0000,6,[0,1,2,3]) := mkSlice (w := 16) s28_B s17_B s17_L rfl
theorem s28_L : LowN true s28_R s28_T 7 := lowProjected (k := 6) s28_B s28_slice (by decide)
def s29_T : Nat := 0xacecacecacecacec
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x000000000000ff00,3,[0,1,2]) := mkSlice (w := 8) s29_B s12_B s12_L rfl
theorem s29_L : LowN true s29_R s29_T 4 := lowProjected (k := 3) s29_B s29_slice (by decide)
def s30_T : Nat := 0xaac0eac0aac0eac0
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,14,30)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x00000000cccccccc,4,[0,2,3,4]) := mkSlice (w := 2) s30_B s29_B s29_L rfl
theorem s30_L : LowN true s30_R s30_T 5 := lowProjected (k := 4) s30_B s30_slice (by decide)
def s31_T : Nat := 0x08b808b808b808b8
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0x000000000000aaaa,3,[1,2,3]),(0x00000000000000ff,3,[0,2,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_Y : ∀ q ∈ s31_Z, SliceN true s31_R s31_T q := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s31_B s14_B s14_L rfl,mkSlice (w := 0) s31_B s12_B s12_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s31_t : Tabs := (2,11,s31_C.map (mkCut true s31_Z),(RN (RN (RN (RN (RL (4,0)) (RL (3,1))) (RL (7,6))) (RN (RN (RL (4,6)) (RL (11,10))) (RL (11,15)))) (RN (RN (RN (RL (3,2)) (RL (11,9))) (RL (7,15))) (RN (RL (4,12)) (RL (3,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s31_D2 : BTree StP := BL []
theorem s31_I2 : LevelNT true s31_T 2 s31_D2 := levelEmpty
noncomputable def s31_G3x0 : List StP := [([w44,w64,w92,w111],[1,7,4,6,8]),([w15,w50,w64,w92],[2,3,9,5,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G3x0_ok : K true s31_T s31_t 2 s31_D2 s31_G3x0 = true := rfl
noncomputable def s31_D3 : BTree StP := (BL s31_G3x0)
theorem s31_I3 : LevelNT true s31_T 3 s31_D3 := (LL s31_B s31_W s31_I2 s31_G3x0_ok)
noncomputable def s31_G4x0 : List StP := [([w50,w64,w92,w111],[3,10,2,1,7,4,6,5,11,12,13,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_G4x0_ok : K true s31_T s31_t 3 s31_D3 s31_G4x0 = true := rfl
noncomputable def s31_D4 : BTree StP := (BL s31_G4x0)
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := (LL s31_B s31_W s31_I3 s31_G4x0_ok)
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchT s31_B s31_I4 0 rfl
def s32_T : Nat := 0x08a808a808a808a8
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s32_B s14_B s14_L rfl
theorem s32_L : LowN true s32_R s32_T 4 := lowProjected (k := 3) s32_B s32_slice (by decide)
def s33_T : Nat := 0xaefeaefeaefeaefe
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s33_B s14_B s14_L rfl
theorem s33_L : LowN true s33_R s33_T 4 := lowProjected (k := 3) s33_B s33_slice (by decide)
def s34_T : Nat := 0x00808b8000808b80
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
def s34_Z : List SliceD := [(0x00000000aaaaaaaa,5,[1,2,3,4]),(0x00000000cccccccc,4,[0,2,3,4]),(0x000000000000ffff,5,[0,1,3,2]),(0x00000000ff00ff00,4,[4,2,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_Y : ∀ q ∈ s34_Z, SliceN true s34_R s34_T q := by
  unfold s34_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s34_B s31_B s31_L rfl,mkSlice (w := 2) s34_B s32_B s32_L rfl,mkSlice (w := 0) s34_B s15_B s15_L rfl,phaseSlice (w := 8) (flip := true) s33_B s33_L rfl,by simp⟩
def s34_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (3,[]))) (RN (RL (2,[(0,0,1)])) (RL (2,[(2,2,3)])))) (RN (RN (RL (1,[])) (RL (2,[]))) (RN (RL (0,[(0,0,1)])) (RL (0,[(2,2,3)])))))
def s34_t : Tabs := (8,32,s34_C.map (mkCut true s34_Z),(RN (RN (RN (RN (RN (RL (8,0)) (RL (7,10))) (RN (RL (15,31)) (RL (23,19)))) (RN (RN (RL (8,24)) (RL (8,1))) (RN (RL (7,19)) (RL (11,13))))) (RN (RN (RN (RL (7,3)) (RL (7,21))) (RN (RL (23,31)) (RL (7,12)))) (RN (RN (RL (11,10)) (RL (15,13))) (RN (RL (7,27)) (RL (23,21)))))) (RN (RN (RN (RN (RL (8,10)) (RL (7,13))) (RN (RL (7,4)) (RL (7,1)))) (RN (RN (RL (7,6)) (RL (8,4))) (RN (RL (11,3)) (RL (15,3))))) (RN (RN (RN (RL (8,12)) (RL (7,22))) (RN (RL (11,27)) (RL (7,20)))) (RN (RN (RL (7,5)) (RL (15,14))) (RN (RL (7,31)) (RL (23,22))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_W : TabsP true s34_R s34_T s34_t := ⟨cutsGoodT s34_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s34_D2 : BTree StP := BL []
theorem s34_I2 : LevelNT true s34_T 2 s34_D2 := levelEmpty
noncomputable def s34_G3x0 : List StP := [([w44,w98,w111,w123],[2,10,1,5,3,17,28,13,15]),([w9,w44,w58,w92],[10,1,2,16,3,4,27]),([w9,w34,w50,w64],[3,4,1,6,8,2,21])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G3x0_ok : K true s34_T s34_t 2 s34_D2 s34_G3x0 = true := rfl
noncomputable def s34_D3 : BTree StP := (BL s34_G3x0)
theorem s34_I3 : LevelNT true s34_T 3 s34_D3 := (LL s34_B s34_W s34_I2 s34_G3x0_ok)
noncomputable def s34_G4x0 : List StP := [([w20,w44,w92,w111,w123],[10,1,12,7,9,11,14,3,5]),([w44,w58,w92,w111,w123],[10,5,7,3,12,1,2,14,22,13,0]),([w9,w44,w64,w92,w111],[4,3,6,7,2,5,12,1,10,16,0]),([w50,w64,w98,w111,w123],[8,4,6,1,5,3,17,20,18,19,13,15,0]),([w34,w50,w64,w111,w123],[4,5,3,2,8,6,1,13,21,20,19,0]),([w9,w50,w58,w64,w92],[6,1,3,12,4,7,10,2,15,0]),([w9,w50,w64,w78,w92],[6,1,9,8,2,24,7,23,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G4x0_ok : K true s34_T s34_t 3 s34_D3 s34_G4x0 = true := rfl
noncomputable def s34_D4 : BTree StP := (BL s34_G4x0)
theorem s34_I4 : LevelNT true s34_T 4 s34_D4 := (LL s34_B s34_W s34_I3 s34_G4x0_ok)
noncomputable def s34_G5x0 : List StP := [([w44,w64,w92,w111,w123],[4,25,1,11,5,9,7,32,2,10,34,35,33,0]),([w50,w55,w64,w92,w111,w123],[7,5,1,11,9,6,2,8,3,29,4,36]),([w20,w50,w64,w92,w111,w123],[6,1,5,11,12,7,14,4,8,2,3,26,9,0]),([w50,w58,w64,w92,w111,w123],[6,5,3,7,12,4,1,8,2,14,18,13,0]),([w50,w64,w78,w92,w111,w123],[2,6,5,9,8,24,7,23,1,4,11,22,3,0]),([w22,w50,w64,w92,w111,w123],[6,8,9,2,7,5,11,4,1,3,30,39]),([w9,w50,w64,w92,w111],[6,8,2,3,4,7,5,9,16,1,37,40,38,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G5x0_ok : K true s34_T s34_t 4 s34_D4 s34_G5x0 = true := rfl
noncomputable def s34_D5 : BTree StP := (BL s34_G5x0)
theorem s34_I5 : LevelNT true s34_T 5 s34_D5 := (LL s34_B s34_W s34_I4 s34_G5x0_ok)
noncomputable def s34_G6x0 : List StP := [([w50,w64,w92,w111,w123],[2,31,6,4,25,1,11,5,7,9,33,38,34,37,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_G6x0_ok : K true s34_T s34_t 5 s34_D5 s34_G6x0 = true := rfl
noncomputable def s34_D6 : BTree StP := (BL s34_G6x0)
theorem s34_I6 : LevelNT true s34_T 6 s34_D6 := (LL s34_B s34_W s34_I5 s34_G6x0_ok)
theorem s34_L : LowN true s34_R s34_T 7 := lowSearchT s34_B s34_I6 0 rfl
def s35_T : Nat := 0xaac0aac0aac0aac0
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s35_B s12_B s12_L rfl
theorem s35_L : LowN true s35_R s35_T 4 := lowProjected (k := 3) s35_B s35_slice (by decide)
def s36_T : Nat := 0x8388838883888388
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x0000000000000f0f,4,[0,3,1]) := mkSlice (w := 0) s36_B s20_B s20_L rfl
theorem s36_L : LowN true s36_R s36_T 5 := lowProjected (k := 4) s36_B s36_slice (by decide)
def s37_T : Nat := 0xe888e888e888e888
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_slice : SliceN true s37_R s37_T (0x000000000000f0f0,4,[0,1,3]) := mkSlice (w := 4) s37_B s0_B s0_L rfl
theorem s37_L : LowN true s37_R s37_T 5 := lowProjected (k := 4) s37_B s37_slice (by decide)
def s38_T : Nat := 0x6e6e6e6e6e6e6e6e
def s38_R : List Nat := [0,1,2]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_slice : SliceN true s38_R s38_T (0x00000000000000f0,3,[0,1]) := mkSlice (w := 4) s38_B s3_B s3_L rfl
theorem s38_L : LowN true s38_R s38_T 4 := lowProjected (k := 3) s38_B s38_slice (by decide)
def s39_T : Nat := 0x08a008a008a008a0
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_slice : SliceN true s39_R s39_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s39_B s20_B s20_L rfl
theorem s39_L : LowN true s39_R s39_T 5 := lowProjected (k := 4) s39_B s39_slice (by decide)
def s40_T : Nat := 0x88e888e888e888e8
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_slice : SliceN true s40_R s40_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s40_B s0_B s0_L rfl
theorem s40_L : LowN true s40_R s40_T 5 := lowProjected (k := 4) s40_B s40_slice (by decide)
def s41_T : Nat := 0x3efe3efe3efe3efe
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s41_slice : SliceN true s41_R s41_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s41_B s38_B s38_L rfl
theorem s41_L : LowN true s41_R s41_T 5 := lowProjected (k := 4) s41_B s41_slice (by decide)
def s42_T : Nat := 0x88ea88ea88ea88ea
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s42_slice : SliceN true s42_R s42_T (0x000000000000f0f0,4,[0,1,3]) := mkSlice (w := 4) s42_B s21_B s21_L rfl
theorem s42_L : LowN true s42_R s42_T 5 := lowProjected (k := 4) s42_B s42_slice (by decide)
def stop_T : Nat := 0xff20a0a023008c8c
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,16,24),(4,2,18),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,7,[0,5,3,4,2]),(0xff00ff00ff00ff00,9,[5,0,2,4,1]),(0xf0f0f0f0f0f0f0f0,8,[5,3,0,1,4]),(0xa0a0a0a0a0a0a0a0,7,[5,3,1,4]),(0xffff0000ffff0000,7,[3,5,0,2,1]),(0x3333000033330000,6,[3,0,5,2]),(0xaaaaaaaaaaaaaaaa,8,[3,5,2,1,4]),(0x5555555555555555,7,[3,4,5,1,2]),(0x00000000ffffffff,6,[3,0,2,1,4]),(0xcccccccccccccccc,7,[2,0,4,5,3]),(0x0000000055555555,5,[3,1,4,2]),(0xffffffff00000000,5,[3,0,2,4,1]),(0x000000ff000000ff,5,[0,2,1,5]),(0x00ff00ff00ff00ff,7,[0,2,5,1,4]),(0x00cc00cc00cc00cc,4,[4,5,2,0]),(0xcccccccc00000000,4,[3,0,2,4]),(0x0505050505050505,5,[3,4,5,1]),(0x3030303030303030,5,[0,5,3,4]),(0x0000000005050505,4,[3,1,4]),(0x0404040404040404,4,[4,5,3]),(0x00000000f0f0f0f0,5,[0,3,1,4]),(0xf0f00000f0f00000,5,[3,5,0,1]),(0xf0f0f0f000000000,4,[3,0,4,1]),(0x3300330033003300,6,[4,0,5,2]),(0x4444444444444444,5,[2,4,5,3]),(0x000000aa000000aa,3,[2,1,5]),(0xaaaaaaaa00000000,4,[3,2,4,1]),(0xf000f000f000f000,7,[5,0,4,1]),(0x00f000f000f000f0,4,[0,5,1,4]),(0xaaaa0000aaaa0000,5,[3,5,2,1]),(0x000000000a0a0a0a,4,[3,1,4]),(0x00aa00aa00aa00aa,5,[2,5,1,4]),(0xcc00cc00cc00cc00,6,[2,0,4,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s2_B s2_L rfl,mkSlice (w := 8) stop_B s18_B s18_L rfl,mkSlice (w := 4) stop_B s19_B s19_L rfl,mkSlice (w := 5) stop_B s22_B s22_L rfl,mkSlice (w := 16) stop_B s23_B s23_L rfl,mkSlice (w := 16) stop_B s1_B s1_L rfl,mkSlice (w := 1) stop_B s24_B s24_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,mkSlice (w := 0) stop_B s27_B s27_L rfl,phaseSlice (w := 2) (flip := true) s28_B s28_L rfl,mkSlice (w := 0) stop_B s26_B s26_L rfl,mkSlice (w := 32) stop_B s30_B s30_L rfl,mkSlice (w := 0) stop_B s15_B s15_L rfl,mkSlice (w := 0) stop_B s34_B s34_L rfl,phaseSlice (w := 2) (flip := true) s33_B s33_L rfl,mkSlice (w := 34) stop_B s35_B s35_L rfl,mkSlice (w := 0) stop_B s36_B s36_L rfl,mkSlice (w := 4) stop_B s37_B s37_L rfl,mkSlice (w := 0) stop_B s20_B s20_L rfl,phaseSlice (w := 2) (flip := true) s38_B s38_L rfl,mkSlice (w := 4) stop_B s39_B s39_L rfl,mkSlice (w := 20) stop_B s40_B s40_L rfl,mkSlice (w := 36) stop_B s29_B s29_L rfl,mkSlice (w := 8) stop_B s1_B s1_L rfl,phaseSlice (w := 2) (flip := true) s41_B s41_L rfl,mkSlice (w := 1) stop_B s12_B s12_L rfl,mkSlice (w := 33) stop_B s29_B s29_L rfl,mkSlice (w := 12) stop_B s13_B s13_L rfl,mkSlice (w := 4) stop_B s32_B s32_L rfl,mkSlice (w := 17) stop_B s42_B s42_L rfl,mkSlice (w := 1) stop_B s20_B s20_L rfl,mkSlice (w := 1) stop_B s31_B s31_L rfl,phaseSlice (w := 10) (flip := true) s17_B s17_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (13,[(1,2,3)]))) (RL (1,[(3,1,2),(0,0,4)]))) (RN (RL (6,[(2,3,4)])) (RL (0,[(3,1,3)])))) (RN (RN (RL (9,[(2,2,3)])) (RL (13,[(3,0,1),(3,1,2)]))) (RN (RL (2,[(3,0,4)])) (RL (1,[(0,3,4),(3,5,0)]))))) (RN (RN (RN (RN (RL (7,[(0,0,1)])) (RL (1,[(0,0,2),(1,5,3)]))) (RL (23,[(3,1,3)]))) (RN (RL (1,[(0,1,2),(2,0,4),(3,6,3)])) (RL (1,[(3,0,4),(3,0,1)])))) (RN (RN (RL (20,[])) (RL (24,[]))) (RN (RL (1,[(0,0,2),(3,1,2),(0,3,4),(1,6,7)])) (RL (1,[(1,3,4),(0,5,2)])))))) (RN (RN (RN (RN (RN (RL (1,[(2,1,4),(1,0,4)])) (RL (1,[(2,0,4),(3,5,2)]))) (RL (2,[(3,3,4)]))) (RN (RL (2,[(0,1,4),(1,0,3),(0,6,4)])) (RL (9,[(2,1,3),(3,5,0)])))) (RN (RN (RL (1,[(2,3,4),(0,1,2)])) (RL (1,[(3,0,3),(3,1,2)]))) (RN (RL (1,[(1,0,4),(3,1,2),(0,3,4),(1,6,7)])) (RL (0,[(3,1,4)]))))) (RN (RN (RN (RN (RL (3,[(0,0,2),(0,1,3)])) (RL (13,[(1,1,2)]))) (RL (1,[(3,1,2),(2,2,3),(0,6,0)]))) (RN (RL (1,[(3,0,2),(0,1,2),(0,0,3)])) (RL (1,[(2,2,4),(3,5,0)])))) (RN (RN (RL (13,[(0,0,1)])) (RL (1,[(0,0,1),(3,3,4)]))) (RN (RL (6,[(0,3,4),(0,1,2),(1,5,6)])) (RL (1,[(3,0,2),(3,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[(1,1,3)])) (RL (1,[(3,0,3),(1,0,4)]))) (RL (1,[(3,1,2),(3,3,4),(1,6,0)]))) (RN (RL (1,[(0,1,2),(0,0,4),(3,6,2)])) (RL (4,[(3,1,2),(3,5,3)])))) (RN (RN (RL (4,[(0,2,3)])) (RL (2,[(0,1,4),(0,0,4)]))) (RN (RL (3,[(2,0,3),(3,4,1)])) (RL (0,[(0,2,3),(3,5,1)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (1,[(3,0,2),(3,0,3)]))) (RL (6,[(0,1,2)]))) (RN (RL (6,[(1,1,4)])) (RL (1,[(0,2,4),(3,5,0)])))) (RN (RN (RL (13,[(2,3,4),(0,0,1)])) (RL (1,[(0,0,1),(0,3,4)]))) (RN (RL (1,[(2,3,4),(3,1,2)])) (RL (13,[(2,1,2)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(0,2,3),(1,5,0)]))) (RL (2,[(1,0,3),(0,5,4)]))) (RN (RL (1,[(3,0,2),(0,1,2),(3,0,4)])) (RL (0,[(2,0,1)])))) (RN (RN (RL (19,[])) (RL (6,[(2,1,4),(3,5,0)]))) (RN (RL (0,[(0,0,4),(3,0,4),(0,2,3)])) (RL (0,[(0,2,3),(2,5,1)]))))) (RN (RN (RN (RN (RL (3,[(0,1,3),(3,4,2)])) (RL (6,[(3,1,4),(1,5,3)]))) (RL (1,[(3,0,3),(3,1,2),(0,0,2)]))) (RN (RL (6,[(0,0,4),(0,1,4)])) (RL (6,[(2,2,3)])))) (RN (RN (RL (3,[(2,2,3)])) (RL (7,[(2,1,2),(0,0,1)]))) (RN (RL (27,[(1,0,3),(0,4,2)])) (RL (1,[(0,0,4),(3,5,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[(0,1,4)])) (RL (1,[(0,0,3)]))) (RL (1,[(3,1,2),(0,0,3)]))) (RN (RL (6,[(2,3,4),(0,0,4)])) (RL (1,[(0,3,4),(3,0,1),(3,6,2)])))) (RN (RN (RL (1,[(0,1,2)])) (RL (1,[(3,1,2),(1,0,3),(0,6,2)]))) (RN (RL (3,[(2,0,3),(1,4,2)])) (RL (13,[(0,3,4),(1,2,3)]))))) (RN (RN (RN (RN (RL (6,[(3,1,3)])) (RL (1,[(1,0,3),(3,5,2)]))) (RL (1,[(3,1,2),(1,0,3)]))) (RN (RL (3,[(2,0,2),(0,1,3)])) (RL (9,[(2,1,3)])))) (RN (RN (RL (2,[(0,3,4),(0,1,4)])) (RL (1,[(0,0,1)]))) (RN (RL (12,[(3,0,1)])) (RL (1,[(3,0,3)])))))) (RN (RN (RN (RN (RN (RL (6,[(0,3,4)])) (RL (13,[(0,2,3)]))) (RL (1,[(3,1,2),(1,0,4),(0,6,2)]))) (RN (RL (6,[(3,1,3),(3,5,0)])) (RL (1,[(3,0,3),(3,0,1),(3,6,2)])))) (RN (RN (RL (6,[(0,3,4),(1,1,3)])) (RL (2,[(2,0,4),(1,5,3)]))) (RN (RL (2,[(0,1,4),(0,3,4),(3,6,2)])) (RL (1,[(3,0,2),(1,5,3)]))))) (RN (RN (RN (RN (RL (0,[(0,2,3)])) (RL (5,[(1,0,2),(0,4,3)]))) (RL (1,[(3,1,2),(0,0,2),(1,0,3)]))) (RN (RL (6,[(0,0,4),(1,5,1)])) (RL (5,[(1,0,3)])))) (RN (RN (RL (1,[(0,1,2),(0,0,4)])) (RL (1,[(0,0,1),(3,0,4)]))) (RN (RL (1,[(3,1,2),(0,0,2)])) (RL (32,[(2,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (1,[(0,0,2),(3,0,4)]))) (RL (4,[(3,2,3),(0,1,3)]))) (RN (RL (2,[(2,0,3)])) (RL (16,[(3,2,3)])))) (RN (RN (RL (16,[])) (RL (1,[(3,1,2),(1,2,3)]))) (RN (RL (24,[(1,0,1)])) (RL (5,[(0,2,3)]))))) (RN (RN (RN (RN (RL (3,[(0,0,2)])) (RL (1,[(0,0,3),(1,5,4)]))) (RL (6,[(0,1,2),(3,5,4)]))) (RN (RL (2,[(1,0,4),(0,5,1)])) (RL (1,[(2,2,4),(3,5,3),(1,6,0)])))) (RN (RN (RL (1,[(0,1,2),(1,3,4)])) (RL (7,[(3,1,3)]))) (RN (RL (1,[(3,1,2),(0,3,4),(1,0,4)])) (RL (7,[(0,2,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(2,1,4),(3,5,3),(1,6,0)])) (RL (1,[(2,2,3),(1,5,0)]))) (RL (6,[(0,1,2),(3,1,3),(3,6,0)]))) (RN (RL (2,[(3,0,3)])) (RL (1,[(3,0,1),(3,3,4)])))) (RN (RN (RL (9,[(0,0,1),(0,2,4)])) (RL (1,[(0,1,3),(1,5,0)]))) (RN (RL (0,[(3,0,4),(0,1,4)])) (RL (1,[(0,3,4),(2,0,3),(3,6,4)]))))) (RN (RN (RN (RL (4,[(1,0,1)])) (RL (28,[]))) (RN (RL (3,[(3,0,3),(0,1,3)])) (RL (1,[(0,3,4),(3,5,2),(0,6,1)])))) (RN (RN (RL (2,[(2,3,4),(3,5,1)])) (RL (9,[(0,1,3)]))) (RN (RL (2,[(1,3,4),(0,5,1)])) (RL (1,[(0,0,4),(1,0,4),(3,5,6)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (4,[(3,0,1)]))) (RL (1,[(3,1,2),(1,3,4),(2,6,0)]))) (RN (RL (1,[(3,0,2),(0,1,2),(3,3,4)])) (RL (0,[(2,0,1),(3,5,4)])))) (RN (RN (RL (3,[(3,0,3)])) (RL (2,[(0,1,4),(1,5,0)]))) (RN (RL (6,[(2,1,4),(1,5,3)])) (RL (1,[(0,3,4),(1,0,4)]))))) (RN (RN (RN (RN (RL (3,[(0,2,3),(0,1,3)])) (RL (1,[(0,0,2),(1,0,3)]))) (RL (6,[(2,1,3),(3,5,4)]))) (RN (RL (6,[(0,0,4),(2,1,3),(3,6,4)])) (RL (30,[(0,0,2)])))) (RN (RN (RL (4,[(3,1,3),(0,2,3)])) (RL (1,[(2,1,3),(1,5,0)]))) (RN (RL (2,[(0,1,4),(1,5,3),(0,3,4),(3,7,2)])) (RL (1,[(0,0,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,1,4),(1,0,4)])) (RL (1,[(2,0,4),(1,5,3)]))) (RL (6,[(0,1,3),(0,1,2)]))) (RN (RL (22,[])) (RL (10,[(2,2,3)])))) (RN (RN (RL (1,[(0,1,2),(0,3,4),(1,6,0)])) (RL (6,[(3,1,4),(3,5,2)]))) (RN (RL (2,[(0,3,4),(3,5,2)])) (RL (6,[(3,1,2)]))))) (RN (RN (RN (RN (RL (7,[(3,2,3)])) (RL (13,[(3,1,2)]))) (RL (2,[(1,0,4),(0,1,4)]))) (RN (RL (5,[(0,1,3),(0,0,3)])) (RL (5,[(2,2,3)])))) (RN (RN (RL (3,[(1,2,3),(2,4,0)])) (RL (7,[(3,1,3),(0,0,1)]))) (RN (RL (1,[(3,1,2),(0,3,4),(0,0,2)])) (RL (31,[(2,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(1,0,2)])) (RL (1,[(3,0,4),(3,5,2)]))) (RL (1,[(3,1,2),(0,0,2),(3,3,4)]))) (RN (RL (1,[(0,1,2),(1,0,2)])) (RL (13,[(2,0,2),(3,5,1)])))) (RN (RN (RL (1,[(0,1,2),(0,3,4),(3,6,2)])) (RL (2,[(3,0,4),(0,1,4)]))) (RN (RL (0,[(3,0,4)])) (RL (1,[(0,3,4),(0,0,2),(1,5,6)]))))) (RN (RN (RN (RN (RL (6,[(0,1,3)])) (RL (5,[(3,0,1)]))) (RL (1,[(3,1,2),(0,0,2),(1,6,3)]))) (RN (RL (1,[(3,0,2),(0,1,2),(1,0,3)])) (RL (1,[(2,2,4)])))) (RN (RN (RL (1,[(0,1,2),(0,3,4),(3,0,4),(1,7,3)])) (RL (13,[(0,3,4)]))) (RN (RL (1,[(3,1,2),(0,3,4),(1,6,0)])) (RL (1,[(3,3,4),(1,5,0)])))))) (RN (RN (RN (RN (RN (RL (3,[(0,2,3),(1,4,0)])) (RL (1,[(0,2,3),(3,5,0)]))) (RL (1,[(3,1,2),(3,0,4),(3,6,2)]))) (RN (RL (23,[(3,2,3),(0,1,3)])) (RL (0,[(2,0,1),(0,2,3)])))) (RN (RN (RL (6,[(0,3,4),(0,0,4),(1,1,3)])) (RL (1,[]))) (RN (RL (0,[(3,0,4),(0,2,3)])) (RL (0,[(0,2,3),(1,5,1)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (1,[(3,0,3),(2,0,3)]))) (RL (6,[(0,0,4),(3,5,2)]))) (RN (RL (1,[(0,1,2),(0,0,3),(3,6,2)])) (RL (1,[(1,0,4),(0,3,4),(3,6,1)])))) (RN (RN (RL (7,[(3,1,3),(3,5,0)])) (RL (0,[(1,1,3)]))) (RN (RL (2,[(1,3,4)])) (RL (1,[(2,0,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (3,[(0,1,3),(1,0,2),(0,5,3)]))) (RL (1,[(3,1,2),(3,3,4)]))) (RN (RL (3,[(2,2,3),(0,1,3)])) (RL (1,[(3,3,4),(3,0,1),(3,6,2)])))) (RN (RN (RL (1,[(0,1,2),(0,3,4)])) (RL (6,[(0,0,4),(3,5,1)]))) (RN (RL (1,[(0,1,2),(2,0,3),(3,6,4)])) (RL (13,[(0,3,4),(3,2,3)]))))) (RN (RN (RN (RN (RL (3,[(3,0,2)])) (RL (1,[(3,0,2),(2,2,3)]))) (RL (2,[(2,0,3),(0,1,4)]))) (RN (RL (20,[(0,1,3)])) (RL (1,[(0,2,4)])))) (RN (RN (RL (5,[(3,2,3),(0,1,3)])) (RL (1,[(0,0,1),(0,3,4),(1,5,6)]))) (RN (RL (8,[(3,1,2)])) (RL (13,[(0,1,2)])))))) (RN (RN (RN (RN (RN (RL (1,[(3,3,4)])) (RL (1,[(0,2,3)]))) (RL (2,[(0,1,4),(1,0,3)]))) (RN (RL (3,[(3,0,2),(3,4,1)])) (RL (1,[(3,0,1)])))) (RN (RN (RL (9,[(0,0,1)])) (RL (2,[(2,0,4),(3,5,3)]))) (RN (RL (25,[])) (RL (31,[(0,2,3)]))))) (RN (RN (RN (RN (RL (3,[(0,1,3)])) (RL (1,[(1,0,3),(0,5,2)]))) (RL (6,[(3,1,4),(0,1,2)]))) (RN (RL (3,[(0,1,3),(3,4,0)])) (RL (1,[(0,3,4),(3,5,2)])))) (RN (RN (RL (1,[(0,1,2),(3,0,4),(1,6,3)])) (RL (6,[(0,0,4),(2,5,1)]))) (RN (RL (13,[(3,0,1),(0,3,4)])) (RL (1,[(3,3,4),(1,0,3),(0,6,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(2,0,2)])) (RL (1,[(3,0,4),(2,0,4)]))) (RL (1,[(3,3,4),(2,0,2),(3,1,2)]))) (RN (RL (3,[(0,1,3),(1,0,2)])) (RL (1,[(3,0,1),(3,5,2),(1,6,3)])))) (RN (RN (RL (18,[])) (RL (6,[(0,1,4)]))) (RN (RL (24,[(1,0,1),(0,1,3)])) (RL (0,[(0,1,4),(0,2,3)]))))) (RN (RN (RN (RN (RL (8,[(0,0,4)])) (RL (5,[(2,0,2)]))) (RL (6,[(0,1,2),(0,0,4)]))) (RN (RL (6,[(3,1,4)])) (RL (17,[(0,2,3)])))) (RN (RN (RL (1,[(0,1,2),(1,3,4),(0,6,2)])) (RL (4,[(0,1,2)]))) (RN (RL (1,[(3,1,2),(1,0,4)])) (RL (1,[(0,0,2),(3,3,4)])))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (1,[(3,0,2),(0,0,2)]))) (RL (13,[(3,0,1),(0,1,2)]))) (RN (RL (1,[(0,1,2),(2,0,4),(3,6,2)])) (RL (13,[(2,0,2)])))) (RN (RN (RL (19,[(0,0,2)])) (RL (1,[(0,1,3),(3,5,0)]))) (RN (RL (6,[(0,3,4),(0,1,2),(0,0,4)])) (RL (1,[(0,3,4),(1,0,3)]))))) (RN (RN (RN (RL (3,[(3,0,3),(3,4,2)])) (RL (1,[(3,1,2),(2,2,3),(3,6,0),(1,5,7)]))) (RN (RL (8,[(0,1,2)])) (RL (1,[(0,3,4),(1,5,0)])))) (RN (RN (RL (3,[(2,2,3),(1,4,0)])) (RL (0,[(1,1,3),(0,5,2)]))) (RN (RL (6,[(1,3,4),(2,5,1)])) (RL (1,[(1,0,4),(0,5,2)])))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[(2,1,4)])) (RL (13,[(3,2,3)]))) (RL (2,[(1,3,4),(2,5,0)]))) (RN (RL (2,[(2,3,4)])) (RL (1,[(3,0,1),(3,5,2)])))) (RN (RN (RL (15,[])) (RL (1,[(2,2,3),(3,1,2)]))) (RN (RL (3,[(2,0,3)])) (RL (3,[(0,2,3),(1,0,2)]))))) (RN (RN (RN (RN (RL (9,[(0,2,4)])) (RL (1,[(2,0,3),(3,5,2)]))) (RL (6,[(3,1,3),(0,1,2)]))) (RN (RL (1,[(0,1,2),(1,0,3)])) (RL (1,[(3,0,1),(1,0,4)])))) (RN (RN (RL (1,[(3,0,2),(0,1,2),(0,3,4)])) (RL (1,[(2,1,3)]))) (RN (RL (5,[(3,1,3),(0,2,3)])) (RL (1,[(1,3,4),(0,5,0)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (5,[(1,0,2)]))) (RL (1,[(2,0,4),(3,1,2)]))) (RN (RL (12,[(0,0,1)])) (RL (1,[(3,0,1),(3,5,2),(3,6,3)])))) (RN (RN (RL (11,[(0,1,2)])) (RL (2,[(3,0,4),(1,5,3)]))) (RN (RL (5,[(3,1,3)])) (RL (1,[(3,0,2),(0,3,4)]))))) (RN (RN (RN (RN (RL (5,[(3,1,2)])) (RL (3,[(0,1,3),(0,4,0)]))) (RL (2,[(0,1,4),(2,5,0)]))) (RN (RL (3,[(0,1,3),(1,4,2)])) (RL (2,[(0,0,3),(0,1,4)])))) (RN (RN (RL (3,[(1,2,3),(0,4,1)])) (RL (1,[(0,0,1),(1,3,4)]))) (RN (RL (2,[(0,3,4),(1,5,0)])) (RL (1,[(3,0,2),(1,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(2,0,3)]))) (RL (6,[(2,3,4),(0,1,2)]))) (RN (RL (9,[(2,0,3),(0,0,1)])) (RL (1,[(3,0,4),(3,0,1),(3,6,2)])))) (RN (RN (RL (6,[(0,3,4),(3,5,2)])) (RL (6,[(3,1,4),(0,0,4)]))) (RN (RL (1,[(3,1,2)])) (RL (0,[(0,1,4)]))))) (RN (RN (RN (RN (RL (5,[(1,1,2)])) (RL (31,[]))) (RL (6,[(0,1,2),(1,5,4)]))) (RN (RL (3,[(1,0,3)])) (RL (1,[(0,2,4),(1,0,4)])))) (RN (RN (RL (2,[(0,3,4),(0,1,4),(1,6,3)])) (RL (0,[(0,0,1),(0,2,3)]))) (RN (RL (26,[])) (RL (4,[(3,1,3)])))))) (RN (RN (RN (RN (RN (RL (7,[(1,1,2)])) (RL (1,[(3,0,2),(0,5,3)]))) (RL (6,[(3,1,3),(3,5,2)]))) (RN (RL (13,[(2,1,2),(0,0,1)])) (RL (1,[(3,0,1),(0,3,4)])))) (RN (RN (RL (0,[(0,0,4),(0,2,3)])) (RL (2,[(2,0,4),(3,5,1)]))) (RN (RL (1,[(3,1,2),(0,3,4),(1,5,6)])) (RL (0,[(0,2,3),(3,5,4)]))))) (RN (RN (RN (RN (RL (1,[(2,1,4),(1,5,3)])) (RL (1,[(3,0,3),(3,5,2)]))) (RL (2,[(0,1,4),(1,5,3)]))) (RN (RL (3,[(0,1,3),(0,0,3)])) (RL (1,[(3,0,3),(2,2,4)])))) (RN (RN (RL (6,[(2,3,4),(3,5,0)])) (RL (9,[(1,2,3)]))) (RN (RL (1,[(2,0,3),(3,1,2)])) (RL (9,[(2,0,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (5,[(3,0,2)]))) (RL (6,[(0,1,2),(2,3,4),(3,6,0)]))) (RN (RL (2,[(2,3,4),(0,1,4)])) (RL (0,[(0,2,3),(2,0,1),(3,6,4)])))) (RN (RN (RL (0,[(0,0,4)])) (RL (1,[(3,1,2),(1,0,3),(2,6,2)]))) (RN (RL (6,[(2,1,4),(3,5,3)])) (RL (1,[(0,3,4),(1,0,3),(3,6,4)]))))) (RN (RN (RN (RN (RL (1,[(2,1,4),(1,5,0)])) (RL (1,[(0,0,3),(3,5,2)]))) (RL (8,[(3,1,2),(0,0,4)]))) (RN (RL (1,[(0,1,2),(2,0,4),(1,6,3)])) (RL (1,[(3,0,3),(3,0,1)])))) (RN (RN (RL (1,[(3,0,2),(0,1,2)])) (RL (5,[(0,1,2)]))) (RN (RL (0,[(3,0,4),(0,2,3),(3,6,4)])) (RL (1,[(3,3,4),(3,5,2)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,3,4),(3,5,1)])) (RL (1,[(3,0,3),(2,0,4)]))) (RL (1,[(2,0,2),(3,1,2)]))) (RN (RL (7,[(3,2,3),(3,5,0)])) (RL (2,[(3,0,4),(3,0,2)])))) (RN (RN (RL (1,[(0,1,2),(0,3,4),(1,0,4)])) (RL (1,[(3,1,2),(2,0,3),(1,6,4)]))) (RN (RL (0,[(0,0,4),(3,0,4)])) (RL (0,[(0,2,3),(3,5,0)]))))) (RN (RN (RN (RN (RL (6,[(0,0,4)])) (RL (1,[(3,2,3)]))) (RL (6,[(0,1,2),(1,1,4),(0,6,0)]))) (RN (RL (3,[(0,1,3),(1,4,0)])) (RL (13,[(2,1,3)])))) (RN (RN (RL (1,[(0,1,2),(1,3,4),(2,6,0)])) (RL (1,[(0,0,1),(1,5,3)]))) (RN (RL (13,[(2,3,4),(3,0,1)])) (RL (1,[(3,3,4),(0,0,3),(3,6,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(1,0,4)])) (RL (8,[(2,0,3)]))) (RL (6,[(2,3,4),(0,1,2),(0,0,4)]))) (RN (RL (1,[(3,0,2),(0,1,2),(0,0,4)])) (RL (7,[(1,1,4),(0,5,0)])))) (RN (RN (RL (17,[])) (RL (1,[(3,1,2),(3,0,3),(3,6,2)]))) (RN (RL (2,[(0,1,4),(1,0,3),(0,3,4),(3,7,2)])) (RL (1,[(0,3,4),(0,0,2)]))))) (RN (RN (RN (RN (RL (1,[(2,1,4),(3,5,0)])) (RL (1,[(0,0,4),(1,5,3)]))) (RL (1,[(3,1,2),(0,0,2),(3,6,3)]))) (RN (RL (3,[(1,0,3),(0,4,1)])) (RL (1,[(2,2,4),(1,5,0)])))) (RN (RN (RL (3,[(1,2,3)])) (RL (1,[(3,3,4),(0,0,1),(1,5,6)]))) (RN (RL (9,[(2,0,1)])) (RL (1,[(3,3,4),(0,0,2),(1,5,6)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (1,[(2,2,3),(3,5,0)]))) (RL (1,[(3,1,2),(0,0,2),(3,0,4)]))) (RN (RL (7,[(2,2,3)])) (RL (4,[(3,1,2)])))) (RN (RN (RL (2,[(0,3,4),(0,1,4),(1,0,3)])) (RL (29,[]))) (RN (RL (1,[(2,0,2),(3,1,2),(0,3,4),(1,6,7)])) (RL (1,[(2,0,3),(1,5,4)]))))) (RN (RN (RN (RL (7,[(2,1,2)])) (RL (6,[(0,0,4),(3,5,2),(3,6,1)]))) (RN (RL (3,[(0,0,3)])) (RL (1,[(1,0,4),(0,3,4),(3,6,2)])))) (RN (RN (RL (1,[(0,1,2),(3,3,4)])) (RL (9,[(1,2,3),(0,5,4)]))) (RN (RL (13,[(3,0,1)])) (RL (1,[(3,0,2),(0,0,4)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,0,4),(2,5,3)]))) (RL (1,[(3,1,2),(3,0,4),(1,6,3)]))) (RN (RL (1,[(3,0,2),(0,1,2),(1,3,4)])) (RL (5,[(2,1,2),(3,4,3)])))) (RN (RN (RL (1,[(3,0,3),(2,1,4)])) (RL (6,[(0,0,4),(1,5,1),(0,2,6)]))) (RN (RL (1,[(0,1,2),(2,0,3),(1,6,4)])) (RL (3,[(0,2,3),(0,1,3),(1,0,2)]))))) (RN (RN (RN (RN (RL (10,[(0,0,2)])) (RL (1,[(3,0,3),(0,0,2)]))) (RL (2,[(2,0,3),(3,5,4)]))) (RN (RL (2,[(0,1,4),(2,0,3),(3,6,4)])) (RL (1,[(3,0,1),(1,0,3)])))) (RN (RN (RL (0,[(0,0,4),(3,1,4),(0,2,3)])) (RL (1,[(2,1,3),(3,5,0)]))) (RN (RL (1,[(3,1,2),(0,3,4),(1,5,6),(3,0,4),(1,8,3)])) (RL (1,[(1,3,4),(2,5,0)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (13,[(2,2,3)]))) (RL (2,[(1,0,3)]))) (RN (RL (3,[(1,0,2),(0,4,3)])) (RL (1,[(1,0,3),(3,0,1),(3,6,2)])))) (RN (RN (RL (7,[(1,2,3)])) (RL (6,[(2,1,4)]))) (RN (RL (7,[(0,1,3),(1,5,4)])) (RL (0,[(3,1,4),(0,2,3)]))))) (RN (RN (RN (RN (RL (1,[(3,0,4),(2,1,4)])) (RL (13,[(1,0,2)]))) (RL (6,[(0,1,2),(1,1,4)]))) (RN (RL (18,[(0,0,2)])) (RL (1,[(3,0,4),(2,2,4)])))) (RN (RN (RL (1,[(3,0,4),(0,1,2)])) (RL (13,[(2,3,4)]))) (RN (RL (1,[(2,0,2),(3,1,2),(0,3,4)])) (RL (1,[(2,2,3),(1,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[(2,1,3)])) (RL (9,[(0,0,3)]))) (RL (1,[(3,1,2),(0,0,2),(1,3,4)]))) (RN (RL (1,[(2,0,4),(0,1,2)])) (RL (23,[(2,1,2),(3,4,3)])))) (RN (RN (RL (2,[(0,3,4)])) (RL (6,[(0,0,4),(3,1,4),(3,6,2)]))) (RN (RL (2,[(1,0,3),(0,3,4),(3,6,2)])) (RL (1,[(2,2,3),(0,5,0)]))))) (RN (RN (RN (RN (RL (1,[(3,0,4)])) (RL (5,[(0,0,3)]))) (RL (6,[(0,1,2),(1,5,4),(0,0,6)]))) (RN (RL (6,[(1,1,4),(0,5,0)])) (RL (5,[(3,2,3)])))) (RN (RN (RL (1,[(2,0,3),(0,1,2)])) (RL (24,[(0,1,3)]))) (RN (RL (4,[(3,2,3)])) (RL (1,[(3,3,4),(3,5,0)])))))) (RN (RN (RN (RN (RN (RL (5,[(2,1,2)])) (RL (1,[(2,2,3)]))) (RL (9,[(2,0,1),(0,0,3)]))) (RN (RL (23,[(0,1,3)])) (RL (1,[(3,0,1),(1,5,3)])))) (RN (RN (RL (1,[(0,1,2),(1,0,4)])) (RL (1,[(0,1,3)]))) (RN (RL (6,[(0,3,4),(0,1,2)])) (RL (1,[(2,0,3),(0,3,4)]))))) (RN (RN (RN (RN (RL (13,[(2,0,3)])) (RL (1,[(2,0,3),(3,0,3),(1,6,5)]))) (RL (5,[(3,0,3),(3,1,3)]))) (RN (RL (1,[(3,0,3),(0,1,2)])) (RL (1,[(0,3,4)])))) (RN (RN (RL (3,[(2,2,3),(3,4,1)])) (RL (1,[(0,0,1),(1,0,3)]))) (RN (RL (1,[(3,1,2),(1,3,4)])) (RL (1,[(0,0,4),(1,0,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[(0,1,4),(1,5,0)])) (RL (1,[(0,0,3),(1,0,4)]))) (RL (2,[(2,3,4),(1,5,0)]))) (RN (RL (3,[(3,2,3)])) (RL (1,[(1,3,4),(3,0,1),(3,6,2)])))) (RN (RN (RL (7,[(0,1,3)])) (RL (2,[(0,1,4),(3,5,0)]))) (RN (RL (3,[(2,0,3),(3,4,2)])) (RL (9,[(0,2,4),(3,5,3)]))))) (RN (RN (RN (RN (RL (3,[(0,1,3),(3,0,2)])) (RL (1,[(3,0,2),(1,0,3)]))) (RL (1,[(3,1,2),(2,0,4),(1,6,3)]))) (RN (RL (16,[(0,0,1)])) (RL (1,[(0,2,4),(1,5,0)])))) (RN (RN (RL (13,[(0,0,1),(0,3,4)])) (RL (0,[(0,0,1)]))) (RN (RL (1,[(3,1,2),(0,3,4)])) (RL (4,[(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (3,[(0,2,3)])) (RL (1,[(0,0,2),(3,5,3)]))) (RL (1,[(3,1,2),(1,0,4),(2,6,3)]))) (RN (RL (2,[(3,0,3),(3,5,1)])) (RL (30,[])))) (RN (RN (RL (2,[(0,3,4),(1,0,3)])) (RL (1,[(3,1,2),(2,0,3),(3,6,4)]))) (RN (RL (7,[(0,0,1),(0,1,3),(1,6,4)])) (RL (3,[(0,2,3),(0,1,3),(1,5,2)]))))) (RN (RN (RN (RN (RL (5,[(1,0,1)])) (RL (1,[(0,0,3),(1,0,3),(3,5,6)]))) (RL (2,[(1,0,4)]))) (RN (RL (1,[(0,1,2),(2,0,3),(3,6,2)])) (RL (5,[(3,0,3)])))) (RN (RN (RL (1,[(0,1,2),(0,0,3)])) (RL (6,[(1,1,4),(0,0,4)]))) (RN (RL (1,[(3,1,2),(0,3,4),(3,0,4),(1,7,3)])) (RL (1,[(2,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(0,1,4),(3,5,0)])) (RL (1,[(3,0,2),(3,0,4)]))) (RL (1,[(2,2,3),(3,1,2),(1,3,4)]))) (RN (RL (1,[(0,1,2),(1,0,4),(2,6,3)])) (RL (10,[(1,2,3)])))) (RN (RN (RL (5,[(0,1,3)])) (RL (2,[(0,0,4)]))) (RN (RL (1,[(3,0,4),(3,1,2),(0,3,4),(1,6,7)])) (RL (1,[(0,0,2)]))))) (RN (RN (RN (RN (RL (2,[(0,1,4)])) (RL (3,[(0,1,3),(2,4,0)]))) (RL (6,[(0,0,4),(0,1,2),(1,6,5)]))) (RN (RL (1,[(3,0,2),(0,1,2),(3,0,3)])) (RL (5,[(1,2,3)])))) (RN (RN (RL (21,[])) (RL (13,[(0,0,2)]))) (RN (RL (9,[(2,0,1),(0,2,4)])) (RL (1,[(0,0,2),(1,3,4)])))))) (RN (RN (RN (RN (RN (RL (6,[(0,3,4),(0,0,4)])) (RL (1,[(3,0,2)]))) (RL (23,[(3,1,3),(0,2,3)]))) (RN (RL (3,[(2,0,2),(3,4,3)])) (RL (1,[(3,0,1),(1,3,4)])))) (RN (RN (RL (0,[(3,1,4),(0,0,4)])) (RL (1,[(1,0,3)]))) (RN (RL (0,[(3,0,4),(0,1,4),(0,2,3)])) (RL (1,[(1,3,4)]))))) (RN (RN (RN (RL (1,[(3,0,3),(2,1,4),(1,5,6)])) (RL (1,[(3,1,2),(2,2,3),(3,6,0)]))) (RN (RL (7,[(1,1,2),(0,5,0)])) (RL (1,[(2,0,3),(3,5,4)])))) (RN (RN (RL (1,[(0,1,2),(3,3,4),(1,6,0)])) (RL (1,[(3,0,3),(0,0,1)]))) (RN (RL (1,[(3,0,4),(3,1,2)])) (RL (13,[(1,2,3),(0,5,1)])))))))))))
def stop_t : Tabs := (572,185,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (24,17))) (RL (56,34))) (RN (RN (RL (25,17)) (RL (39,18))) (RL (56,50)))) (RN (RN (RN (RL (60,28)) (RL (7,36))) (RL (62,54))) (RN (RN (RL (53,48)) (RL (57,35))) (RL (53,32))))) (RN (RN (RN (RN (RL (24,26)) (RL (60,30))) (RL (24,21))) (RN (RN (RL (3,1)) (RL (53,50))) (RL (7,32)))) (RN (RN (RN (RL (56,32)) (RL (29,16))) (RL (59,51))) (RN (RN (RL (59,27)) (RL (62,50))) (RL (7,4)))))) (RN (RN (RN (RN (RN (RL (37,36)) (RL (45,36))) (RL (25,9))) (RN (RN (RL (39,35)) (RL (39,51))) (RL (63,55)))) (RN (RN (RN (RL (56,48)) (RL (24,22))) (RL (24,4))) (RN (RN (RL (56,0)) (RL (59,35))) (RL (60,26))))) (RN (RN (RN (RN (RL (29,28)) (RL (2,23))) (RL (7,35))) (RN (RN (RL (29,5)) (RL (56,12))) (RL (39,23)))) (RN (RN (RN (RL (7,23)) (RL (37,23))) (RL (24,1))) (RN (RL (2,16)) (RL (10,6))))))) (RN (RN (RN (RN (RN (RN (RL (2,34)) (RL (25,49))) (RL (63,31))) (RN (RN (RL (2,32)) (RL (39,33))) (RL (58,34)))) (RN (RN (RN (RL (24,8)) (RL (24,12))) (RL (10,14))) (RN (RN (RL (10,8)) (RL (58,27))) (RL (58,30))))) (RN (RN (RN (RN (RL (24,28)) (RL (62,38))) (RL (2,8))) (RN (RN (RL (2,5)) (RL (56,4))) (RL (24,13)))) (RN (RN (RN (RL (7,5)) (RL (37,8))) (RL (7,0))) (RN (RL (37,4)) (RL (7,31)))))) (RN (RN (RN (RN (RN (RL (39,55)) (RL (59,19))) (RL (3,0))) (RN (RN (RL (53,49)) (RL (45,44))) (RL (2,35)))) (RN (RN (RN (RL (29,21)) (RL (29,6))) (RL (53,36))) (RN (RN (RL (39,5)) (RL (62,26))) (RL (3,18))))) (RN (RN (RN (RN (RL (58,26)) (RL (7,19))) (RL (56,26))) (RN (RN (RL (60,36)) (RL (56,36))) (RL (53,16)))) (RN (RN (RN (RL (60,44)) (RL (37,48))) (RL (29,4))) (RN (RL (24,32)) (RL (15,14)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,6)) (RL (25,33))) (RL (58,18))) (RN (RN (RL (39,38)) (RL (39,32))) (RL (57,41)))) (RN (RN (RN (RL (37,5)) (RL (15,6))) (RL (2,38))) (RN (RN (RL (2,50)) (RL (58,6))) (RL (58,28))))) (RN (RN (RN (RN (RL (58,50)) (RL (60,38))) (RL (56,16))) (RN (RN (RL (53,21)) (RL (53,51))) (RL (7,38)))) (RN (RN (RN (RL (24,0)) (RL (29,18))) (RL (62,46))) (RN (RL (24,5)) (RL (7,28)))))) (RN (RN (RN (RN (RN (RL (7,6)) (RL (58,36))) (RL (45,40))) (RN (RN (RL (37,0)) (RL (45,32))) (RL (2,4)))) (RN (RN (RN (RL (56,40)) (RL (25,48))) (RL (37,1))) (RN (RN (RL (29,31)) (RL (60,34))) (RL (2,55))))) (RN (RN (RN (RN (RL (37,33)) (RL (3,27))) (RL (37,34))) (RN (RN (RL (57,49)) (RL (56,20))) (RL (45,13)))) (RN (RN (RN (RL (39,34)) (RL (37,40))) (RL (25,27))) (RN (RL (24,40)) (RL (10,26))))))) (RN (RN (RN (RN (RN (RN (RL (2,18)) (RL (29,26))) (RL (24,18))) (RN (RN (RL (62,30)) (RL (39,50))) (RL (62,28)))) (RN (RN (RN (RL (60,52)) (RL (24,20))) (RL (10,42))) (RN (RN (RL (29,13)) (RL (58,46))) (RL (60,6))))) (RN (RN (RN (RN (RL (24,16)) (RL (2,22))) (RL (7,1))) (RN (RN (RL (24,48)) (RL (56,6))) (RL (29,0)))) (RN (RN (RN (RL (37,55)) (RL (37,16))) (RL (7,18))) (RN (RL (58,55)) (RL (7,55)))))) (RN (RN (RN (RN (RN (RL (53,55)) (RL (59,26))) (RL (3,34))) (RN (RN (RL (53,52)) (RL (53,33))) (RL (3,33)))) (RN (RN (RN (RL (2,26)) (RL (29,12))) (RL (58,38))) (RN (RN (RL (56,28)) (RL (62,44))) (RL (3,32))))) (RN (RN (RN (RN (RL (37,32)) (RL (7,26))) (RL (57,33))) (RN (RN (RL (3,19)) (RL (56,49))) (RL (53,23)))) (RN (RN (RN (RL (3,35)) (RL (37,49))) (RL (39,36))) (RN (RL (25,1)) (RL (24,6))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP := [([w64,w102,0xffdf5f5fdcdc5050,w127],[1,26,38,2,56,65,9,79,85])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G3x0_ok : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
noncomputable def stop_D3 : BTree StP := (BL stop_G3x0)
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_G3x0_ok)
noncomputable def stop_G4x0 : List StP := [([w30,w71,w92,w102,w127],[25,35,15,10,1,9,4,43,91,132,11,58,108,105,117]),([w19,w71,w92,w102,w127],[4,35,15,9,1,6,26,43,91,25,58,108,105,117]),([w26,w64,w102,w127,w134],[1,26,16,56,2,43,58,59,65,79,9,171,85,3,398]),([w64,w71,w100,w102,w127],[1,26,88,3,15,96,5,78,16,114,2]),([w4,w71,w92,w102,w127],[4,16,25,5,1,18,43,35,68,134,53,413,280])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_G4x1 : List StP := [([w64,w71,w74,w102,w127],[1,26,2,25,16,38,9,59,392,398]),([w64,w71,w102,w118,w127],[1,2,3,11,15,88,134,78,16,114,26]),([w18,w71,w92,w117,w127],[4,5,16,1,65,116,88,3,43,178,53,413]),([w64,w71,w102,w112,w127],[1,26,2,25,16,38,9,59,280,0]),([w60,w64,w102,w114,w127],[10,26,2,115,38,11,9,4,0]),([w7,w64,w102,w114,w127],[2,38,11,26,28,9,56,1,24,4,118])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x1_ok : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
noncomputable def stop_D4 : BTree StP := (BN (BL stop_G4x0) (BL stop_G4x1))
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LL stop_B stop_W stop_I3 stop_G4x0_ok) (LL stop_B stop_W stop_I3 stop_G4x1_ok))
noncomputable def stop_G5x0 : List StP := [([w26,w64,w111,w123,w127,w134],[1,12,19,16,56,2,43,73,107,59,75,61,79,9,174,125,173,147,3,396,0]),([w29,w64,w71,w92,w102,w127],[1,16,26,25,4,15,17,5,3,9,43,65,6,95,50,58,276,404,401,398]),([w71,w92,w102,w117,w127],[18,15,16,5,65,9,1,26,280,412,400,0]),([w17,w64,w71,w102,w127],[18,15,1,11,16,26,5,10,43,58,280,414,415,0]),([w40,w64,w102,w119,w123,w127],[1,11,3,9,15,6,16,2,5,8,12,144,92,4]),([w64,w102,w114,w123,w127],[8,11,10,2,38,115,1,12,9,4,24,365,504,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w19,w47,w60,w92,w102,w127],[4,35,1,45,27,26,29,15,9,25,6,16,145,56,2]),([w4,w47,w60,w92,w102,w127],[4,25,28,1,18,27,6,2,16,122,128,53,280,292]),([w30,w71,w92,w111,w123,w127],[19,35,12,15,1,9,31,121,43,91,75,61,132,11,10,73,153,105,117,0]),([w64,w71,w100,w111,w123,w127],[1,19,12,3,15,5,16,96,78,75,61,114,2,133,87,158,159,0]),([w64,w71,w92,w102,w127,w135],[1,4,16,13,15,25,17,43,65,5,88,63,26,3,280,404,398]),([w18,w64,w71,w92,w102,w127],[1,4,16,5,26,15,17,25,3,43,95,58,53,280,404,398,0]),([w19,w40,w60,w92,w102,w127],[4,35,17,1,26,13,9,6,43,91,25,2,92,141,157,58,108,0]),([w4,w40,w60,w92,w102,w127],[4,25,1,18,5,28,16,6,43,35,2,151,68,60,53,433,280,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w26,w64,w71,w102,w127],[18,45,15,1,11,16,88,43,6,392,400,402,0]),([w64,w71,w92,w102,w127,w134],[1,26,16,10,5,15,17,96,43,59,4,58,3,280,404,398,0]),([w40,w60,w64,w102,w118,w127],[2,17,3,4,11,1,7,60,47,9,16,78,26,0]),([w40,w60,w64,w102,w112,w127],[2,10,26,4,1,16,38,11,59,9,161,162,3,434,280,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w18,w47,w60,w92,w117,w127],[6,2,5,4,7,1,65,66,182,3,16,28,27,172,53,292]),([w71,w92,w102,w127,w133],[13,45,137,35,16,1,10,5,18,280,391,393,0]),([w64,w71,w74,w111,w123,w127],[1,19,2,12,16,38,9,125,59,166,113,155,156,390,396,0]),([w18,w40,w60,w92,w117,w127],[6,16,5,4,7,1,65,66,60,3,2,28,43,116,53,433,0]),([w19,w50,w60,w92,w127,w135],[1,4,2,6,28,14,25,5,71,9,76,35]),([0x3333ffff3300cccc,w50,w92,w102,w127,w135],[1,2,6,28,14,13,25,5,9,11,63,15,35,641])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w64,w71,w85,w102,w127],[1,3,15,11,16,26,5,47,78,38,280,409,407,0]),([w7,w40,w64,w102,w118,w127],[2,3,11,15,28,30,16,9,1,139,5,26]),([w7,w40,w64,w102,w112,w127],[2,30,38,11,16,26,28,9,25,4,1,24,118,59,3,0]),([w4,w18,w50,w60,w92,w127],[4,28,6,2,14,5,66,18,638])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BN (BL stop_G5x2) (BL stop_G5x3)) (BL stop_G5x4)))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x2_ok) (LL stop_B stop_W stop_I4 stop_G5x3_ok)) (LL stop_B stop_W stop_I4 stop_G5x4_ok)))
noncomputable def stop_G6x0 : List StP := [([w18,w47,w60,w64,w92,w102,w127],[6,2,4,1,7,5,45,15,26,17,25,3,16,9,27,53,280,275,286,293,0]),([w47,w56,w64,w102,w123,w127],[6,10,23,2,3,67,1,16,4,7,27,13,11,9,24,288,239,324,278,344]),([w18,w40,w60,w64,w92,w102,w127],[6,16,4,1,5,7,26,15,17,25,3,2,95,9,43,58,53,280,404,286,435,0]),([w40,w64,w89,w102,w123,w127],[36,8,20,11,29,6,1,3,16,10,12,9,7,5,30,49,24,353,409,462,463,0]),([w7,w50,w64,w92,w102,w115,w127],[2,6,3,14,13,15,9,28,4,7,11,1,181,72,26,238,219]),([w7,w50,w64,w92,w102,w104,w127],[2,3,13,11,9,28,15,5,4,48,14,1,142,26]),([w50,w60,w64,w92,w102,w105,w127],[11,6,17,4,1,14,3,5,29,45,27,9,7,280]),([w50,w64,w92,w102,w119,w123,w127],[1,11,6,3,8,15,13,4,29,9,72,56,12,123,697,218,239,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w7,w47,w64,w92,w102,w127,w135],[6,2,9,13,11,15,4,7,28,1,99,16,5,56,63,25,26,3,275,278]),([w18,w47,w64,w92,w117,w123,w127],[4,6,2,5,68,12,7,10,17,66,97,185,3,16,149,1,23,74,304,293,0]),([w7,w40,w64,w92,w102,w127,w135],[6,16,13,9,15,4,7,28,25,17,1,99,2,60,63,26,3,280,404,319]),([w18,w40,w64,w92,w117,w123,w127],[4,6,16,5,68,12,7,10,17,66,97,60,3,2,13,154,1,73,74,445,435,0]),([w18,w50,w60,w92,w102,w127,w133],[6,2,4,28,26,14,5,1,25,35,93,71,9,85,76,15,66,17,641,640]),([w7,w50,w64,w92,w102,w127,w129],[6,11,18,13,9,28,14,4,29,26,25,1,24,124,59,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w3,w47,w64,w109,w123,w127],[6,4,2,3,1,10,16,23,27,29,8,7,340,336,288]),([w40,w64,w85,w109,w123,w127],[2,4,31,3,30,1,5,12,20,8,75,38,473,411,470,337]),([w40,w64,w90,w102,w123,w127,w135],[1,13,2,8,16,4,7,21,15,17,9,60,25,44,12,3,511]),([w50,w64,w88,w109,w123,w127],[2,4,32,34,7,17,1,14,12,8,40,10,11,33,20,581,335,470,580])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w29,w64,w71,w92,w111,w123,w127],[1,16,12,19,15,6,21,22,17,5,3,9,43,75,61,2,146,152,106,73,107,270,388,397,396,0]),([w7,w17,w40,w64,w102,w127],[18,11,6,17,30,4,7,26,10,1,24,58,5,280,415,457,319,0]),([w50,w64,w88,0xff00f000ff005000,w123,w127],[1,5,2,12,4,3,8,31,17,14,10,11,9,20,485,583,571]),([w24,w50,w64,w88,w102,w123,w127],[5,1,3,20,8,12,15,9,2,14,7,11,4,129,87,103,140,47,488,218]),([w50,w64,w88,w102,0xfff0f0f0ff505050,w123,w127],[1,5,3,8,4,7,20,11,15,9,148,2,12,47,489,218]),([w4,w18,w50,w64,w92,w123,w127],[6,68,2,7,4,8,14,5,66,18,698,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w47,w60,w64,w92,w102,w127,w135],[4,1,6,11,7,13,2,15,10,25,17,16,5,9,63,26,3,278,275]),([w40,w60,w64,w92,w102,w127,w135],[4,1,6,16,13,7,10,15,17,25,2,9,43,60,63,26,3,280,404,286,0]),([w19,w50,w60,w92,w102,w127],[13,9,28,11,15,14,104,5,1,26,27,45,17,25,642,219,638,0]),([w4,w50,w60,w92,w102,w127],[5,28,9,14,25,11,13,1,18,27,80,47,53,658,280,640,0]),([w50,w60,w64,w92,w102,w127,w129],[11,6,26,10,4,1,14,13,29,27,18,59,9,109,3,280])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w47,w64,w77,w102,w123,w127],[67,1,13,3,2,16,11,8,12,4,10,7,9,24,280,369,324]),([w8,w47,w64,w102,w123,w127],[6,10,23,2,3,49,1,9,11,18,27,4,29,13,24,15,288,221,372]),([w17,w40,w60,w64,w102,w127],[18,11,15,16,26,6,29,30,5,10,58,9,7,280,415,286,0]),([w16,w40,w64,w102,w123,w127],[17,2,1,3,8,11,7,5,12,4,10,38,9,24,280,484,490,479]),([w50,w60,w92,w102,w127,w133,w135],[2,6,4,13,28,11,25,14,1,5,97,9,15,26,17,35,638,639,0]),([w18,w50,w60,w67,w92,w102,w127],[6,2,4,28,1,14,26,5,15,10,35,71,93,9,76,17,85,53,641,662]),([w50,w64,0xf0f0f0f0f0505050,w102,w123,w127,w135],[1,2,5,8,13,11,15,4,7,9,14,25,44,21,12,3,218,509])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w47,w60,w92,w102,w117,w127],[18,15,6,2,29,65,1,101,5,16,13,27,28,7,11,280,275,291,289,0]),([w47,w64,w92,w102,w113,w123,w127],[1,3,6,2,13,11,9,15,4,16,106,55,56,12,25,351]),([w40,w60,w92,w102,w117,w127],[17,138,6,16,18,29,1,15,5,2,13,28,7,43,280,404,291,432,0]),([w40,w64,w92,w102,w113,w123,w127],[1,3,17,13,6,16,9,30,4,2,20,21,92,12,25,481]),([0xaaaaaaaaaa888888,w64,w92,w102,w123,w127,w135],[1,6,2,8,13,11,15,4,7,9,14,5,25,44,21,12,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w40,w64,w102,w118,w123,w127],[1,11,3,17,2,9,16,4,60,7,20,30,8,5,479,489,484,0]),([w40,w64,w85,w102,w118,w123,w127],[1,11,5,8,4,7,20,2,3,15,9,60,16,17,12,47,479]),([w40,w64,w102,w112,w123,w127],[5,8,10,7,16,11,38,1,2,12,9,30,49,24,3,111,479,503,506,280,505,0]),([w50,w60,w64,w92,w102,w115,w127],[2,6,3,4,1,17,13,7,11,89,80,14,72,9,26,219,238]),([w3,w50,w64,w102,w118,w123,w127],[5,1,2,3,11,13,9,15,6,4,77,8,12,175,160,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w47,w62,w64,w92,w102,w127],[27,9,3,2,11,25,7,18,6,13,4,23,15,10,16,221,256,348,311]),([w40,w62,w64,w92,w102,w127],[36,9,13,4,3,12,47,30,5,29,2,414,395,425,348,349,479]),([w50,w60,w64,w92,w102,w104,w127],[2,13,17,4,1,3,5,11,48,41,64,7,16,9,26,549]),([w7,w50,w64,w92,w102,w105,w127],[3,6,11,9,28,14,15,5,4,29,1,123,45,95,26])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w50,w64,w92,w102,w123,w127,0xffffffffff222222],[1,6,2,8,13,18,11,4,7,9,16,5,86,64,44,33,12,3]),([w50,w64,0xdddddddddd000000,w92,w102,w123,w127],[1,6,2,18,15,11,9,33,4,21,7,34,71,14,64]),([w7,w18,w47,w64,w92,w102,w127],[6,2,5,9,28,4,7,45,26,15,1,24,25,3,16,56,53,319,280]),([w7,w18,w40,w64,w92,w102,w127],[6,16,5,9,28,4,7,26,15,13,1,24,25,3,2,58,17,53,280,319]),([w40,w64,w85,w108,w123,w127],[5,8,31,20,10,1,11,102,16,3,9,38,15,479,411,485,484]),([w25,w40,w64,w85,w102,w123,w127],[2,1,20,12,3,11,9,15,5,8,49,4,16,7,113,38,47]),([w19,w50,w64,w92,w123,w127,w135],[13,9,11,21,4,7,8,12,14,5,6,2,25,15,44,3,219,0]),([w50,w64,0xf0f0f0f0f0c0c0c0,w102,w123,w127,w135],[1,2,6,8,13,11,15,4,7,9,14,5,25,44,21,12,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w50,w64,w92,w102,0xffcfcfcfff000000,w123,w127],[1,2,6,18,15,13,11,9,4,7,30,12,25]),([w7,w50,w64,w92,w102,w118,w127],[2,6,3,13,11,15,9,28,4,7,1,139,72,77,26,238,219,0]),([w7,w50,w64,w92,w102,w112,w127],[2,6,18,9,26,4,28,25,11,119,1,24,124,93,59,14,82,3,686,238,318,556,687,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w19,w47,w64,w92,w102,w123,w127],[9,15,8,4,13,11,6,2,3,21,16,106,56,26,329,0]),([w4,w47,w64,w92,w102,w123,w127],[8,9,7,21,4,5,2,13,18,12,3,16,11,24,74,280,233,304,0]),([w19,w40,w64,w92,w102,w123,w127],[9,15,13,16,6,8,3,4,17,21,2,73,12,92,26,465,353,233,0]),([w4,w40,w64,w92,w102,w123,w127],[8,5,16,13,9,7,21,4,18,6,12,3,2,60,24,74,280,233,445,0]),([w50,w60,w92,w102,w127,w135,w136],[2,6,4,28,14,13,25,5,1,71,9,11,76,63,15,35,640,641,0]),([w7,w18,w50,w64,w92,w127,w135],[6,2,14,5,4,7,9,28,1,63,26,53,641])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w3,w47,w60,w64,w102,w127],[45,16,6,15,2,29,3,10,11,18,13,9,7,280,285,286]),([w40,w64,w99,w111,w123,w127],[2,10,3,30,36,19,164,5,12,1,11,20,169,70,51,411,426,427])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w3,w5,w47,w64,w102,w123,w127],[6,1,2,11,13,9,3,21,12,16,18,4,15,8,25,7,50]),([w47,w64,w81,w102,w123,w127],[6,2,3,1,54,17,13,16,24,365,364,296]),([w64,w71,w85,w111,w123,w127],[20,3,15,1,5,90,11,16,12,19,78,70,38,274,411,407,410,0]),([w7,w40,w64,w85,w102,w127],[11,47,30,3,2,15,5,26,4,1,7,24,38,280,409,453,456,0]),([w40,w64,w90,w102,w123,w127],[17,1,13,3,2,16,54,20,7,12,4,5,8,49,24,280,510,484,463]),([w40,w64,w86,w102,w123,w127],[6,10,3,30,1,11,20,4,12,5,8,18,15,9,7,24,411,517,518,507,463,519]),([w7,w50,w64,w88,w102,w127],[2,32,34,10,17,14,64,9,28,4,11,7,47,1,24,575,556,455,577]),([w18,w50,w60,w92,w117,w127],[6,2,14,4,7,1,5,65,66,27,177,138,135,116,3,28,53,642,641,548,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w50,w64,w92,w102,0xffddddddff000000,w123,w127],[1,2,6,18,15,13,11,9,4,7,14,12,25]),([w47,w64,w92,w102,w122,w127],[18,45,1,29,8,15,13,16,40,11,10,7,280,331,330]),([w26,w64,w71,w111,w123,w127],[23,52,1,11,16,10,18,180,43,6,56,400,390,399,0]),([w64,w71,w92,w111,w123,w127,w134],[1,19,16,12,5,15,21,22,17,96,43,75,61,133,87,59,6,73,107,3,274,388,396,0]),([w40,w64,w92,w102,w122,w127],[36,8,1,20,40,6,26,29,2,16,7,280,414,330]),([w50,w60,w64,w92,w102,w118,w127],[2,6,3,4,1,17,13,7,11,81,47,72,9,26,219,238,0]),([w50,w60,w64,w92,w102,w112,w127],[2,6,26,10,4,1,18,119,71,93,9,143,109,76,85,14,280,238,217,434,0]),([w7,w38,w50,w92,w102,w127,w135],[6,11,2,13,15,1,7,9,28,14,99,5,63,25,3,688,641,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w47,w60,w92,w102,w127,w133],[45,67,29,35,6,2,13,11,10,16,5,1,28,9,280,275,279,0]),([w3,w47,w64,w110,w123,w127],[6,10,23,2,3,4,16,1,22,11,15,27,29,13,9,8,288,359]),([w40,w60,w92,w102,w127,w133],[36,47,35,6,16,26,13,29,1,2,5,28,9,27,280,404,279,0]),([w40,w64,w85,w110,w123,w127],[5,8,31,20,10,1,11,102,16,3,9,70,38,15,479,411,495]),([w50,w64,w88,w110,w123,w127],[1,5,2,12,4,3,8,17,11,22,10,9,20,7,495,377,571])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w64,w71,w92,w102,w127],[10,3,45,4,30,15,13,5,1,404,398,400,217,0]),([w5,w40,w64,w85,w102,w123,w127],[2,1,21,11,8,12,5,9,16,7,4,15,60,113,38,25,3,50,492]),([w5,w50,w64,w88,w102,w123,w127],[5,1,2,11,9,3,21,12,8,14,7,4,15,129,87,103,25,50,488,218]),([w18,w50,w60,w64,w92,w127,w135],[6,14,2,5,4,7,1,10,25,63,9,15,17,26,53,641])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w50,w64,w73,w92,w102,w123,w135],[1,6,2,13,11,9,4,7,37,34,44,79,8,131,21,3,130,12]),([w3,w47,w64,w106,w123,w127],[16,1,12,4,13,2,3,11,8,10,19,15,23,29,27,9,7,6,309,281,287]),([w40,w64,w85,w106,w123,w127],[1,11,12,4,31,5,16,3,20,8,15,9,70,49,102,38,406,447,310,430]),([w50,w64,w88,w106,w123,w127],[1,5,2,12,4,3,8,17,11,7,10,19,9,20,447,308,571])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w50,w64,w92,w102,w123,w130,w135],[1,6,2,15,11,9,4,5,7,131,14,150,8,130,44,12,3,226]),([w3,w7,w47,w64,w102,w127],[16,10,6,45,2,3,9,4,11,15,28,29,54,1,24,7,13,285,320,317]),([w71,w92,w111,w123,w127,w133],[23,137,35,13,16,19,10,5,1,31,70,27,51,274,395,389,394,0]),([w40,w60,w64,w85,w102,w127],[47,2,15,5,26,30,3,7,4,11,9,38,280,409,429,0]),([w50,w60,w64,w88,w102,w127],[14,64,32,48,17,5,7,47,11,34,9,549,575,408])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_G6x19 : List StP := [([w3,w47,w64,w102,w123,w127,w135],[6,1,2,11,13,9,15,4,7,16,56,8,25,44,21,12,3]),([w40,w64,w85,w102,w123,w127,w135],[1,11,5,8,4,7,21,2,16,9,60,17,25,44,15,12,3,491]),([w50,w64,w100,w111,w123,w127],[2,32,34,10,33,19,165,17,14,1,170,167,83,51,573,397,426]),([w50,w64,w88,w102,w123,w127,w135],[1,2,5,8,4,7,14,21,15,176,136,11,9,25,44,12,3,218,488])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x19_ok : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BL stop_G6x0) (BN (BL stop_G6x1) (BL stop_G6x2))) (BL stop_G6x3)) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BN (BN (BL stop_G6x6) (BL stop_G6x7)) (BL stop_G6x8)) (BL stop_G6x9)))) (BN (BN (BN (BL stop_G6x10) (BL stop_G6x11)) (BN (BL stop_G6x12) (BL stop_G6x13))) (BN (BL stop_G6x14) (BN (BN (BL stop_G6x15) (BL stop_G6x16)) (BN (BN (BL stop_G6x17) (BL stop_G6x18)) (BL stop_G6x19))))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x1_ok) (LL stop_B stop_W stop_I5 stop_G6x2_ok))) (LL stop_B stop_W stop_I5 stop_G6x3_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LL stop_B stop_W stop_I5 stop_G6x9_ok)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x10_ok) (LL stop_B stop_W stop_I5 stop_G6x11_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LL stop_B stop_W stop_I5 stop_G6x13_ok))) (LN (LL stop_B stop_W stop_I5 stop_G6x14_ok) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x15_ok) (LL stop_B stop_W stop_I5 stop_G6x16_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x17_ok) (LL stop_B stop_W stop_I5 stop_G6x18_ok)) (LL stop_B stop_W stop_I5 stop_G6x19_ok))))))
noncomputable def stop_G7x0 : List StP := [([w3,w47,w64,w102,w123,w127],[1,2,3,11,12,4,10,8,16,15,9,7,6,13,240,288,352,280,287,339,0]),([w40,w64,w85,w102,w123,w127],[1,11,5,16,20,8,3,15,7,12,4,9,2,30,38,280,488,411,479,430,472,233,0]),([w50,w64,w88,w102,w123,w127],[1,2,17,12,4,3,11,8,34,10,7,9,20,488,573,549,580,571,218,221,353,0]),([w50,w64,w89,w92,w102,w123,w127],[8,36,6,32,20,13,29,11,9,12,1,5,2,24,7,353,646,464,226,696,0]),([w50,w56,w64,w92,w102,w123,w127],[41,36,5,9,13,3,14,55,24,352,353,219,714,0]),([w3,w50,w64,w85,w102,w123,w127],[5,1,13,3,15,8,2,11,20,7,12,4,14,9,39,24,280,233,728,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w3,w47,w63,w64,w111,w123],[30,2,10,4,1,7,6,115,27,23,29,8,19,288,327,230,326]),([w2,w3,w47,w64,w111,w123],[2,6,4,19,3,8,12,38,288,338,224,282]),([w40,w63,w64,w85,w111,w123],[34,30,10,4,31,20,3,15,1,11,17,8,51,411,416,460]),([w2,w40,w64,w85,w111,w123],[2,30,4,31,8,5,3,1,36,12,20,411,471,475,461,416])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w18,w50,w60,w64,w92,w102,w127],[6,2,15,14,4,26,5,7,1,45,57,17,27,25,9,642,548,280,217,286,661,219,0]),([0x33333333cccccccc,w50,w92,w111,w123,w127],[8,14,7,5,1,21,13,11,12,4,210,694,282,192]),([w11,w50,w64,w92,w111,w127],[7,14,8,5,2,21,6,9,12,210,753,192,282])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w50,w64,w92,w102,w123,w127,w130],[14,8,10,6,1,18,5,9,11,24,7,3,221,227,225,223,226,0]),([w50,w64,w73,w92,w102,w123,w127],[10,37,34,7,1,9,11,13,18,104,3,24,234,235,232,226,231,0]),([w49,w50,w64,w92,w109,w123,w127],[10,4,3,1,2,14,8,7,12,46,5,19,336,543,553,335]),([w1,w50,w64,w92,w109,w123,w127],[10,4,3,1,33,2,14,41,48,19,6,8,7,336,213,600,335,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w7,w50,w64,w92,w102,w127,w135],[6,2,14,10,15,13,4,7,9,5,28,57,17,47,1,99,80,26,660,557,280,318,319,219,0]),([w18,w50,w64,w92,w117,w123,w127],[6,2,14,5,4,7,10,12,66,89,81,135,17,23,68,74,703,641,226,707,0]),([0xaaaaaaaaaa000000,w50,w64,w92,w102,w123,w127,w135],[1,2,8,4,7,14,21,15,46,57,13,94,6,11,25,44,12,3,366,218]),([0x0000000000aaaaaa,w50,w64,w92,w102,w123,w127,w135],[1,2,4,5,8,7,14,13,21,41,48,6,9,11,25,44,15,12,3,604,508,749,218,366,0]),([w18,w50,w64,w92,w123,w127,w135],[8,14,7,1,6,5,2,12,21,15,11,10,13,17,221,352,216,641,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w32,w47,w64,w111,w123,w127],[2,30,3,1,4,18,27,12,23,29,19,265,210,322]),([w47,w64,w92,w109,w123,w127],[4,3,1,10,13,16,12,5,11,8,7,341,336,265,0]),([w47,w56,w64,w111,w123,w127],[16,10,19,7,2,1,13,3,67,11,9,55,282,272,200,344,0]),([w40,w64,w89,w111,w123,w127],[20,31,36,11,4,8,1,3,16,5,49,262,423,462,282,419,0]),([w40,w64,w87,w111,w123,w127],[3,2,30,1,17,4,31,12,20,8,5,395,468,467,342,469]),([w40,w64,w92,w109,w123,w127],[4,3,6,30,17,10,1,2,12,31,5,8,474,395,334,337,0]),([w50,w64,w92,w102,w123,w127,w131],[8,6,17,18,13,2,14,1,9,24,3,365,616,615]),([w50,w64,w69,w92,w102,w123,w127],[6,37,10,23,7,11,1,34,17,13,18,9,41,4,112,3,24,620,232,619,218,239,226,618,0]),([0x1010505010105050,w33,w64,w111,w123,w127],[3,31,17,20,4,27,6,51,2,13,16,70,264,395]),([w50,w64,w85,w92,w109,w123,w127],[6,10,2,7,3,19,20,13,5,33,8,1,32,14,646,711,337,672,470,335,0]),([w3,w50,w64,w92,w109,w123,w127],[10,4,3,6,23,1,5,27,29,19,2,14,8,7,336,613,674,711,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w47,w64,w92,w102,w123,w127,w133],[23,67,6,2,3,13,11,10,8,16,4,5,1,24,7,280,265,328,277,298,0]),([w2,w3,w47,w64,w111,w123,w127],[6,29,23,2,19,3,8,18,288,267,210,338,0]),([w37,w47,w64,w92,w102,w123,w127],[3,21,1,9,2,6,5,8,16,67,11,24,221,265,350,298,325,0]),([w40,w64,w92,w102,w123,w127,w133],[36,8,13,3,16,6,12,20,2,4,5,30,1,24,7,280,395,464,424,439,0]),([w2,w40,w64,w85,w111,w123,w127],[2,31,4,20,8,5,3,38,411,416,475,471,461,0]),([w37,w40,w64,w92,w102,w123,w127],[6,30,20,3,1,9,5,16,36,8,2,13,24,365,395,480,439,459,0]),([w2,w50,w64,w88,w111,w123,w127],[2,34,10,19,7,8,12,4,17,3,100,20,573,475,579,416,196,195,582,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w5,w47,w64,w65,w92,w111,w123,w127],[21,6,2,9,22,3,7,12,18,13,11,5,4,16,1,10,265,272,264,378]),([w5,w40,w64,w65,w92,w111,w123,w127],[21,6,16,9,22,3,13,12,7,18,5,30,4,2,1,10,73,395,274,523]),([w50,w64,w88,w111,w123,0xfffff0f0ffff5050,w127],[32,8,51,5,17,39,7,11,12,10,2,573,262,584,483,585,496,0]),([w24,w50,w64,w88,w111,w123,w127],[8,20,32,7,17,5,9,33,31,15,2,14,1,11,10,262,587,486,588,572,586,578,493,496,0]),([w64,0xd0d05050d0d05050,w92,w111,w123,w127],[3,31,17,27,20,4,6,51,13,16,2,70,264,395]),([w7,w17,w50,w64,w92,w102,w127],[18,13,29,9,28,6,11,15,3,7,26,10,1,24,2,5,280,319,659,685,0]),([w50,w64,w92,w102,w123,w127,w135,w136],[6,2,4,9,13,11,15,8,7,14,5,1,25,44,21,3,715,641,366,508,537,699,0]),([w38,w50,w64,w92,w102,w123,w127,w135],[6,2,13,11,15,4,10,17,21,7,1,9,16,5,25,44,3,715,641,664,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w33,w47,w64,w111,w123,w127],[3,27,52,23,18,4,16,264,265,260]),([w8,w47,w64,w111,w123,w127],[49,10,8,22,51,2,4,6,3,282,375,372,288,0]),([w47,w64,w83,w111,w123,w127],[3,10,1,8,23,4,13,2,16,22,265,379,369,376]),([w33,w40,w64,w111,w123,w127],[3,31,17,27,20,4,6,51,16,2,70,13,264,395]),([w40,w64,w85,w111,w123,w126,w127],[2,8,20,7,51,5,3,16,111,411,416,483,484,0]),([w50,0xaaaaeeee0000cccc,w64,w92,w111,w123,w127],[12,9,19,15,7,8,13,2,46,34,11,3,14,312,545,552,551]),([w50,w60,w64,w92,w102,w127,w135],[6,2,15,10,14,4,13,7,1,5,57,17,27,47,80,9,26,660,548,280,217,286,219,0]),([w0,w50,w64,w92,w102,w123,w127,w135],[13,1,4,6,11,8,14,7,27,29,5,9,2,25,44,21,15,12,3,352,746,353,508])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w47,w62,w64,w92,w111,w123,w127],[10,3,1,9,2,21,11,16,265,345,210,346,0]),([w40,w62,w64,w92,w111,w123,w127],[36,9,13,3,12,20,30,5,6,2,22,4,414,395,477,476,262,423,416,0]),([w26,w33,w64,w111,w123,w127],[3,27,52,23,18,4,16,264,265,630]),([w33,w50,w111,w123,w127,w133],[23,52,27,35,2,6,14,4,11,13,120,21,264,192,631]),([w25,w50,w64,w85,w92,w102,w123,w127],[6,1,20,8,12,2,3,13,11,15,9,5,4,14,7,18,77,47,232,730,0]),([w50,w64,w90,w92,w102,w123,w127,w135],[1,6,54,4,7,15,13,2,21,17,20,5,11,25,44,12,3,508,353,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w50,w64,0xeeeeaaaacccc0000,w92,w111,w123,w127],[10,3,2,12,19,7,1,14,8,5,543,212,544,257]),([w50,w60,w92,w102,w117,w127],[6,2,3,10,14,1,4,5,7,122,28,15,128,18,238,657,548,219,280,0]),([w50,w64,w92,w102,w113,w123,w127],[6,2,3,14,1,13,21,4,9,17,32,11,7,46,5,27,20,715,232,353,716,239,233,219,717,0]),([w50,w64,w92,w102,0xffcccccc00000000,w123,w127],[37,41,7,10,13,11,34,9,18,23,8,24,42,221,219,352,718,743,670,667])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([0x22222222ffff2222,w50,w64,w92,w111,w123,w127],[10,3,2,12,69,7,6,14,1,34,235,248,249,250]),([w47,w66,w92,w111,w123,w127],[10,1,4,35,42,16,382,210,381,258,272]),([w40,w66,w92,w111,w123,w127],[1,35,17,6,16,4,13,2,12,20,184,5,8,527,421,423,526,380,416]),([w50,w64,w92,w102,w118,w123,w127],[1,13,2,3,17,8,6,11,4,7,20,101,32,5,9,508,232,730,489,218,238,219,670,0]),([w50,w64,w85,w92,w102,w118,w123,w127],[1,6,8,4,7,20,5,2,3,11,15,13,9,17,77,12,47,672,232,0]),([w50,w64,w92,w102,w112,w123,w127],[1,10,4,5,9,18,2,11,13,12,42,6,112,82,24,3,747,232,748,219,238,670,218,280,727,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w47,w64,w92,w111,w123,w127,w132],[10,19,15,7,12,1,13,5,11,8,16,265,212,268,267,262]),([w47,w64,w92,w111,w123,w127,w128],[12,9,19,7,3,8,10,13,11,6,2,84,16,5,312,258,255,313,267]),([w40,w64,w92,w111,w123,w127,w132],[1,6,12,19,20,7,15,5,36,27,2,419,395,420,262,188,268]),([w40,w64,w92,w111,w123,w127,w128],[9,12,19,13,7,6,16,3,8,10,2,5,419,449,421,388,450,262]),([w25,w40,w64,w85,w111,w123,w127],[20,5,8,7,11,10,31,9,3,15,2,1,30,38,416,486,487,411,469,0]),([w50,w62,w64,w92,w102,w127],[13,9,11,15,18,14,25,4,5,7,216,219,352,348,221,192,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w5,w40,w64,w86,w111,w123,w127],[9,11,84,21,49,7,18,8,12,22,6,20,5,30,15,10,50,414,524,282,411,274]),([w50,w64,w92,w111,w123,w127,0xffffffffcfcf0000],[6,2,10,23,52,1,14,8,22,15,57,7,3,613,215,614,427,195,205]),([w17,w50,w60,w64,w92,w102,w127],[18,13,6,15,29,11,1,27,26,10,2,5,9,7,280,659,286,0]),([w50,w64,w85,w92,w108,w123,w127],[10,31,5,1,2,3,8,14,20,359,232,646,672,0]),([w16,w50,w64,w92,w102,w123,w127],[6,17,1,32,8,7,23,2,5,4,13,11,10,14,18,9,24,280,730,232,645,0]),([w8,w50,w64,w92,w102,w123,w127],[1,15,13,10,40,23,8,27,39,24,371,216,613,232,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w50,w64,w92,w111,w123,w127,0xffffffffdddd0000],[10,6,2,69,1,33,7,14,3,213,212,215,214]),([w7,w18,w50,w64,w92,w102,w127],[6,2,14,15,26,5,9,28,4,7,45,57,17,1,24,25,642,557,280,318,319,0]),([w50,w64,w77,w92,w102,w123,w127],[17,13,1,32,9,29,27,10,7,5,14,12,8,2,24,280,368,731,654,751,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w47,w61,w92,w111,w123,w127],[10,22,1,15,4,16,385,210,255,258,384]),([w40,w61,w92,w111,w123,w127],[1,18,6,16,4,5,15,2,12,20,31,8,529,421,388,528,383,416]),([w17,w31,w50,w64,w102,w123,w127],[6,3,13,18,1,9,2,11,15,23,27,24,365,625,623,216])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w6,w47,w64,w92,w111,w123,w127],[23,7,18,8,9,21,4,22,110,16,274,300,258,303]),([w47,w64,w92,w111,w122,w123,w127],[23,8,1,52,18,10,15,40,16,274,331,333,265,0]),([w6,w40,w64,w92,w111,w123,w127],[20,31,4,9,5,12,127,8,18,2,274,419,421,444,443]),([w40,w64,w92,w111,w122,w123,w127],[36,20,8,1,40,12,49,6,19,2,274,414,395,466,0]),([w19,w50,w64,w92,w102,w123,w127],[6,2,3,9,13,11,8,4,14,12,17,23,32,7,5,21,703,353,701,698,239,233,219,0]),([w4,w50,w64,w92,w102,w123,w127],[6,2,14,8,18,10,5,9,7,4,46,20,24,74,744,699,280,239,233,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w50,w64,w92,w99,w111,w123,w127],[6,12,1,19,36,7,2,32,14,332,646,644,426,195,0]),([w50,w64,w92,0xf0f0fcfc0000cccc,w111,w123,w127],[9,13,2,12,19,7,3,8,5,11,20,15,37,33,32,643,673,449,679,195,205]),([w18,w50,w64,w92,w102,w123,w127,w133],[6,2,4,8,14,7,12,5,13,11,15,21,3,79,1,24,66,17,641,238,699,216,700,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w50,w64,w92,w102,0xff222222ff222222,w123,w127],[15,1,13,4,11,18,94,14,33,34,12,64,46,7,244,242,241,243,232,0]),([w47,w64,w84,w111,w123,w127],[18,23,29,16,1,13,10,8,7,262,297,272,296]),([w40,w64,w91,w111,w123,w127],[20,31,17,4,3,2,54,8,16,12,5,395,262,510,497]),([w40,w64,w86,w111,w123,w127],[20,31,27,18,11,4,6,8,15,30,5,10,262,519,411,282,419,0]),([w50,w64,w92,w102,w115,w123,w127],[1,3,4,9,13,2,17,6,11,7,46,14,89,8,367,218,559,238,219,553,232,0]),([w5,w50,w64,w85,w92,w102,w123,w127],[6,1,21,8,2,13,11,12,5,9,7,20,3,15,14,18,77,25,232,492,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([w3,w7,w47,w64,w111,w123,w127],[16,12,127,2,3,9,8,19,11,10,23,54,15,52,1,4,28,22,284,306,281,316,282,267,0]),([w3,w5,w47,w64,w111,w123,w127],[23,13,27,9,6,2,7,22,11,3,10,4,50,267,252,361,288,323,362,0]),([w40,w60,w64,w85,w111,w123,w127],[2,20,31,15,5,3,30,12,19,9,10,38,274,411,428,332,416,429,0]),([w5,w49,w50,w64,w92,w102,w123,w127],[1,2,21,8,6,13,11,14,12,9,7,46,3,4,15,5,32,72,25,50,562,561]),([w50,w60,w64,w88,w111,w123,w127],[2,32,10,34,17,19,14,15,31,12,9,20,573,538,574,405,332,262,416,0]),([w50,w64,w92,w102,w104,w123,w127],[8,13,34,2,3,17,11,4,9,1,33,14,604,549,597,238,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_G7x20 : List StP := [([w1,w7,w50,w64,w92,w102,w127],[10,3,2,64,9,4,14,15,28,48,6,94,1,11,24,7,320,596,556,557,601,0]),([w50,w64,w68,w92,w102,w127],[15,9,12,13,4,2,14,5,10,45,7,220,216,192,219])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
noncomputable def stop_G7x21 : List StP := [([w47,w60,w92,w111,w123,w127,w133],[23,67,52,8,1,35,27,10,6,16,5,2,9,22,274,265,271,264,273,0]),([w7,w47,w64,w92,w102,w127],[3,10,6,2,26,9,28,15,4,13,1,11,24,7,16,5,320,275,290,294,0]),([w64,w71,w92,w111,w123,w127],[3,6,30,1,19,90,15,12,10,5,2,395,403,396,400,206,0]),([w40,w60,w92,w111,w123,w127,w133],[36,20,1,31,8,6,12,19,16,2,13,5,9,27,274,395,422,264,273,0]),([w7,w40,w64,w92,w102,w127],[3,10,17,6,30,13,9,26,28,4,1,24,7,2,5,404,319,318,431,437,0]),([w50,w60,w64,w85,w92,w102,w127],[6,47,2,64,7,5,15,3,4,1,13,9,14,280,648,286,219,548,0]),([w3,w7,w50,w64,w92,w102,w127],[5,45,29,9,32,14,15,6,28,10,54,2,1,24,7,13,280,653,319,557,683,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
noncomputable def stop_G7x22 : List StP := [([w17,w40,w64,w102,w123,w127],[11,1,3,6,17,16,8,29,18,30,12,10,7,5,24,280,439,500,501,233,502,414,507,0]),([w50,w64,w92,w102,w122,w127],[15,13,11,18,39,26,4,1,40,8,10,7,216,219,704,280,0]),([w3,w17,w50,w64,w102,w123,w127],[5,1,13,29,3,8,15,11,14,12,7,27,82,10,24,280,674,233,232,216,736]),([w18,w50,w64,w67,w92,w102,w123,w127],[6,2,4,8,17,13,11,14,12,5,7,15,10,3,1,24,74,641,232,633,661,700,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
noncomputable def stop_G7x23 : List StP := [([w1,w5,w50,w64,w92,w102,w123,w127],[1,2,12,5,7,11,3,9,41,33,21,14,6,32,4,15,87,103,8,25,50,191,216,516,239,218,0]),([w50,w60,w92,w102,w127,w133],[6,2,26,15,14,4,13,11,104,1,28,5,10,9,238,219,637,280,638,0]),([w50,w64,w81,w92,w102,w123,w127],[6,3,54,17,1,14,5,13,81,2,29,24,365,741,363,666,0]),([w50,w64,w90,w92,w102,w123,w127],[17,13,1,32,54,7,20,6,2,12,4,5,8,11,24,280,508,752,750,751,0]),([w50,w64,w86,w92,w102,w123,w127],[27,18,6,20,8,13,11,12,5,68,24,353,646,216,516,0]),([w5,w11,w50,w64,w92,w111,w127],[14,8,21,9,23,7,6,22,13,2,11,10,62,210,215,282,757,192])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x23_ok : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
noncomputable def stop_G7x24 : List StP := [([w47,w64,w92,w107,w123,w127],[23,18,29,1,8,10,16,126,7,274,298,258,299]),([w47,w64,w92,w110,w123,w127],[3,10,4,1,22,12,13,16,5,11,8,265,359,298,0]),([w40,w64,w92,w107,w123,w127],[20,17,90,1,8,13,4,121,2,12,5,16,274,439,421,438]),([w40,w64,w92,w110,w123,w127],[3,10,17,31,4,1,20,6,2,12,5,16,8,395,439,358,357,0]),([w7,w50,w64,w85,w92,w102,w127],[13,47,7,9,28,32,15,11,5,26,4,1,24,14,280,648,319,681,557,0]),([w50,w64,w85,w92,w110,w123,w127],[6,10,2,3,8,22,20,7,13,5,9,33,32,14,646,232,358,672,495,377,0]),([w3,w50,w64,w92,w110,w123,w127],[10,4,3,6,23,1,22,5,27,29,2,14,8,359,613,674,232,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x24_ok : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
noncomputable def stop_G7x25 : List StP := [([w49,w50,w64,w92,w110,w123,w127],[1,12,4,3,8,2,46,14,22,17,10,9,11,5,7,359,377,553,552,567,568]),([w1,w50,w64,w92,w110,w123,w127],[1,12,4,3,2,22,17,10,14,9,41,33,48,8,11,6,359,377,599,600,567,568,0]),([w50,w64,w92,w102,0xff303030ff303030,w123,w127],[3,6,4,11,7,13,37,15,1,32,54,20,23,5,12,45,616,244,622]),([w50,w64,w92,w102,w105,w123,w127],[1,5,11,37,7,3,13,9,17,23,6,352,368,280,654,238,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x25_ok : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
noncomputable def stop_G7x26 : List StP := [([w50,w64,w72,w92,w102,w127],[15,9,12,11,14,4,5,6,64,10,7,220,216,192,219]),([w3,w47,w60,w64,w111,w123,w127],[6,23,52,10,2,15,16,3,18,9,22,274,288,283,282,209,267,0]),([w47,w64,w92,w102,w121,w123,w127],[9,12,3,10,40,8,13,16,11,24,7,331,371,265,221,0]),([w5,w47,w64,w92,w102,w123,w127],[9,21,3,12,13,11,4,16,5,8,25,331,374,265,0]),([w40,w64,w92,w102,w121,w123,w127],[9,3,12,20,40,49,6,8,18,2,24,7,414,395,370,514,479]),([w5,w40,w64,w92,w102,w123,w127],[9,13,3,21,49,18,7,8,12,6,5,4,2,30,10,25,414,515,516,421,404,425,0]),([w7,w49,w50,w64,w92,w102,w127],[10,3,2,14,15,28,7,9,26,80,4,1,11,24,5,320,547,556,555,557,0]),([w7,w13,w50,w64,w92,w102,w127],[11,15,9,4,7,26,1,24,6,28,14,10,684,655,320,556]),([w50,w64,w92,w102,w123,w127,w133,w135],[13,2,6,11,4,8,15,21,7,14,5,97,79,1,25,12,17,698,238,219,216,246,0]),([w37,w50,w64,w92,w102,w123,w127,w135],[6,2,4,14,5,10,7,1,9,21,15,8,17,13,100,11,25,12,3,246,216,718,717]),([w3,w5,w50,w64,w92,w102,w123,w127],[5,1,12,13,14,8,7,9,21,2,18,15,168,3,82,25,352,353,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x26_ok : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
noncomputable def stop_G7x27 : List StP := [([w47,w64,w92,w106,w123,w127],[1,12,4,3,42,10,13,16,5,11,19,8,7,309,298,255,258,0]),([w47,w64,w92,w103,w123,w127],[3,10,4,19,1,16,265,386,210,298]),([w40,w64,w92,w106,w123,w127],[1,3,17,31,10,4,20,6,2,12,5,16,8,421,439,388,310,307,0]),([w40,w64,w92,w103,w123,w127],[3,10,17,19,1,6,8,13,2,12,5,16,7,395,439,531,530,416]),([w28,w92,w111,w123,w127,w133],[23,52,27,35,2,14,6,4,13,120,11,21,264,192,628]),([w50,w64,w85,w92,w106,w123,w127],[1,13,32,8,20,7,5,15,2,19,12,11,9,14,280,310,673,672,0]),([w3,w50,w64,w92,w106,w123,w127],[5,1,23,29,32,8,15,14,13,27,10,19,7,2,9,280,310,675,674,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x27_ok : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
noncomputable def stop_G7x28 : List StP := [([w47,w60,w64,w92,w102,w127],[10,15,4,1,26,6,3,2,13,16,5,9,7,11,275,220,289,254,0]),([w3,w47,w64,w111,w123,w127,w137],[6,27,23,2,7,22,62,4,3,288,267,356,355,0]),([w40,w60,w64,w92,w102,w127],[10,15,6,4,1,26,13,3,5,16,2,9,7,404,286,217,432,387,0]),([w40,w64,w85,w111,w123,w127,w137],[2,8,20,7,51,5,111,3,411,416,493,494,378,0]),([w49,w50,w64,w92,w102,w123,w127,w135],[1,2,8,4,7,14,21,46,6,15,13,5,57,179,9,11,25,44,12,3,560]),([w50,w64,w88,w111,w123,w127,w137],[1,2,5,12,57,14,8,22,17,7,10,20,62,4,3,578,589,493,211,252,572,586,416,0]),([w1,w50,w64,w92,w102,w123,w127,w135],[1,2,4,5,8,21,7,14,6,57,15,136,9,11,25,3,604,218,508,0]),([w3,w50,w60,w64,w92,w102,w127],[45,5,29,1,32,14,15,6,27,10,2,13,9,7,280,653,286,548,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x28_ok : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
noncomputable def stop_G7x29 : List StP := [([w27,w50,w64,w92,w102,w123,w127,w135],[2,4,14,21,15,1,6,7,9,46,34,13,41,71,17,11,25,44,12,3,218,246,216,0]),([w47,w64,w92,w102,w117,w123,w127],[18,6,2,101,5,15,9,16,4,24,7,280,265,298,363,254,221,0]),([w47,w64,w92,w102,w123,w127,w135],[1,4,15,9,21,7,13,11,6,2,17,8,16,101,5,367,298,347,221,275,278,331,0]),([w40,w64,w92,w102,w117,w123,w127],[17,18,9,13,16,5,81,30,6,2,4,24,7,280,395,439,499,387,352,0]),([w40,w64,w92,w102,w123,w127,w135],[1,13,16,4,6,15,8,21,7,17,10,2,5,30,49,439,508,366,478,352,404,425,414,0]),([w49,w50,w60,w64,w92,w102,w127],[14,80,17,1,7,4,3,26,11,5,9,549,220,547,219,548,0]),([w49,w50,w64,w92,w106,w123,w127],[1,12,4,3,17,14,8,10,7,19,11,46,9,5,2,309,308,552,545,553]),([w1,w50,w60,w64,w92,w102,w127],[64,14,17,48,1,3,10,7,11,6,41,9,549,220,596,548,0]),([w1,w50,w64,w92,w106,w123,w127],[1,12,4,3,17,14,10,19,9,11,41,33,48,8,7,6,2,309,308,599,594,600,0]),([w31,w50,w64,w92,w102,w123,w127,w135],[6,4,13,15,2,1,21,17,9,7,20,37,27,11,5,76,25,44,12,3,219,616,246,216]),([w13,w50,w60,w64,w92,w102,w127],[15,11,4,1,10,6,14,26,9,7,656,655,220,549]),([w50,w64,w85,w92,w102,w123,w127,w135],[1,6,8,4,7,21,5,2,20,15,11,13,9,14,17,56,25,44,12,3,491,0]),([w3,w50,w64,w92,w102,w123,w127,w135],[5,1,4,8,21,7,14,6,2,17,13,9,15,183,25,3,352,353,0]),([w50,w64,w92,w102,w123,w127,w129],[1,12,4,8,13,11,37,18,5,10,42,9,7,6,24,745,280,746,238,726,702,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x29_ok : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := rfl
noncomputable def stop_G7x30 : List StP := [([w18,w47,w64,w92,w102,w123,w127],[8,15,1,2,7,11,9,6,5,21,16,12,17,24,221,368,298,347,275,278,293,331,0]),([w7,w40,w64,w85,w111,w123,w127],[11,12,5,30,3,19,9,20,31,15,8,2,49,1,4,28,38,406,452,451,454,332,416,315,0]),([w5,w40,w64,w85,w111,w123,w127],[2,1,21,11,9,7,16,31,3,12,5,30,8,10,416,496,498,297,411,469,0]),([w18,w40,w64,w92,w102,w123,w127],[5,8,16,7,12,13,15,1,9,6,17,49,21,2,30,24,352,512,439,478,404,425,513,435,414,0]),([w7,w50,w64,w88,w111,w123,w127],[2,32,34,10,19,17,11,9,31,8,1,12,4,28,20,572,451,576,578,332,550,262,416,0]),([w5,w50,w64,w88,w111,w123,w127],[5,1,2,21,11,3,22,7,33,8,9,34,10,20,50,496,590,573,416,247,586,355,591,0]),([w0,w50,w64,w92,w102,w123,w127],[13,17,1,32,6,11,37,29,9,27,12,10,7,2,18,5,8,24,280,654,734,726])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x30_ok : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BN (BN (BL stop_G7x3) (BL stop_G7x4)) (BN (BL stop_G7x5) (BL stop_G7x6)))) (BL stop_G7x7)) (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BN (BN (BN (BL stop_G7x10) (BL stop_G7x11)) (BL stop_G7x12)) (BN (BL stop_G7x13) (BL stop_G7x14))))) (BN (BN (BN (BL stop_G7x15) (BL stop_G7x16)) (BN (BN (BN (BL stop_G7x17) (BL stop_G7x18)) (BL stop_G7x19)) (BN (BL stop_G7x20) (BL stop_G7x21)))) (BN (BL stop_G7x22) (BN (BN (BN (BL stop_G7x23) (BL stop_G7x24)) (BN (BL stop_G7x25) (BL stop_G7x26))) (BN (BN (BL stop_G7x27) (BL stop_G7x28)) (BN (BL stop_G7x29) (BL stop_G7x30)))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LL stop_B stop_W stop_I6 stop_G7x2_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x3_ok) (LL stop_B stop_W stop_I6 stop_G7x4_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x5_ok) (LL stop_B stop_W stop_I6 stop_G7x6_ok)))) (LL stop_B stop_W stop_I6 stop_G7x7_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LL stop_B stop_W stop_I6 stop_G7x11_ok)) (LL stop_B stop_W stop_I6 stop_G7x12_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x13_ok) (LL stop_B stop_W stop_I6 stop_G7x14_ok))))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x15_ok) (LL stop_B stop_W stop_I6 stop_G7x16_ok)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x17_ok) (LL stop_B stop_W stop_I6 stop_G7x18_ok)) (LL stop_B stop_W stop_I6 stop_G7x19_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x20_ok) (LL stop_B stop_W stop_I6 stop_G7x21_ok)))) (LN (LL stop_B stop_W stop_I6 stop_G7x22_ok) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x23_ok) (LL stop_B stop_W stop_I6 stop_G7x24_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x25_ok) (LL stop_B stop_W stop_I6 stop_G7x26_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x27_ok) (LL stop_B stop_W stop_I6 stop_G7x28_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x29_ok) (LL stop_B stop_W stop_I6 stop_G7x30_ok)))))))
noncomputable def stop_G8x0 : List StP := [([0x7777777700000000,w50,w64,w92,w111,w123,w127],[10,22,5,1,14,4,8,2,32,200,192,198,201]),([w50,w64,w92,w111,w123,w127,w130],[10,7,14,19,1,5,6,8,18,11,42,210,224,223,203,191,216,0]),([w27,w50,w64,w92,w102,w123,w127],[3,14,12,6,10,11,33,18,15,4,1,34,9,24,7,240,219,192,245,218,187,221,0]),([w47,w64,w92,w102,w123,w127],[1,3,12,4,10,8,6,2,15,9,7,13,16,5,11,240,265,254,298,0]),([w40,w64,w92,w102,w123,w127],[1,3,17,13,6,9,12,4,16,10,8,7,2,5,30,233,239,395,387,439,0]),([w48,w50,w64,w92,w102,w123,w127],[11,15,10,1,39,12,5,6,8,24,535,216,192,240]),([0x3f3f3f3f00000000,w50,w64,w92,w111,w123,w127],[10,22,5,1,14,4,8,2,36,200,192,198,610]),([w50,w64,w69,w92,w111,w123,w127],[10,1,4,34,37,7,17,11,9,13,18,8,230,198,618,203,191,216,0]),([w31,w50,w64,w92,w102,w123,w127],[3,12,5,2,10,13,23,18,37,15,4,1,9,24,7,240,219,192,623,612,365,0]),([w50,w64,w85,w92,w102,w123,w127],[1,12,4,3,8,6,20,7,2,5,9,15,13,11,14,240,646,280,672,649,232,219,216,0]),([w3,w50,w64,w92,w102,w123,w127],[1,12,4,3,6,10,8,37,5,15,27,23,29,9,7,2,13,240,613,352,280,216,729,219,674,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w37,w47,w64,w92,w111,w123,w127],[21,22,3,1,5,8,2,4,18,16,67,11,9,55,210,200,272,325,258,0]),([w37,w40,w64,w92,w111,w123,w127],[21,22,5,16,13,3,36,8,4,18,1,2,9,55,49,282,423,459,197,421,0]),([w50,w63,w64,w85,w92,w111,w123],[10,4,34,3,19,18,2,17,15,1,13,8,112,11,51,86,646,230,198,0]),([w3,w50,w63,w64,w92,w111,w123],[10,4,34,1,6,18,27,3,36,2,23,29,86,8,7,19,613,230,695,326,198,0]),([w2,w50,w64,w85,w92,w111,w123],[6,2,19,4,18,17,3,1,36,8,55,86,274,646,710,0]),([w2,w3,w50,w64,w92,w111,w123],[6,19,29,23,37,3,18,84,17,1,8,55,2,274,613,224,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w50,w64,w92,w111,w123,w127,0xffffffff88888888],[10,4,1,13,2,14,34,12,7,8,196,192,193]),([w50,w64,w73,w92,w111,w123,w127],[10,1,4,37,34,7,18,9,11,13,8,42,230,198,231,203,191,216,0]),([w49,w50,w64,w92,w102,w123,w127],[1,3,17,14,8,46,7,4,10,9,5,11,240,218,543,232,549,542,216,219,553,0]),([w1,w50,w64,w92,w102,w123,w127],[1,3,17,33,48,14,9,10,41,2,8,7,6,11,240,218,213,600,592,549,221,219,216,0]),([w50,w64,w92,w111,w123,w127,0xffffffffc0c0c0c0],[10,4,1,13,11,14,12,5,7,8,196,192,609]),([w50,w64,w92,w111,w123,w127,w131],[4,12,1,2,17,39,18,6,8,7,5,10,3,263,224,615,617,203,282,215,216,0]),([w50,w63,w92,w111,w123,w127,w133],[37,7,10,34,41,210,282,192,693,203,0]),([w2,w37,w50,w92,w111,w123,w127],[2,5,21,22,14,1,48,41,3,8,33,100,55,282,192,712,236,0]),([w13,w50,w64,w92,w102,w123,w127],[9,11,15,4,18,1,2,10,8,7,6,14,12,24,739,240,218,740,549,216,539,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w44,w50,w92,w111,w123,w127,w133],[12,89,4,37,11,13,5,7,19,6,32,41,196,192,204,198,203]),([w47,w64,w92,w111,w123,w127,w133],[23,29,67,8,13,11,6,3,2,19,7,16,5,10,35,1,274,277,265,210,196,332,0]),([w40,w64,w92,w111,w123,w127,w133],[20,31,36,8,13,16,19,6,12,3,2,4,5,30,35,1,274,424,395,461,282,419,0]),([w50,w55,w92,w111,w123,w127,w133],[12,4,81,6,11,14,7,13,5,19,2,36,27,196,192,611,198,203]),([w5,0xaaaaaaaa0000aaaa,w50,w64,w92,w111,w123,w127],[46,9,3,14,22,8,12,7,2,11,10,210,216,252,543,538,250])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w50,w64,w92,0xff005500ff005500,w123,w127],[3,10,19,1,13,2,14,12,8,5,7,240,192,226]),([w2,w49,w50,w64,w92,w111,w123,w127],[10,19,4,6,2,14,8,7,3,5,46,17,543,224,198,558,194,0]),([w1,w2,w50,w64,w92,w111,w123,w127],[10,4,2,33,8,14,7,6,48,1,19,3,100,213,224,602,236,203,603,198,0]),([w50,w64,w92,w111,w121,w127,w137],[6,10,39,8,83,40,4,19,13,22,7,62,51,109,3,210,192,282,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w3,w47,w64,w111,w123,w127],[1,12,4,2,3,11,8,16,15,19,7,6,13,10,189,287,282,274,0]),([w40,w64,w85,w111,w123,w127],[1,2,4,31,8,16,5,3,12,20,30,49,15,11,38,430,482,274,416,188,0]),([w50,w64,w88,w111,w123,w127],[1,12,4,2,8,3,17,7,11,5,19,20,482,571,274,195,210,0]),([w32,w50,w64,w92,w111,w123,w127],[34,10,3,4,19,37,282,192,230,690,0]),([w50,w64,w89,w92,w111,w123,w127],[8,29,6,36,32,1,20,13,11,7,12,262,696,203,196,646,216,282,332,0]),([w50,w64,w87,w92,w111,w123,w127],[18,6,8,23,51,7,5,2,4,10,262,192,708,224,0]),([w50,w64,w92,w109,w123,w127],[6,2,3,10,23,110,4,14,1,8,5,19,7,192,226,336,0]),([w50,w56,w64,w92,w111,w123,w127],[10,4,1,3,5,14,36,9,13,55,39,282,200,714,203,216,191,0]),([w3,w50,w64,w85,w111,w123,w127],[5,8,20,7,1,77,14,13,3,39,82,15,274,282,728,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w2,w27,w50,w92,w111,w123,w127],[14,4,18,1,11,33,69,41,35,21,7,224,192,236,237,202,198]),([w47,w63,w64,w92,w111,w123,w127],[10,4,19,17,7,34,1,16,8,3,35,265,230,210,302,0]),([w2,w47,w64,w92,w111,w123,w127],[19,10,4,6,2,12,8,5,7,1,3,16,55,265,224,301,277,210,0]),([w40,w63,w64,w92,w111,w123,w127],[34,10,7,30,31,2,18,8,3,35,395,282,442,228,0]),([w2,w40,w64,w92,w111,w123,w127],[6,18,4,31,30,8,5,1,12,3,2,20,55,395,441,342,222,424,282,0]),([w2,w31,w50,w92,w111,w123,w127],[12,19,6,2,163,4,18,5,27,1,8,52,21,7,224,192,621,203,198]),([w50,w64,w92,w102,w123,w127,w133],[6,2,10,23,3,14,13,11,5,36,8,4,1,24,7,192,219,328,280,698,218,199,0]),([w2,w50,w64,w85,w92,w111,w123,w127],[6,2,19,20,33,7,5,4,1,8,14,274,646,710,342,461,203,0]),([w2,w3,w50,w64,w92,w111,w123,w127],[6,19,4,13,37,2,18,86,274,613,282,215,713,0]),([w37,w50,w64,w92,w102,w123,w127],[6,2,10,3,23,14,5,36,21,13,11,8,1,9,24,7,192,219,365,350,717,218,692,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([w5,w50,w64,w65,w92,w111,w123,w127],[13,11,14,9,21,5,23,3,54,18,4,22,7,216,192,250,754,523,274,264,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w33,w50,w64,w111,w123,w127],[2,6,3,14,4,18,1,23,52,27,5,10,22,192,624,262,263,259,0]),([w50,w64,w92,w111,w123,0xffffcccc00000000,w127],[8,37,7,34,10,1,210,667,282,191,203]),([w50,w62,w64,w92,w111,w123,w127],[13,11,9,15,14,12,18,27,21,5,33,22,216,192,282,210,476,203,262,0]),([w50,w64,w92,w111,w123,0xffff0f0f00000000,w127],[10,22,39,1,40,4,8,2,375,192,198,727]),([w50,w64,w85,w92,w111,w123,w126,w127],[10,1,3,6,8,2,7,5,39,20,646,355,198,730,721,0]),([w25,w50,w64,w85,w92,w111,w123,w127],[9,12,13,6,2,41,3,31,7,11,10,15,14,332,198,252,721,643,709,730,0]),([w5,w50,w64,w86,w92,w111,w123,w127],[9,21,84,13,8,22,6,11,12,20,4,7,50,216,252,646,251,274,282,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w50,w64,0xf0f03030f0f03030,w92,w111,w123,w127],[48,32,54,33,6,10,2,37,5,8,22,262,263,671,191]),([w50,w64,0xf0f0000000000000,w92,w111,w123,w127],[15,12,51,8,40,4,2,14,19,20,6,10,18,39,7,42,216,375,198,186,203]),([w50,w66,w92,w111,w123,w127],[1,6,2,35,28,8,19,42,14,12,5,10,663,203,191,382,210,282,0]),([w50,w64,w83,w92,w111,w123,w127],[3,10,1,6,8,5,14,23,4,22,379,192,731,198,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_G8x10 : List StP := [([w33,w50,w64,w92,w111,w123,w127],[6,3,27,23,52,18,4,264,192,624,195,205,0]),([w50,w64,w92,w111,w123,w127,w132],[6,2,14,7,5,8,1,12,19,15,10,192,632,212,419,262,332,0]),([w50,w64,w92,w111,w123,w127,w128],[6,2,10,7,19,3,14,9,13,11,12,72,8,186,676,191,312,332,262,419,0]),([w25,w50,w64,w92,w111,w123,w127],[9,15,12,13,11,20,31,18,14,7,8,6,2,4,5,10,216,252,646,198,203,332]),([w8,w50,w64,w92,w111,w123,w127],[8,18,23,29,22,40,6,1,15,2,39,10,282,262,735,613,0]),([w5,w10,w50,w64,w92,w111,w127],[14,8,48,5,9,21,7,13,11,12,22,3,210,756,192,282,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
noncomputable def stop_G8x11 : List StP := [([0x0f0fffff00000000,w50,w64,w92,w111,w123,w127],[1,21,22,14,5,2,4,17,36,6,3,10,297,379,198,724,186,203]),([w5,w50,w64,w92,w111,w121,w127],[8,21,39,48,40,19,9,6,13,2,62,22,7,3,10,18,50,210,216,282,532])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x11_ok : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
noncomputable def stop_G8x12 : List StP := [([0x3333ffff00000000,w50,w64,w92,w111,w123,w127],[5,2,14,1,22,21,48,41,15,8,33,57,282,192,634,195,205]),([w6,w50,w64,w92,w111,w123,w127],[5,14,8,9,2,18,6,7,23,4,22,21,669,191,274,332,440,570,188,0]),([w50,w64,w92,w111,w122,w123,w127],[83,84,39,13,8,10,40,1,12,19,216,192,333,274,0]),([w50,w64,w82,w92,w102,w123,w127],[15,10,1,2,14,13,12,5,8,24,297,216,192,240]),([w50,w64,w92,0xff000f00ff000f00,w123,w127],[3,10,19,1,13,2,14,12,8,5,7,240,192,226]),([w17,w50,w64,w92,w102,w123,w127],[1,3,4,8,13,12,10,6,18,7,11,5,24,240,625,226,280,216,219,502,725,0]),([w50,w61,w92,w111,w123,w127],[1,6,2,18,8,14,15,4,12,5,10,22,633,191,186,385,210,282,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x12_ok : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
noncomputable def stop_G8x13 : List StP := [([w47,w64,w92,w111,w123,w125,w127],[18,23,5,9,8,29,16,10,61,1,19,7,274,258,294,295,210,0]),([w40,w64,w92,w111,w123,w125,w127],[20,17,90,9,18,5,16,6,4,8,2,12,61,1,19,274,421,437,436,282,0]),([w50,w64,w92,w111,w123,w127,0xffffffffaaaa0000],[14,7,10,8,51,5,6,2,12,42,19,57,3,210,535,355,534]),([w49,w50,w60,w64,w92,w111,w123,w127],[14,46,98,15,3,1,5,2,12,19,9,10,543,538,209,546,203,262,419,198,0]),([w50,w64,w92,w111,0xffff000055550000,w123,w127],[11,15,9,12,40,18,2,48,69,6,14,10,4,593,216,186,203]),([w1,w50,w60,w64,w92,w111,w123,w127],[33,69,15,10,14,3,1,83,6,41,9,22,213,538,209,595,593,215,0]),([w5,w50,w64,w92,w111,w123,w127,w133],[2,12,6,13,8,11,3,22,7,14,4,33,32,1,332,192,706,250,269,194,247,360,216]),([w5,w37,w50,w64,w92,w111,w123,w127],[21,5,2,1,13,9,14,33,22,11,7,41,3,8,32,282,192,719,343,197,360,247])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x13_ok : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
noncomputable def stop_G8x14 : List StP := [([w47,w60,w64,w92,w111,w123,w127],[3,10,1,19,15,6,16,12,5,9,2,4,61,22,265,209,256,195,210,0]),([w40,w60,w64,w92,w111,w123,w127],[3,10,6,30,17,1,19,15,2,12,31,5,9,4,61,395,417,206,261,282,0]),([w50,w64,w92,w111,w123,w127,0xffffffff0000aaaa],[10,4,1,13,2,14,8,34,12,252,192,540]),([0x55550000ffff0000,w50,w64,w92,w111,w123,w127],[9,15,12,13,11,46,7,18,14,98,8,6,5,216,252,538,543,198]),([w3,w50,w60,w64,w92,w111,w123,w127],[6,23,52,10,37,5,15,3,1,27,2,9,22,274,613,651,261,282,652,215,0]),([w50,w64,w92,w111,w121,w123,w127,w133],[14,10,6,23,4,19,11,40,13,39,8,2,3,7,210,192,282,705])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x14_ok : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
noncomputable def stop_G8x15 : List StP := [([w5,w27,w50,w64,w92,w111,w123,w127],[12,3,98,6,11,14,18,1,9,4,33,7,251,252,192,253,195,216,0]),([w5,w31,w50,w64,w92,w111,w123,w127],[13,23,31,2,3,21,7,18,37,4,251,192,627,378,203,263,262,626,360,247]),([w7,w50,w64,w85,w92,w111,w123,w127],[20,6,2,32,9,8,31,5,1,12,19,14,274,673,680,315,332,198,0]),([w5,w50,w64,w85,w92,w111,w123,w127],[6,1,21,2,22,8,7,13,11,9,33,3,5,10,14,20,198,378,733,646,496,678,709,297,247,250,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x15_ok : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
noncomputable def stop_G8x16 : List StP := [([w50,w64,w72,w92,w111,w123,w127],[15,9,12,11,14,33,5,6,69,10,4,216,209,192,203,198,0]),([0x5555ffff00000000,w50,w64,w92,w111,w123,w127],[1,21,22,5,14,2,4,42,57,6,3,10,535,379,198,536,186,203]),([w7,w49,w50,w64,w92,w111,w123,w127],[12,19,3,2,9,46,98,15,8,14,1,4,5,28,306,545,550,554,552,419,198,0]),([w5,w49,w50,w64,w92,w111,w123,w127],[1,21,22,9,14,6,7,13,11,8,12,3,2,5,46,10,252,198,569,543,535,566,250,0]),([w50,w60,w92,w111,w123,w127,w133],[6,2,35,1,14,8,13,5,11,12,19,10,15,9,22,192,636,635,274,264,203,0]),([w7,w50,w64,w92,w102,w127],[6,2,3,10,45,14,9,4,5,13,11,28,15,1,24,7,238,320,557,665,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x16_ok : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
noncomputable def stop_G8x17 : List StP := [([w50,w64,w92,w111,w123,0xffff333300000000,w127],[14,8,48,5,22,10,1,210,677,282,191,186]),([w50,w64,w92,w111,w121,w123,0xffffcccccccccccc,w127],[14,10,6,83,4,23,19,3,40,13,39,7,210,192,282,742])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x17_ok : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
noncomputable def stop_G8x18 : List StP := [([w50,w64,w92,w107,w123,w127],[1,6,2,3,12,14,18,126,5,10,23,8,7,191,203,226,299,274,0]),([w50,w64,w92,w111,0xffff00000f0f0000,w123,w127],[9,15,12,39,40,2,29,52,18,6,10,4,216,375,282,186,203]),([w50,w64,w92,w110,w123,w127],[6,2,3,10,23,14,22,1,5,4,8,192,226,359,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x18_ok : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
noncomputable def stop_G8x19 : List StP := [([w10,w47,w64,w92,w111,w123,w127],[15,1,4,10,19,5,7,3,16,50,265,379,210,293,0]),([w10,w40,w64,w92,w111,w123,w127],[5,10,30,8,4,6,1,7,3,2,42,15,50,395,282,435,525,0]),([w28,w64,w92,w111,w123,w127],[6,2,3,4,14,1,18,12,52,5,10,22,192,207,195,396,262,0]),([w50,w64,w92,w111,w123,w127,0xfffffffff0f00000],[1,12,4,2,14,17,6,10,36,5,8,7,19,3,297,355,722,617,215,282,203,723]),([0x00000000f0f00000,w50,w64,w92,w111,w123,w127],[15,54,13,12,39,2,4,18,6,23,19,11,29,42,10,216,252,215,613,203,722,282]),([w50,w64,w92,w111,w123,w127,0xffffffff0000f0f0],[10,4,1,13,11,14,8,12,5,252,192,726]),([w50,w64,w92,w102,w121,w123,w127],[13,2,39,10,8,23,40,1,3,24,7,216,192,371,221,218,352,0]),([w5,w50,w64,w92,w102,w123,w127],[13,11,9,14,21,3,23,5,8,4,25,216,192,374,218,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x19_ok : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
noncomputable def stop_G8x20 : List StP := [([w50,w64,w92,w111,w123,0xffff555500000000,w127],[10,22,1,8,39,2,40,4,6,12,32,18,375,198,541,191,186,203]),([w50,w64,w92,w106,w123,w127],[1,6,2,3,110,12,14,19,5,10,23,8,7,191,186,226,309,0]),([w50,w64,w92,w103,w123,w127],[6,2,3,10,23,14,19,1,5,8,7,192,226,386,210,282,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x20_ok : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
noncomputable def stop_G8x21 : List StP := [([w47,w64,w92,w111,w121,w123,w127],[10,8,51,4,3,2,19,13,16,40,7,62,210,375,305,265,272,373,0]),([w47,w64,w92,w111,w123,w127,w137],[1,15,10,22,8,6,12,2,16,7,5,62,4,3,265,355,347,210,373,0]),([w40,w64,w92,w111,w121,w123,w127],[10,40,8,4,16,1,6,3,19,49,2,30,18,7,62,282,446,520,395,423,522,0]),([w40,w64,w92,w111,w123,w127,w137],[6,1,42,30,8,7,5,2,12,20,15,62,4,3,395,478,354,497,282,522,0]),([w1,w7,w50,w64,w92,w111,w123,w127],[12,19,3,9,2,15,14,8,6,94,33,69,1,4,10,28,22,306,594,550,598,599,593,215,0]),([w1,w5,w50,w64,w92,w111,w123,w127],[1,12,22,2,10,9,3,7,11,14,8,41,33,50,252,247,213,607,198,216,606,250,191,0]),([w50,w64,w68,w92,w111,w123,w127],[15,9,12,13,2,14,23,31,5,10,4,216,209,192,203,195,198,0]),([w50,w60,w64,w92,w102,w127],[10,15,6,2,18,45,4,14,1,7,13,5,11,9,238,220,548,532,0]),([w50,w64,w84,w92,w111,w123,w127],[41,32,29,5,8,13,14,12,10,7,262,297,666,203,0]),([w50,w64,w85,w92,w111,w123,w127,w137],[6,10,2,8,7,1,5,15,22,14,20,3,646,198,732,497,493,211,678,378,0]),([w3,w50,w64,w92,w111,w123,w127,w137],[10,5,1,22,9,15,6,2,7,14,3,613,282,355,737,262,0]),([w50,w64,w91,w92,w111,w123,w127],[6,32,23,54,7,42,5,1,2,4,10,8,262,192,752,355,0]),([w50,w64,w86,w92,w111,w123,w127],[27,18,7,6,19,8,3,10,13,11,12,2,20,262,755,646,252,282,203,332,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x21_ok : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := rfl
noncomputable def stop_G8x22 : List StP := [([w50,w64,w92,w102,w117,w123,w127],[6,2,3,10,14,5,4,18,9,13,11,24,15,7,192,219,363,226,280,218,532,0]),([w50,w64,w92,w102,w123,w127,w135],[1,13,2,8,4,7,14,6,15,10,5,20,25,12,226,715,367,216,218,219,537,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x22_ok : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := rfl
noncomputable def stop_G8x23 : List StP := [([w7,w47,w64,w92,w111,w123,w127],[3,10,19,6,2,1,12,4,9,16,5,8,28,22,306,255,311,258,210,0]),([w36,w47,w64,w92,w111,w123,w127],[6,2,3,42,4,9,10,12,19,1,16,5,28,7,274,265,266,321]),([w5,w47,w64,w92,w111,w123,w127],[1,21,3,22,9,6,2,12,7,8,13,11,16,5,10,50,252,373,265,210,272,332,0]),([w7,w40,w64,w92,w111,w123,w127],[3,6,30,17,8,1,12,4,9,2,20,19,31,5,28,388,448,421,314,315,282,0]),([w36,w40,w64,w92,w111,w123,w127],[6,30,3,4,17,9,10,12,19,1,2,90,5,28,274,395,418,458]),([w5,w40,w64,w92,w111,w123,w127],[1,6,16,9,3,7,13,10,12,8,22,5,2,30,50,522,378,360,395,282,423,419,0]),([w49,w50,w64,w92,w111,w123,w127,w137],[1,12,8,22,14,2,7,46,6,15,5,13,10,17,3,355,198,565,552,563,564,360,545,566,0]),([w1,w50,w64,w92,w111,w123,w127,w137],[10,8,2,51,22,14,7,6,12,15,17,3,593,599,605,211,355,594,606,0]),([w50,w60,w64,w85,w92,w111,w123,w127],[6,2,32,5,31,10,15,1,12,19,9,14,20,274,646,647,261,482,210,332,203,0]),([w3,w7,w50,w64,w92,w111,w123,w127],[23,6,9,32,37,52,8,5,54,2,1,10,22,274,675,682,315,282,215,0]),([w3,w5,w50,w64,w92,w111,w123,w127],[21,5,1,22,7,13,9,14,23,10,6,2,15,3,37,39,282,215,252,738,262,691,650,0]),([w18,w50,w64,w92,w102,w123,w127],[6,1,2,8,7,14,15,5,4,23,12,57,17,21,68,24,365,226,703,216,512,513,218,219,707,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x23_ok : K true stop_T stop_t 7 stop_D7 stop_G8x23 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BL stop_G8x4) (BN (BL stop_G8x5) (BL stop_G8x6)))) (BL stop_G8x7)) (BN (BL stop_G8x8) (BN (BN (BL stop_G8x9) (BL stop_G8x10)) (BL stop_G8x11)))) (BN (BN (BL stop_G8x12) (BN (BN (BL stop_G8x13) (BL stop_G8x14)) (BN (BL stop_G8x15) (BL stop_G8x16)))) (BN (BL stop_G8x17) (BN (BN (BL stop_G8x18) (BL stop_G8x19)) (BN (BN (BL stop_G8x20) (BL stop_G8x21)) (BN (BL stop_G8x22) (BL stop_G8x23)))))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok))) (LN (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x5_ok) (LL stop_B stop_W stop_I7 stop_G8x6_ok)))) (LL stop_B stop_W stop_I7 stop_G8x7_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x8_ok) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x9_ok) (LL stop_B stop_W stop_I7 stop_G8x10_ok)) (LL stop_B stop_W stop_I7 stop_G8x11_ok)))) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x12_ok) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x13_ok) (LL stop_B stop_W stop_I7 stop_G8x14_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x15_ok) (LL stop_B stop_W stop_I7 stop_G8x16_ok)))) (LN (LL stop_B stop_W stop_I7 stop_G8x17_ok) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x18_ok) (LL stop_B stop_W stop_I7 stop_G8x19_ok)) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x20_ok) (LL stop_B stop_W stop_I7 stop_G8x21_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x22_ok) (LL stop_B stop_W stop_I7 stop_G8x23_ok)))))))
noncomputable def stop_G9x0 : List StP := [([w50,w64,w92,w111,w123,w127,w133],[13,12,19,11,14,7,3,5,8,10,35,1,203,199,196,192,274,195,0]),([w37,w50,w64,w92,w111,w123,w127],[5,14,21,22,29,11,3,1,13,36,8,9,55,203,692,200,264,192,195,0]),([w50,w64,w92,w102,w123,w127],[1,13,2,3,8,12,4,5,14,10,11,15,6,9,7,240,192,226,532,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w49,w50,w64,w92,w111,w123,w127],[1,12,4,8,3,14,7,17,2,46,19,5,11,189,542,195,538,198,203,186,191,0]),([w1,w50,w64,w92,w111,w123,w127],[1,12,4,3,17,14,8,41,2,48,10,19,7,6,33,11,189,592,195,538,210,203,186,191,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_G9x2 : List StP := [([w44,w50,w64,w92,w111,w123,w127],[3,89,4,37,2,1,7,12,32,6,13,5,19,192,189,190,0]),([w27,w50,w64,w92,w111,w123,w127],[12,69,3,42,14,6,1,11,7,33,4,34,10,9,189,203,187,192,210,0]),([w47,w64,w92,w111,w123,w127],[1,12,4,3,8,42,13,11,6,2,10,19,7,16,5,189,254,0]),([w40,w64,w92,w111,w123,w127],[1,4,3,31,17,6,16,8,13,12,10,2,5,30,49,387,188,205,0]),([w48,w50,w64,w92,w111,w123,w127],[1,12,3,42,8,39,4,31,2,10,33,189,533,195,192,538,216,203,0]),([0x0000aaaa0000aaaa,w50,w64,w92,w111,w123,w127],[3,1,10,14,4,2,41,32,8,6,12,13,40,31,192,189,539,0]),([w50,w55,w64,w92,w111,w123,w127],[3,4,81,6,1,14,7,11,36,12,5,2,19,192,189,608,0]),([w31,w50,w64,w92,w111,w123,w127],[12,4,3,42,13,52,1,2,37,5,7,23,10,9,189,203,612,192,264,0]),([w50,w64,w85,w92,w111,w123,w127],[1,12,4,8,3,13,7,5,2,20,11,19,15,6,14,189,649,274,198,186,203,191,0]),([w3,w50,w64,w92,w111,w123,w127],[1,12,4,3,5,8,14,15,6,27,29,19,7,2,23,13,37,10,39,189,729,282,274,186,203,191,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x2_ok : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
noncomputable def stop_G9x3 : List StP := [([w50,w63,w64,w92,w111,w123,w127],[34,37,10,18,4,2,1,6,7,17,8,3,19,35,192,668,230,210,195,692,282,0]),([w2,w50,w64,w92,w111,w123,w127],[6,2,18,4,8,14,7,12,17,5,1,19,3,10,55,192,229,224,195,199,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x3_ok : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
noncomputable def stop_G9x4 : List StP := [([w50,w60,w64,w92,w111,w123,w127],[6,2,3,10,14,1,19,5,15,12,9,4,61,22,192,629,209,205,195,188,0]),([w50,w64,w92,w111,w123,w125,w127],[14,5,18,2,3,12,4,9,13,8,10,61,1,19,7,203,665,191,295,274,195,0]),([w50,w64,w82,w92,w111,w123,w127],[1,12,3,8,42,13,4,6,22,2,14,23,5,10,189,720,192,274,203,297,216,0]),([0x0000f0f00000f0f0,w50,w64,w92,w111,w123,w127],[3,1,10,6,4,27,18,11,39,8,2,12,5,22,192,189,725,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x4_ok : K true stop_T stop_t 8 stop_D8 stop_G9x4 = true := rfl
noncomputable def stop_G9x5 : List StP := [([w7,w50,w64,w92,w111,w123,w127],[6,2,3,14,10,9,19,5,1,12,4,8,28,22,186,208,191,306,195,0]),([w36,w50,w64,w92,w111,w123,w127],[6,2,3,10,14,4,1,5,9,12,19,28,7,192,689,321,203,274,0]),([w50,w64,w92,w111,w121,w123,w127],[1,6,2,8,39,40,3,29,10,18,23,19,7,62,702,264,192,520,521,195,203,216,670,0]),([w50,w64,w92,w111,w123,w127,w137],[6,2,1,42,8,14,7,15,12,22,5,10,62,4,3,192,537,355,195,670,0]),([w5,w50,w64,w92,w111,w123,w127],[6,1,2,8,7,3,22,14,10,13,9,11,12,5,4,50,670,192,252,216,195,203,702,0]),([w10,w50,w64,w92,w111,w123,w127],[6,2,1,14,42,4,15,5,12,8,7,3,10,50,192,707,379,210,195,702,282,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x5_ok : K true stop_T stop_t 8 stop_D8 stop_G9x5 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BL stop_G9x0) (BN (BL stop_G9x1) (BN (BL stop_G9x2) (BL stop_G9x3)))) (BL [])) (BL [])) (BN (BL stop_G9x4) (BL stop_G9x5)))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LN (LL stop_B stop_W stop_I8 stop_G9x1_ok) (LN (LL stop_B stop_W stop_I8 stop_G9x2_ok) (LL stop_B stop_W stop_I8 stop_G9x3_ok)))) levelEmpty) levelEmpty) (LN (LL stop_B stop_W stop_I8 stop_G9x4_ok) (LL stop_B stop_W stop_I8 stop_G9x5_ok)))
noncomputable def stop_G10x0 : List StP := [([w50,w64,w92,w111,w123,w127],[1,6,2,4,3,8,42,7,14,12,13,5,10,19,11,532,189,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (18383870288568814732 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xff20a0a023008c8c
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨2, by decide⟩
    let r1 : Row := ⟨6, by decide⟩
    let r2 : Row := ⟨7, by decide⟩
    let r3 : Row := ⟨23, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.and, [3,4]⟩,⟨.and, [6,5]⟩,⟨.and, [0,2]⟩,⟨.or, [1,6]⟩,⟨.and, [1,4]⟩,⟨.or, [9,5]⟩,⟨.not, [10]⟩,⟨.and, [12,11]⟩,⟨.or, [2,5]⟩,⟨.not, [14]⟩,⟨.or, [8,15]⟩,⟨.and, [13,16]⟩,⟨.or, [17,7]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129513__k13

theorem PEqualNP.Outside.V_meta_129513__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18383870288568814732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18383870288568814732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129513__k13.LB.upper, PEqualNP.Outside.V_meta_129513__k13.LB.lower⟩
