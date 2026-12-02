import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129671__k13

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

def w0 : Nat := 0x00000f0f00000000
def w1 : Nat := 0x000050500000f0f0
def w2 : Nat := 0x00005f5f00000000
def w3 : Nat := 0x0000aa0000000000
def w4 : Nat := 0x0000aa0a00000a0a
def w5 : Nat := 0x0000aaaa00000000
def w6 : Nat := 0x0000aaaa0000aaaa
def w7 : Nat := 0x0000f0f000000000
def w8 : Nat := 0x0000f0f00000f0f0
def w9 : Nat := 0x0000f5f500000000
def w10 : Nat := 0x0000fafa0000f0f0
def w11 : Nat := 0x0000ff0000000000
def w12 : Nat := 0x0000ff0f00000000
def w13 : Nat := 0x0000fff00000f0f0
def w14 : Nat := 0x0000ffff00000000
def w15 : Nat := 0x00aa00aaaaaaaaaa
def w16 : Nat := 0x00f000f0f0f0f0f0
def w17 : Nat := 0x00ff0000ffff0000
def w18 : Nat := 0x00ff00f0fffff0f0
def w19 : Nat := 0x05050f0f00000000
def w20 : Nat := 0x0a0a0a0a00000000
def w21 : Nat := 0x0a0a0a0a0a0a0a0a
def w22 : Nat := 0x0a0aaaaa0a0a0a0a
def w23 : Nat := 0x0c0c0c0c0c0c0c0c
def w24 : Nat := 0x0f000f0000000000
def w25 : Nat := 0x0f0f00000f0f0000
def w26 : Nat := 0x0f0f0a0a0f0f0000
def w27 : Nat := 0x0f0f0f0f00000000
def w28 : Nat := 0x0f0fffff00000000
def w29 : Nat := 0x2222222222222222
def w30 : Nat := 0x3030303030303030
def w31 : Nat := 0x3300330033003300
def w32 : Nat := 0x3333000033330000
def w33 : Nat := 0x3333333300000000
def w34 : Nat := 0x4444444444444444
def w35 : Nat := 0x50505050f0f0f0f0
def w36 : Nat := 0x5050f0f000000000
def w37 : Nat := 0x5050f0f050505050
def w38 : Nat := 0x5050f0f05050f0f0
def w39 : Nat := 0x5500550055005500
def w40 : Nat := 0x5500ff0000000000
def w41 : Nat := 0x5550fff05050f0f0
def w42 : Nat := 0x5555000055550000
def w43 : Nat := 0x55555050fffff0f0
def w44 : Nat := 0x55555f5f00000000
def w45 : Nat := 0x5555ffff00000000
def w46 : Nat := 0x5f5f5f5f00000000
def w47 : Nat := 0x7777000077770000
def w48 : Nat := 0x8888888888888888
def w49 : Nat := 0x8a8a8a8a8a8a8a8a
def w50 : Nat := 0xa0a0a0a000000000
def w51 : Nat := 0xa0a0a0a0a0a0a0a0
def w52 : Nat := 0xa0a0a0a0aaaaaaaa
def w53 : Nat := 0xa0a0aaaaa0a0a0a0
def w54 : Nat := 0xa0a0ffffa0a0a0a0
def w55 : Nat := 0xaa00aa0000000000
def w56 : Nat := 0xaa0aaa0a0a0a0a0a
def w57 : Nat := 0xaaa0aaa0a0a0a0a0
def w58 : Nat := 0xaaaa0000aaaa0000
def w59 : Nat := 0xaaaa0000aaaaaaaa
def w60 : Nat := 0xaaaa00a0aaaaa0a0
def w61 : Nat := 0xaaaa00aaaaaaaaaa
def w62 : Nat := 0xaaaa0a0a00000000
def w63 : Nat := 0xaaaa0a0aaaaa0000
def w64 : Nat := 0xaaaa0a0aaaaa0a0a
def w65 : Nat := 0xaaaa0a0aaaaaaaaa
def w66 : Nat := 0xaaaa8888aaaa8888
def w67 : Nat := 0xaaaaa0a0aaaaa0a0
def w68 : Nat := 0xaaaaa0a0aaaaaaaa
def w69 : Nat := 0xaaaaaaaa00000000
def w70 : Nat := 0xaaaaaaaaaaaaaaaa
def w71 : Nat := 0xaaaafafa0000f0f0
def w72 : Nat := 0xaafa00f0fafaf0f0
def w73 : Nat := 0xbbaabbaabbaabbaa
def w74 : Nat := 0xc0c0c0c0c0c0c0c0
def w75 : Nat := 0xc0c0c0c0cccccccc
def w76 : Nat := 0xcccc0000cccc0000
def w77 : Nat := 0xcccccccccccccccc
def w78 : Nat := 0xcfcf0000cfcf0000
def w79 : Nat := 0xcfcfcfcfcccccccc
def w80 : Nat := 0xddccddccddccddcc
def w81 : Nat := 0xeaeac0c0eeeecccc
def w82 : Nat := 0xeeeecccceeeecccc
def w83 : Nat := 0xeeeeeeeeeeeeeeee
def w84 : Nat := 0xf000f00000000000
def w85 : Nat := 0xf0f00000f0f00000
def w86 : Nat := 0xf0f00000f0f0f0f0
def w87 : Nat := 0xf0f05050f0f0f0f0
def w88 : Nat := 0xf0f0a0a0f0f00000
def w89 : Nat := 0xf0f0f0f000000000
def w90 : Nat := 0xf0f0f0f0f0f0f0f0
def w91 : Nat := 0xf0f0fafaf0f0f0f0
def w92 : Nat := 0xf0f0ffff00000000
def w93 : Nat := 0xf0f0fffff0f0f0f0
def w94 : Nat := 0xf0fff0f0fffff0f0
def w95 : Nat := 0xf2f2f2f2f2f2f2f2
def w96 : Nat := 0xf3f3f0f0f3f3f0f0
def w97 : Nat := 0xfa00f000fa00f000
def w98 : Nat := 0xfa00fa00f000f000
def w99 : Nat := 0xfafaf0f0fafaf0f0
def w100 : Nat := 0xfafaf0f0fafafafa
def w101 : Nat := 0xfafafafaf0f0f0f0
def w102 : Nat := 0xfafafafafafafafa
def w103 : Nat := 0xfcfcfcfcfcfcfcfc
def w104 : Nat := 0xff00000000000000
def w105 : Nat := 0xff00f00000000000
def w106 : Nat := 0xff00f000ff00f000
def w107 : Nat := 0xff00f000ff00ff00
def w108 : Nat := 0xff00ff0000000000
def w109 : Nat := 0xff00ff00ff00ff00
def w110 : Nat := 0xffaaffaaffaaffaa
def w111 : Nat := 0xffccffccffccffcc
def w112 : Nat := 0xfff0fff0f0f0f0f0
def w113 : Nat := 0xffff000000000000
def w114 : Nat := 0xffff0000ffff0000
def w115 : Nat := 0xffff00aaffffaaaa
def w116 : Nat := 0xffff00f0fffff0f0
def w117 : Nat := 0xffff0a0a00000000
def w118 : Nat := 0xffff0a0affff0000
def w119 : Nat := 0xffff0a0affff0a0a
def w120 : Nat := 0xffff0f0f00000000
def w121 : Nat := 0xffff0f0fffff0000
def w122 : Nat := 0xffff5050fffff0f0
def w123 : Nat := 0xffffa0a000000000
def w124 : Nat := 0xffffa0a0ffff0000
def w125 : Nat := 0xffffa0a0ffffa0a0
def w126 : Nat := 0xffffa0a0ffffaaaa
def w127 : Nat := 0xffffaa00ffff0000
def w128 : Nat := 0xffffaaa0ffffa0a0
def w129 : Nat := 0xffffaaaaffff0000
def w130 : Nat := 0xffffccccffffcccc
def w131 : Nat := 0xfffff0f000000000
def w132 : Nat := 0xfffff0f0fffff0f0
def w133 : Nat := 0xfffffafafffff0f0
def w134 : Nat := 0xffffff00ffff0000
def w135 : Nat := 0xffffffff00000000
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w70,w77],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x6e6e6e6e6e6e6e6e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x00000000000000f0,3,[0,1]) := mkSlice (w := 4) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0x6aea6aea6aea6aea
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x000000000000cccc,4,[0,2,3]) := mkSlice (w := 2) s2_B s1_B s1_L rfl
theorem s2_L : LowN true s2_R s2_T 5 := lowProjected (k := 4) s2_B s2_slice (by decide)
def s3_T : Nat := 0x8282828282828282
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x00000000000000aa,3,[1,2]) := phaseSlice (w := 1) (flip := true) s0_B s0_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0x3cfe3cfe3cfe3cfe
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x0000000000005555,4,[1,2,3]),(0x000000000000aaaa,4,[3,1,2]),(0x0000000000005500,3,[1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s4_B s1_B s1_L rfl,phaseSlice (w := 1) (flip := true) s3_B s3_L rfl,mkSlice (w := 8) s4_B s0_B s0_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s4_t : Tabs := (3,13,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (1,0)) (RL (11,14))) (RN (RL (4,0)) (RL (11,15)))) (RN (RN (RL (2,0)) (RL (12,9))) (RL (12,14)))) (RN (RN (RN (RL (1,9)) (RL (6,0))) (RL (10,14))) (RN (RN (RL (6,14)) (RL (13,14))) (RL (10,9))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0 : List StP := [([w70,w74,w103,w109],[1,4,2,9,6,8,3,10]),([w70,w77,w90,0xf300f300f300f300],[1,3,5,4,2,12,11,7]),([w70,w77,0xcf00cf00cf00cf00,w90],[1,3,4,2,5,8,9,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G3x0_ok : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
noncomputable def s4_D3 : BTree StP := (BL s4_G3x0)
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_G3x0_ok)
noncomputable def s4_G4x0 : List StP := [([w70,w74,w77,w90,w109],[1,4,2,3,5,8,11,7,6,15,14,0]),([w70,w77,w90,w103,w109],[1,4,2,7,6,12,9,3,5,15,14,0]),([w23,w70,w77,w90,w109],[1,2,4,7,5,3,6,12,11,10,16,15,0]),([w30,w70,w77,w90,w109],[1,2,4,3,6,7,5,8,9,10,16,15,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G4x0_ok : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
noncomputable def s4_D4 : BTree StP := (BL s4_G4x0)
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_G4x0_ok)
noncomputable def s4_G5x0 : List StP := [([w70,w77,w90,w109],[1,3,5,13,4,2,7,8,16,15,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G5x0_ok : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
noncomputable def s4_D5 : BTree StP := (BL s4_G5x0)
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_G5x0_ok)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 0 rfl
def s5_T : Nat := 0xacacacacacacacac
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_Y : ∀ q ∈ s5_Z, SliceN true s5_R s5_T q := by
  intro q h; cases h
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,5,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0 : List StP := [([w70,w77,w90],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G2x0_ok : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
noncomputable def s5_D2 : BTree StP := (BL s5_G2x0)
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_G2x0_ok)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 0 rfl
def s6_T : Nat := 0xacecacecacecacec
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x000000000000ff00,3,[0,1,2]) := mkSlice (w := 8) s6_B s5_B s5_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0x3efe3efe3efe3efe
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s7_B s1_B s1_L rfl
theorem s7_L : LowN true s7_R s7_T 5 := lowProjected (k := 4) s7_B s7_slice (by decide)
def s8_T : Nat := 0x3e3e3e3e3e3e3e3e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s8_B s0_B s0_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x3cee3cee3cee3cee
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x000000000000aaaa,4,[3,1,2]),(0x000000000000f0f0,4,[0,1,3]),(0x0000000000005500,3,[1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s3_B s3_L rfl,mkSlice (w := 4) s9_B s8_B s8_L rfl,mkSlice (w := 8) s9_B s0_B s0_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s9_t : Tabs := (3,7,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (1,0)) (RL (10,9))) (RN (RL (2,0)) (RL (12,8)))) (RN (RN (RL (1,9)) (RL (10,14))) (RL (6,14)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0 : List StP := [([w70,w77,w90,w109],[1,3,2,4,5,6,7,10,9,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G5x0_ok : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
noncomputable def s9_D5 : BTree StP := (BL s9_G5x0)
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_G5x0_ok)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 0 rfl
def s10_T : Nat := 0x8008800880088008
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s10_B s3_B s3_L rfl
theorem s10_L : LowN true s10_R s10_T 5 := lowProjected (k := 4) s10_B s10_slice (by decide)
def s11_T : Nat := 0x3ceefeee3ceefeee
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,9,25)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x0000000055555555,5,[1,2,3,4]),(0x00000000ff00ff00,6,[0,1,2,4]),(0x0000000033333333,4,[2,0,3,4]),(0x00000000f0f0f0f0,5,[0,1,3,4]),(0x00000000ffff0000,6,[0,1,2,3]),(0x00000000aaaaaaaa,5,[3,4,1,2]),(0x0000000050505050,4,[1,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s11_B s2_B s2_L rfl,mkSlice (w := 8) s11_B s4_B s4_L rfl,mkSlice (w := 0) s11_B s6_B s6_L rfl,mkSlice (w := 4) s11_B s7_B s7_L rfl,mkSlice (w := 16) s11_B s9_B s9_L rfl,phaseSlice (w := 1) (flip := true) s10_B s10_L rfl,mkSlice (w := 4) s11_B s1_B s1_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(3,1,2),(1,4,3)]))) (RL (4,[(2,0,1)]))) (RN (RL (4,[(1,0,1)])) (RL (3,[])))) (RN (RN (RN (RL (2,[])) (RL (4,[]))) (RL (1,[(0,1,2)]))) (RN (RL (5,[])) (RL (6,[(0,0,2)]))))) (RN (RN (RN (RN (RL (1,[(2,0,1)])) (RL (1,[]))) (RL (1,[(3,1,2)]))) (RN (RL (1,[(1,0,1)])) (RL (4,[(3,1,2)])))) (RN (RN (RL (3,[(1,0,1)])) (RL (4,[(0,1,2)]))) (RN (RL (6,[])) (RL (1,[(3,1,2),(3,4,3)]))))))
def s11_t : Tabs := (19,22,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (2,8))) (RL (26,30))) (RN (RN (RL (17,25)) (RL (13,30))) (RL (17,0)))) (RN (RN (RN (RL (12,4)) (RL (6,4))) (RL (26,25))) (RN (RL (22,30)) (RL (27,31))))) (RN (RN (RN (RN (RL (9,25)) (RL (6,0))) (RL (5,4))) (RN (RN (RL (1,0)) (RL (29,30))) (RL (17,16)))) (RN (RN (RN (RL (12,8)) (RL (10,25))) (RL (27,25))) (RN (RL (14,30)) (RL (29,25)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0 : List StP := [([w77,w78,w83,w90,w109],[2,4,3,9,7,20,21,1,6,13,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G4x0_ok : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
noncomputable def s11_D4 : BTree StP := (BL s11_G4x0)
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_G4x0_ok)
noncomputable def s11_G5x0 : List StP := [([w30,w77,w83,w90,w109,w114],[5,2,3,6,10,8,11,22,4,1,9,7,13,27,26,0]),([w70,w77,w78,w90,w109],[5,12,2,6,4,1,15,3,7,14,37,38,0]),([w30,w70,w77,w78,w90,w109],[6,5,3,1,10,8,2,19,4,11,9,18,17,39])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x0_ok : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
noncomputable def s11_D5 : BTree StP := (BL s11_G5x0)
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_G5x0_ok)
noncomputable def s11_G6x0 : List StP := [([w77,w83,w90,w109,w114],[4,3,9,2,7,8,6,11,5,1,27,28,26,29,24,25,0]),([w29,w77,w90,w109,w114],[5,2,1,4,16,11,3,8,9,7,30,24,31,28]),([w70,w74,w77,w90,w109,w114],[6,3,8,2,7,4,1,12,5,16,10,14,9,25,33,35,23,29,34]),([w30,w70,w77,w90,w109,w114],[5,2,12,6,3,1,10,4,8,7,30,36,32,25,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G6x0_ok : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
noncomputable def s11_D6 : BTree StP := (BL s11_G6x0)
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LL s11_B s11_W s11_I5 s11_G6x0_ok)
noncomputable def s11_G7x0 : List StP := [([w70,w77,w90,w109,w114],[6,1,4,15,3,12,5,8,2,7,40,41,35,23,29,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G7x0_ok : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
noncomputable def s11_D7 : BTree StP := (BL s11_G7x0)
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LL s11_B s11_W s11_I6 s11_G7x0_ok)
theorem s11_L : LowN true s11_R s11_T 8 := lowSearchT s11_B s11_I7 0 rfl
def s12_T : Nat := 0x7e7e7e7e7e7e7e7e
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  intro q h; cases h
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,10,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (2,0)) (RL (3,0))) (RL (4,0))) (RN (RL (3,7)) (RL (1,7)))) (RN (RN (RN (RL (1,0)) (RL (4,7))) (RL (6,7))) (RN (RL (5,7)) (RL (2,7))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D1 : BTree StP := BL []
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := levelEmpty
noncomputable def s12_G2x0 : List StP := [([w48,w83,w90],[5,3,9]),([w70,w77,w95],[1,7,5,3]),([w70,w77,0xd0d0d0d0d0d0d0d0],[2,6,1,3,7]),([w70,w77,0xf4f4f4f4f4f4f4f4],[2,8,5,3]),([w70,0xb0b0b0b0b0b0b0b0,w77],[2,3,4,1,8]),([w51,w77,w102],[1,4,8]),([w70,0xcececececececece,w90],[1,4,5,7]),([w70,0xc4c4c4c4c4c4c4c4,w90],[2,6,4,1]),([w70,0xdcdcdcdcdcdcdcdc,w90],[2,10,1,3,7]),([0x8c8c8c8c8c8c8c8c,w70,w90],[2,4,1,3,8]),([w70,w74,w103],[2,6,7]),([0xaeaeaeaeaeaeaeae,w77,w90],[2,4,8,5,1]),([0xa2a2a2a2a2a2a2a2,w77,w90],[2,6,4,1]),([0xbabababababababa,w77,w90],[2,10,1,3,8]),([w49,w77,w90],[2,6,1,3,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G2x0_ok : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
noncomputable def s12_D2 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s12_G2x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LN (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I1 s12_G2x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s12_G3x0 : List StP := [([w48,w70,w77,w90],[5,3,6,4,1,2,0]),([w70,w77,w83,w90],[5,3,6,4,2,1,0]),([w29,w70,w77,w90],[3,5,2,4,1,6,9,0]),([w34,w70,w77,w90],[3,5,6,1,2,4,9,0]),([w51,w70,w77,w90],[1,4,6,3,5,2,0]),([w70,w77,w90,w102],[1,4,6,3,2,5,0]),([w21,w70,w77,w90],[1,4,2,3,5,6,8,0]),([0x5050505050505050,w70,w77,w90],[1,4,6,5,2,3,8,0]),([w70,w74,w77,w90],[2,6,4,3,5,1,0]),([w70,w77,w90,w103],[2,6,4,3,1,5,0]),([w23,w70,w77,w90],[2,6,1,3,4,5,7,0]),([w30,w70,w77,w90],[2,6,4,5,1,3,7,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G3x0_ok : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
noncomputable def s12_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s12_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LN (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I2 s12_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s12_G4x0 : List StP := [([w70,w77,w90],[2,6,1,4,5,3,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x0_ok : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
noncomputable def s12_D4 : BTree StP := (BL s12_G4x0)
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_G4x0_ok)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchT s12_B s12_I4 0 rfl
def s13_T : Nat := 0x07fe07fe07fe07fe
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x0000000000005555,4,[1,2,3]),(0x0000000000000f0f,5,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s13_B s8_B s8_L rfl,mkSlice (w := 0) s13_B s8_B s8_L rfl,mkSlice (w := 0) s13_B s12_B s12_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (2,[(3,1,2),(3,3,0)]))) (RL (2,[(3,1,2),(1,3,0)]))) (RN (RL (2,[(2,1,2),(1,3,0)])) (RL (2,[(3,0,2),(3,3,1)])))) (RN (RN (RL (2,[(1,0,1)])) (RL (2,[]))) (RN (RL (0,[(2,0,2),(1,3,1)])) (RL (1,[(1,0,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (2,[(3,1,2)]))) (RL (2,[(3,0,2),(1,3,1)]))) (RN (RL (2,[(2,0,2),(1,3,1)])) (RL (2,[(3,0,2)])))) (RN (RN (RL (0,[(1,0,2)])) (RL (2,[(1,0,2)]))) (RN (RL (0,[(2,0,2)])) (RL (2,[(1,1,2)]))))))
def s13_t : Tabs := (18,30,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (5,12))) (RN (RL (10,14)) (RL (1,12)))) (RN (RN (RL (9,11)) (RL (4,13))) (RN (RL (1,11)) (RL (5,14))))) (RN (RN (RN (RL (4,0)) (RL (6,12))) (RN (RL (5,13)) (RL (2,12)))) (RN (RN (RL (10,11)) (RL (8,0))) (RL (9,12))))) (RN (RN (RN (RN (RL (2,0)) (RL (6,14))) (RN (RL (4,12)) (RL (1,13)))) (RN (RN (RL (8,12)) (RL (4,14))) (RN (RL (2,11)) (RL (8,14))))) (RN (RN (RN (RL (3,11)) (RL (3,0))) (RN (RL (8,11)) (RL (2,14)))) (RN (RN (RL (9,13)) (RL (8,13))) (RL (10,12)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP := [([w70,w77,0xf0fef0fef0fef0fe,w109],[5,3,28,26,12,15,1,16,23,37]),([w39,w70,0xf8fcf8fcf8fcf8fc,w109],[2,6,5,27,1,4,14,34]),([w31,w77,0xf8faf8faf8faf8fa,w109],[1,6,7,25,2,4,13,45])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G3x0_ok : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
noncomputable def s13_D3 : BTree StP := (BL s13_G3x0)
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_G3x0_ok)
noncomputable def s13_G4x0 : List StP := [([w39,w77,w83,w90,w109],[6,5,1,3,7,9,11,10,2,13,21,31]),([w31,w70,w83,w90,w109],[6,7,2,3,5,8,13,10,1,29,22,32]),([w70,w77,0xee00ee00ee00ee00,w90,w109],[1,5,8,2,3,7,9,4]),([w70,w77,w90,w109,0xffeeffeeffeeffee],[3,5,11,6,12,15,24,17,14,1,16,13,2,10,34]),([0x00ee00ee00ee00ee,w70,w77,w90,w109],[7,5,3,10,1,2,4,15,21,16,22,23,35,36,38,0]),([0x1100110011001100,w70,w77,w90,w109],[3,1,6,5,2,10,8,4,14,9,39,40]),([w39,w77,w90,w109,w110],[2,3,6,5,12,17,16,14,34]),([0x3322332233223322,w70,w77,w90,w109],[7,3,4,11,6,2,1,5,20,15,17,9,39]),([w70,w80,w90,w109],[1,2,3,19,12,8,5,4,6,11,40]),([w39,w70,w80,w90,w109],[3,6,1,5,2,12,19,8,4,14,43]),([w70,w77,w80,w90,w109],[1,8,7,11,4,6,2,16,30]),([w39,0x88cc88cc88cc88cc,w70,w90,w109],[3,5,6,2,1,10,8,4,14,40,34,0]),([0x5544554455445544,w70,w77,w90,w109],[5,3,4,18,6,1,7,2,20,8,16,11,40]),([w31,w70,w90,w109,w111],[1,3,6,7,12,19,15,13,45]),([w73,w77,w90,w109],[1,2,3,18,12,6,7,4,9,17,39]),([w31,w73,w77,w90,w109],[3,6,1,7,9,12,17,2,4,13,47]),([w70,w73,w77,w90,w109],[2,3,5,18,4,6,1,15,24,9]),([w31,0x88aa88aa88aa88aa,w77,w90,w109],[3,1,6,7,9,10,2,4,13,39,45,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
noncomputable def s13_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s13_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LN (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I3 s13_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s13_G5x0 : List StP := [([w70,w77,w83,w90,w109],[3,10,4,8,5,7,9,31,33,32,0]),([w70,w77,w90,w109,w110],[2,3,5,8,7,4,11,9,1,32,42,34,0]),([w39,w70,w77,w90,w109],[2,3,9,1,5,4,11,7,8,32,44,31,0]),([w70,w77,w90,w109,w111],[1,3,7,9,5,18,4,8,2,31,46,45,0]),([w31,w70,w77,w90,w109],[1,3,8,2,7,18,4,5,9,31,48,32,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
noncomputable def s13_D5 : BTree StP := (BL s13_G5x0)
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_G5x0_ok)
noncomputable def s13_G6x0 : List StP := [([w70,w77,w90,w109],[1,2,3,10,4,5,7,8,9,41,31,32,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x0_ok : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
noncomputable def s13_D6 : BTree StP := (BL s13_G6x0)
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LL s13_B s13_W s13_I5 s13_G6x0_ok)
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchT s13_B s13_I6 0 rfl
def s14_T : Nat := 0x07fefffe07fefffe
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,11,27)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x00000000ffff0000,7,[0,1,2,3]) := mkSlice (w := 16) s14_B s13_B s13_L rfl
theorem s14_L : LowN true s14_R s14_T 8 := lowProjected (k := 7) s14_B s14_slice (by decide)
def s15_T : Nat := 0x3cec3cec3cec3cec
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x000000000000aaaa,4,[1,2,3]),(0x000000000000f0f0,4,[0,1,3]),(0x0000000000005500,3,[1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s15_B s1_B s1_L rfl,mkSlice (w := 4) s15_B s8_B s8_L rfl,mkSlice (w := 8) s15_B s0_B s0_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s15_t : Tabs := (3,7,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RL (3,1)) (RL (7,14))) (RN (RL (5,4)) (RL (12,4)))) (RN (RN (RL (5,1)) (RL (10,14))) (RL (6,14)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D4 : BTree StP := BL []
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := levelEmpty
noncomputable def s15_G5x0 : List StP := [([w70,w77,w90,w109],[1,2,3,4,6,5,7,10,9,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G5x0_ok : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
noncomputable def s15_D5 : BTree StP := (BL s15_G5x0)
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_G5x0_ok)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 0 rfl
def s16_T : Nat := 0x3cecfcec3cecfcec
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,14,30)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x00000000ffff0000,6,[0,1,2,3]) := mkSlice (w := 16) s16_B s15_B s15_L rfl
theorem s16_L : LowN true s16_R s16_T 7 := lowProjected (k := 6) s16_B s16_slice (by decide)
def s17_T : Nat := 0x2e2e2e2e2e2e2e2e
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_Y : ∀ q ∈ s17_Z, SliceN true s17_R s17_T q := by
  intro q h; cases h
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s17_t : Tabs := (0,6,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s17_D1 : BTree StP := BL []
theorem s17_I1 : LevelNT true s17_T 1 s17_D1 := levelEmpty
noncomputable def s17_G2x0 : List StP := [([w70,w77,w90],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G2x0_ok : K true s17_T s17_t 1 s17_D1 s17_G2x0 = true := rfl
noncomputable def s17_D2 : BTree StP := (BL s17_G2x0)
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := (LL s17_B s17_W s17_I1 s17_G2x0_ok)
theorem s17_L : LowN true s17_R s17_T 3 := lowSearchT s17_B s17_I2 0 rfl
def s18_T : Nat := 0x0606060606060606
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x000000000000000f,3,[0,1]) := mkSlice (w := 0) s18_B s0_B s0_L rfl
theorem s18_L : LowN true s18_R s18_T 4 := lowProjected (k := 3) s18_B s18_slice (by decide)
def s19_T : Nat := 0x06fe06fe06fe06fe
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x0000000000003333,3,[0,2,3]),(0x0000000000005555,3,[1,2,3]),(0x0000000000000f0f,4,[0,1,3]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_Y : ∀ q ∈ s19_Z, SliceN true s19_R s19_T q := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s19_B s17_B s17_L rfl,mkSlice (w := 0) s19_B s17_B s17_L rfl,mkSlice (w := 0) s19_B s1_B s1_L rfl,mkSlice (w := 8) s19_B s18_B s18_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s19_t : Tabs := (4,9,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RL (1,0)) (RL (10,14))) (RL (4,12))) (RN (RL (3,11)) (RL (9,13)))) (RN (RN (RL (2,0)) (RL (9,11))) (RN (RL (4,0)) (RL (10,11))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0 : List StP := [([w70,w77,w83,w90,w109],[7,5,3,4,6,8,1,2,9,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x0_ok : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
noncomputable def s19_D4 : BTree StP := (BL s19_G4x0)
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_G4x0_ok)
noncomputable def s19_G5x0 : List StP := [([w70,w77,w90,w109],[1,2,4,6,8,7,5,3,9,13,12,10,11,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x0_ok : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
noncomputable def s19_D5 : BTree StP := (BL s19_G5x0)
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_G5x0_ok)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchT s19_B s19_I5 0 rfl
def s20_T : Nat := 0x06fefefe06fefefe
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,19,27),(4,11,27)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x00000000ff00ff00,6,[0,1,2,4]) := mkSlice (w := 8) s20_B s19_B s19_L rfl
theorem s20_L : LowN true s20_R s20_T 7 := lowProjected (k := 6) s20_B s20_slice (by decide)
def s21_T : Nat := 0x2aec2aec2aec2aec
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x000000000000aaaa,5,[1,2,3]) := mkSlice (w := 1) s21_B s12_B s12_L rfl
theorem s21_L : LowN true s21_R s21_T 6 := lowProjected (k := 5) s21_B s21_slice (by decide)
def s22_T : Nat := 0x0666066606660666
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x000000000000f0f0,4,[0,1,3]) := mkSlice (w := 4) s22_B s18_B s18_L rfl
theorem s22_L : LowN true s22_R s22_T 5 := lowProjected (k := 4) s22_B s22_slice (by decide)
def s23_T : Nat := 0xa88aa88aa88aa88a
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s23_B s3_B s3_L rfl
theorem s23_L : LowN true s23_R s23_T 5 := lowProjected (k := 4) s23_B s23_slice (by decide)
def s24_T : Nat := 0x0666fefa0666fefa
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x00000000cccccccc,7,[2,3,0,4]),(0x000000000f0f0f0f,6,[3,0,1,4]),(0x0000000055555555,6,[1,2,3,4]),(0x00000000ff00ff00,6,[0,1,2,4]),(0x00000000f0f00000,4,[0,1,3]),(0x0000000000ff00ff,6,[2,0,1,4]),(0x00000000ffff0000,5,[0,1,2,3]),(0x00000000f0f0f0f0,5,[4,3,0,1]),(0x00000000000f0000,3,[0,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_Y : ∀ q ∈ s24_Z, SliceN true s24_R s24_T q := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s24_B s13_B s13_L rfl,mkSlice (w := 0) s24_B s15_B s15_L rfl,mkSlice (w := 0) s24_B s21_B s21_L rfl,mkSlice (w := 8) s24_B s19_B s19_L rfl,mkSlice (w := 20) s24_B s18_B s18_L rfl,mkSlice (w := 0) s24_B s9_B s9_L rfl,mkSlice (w := 16) s24_B s22_B s22_L rfl,phaseSlice (w := 4) (flip := true) s23_B s23_L rfl,mkSlice (w := 16) s24_B s0_B s0_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (5,[(3,1,3)]))) (RN (RL (0,[(1,2,3)])) (RL (8,[])))) (RN (RN (RL (3,[(1,0,2)])) (RL (3,[(1,2,3)]))) (RL (5,[(1,1,3)])))) (RN (RN (RN (RL (0,[(1,0,2)])) (RL (0,[(1,0,3)]))) (RL (6,[]))) (RN (RN (RL (5,[])) (RL (0,[(1,0,3),(2,4,2)]))) (RL (0,[(3,2,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (3,[(3,0,3)]))) (RN (RL (1,[(1,1,3)])) (RL (0,[(3,0,3)])))) (RN (RN (RL (4,[])) (RL (2,[(1,1,3)]))) (RL (7,[])))) (RN (RN (RN (RL (2,[])) (RL (5,[(1,0,3)]))) (RL (3,[(1,0,3)]))) (RN (RN (RL (3,[])) (RL (5,[(1,0,3),(2,4,1)]))) (RL (1,[(3,1,3)]))))))
def s24_t : Tabs := (26,22,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RN (RL (10,2)) (RL (18,16))) (RL (21,23))) (RN (RN (RL (1,0)) (RL (17,16))) (RL (26,30)))) (RN (RN (RN (RL (21,29)) (RL (3,2))) (RL (11,27))) (RN (RL (4,20)) (RL (13,29))))) (RN (RN (RN (RN (RL (10,8)) (RL (22,30))) (RL (9,8))) (RN (RN (RL (4,0)) (RL (18,2))) (RL (7,23)))) (RN (RN (RN (RL (25,29)) (RL (3,23))) (RL (21,20))) (RN (RL (3,19)) (RL (17,19)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s24_D5 : BTree StP := BL []
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := levelEmpty
noncomputable def s24_G6x0 : List StP := [([0x5555505055555050,w70,w77,w90,w109,w114],[2,4,1,8,7,3,13,9,5,17,18,19,10,11,33,36,45,46,30])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x0_ok : K true s24_T s24_t 5 s24_D5 s24_G6x0 = true := rfl
noncomputable def s24_D6 : BTree StP := (BL s24_G6x0)
theorem s24_I6 : LevelNT true s24_T 6 s24_D6 := (LL s24_B s24_W s24_I5 s24_G6x0_ok)
noncomputable def s24_G7x0 : List StP := [([w70,w77,w90,w102,w109,w114],[2,1,7,3,11,12,4,22,16,5,28,25,26,27,24,29]),([w70,w77,w90,w109,w114,0xffffaaaaffffaaaa],[2,6,1,3,9,4,8,21,15,12,5,33,26,31,34,35,32,36]),([w42,w70,w77,w90,w109,w114],[2,6,1,3,13,15,18,5,8,17,4,37,26,28,40,39,38]),([w70,w77,w90,w109,w114,w132],[5,2,1,3,9,13,7,4,10,14,6,33,24,41,42,43,44,0]),([w25,w70,w77,w90,w109,w114],[2,1,10,6,3,7,16,4,8,14,20,47,48,36,30,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G7x0_ok : K true s24_T s24_t 6 s24_D6 s24_G7x0 = true := rfl
noncomputable def s24_D7 : BTree StP := (BL s24_G7x0)
theorem s24_I7 : LevelNT true s24_T 7 s24_D7 := (LL s24_B s24_W s24_I6 s24_G7x0_ok)
noncomputable def s24_G8x0 : List StP := [([w70,w77,w90,w109,w114],[5,6,3,7,4,1,11,2,12,9,23,30,29,24,26,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G8x0_ok : K true s24_T s24_t 7 s24_D7 s24_G8x0 = true := rfl
noncomputable def s24_D8 : BTree StP := (BL s24_G8x0)
theorem s24_I8 : LevelNT true s24_T 8 s24_D8 := (LL s24_B s24_W s24_I7 s24_G8x0_ok)
theorem s24_L : LowN true s24_R s24_T 9 := lowSearchT s24_B s24_I8 0 rfl
def s25_T : Nat := 0x8880808888808088
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,11,15),(3,3,11),(4,3,19)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x000000000f0f0f0f,5,[0,1,3,4]) := mkSlice (w := 0) s25_B s10_B s10_L rfl
theorem s25_L : LowN true s25_R s25_T 6 := lowProjected (k := 5) s25_B s25_slice (by decide)
def s26_T : Nat := 0x6eee6eee6eee6eee
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x000000000000f0f0,4,[0,1,3]) := mkSlice (w := 4) s26_B s1_B s1_L rfl
theorem s26_L : LowN true s26_R s26_T 5 := lowProjected (k := 4) s26_B s26_slice (by decide)
def s27_T : Nat := 0x7efe7efe7efe7efe
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x000000000000ff00,5,[0,1,2]) := mkSlice (w := 8) s27_B s12_B s12_L rfl
theorem s27_L : LowN true s27_R s27_T 6 := lowProjected (k := 5) s27_B s27_slice (by decide)
def s28_T : Nat := 0x2aeceeec2aeceeec
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,10,26)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x00000000aaaaaaaa,6,[1,2,3,4]) := mkSlice (w := 1) s28_B s27_B s27_L rfl
theorem s28_L : LowN true s28_R s28_T 7 := lowProjected (k := 6) s28_B s28_slice (by decide)
def s29_T : Nat := 0x2aee2aee2aee2aee
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s29_B s17_B s17_L rfl
theorem s29_L : LowN true s29_R s29_T 4 := lowProjected (k := 3) s29_B s29_slice (by decide)
def s30_T : Nat := 0x0666fefe0666fefe
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,21,29),(4,3,19)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x0000000033333333,4,[0,2,3,4]),(0x0000000000ff00ff,6,[2,0,1,4]),(0x00000000f0f0f0f0,5,[4,3,0,1]),(0x00000000000f000f,4,[0,1,4]),(0x00000000ff00ff00,6,[0,1,2,4]),(0x00000000ffff0000,5,[0,1,2,3]),(0x0000000055555555,4,[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_Y : ∀ q ∈ s30_Z, SliceN true s30_R s30_T q := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s30_B s29_B s29_L rfl,mkSlice (w := 0) s30_B s4_B s4_L rfl,phaseSlice (w := 4) (flip := true) s23_B s23_L rfl,mkSlice (w := 0) s30_B s1_B s1_L rfl,mkSlice (w := 8) s30_B s19_B s19_L rfl,mkSlice (w := 16) s30_B s22_B s22_L rfl,mkSlice (w := 0) s30_B s29_B s29_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (4,[(3,1,3)]))) (RL (1,[(3,1,2)]))) (RN (RL (4,[(0,0,1),(1,0,1)])) (RL (2,[(2,0,2)])))) (RN (RN (RL (4,[])) (RL (2,[(0,0,2)]))) (RN (RL (1,[(1,1,2)])) (RL (2,[(0,0,3)]))))) (RN (RN (RN (RL (2,[])) (RL (4,[(3,0,1)]))) (RN (RL (1,[(0,1,2)])) (RL (1,[(0,2,3)])))) (RN (RN (RL (1,[])) (RL (3,[(0,0,2)]))) (RN (RL (1,[(2,1,2),(3,4,3)])) (RL (3,[(0,1,2)])))))) (RN (RN (RN (RN (RL (1,[(2,1,2)])) (RL (1,[(3,1,2),(3,4,3)]))) (RN (RL (6,[])) (RL (4,[(3,0,3)])))) (RN (RN (RL (5,[])) (RL (4,[(0,0,3)]))) (RN (RL (4,[(1,0,1)])) (RL (4,[(0,1,3)]))))) (RN (RN (RN (RL (3,[])) (RL (1,[(0,1,3)]))) (RN (RL (4,[(0,0,1)])) (RL (1,[(3,2,3)])))) (RN (RN (RL (1,[(0,1,2),(1,1,2)])) (RL (1,[(3,1,3)]))) (RN (RL (4,[(2,0,1)])) (RL (2,[(2,0,3)])))))))
def s30_t : Tabs := (33,53,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RN (RN (RL (4,0)) (RL (13,30))) (RN (RL (21,23)) (RL (9,19)))) (RN (RN (RL (18,19)) (RL (25,19))) (RL (17,27)))) (RN (RN (RN (RL (25,29)) (RL (18,23))) (RN (RL (1,19)) (RL (12,30)))) (RN (RN (RL (13,29)) (RL (5,19))) (RL (22,19))))) (RN (RN (RN (RN (RL (2,0)) (RL (17,23))) (RN (RL (14,30)) (RL (11,0)))) (RN (RN (RL (26,30)) (RL (3,8))) (RL (10,0)))) (RN (RN (RN (RL (17,19)) (RL (22,20))) (RL (3,0))) (RN (RN (RL (17,16)) (RL (6,30))) (RL (4,28)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (17,20))) (RN (RL (2,8)) (RL (10,8)))) (RN (RN (RL (3,19)) (RL (1,16))) (RL (1,8)))) (RN (RN (RN (RL (4,20)) (RL (18,27))) (RL (2,19))) (RN (RN (RL (9,0)) (RL (5,29))) (RL (1,27))))) (RN (RN (RN (RN (RL (21,29)) (RL (18,20))) (RN (RL (21,20)) (RL (12,29)))) (RN (RN (RL (21,19)) (RL (4,8))) (RL (11,27)))) (RN (RN (RN (RL (22,30)) (RL (22,23))) (RL (3,27))) (RN (RN (RL (18,16)) (RL (7,19))) (RL (12,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s30_D3 : BTree StP := BL []
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := levelEmpty
noncomputable def s30_G4x0 : List StP := [([w47,w83,w90,w109,w114],[2,1,15,7,21,35,25,41,6,34,26,14,44,32,45,49,30]),([0x6666666666666666,w83,w90,w109,w114],[1,5,13,6,7,23,2,25,41,43,51])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G4x0_ok : K true s30_T s30_t 3 s30_D3 s30_G4x0 = true := rfl
noncomputable def s30_D4 : BTree StP := (BL s30_G4x0)
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := (LL s30_B s30_W s30_I3 s30_G4x0_ok)
noncomputable def s30_G5x0 : List StP := [([w48,w83,w90,w109,w114],[1,4,6,28,5,7,2,20,17,23,62,54,61,0]),([w58,w77,w83,w90,w109,w114],[1,4,5,7,6,8,2,9,15,22,3,12,33,14,42,31,54]),([w42,w77,w83,w90,w109,w114],[1,4,7,2,9,13,5,8,22,37,6,3,12,14,52,54]),([w29,w42,w77,w90,w109,w114],[5,4,13,22,3,1,9,15,7,2,14,16,37,38,6,36,18])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G5x0_ok : K true s30_T s30_t 4 s30_D4 s30_G5x0 = true := rfl
noncomputable def s30_G5x1 : List StP := [([w70,w77,0xeeee0000eeee0000,w90,w109,w114],[2,7,1,5,4,3,9,14,12,18,10,6,31,60,58]),([0x1111000011110000,w70,w77,w90,w109,w114],[1,4,2,7,10,3,15,16,6,29,14,22,12,18,32,48,24,57,56,58]),([w70,0xbbbb0000bbbb0000,w77,w90,w109,w114],[2,7,1,5,8,3,15,4,10,12,47,71]),([w70,w77,0xddddccccddddcccc,w90,w109,w114],[2,1,4,10,11,9,8,13,29,3]),([w70,w77,0xeeeeaaaaeeeeaaaa,w90,w109,w114],[3,1,4,6,10,5,7,2,9,38,12,18,24,60,58]),([w70,0xbbbbaaaabbbbaaaa,w77,w90,w109,w114],[3,1,8,10,5,7,4,19,2,12])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G5x1_ok : K true s30_T s30_t 4 s30_D4 s30_G5x1 = true := rfl
noncomputable def s30_G5x2 : List StP := [([w47,w70,w77,w90,w109,w114],[2,3,1,5,4,15,16,6,14,36,18,10,24,60,58,0]),([w70,w76,w83,w90,w109,w114],[1,4,5,9,6,13,7,8,2,16,12,21,3,27,54]),([w32,w70,w83,w90,w109,w114],[1,5,8,9,3,7,21,4,6,2,33,27,53,30,63]),([w70,w77,0xdddd0000dddd0000,w90,w109,w114],[2,1,3,11,4,9,16,8,29,10,46,68]),([w32,w34,w70,w90,w109,w114],[1,8,2,11,15,3,7,19,21,16,35,25,6,9,27,34,26]),([w70,w77,w82,w90,w109,w114],[2,1,8,6,10,9,5,7,26,3,12,25,24,60,58])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G5x2_ok : K true s30_T s30_t 4 s30_D4 s30_G5x2 = true := rfl
noncomputable def s30_D5 : BTree StP := (BN (BN (BL s30_G5x0) (BL s30_G5x1)) (BL s30_G5x2))
theorem s30_I5 : LevelNT true s30_T 5 s30_D5 := (LN (LN (LL s30_B s30_W s30_I4 s30_G5x0_ok) (LL s30_B s30_W s30_I4 s30_G5x1_ok)) (LL s30_B s30_W s30_I4 s30_G5x2_ok))
noncomputable def s30_G6x0 : List StP := [([w48,w70,w77,w90,w109,w114],[1,4,6,28,3,2,5,20,8,39,9,7,54,64,65,56,57,63,59,0]),([w70,w77,w83,w90,w109,w114],[1,8,6,28,5,7,9,4,11,40,17,66,63,54,67,57,56,59,0]),([w29,w70,w77,w90,w109,w114],[1,8,10,5,13,4,3,9,39,11,2,7,23,40,63,55,69,54,66,56,57,59,0]),([w34,w70,w77,w90,w109,w114],[1,4,10,11,19,8,2,7,20,5,9,3,23,17,54,70,72,66,56,57,59,63,0]),([w58,w70,w77,w90,w109,w114],[3,1,8,5,17,4,6,2,19,11,50,10,63,59,73,74,76,54,75,0]),([w42,w70,w77,w90,w109,w114],[3,1,4,11,8,2,10,17,13,16,5,6,59,77,78,54,57,63,79,0]),([w70,w76,w77,w90,w109,w114],[2,1,8,11,9,4,6,3,13,5,20,10,54,80,59,82,84,63,83,0]),([w32,w70,w77,w90,w109,w114],[2,1,8,5,4,3,20,19,10,9,11,6,59,81,85,63,57,54,86,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G6x0_ok : K true s30_T s30_t 5 s30_D5 s30_G6x0 = true := rfl
noncomputable def s30_D6 : BTree StP := (BL s30_G6x0)
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := (LL s30_B s30_W s30_I5 s30_G6x0_ok)
noncomputable def s30_G7x0 : List StP := [([w70,w77,w90,w109,w114],[2,3,1,6,10,17,5,9,8,4,11,58,56,57,59,60,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G7x0_ok : K true s30_T s30_t 6 s30_D6 s30_G7x0 = true := rfl
noncomputable def s30_D7 : BTree StP := (BL s30_G7x0)
theorem s30_I7 : LevelNT true s30_T 7 s30_D7 := (LL s30_B s30_W s30_I6 s30_G7x0_ok)
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchT s30_B s30_I7 0 rfl
def s31_T : Nat := 0x2eee2eee2eee2eee
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_slice : SliceN true s31_R s31_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s31_B s17_B s17_L rfl
theorem s31_L : LowN true s31_R s31_T 4 := lowProjected (k := 3) s31_B s31_slice (by decide)
def s32_T : Nat := 0x2aeeeeee2aeeeeee
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,27,31),(3,18,26),(4,10,26)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x00000000f0f0f0f0,4,[0,1,3,4]) := mkSlice (w := 4) s32_B s31_B s31_L rfl
theorem s32_L : LowN true s32_R s32_T 5 := lowProjected (k := 4) s32_B s32_slice (by decide)
def stop_T : Nat := 0x15ff2afafffff8f8
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,36,44),(4,0,16),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,8,[2,4,0,5,3]),(0xaaaaaaaaaaaaaaaa,8,[1,2,4,5,3]),(0x0f0f0f0f0f0f0f0f,7,[1,4,0,5,3]),(0xcccccccccccccccc,7,[0,4,2,3,5]),(0xff00ff00ff00ff00,9,[4,0,2,1,5]),(0xf0f0f0f0f0f0f0f0,6,[3,5,1,0,4]),(0x0c0c0c0c0c0c0c0c,5,[0,4,3,5]),(0xcccccccc00000000,6,[0,4,2,3]),(0x0000aaaa0000aaaa,6,[1,2,5,3]),(0x2222222222222222,5,[2,4,5,3]),(0x0000ffff0000ffff,7,[0,2,1,5,3]),(0xffffffff00000000,8,[0,4,2,1,3]),(0x0a0a0a0a0a0a0a0a,5,[1,4,5,3]),(0x3030303030303030,5,[3,5,0,4]),(0xf000f000f000f000,5,[5,1,0,4]),(0x0202020202020202,4,[4,5,3]),(0x0300030000000000,3,[0,4]),(0xff00ff0000000000,5,[0,4,1,2]),(0x0c0c0c0c00000000,4,[0,4,3]),(0x0303030300000000,4,[0,4,3]),(0xf000f00000000000,4,[0,4,1]),(0x0000ffff00000000,4,[0,2,1,3]),(0xf0f0f0f000000000,5,[3,1,0,4]),(0x5555555555555555,5,[4,2,1,3,5]),(0x3030303000000000,4,[3,0,4]),(0xaa00aa00aa00aa00,7,[1,2,4,5]),(0x5555555500000000,4,[4,2,1,3]),(0x0303030303030303,5,[4,0,5,3]),(0x3333333300000000,6,[2,0,4,3]),(0x0000ff000000ff00,6,[0,2,1,5]),(0x4444444444444444,4,[4,2,3,5]),(0x0000aa000000aa00,5,[1,2,5]),(0x0f000f000f000f00,6,[1,4,0,5]),(0xcc00cc0000000000,4,[0,4,2]),(0x3000300030003000,4,[5,0,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s11_B s11_L rfl,mkSlice (w := 1) stop_B s14_B s14_L rfl,mkSlice (w := 0) stop_B s16_B s16_L rfl,mkSlice (w := 2) stop_B s20_B s20_L rfl,mkSlice (w := 8) stop_B s24_B s24_L rfl,phaseSlice (w := 4) (flip := true) s25_B s25_L rfl,mkSlice (w := 2) stop_B s26_B s26_L rfl,mkSlice (w := 34) stop_B s19_B s19_L rfl,mkSlice (w := 1) stop_B s27_B s27_L rfl,mkSlice (w := 1) stop_B s7_B s7_L rfl,mkSlice (w := 0) stop_B s28_B s28_L rfl,mkSlice (w := 32) stop_B s30_B s30_L rfl,mkSlice (w := 1) stop_B s7_B s7_L rfl,phaseSlice (w := 4) (flip := true) s10_B s10_L rfl,phaseSlice (w := 12) (flip := true) s23_B s23_L rfl,mkSlice (w := 1) stop_B s1_B s1_L rfl,mkSlice (w := 40) stop_B s0_B s0_L rfl,mkSlice (w := 40) stop_B s22_B s22_L rfl,mkSlice (w := 34) stop_B s1_B s1_L rfl,mkSlice (w := 32) stop_B s1_B s1_L rfl,mkSlice (w := 44) stop_B s18_B s18_L rfl,mkSlice (w := 32) stop_B s29_B s29_L rfl,phaseSlice (w := 36) (flip := true) s23_B s23_L rfl,mkSlice (w := 0) stop_B s32_B s32_L rfl,phaseSlice (w := 36) (flip := true) s3_B s3_L rfl,mkSlice (w := 9) stop_B s13_B s13_L rfl,mkSlice (w := 32) stop_B s29_B s29_L rfl,mkSlice (w := 0) stop_B s2_B s2_L rfl,mkSlice (w := 32) stop_B s4_B s4_L rfl,mkSlice (w := 8) stop_B s21_B s21_L rfl,mkSlice (w := 2) stop_B s31_B s31_L rfl,mkSlice (w := 9) stop_B s12_B s12_L rfl,mkSlice (w := 8) stop_B s15_B s15_L rfl,mkSlice (w := 42) stop_B s18_B s18_L rfl,phaseSlice (w := 12) (flip := true) s3_B s3_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(3,1,3),(0,3,4),(1,0,1)]))) (RL (0,[(0,3,4),(3,1,2),(0,6,3)]))) (RN (RN (RL (4,[(3,2,4),(3,5,1)])) (RL (0,[(0,3,4),(3,1,3),(1,6,0)]))) (RL (4,[(0,1,4),(2,5,0)])))) (RN (RN (RN (RL (1,[(2,1,3)])) (RL (0,[(3,0,3),(0,3,4)]))) (RL (0,[(0,3,4),(0,2,3),(1,6,0)]))) (RN (RL (2,[(0,1,2)])) (RL (4,[(1,2,3)]))))) (RN (RN (RN (RN (RL (15,[(0,0,2)])) (RL (0,[(0,3,4),(3,0,1),(3,6,3)]))) (RL (2,[(3,0,3),(0,3,4)]))) (RN (RL (0,[(0,1,2),(1,5,0)])) (RL (4,[(3,0,2),(0,1,4)])))) (RN (RN (RN (RL (1,[(3,2,3),(1,5,1)])) (RL (29,[(2,1,3)]))) (RL (1,[(0,1,3),(2,1,2),(1,6,3)]))) (RN (RL (7,[(2,2,3)])) (RL (3,[(0,3,4),(0,5,1)])))))) (RN (RN (RN (RN (RN (RL (4,[(2,1,2),(2,1,3)])) (RL (10,[(3,1,3),(3,5,4)]))) (RL (1,[(0,3,4),(1,2,3)]))) (RN (RL (2,[(0,2,3),(0,3,4)])) (RL (0,[(0,2,3),(1,0,1),(0,6,4),(0,7,3)])))) (RN (RN (RN (RL (0,[(0,0,2)])) (RL (4,[(3,0,4),(3,1,4)]))) (RL (1,[(2,1,2),(1,1,3),(0,3,4)]))) (RN (RL (2,[(1,0,3)])) (RL (0,[(0,0,1)]))))) (RN (RN (RN (RN (RL (4,[(3,0,4),(2,0,2)])) (RL (2,[(1,0,3),(0,3,4),(0,6,2)]))) (RL (8,[(0,2,3),(0,4,1)]))) (RN (RL (11,[(0,0,1)])) (RL (3,[(0,3,4),(3,5,2),(1,6,1)])))) (RN (RN (RN (RL (11,[(3,0,1)])) (RL (11,[(0,1,4)]))) (RL (4,[(0,1,4),(1,5,2),(1,0,2),(0,7,4)]))) (RN (RL (0,[(0,3,4),(3,5,0),(1,6,1)])) (RL (4,[(0,2,4),(1,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(3,1,3),(1,0,1)]))) (RL (8,[(1,1,2)]))) (RN (RN (RL (0,[(3,0,2),(3,5,3)])) (RL (11,[(3,1,2),(2,1,2),(1,5,6)]))) (RL (4,[(0,1,4),(1,0,2),(3,5,6)])))) (RN (RN (RN (RL (4,[(2,1,2),(0,5,4)])) (RL (11,[(0,0,4)]))) (RL (7,[(1,0,2)]))) (RN (RL (10,[(3,2,3),(0,3,4)])) (RL (4,[(2,2,3),(1,5,0),(0,1,6)]))))) (RN (RN (RN (RN (RL (11,[(0,0,2),(1,5,1)])) (RL (4,[(0,2,4),(1,5,0),(0,1,6)]))) (RL (30,[]))) (RN (RL (4,[(3,0,1),(0,5,4)])) (RL (3,[(0,3,4),(0,5,2)])))) (RN (RN (RN (RL (0,[(3,1,3)])) (RL (0,[(0,3,4),(3,5,0),(0,5,1)]))) (RL (0,[(0,3,4),(0,2,3),(1,6,1)]))) (RN (RL (0,[(0,1,2),(0,3,4)])) (RL (0,[(0,0,1),(3,5,3)])))))) (RN (RN (RN (RN (RN (RL (13,[])) (RL (4,[(1,2,4),(2,5,0)]))) (RL (4,[(3,0,1),(2,2,3)]))) (RN (RL (1,[(1,0,2)])) (RL (4,[(3,0,2),(0,1,4),(1,5,6)])))) (RN (RN (RN (RL (1,[(0,3,4),(1,2,3),(1,6,1)])) (RL (4,[(3,0,4),(1,5,2)]))) (RL (0,[(0,2,3),(1,5,0),(2,6,1)]))) (RN (RL (1,[(0,3,4),(3,1,3),(1,6,0)])) (RL (4,[(2,0,3)]))))) (RN (RN (RN (RN (RL (1,[(3,2,3),(1,1,2)])) (RL (4,[(3,2,4),(1,5,0),(0,1,6)]))) (RL (4,[(0,1,4),(2,5,2)]))) (RN (RL (0,[(0,1,2)])) (RL (4,[(0,1,4),(0,5,0)])))) (RN (RN (RN (RL (1,[(0,3,4),(2,1,2),(3,6,3)])) (RL (0,[(3,1,3),(0,3,4),(3,6,1),(1,7,0)]))) (RL (31,[(3,1,2)]))) (RN (RL (0,[(3,1,2),(0,5,3)])) (RL (4,[(1,0,2),(0,5,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[(2,0,1)])) (RL (0,[(0,3,4),(1,0,1),(3,6,3)]))) (RL (25,[(0,1,2),(3,4,3)]))) (RN (RN (RL (4,[(2,1,2),(3,5,4)])) (RL (0,[(0,1,3),(1,5,0)]))) (RL (1,[(0,1,3),(1,5,2)])))) (RN (RN (RN (RL (2,[(0,1,3)])) (RL (1,[(3,2,3),(0,3,4),(1,6,2)]))) (RL (1,[(0,3,4),(2,5,1)]))) (RN (RL (1,[(3,0,3)])) (RL (4,[(2,2,3),(1,5,0)]))))) (RN (RN (RN (RN (RL (0,[(0,0,2),(1,5,1)])) (RL (0,[(0,0,3),(3,5,2)]))) (RL (4,[(3,0,1),(3,2,4)]))) (RN (RL (4,[(0,0,1),(3,5,2)])) (RL (4,[(0,1,4),(0,2,4)])))) (RN (RN (RN (RL (1,[(1,1,3),(2,5,2)])) (RL (4,[(1,0,4),(1,5,2)]))) (RL (4,[(2,2,4),(0,1,4)]))) (RN (RL (4,[(0,0,4),(0,5,1)])) (RL (4,[(3,0,4),(3,3,4)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,0,1)])) (RL (4,[(3,0,2),(3,5,1)]))) (RL (1,[(1,1,3),(0,3,4)]))) (RN (RL (11,[(1,0,1)])) (RL (0,[(0,2,3),(0,3,4),(1,0,1),(3,6,7)])))) (RN (RN (RN (RL (1,[(0,3,4),(3,2,3),(1,6,1)])) (RL (3,[(0,3,4),(3,5,0)]))) (RL (8,[(1,1,2),(0,4,3)]))) (RN (RL (10,[(0,3,4),(3,1,3),(1,6,2)])) (RL (4,[(1,0,3),(2,5,2)]))))) (RN (RN (RN (RN (RL (18,[])) (RL (4,[(3,2,4),(3,5,3)]))) (RL (8,[(0,2,3),(3,4,1)]))) (RN (RL (26,[])) (RL (0,[(0,2,3),(0,3,4),(3,6,0)])))) (RN (RN (RN (RL (11,[(2,0,2),(1,5,1)])) (RL (31,[]))) (RL (1,[(0,3,4),(1,2,3),(2,6,1)]))) (RN (RL (0,[(3,1,2)])) (RL (4,[(3,0,2),(3,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (4,[(1,0,2),(3,5,4),(3,6,1)]))) (RL (11,[(3,0,2)]))) (RN (RN (RL (5,[(0,1,3)])) (RL (11,[(0,1,2),(3,1,2)]))) (RL (4,[(0,1,4),(0,2,4),(1,0,2)])))) (RN (RN (RN (RL (8,[(3,1,2)])) (RL (25,[(2,1,3)]))) (RL (0,[(2,0,1)]))) (RN (RL (0,[(0,0,3)])) (RL (4,[(1,0,3),(0,5,1)]))))) (RN (RN (RN (RN (RL (8,[(0,2,3)])) (RL (4,[(1,0,1),(2,5,4)]))) (RL (0,[(3,1,2),(0,3,4)]))) (RN (RL (4,[(0,0,1),(3,5,4)])) (RL (4,[(3,2,4),(0,1,4)])))) (RN (RN (RN (RL (1,[(2,1,2)])) (RL (4,[(2,1,4),(2,2,4)]))) (RL (1,[(0,3,4),(2,1,3),(1,6,2)]))) (RN (RL (1,[(0,3,4),(2,1,2),(1,6,3)])) (RL (4,[(1,0,2),(0,5,1),(3,6,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(1,1,2),(0,5,4)])) (RL (4,[(3,0,2),(3,0,4),(1,6,2)]))) (RL (4,[(3,0,1),(3,3,4)]))) (RN (RL (11,[(1,1,2),(3,5,0)])) (RL (11,[(3,1,2),(3,5,0)])))) (RN (RN (RN (RL (0,[(3,1,3),(0,3,4)])) (RL (0,[(0,3,4),(3,5,0),(3,6,2)]))) (RL (8,[(2,1,2)]))) (RN (RL (10,[(3,1,3),(0,3,4)])) (RL (28,[(0,1,3)]))))) (RN (RN (RN (RN (RL (10,[(0,0,1)])) (RL (1,[(3,1,3),(0,3,4),(1,6,1)]))) (RL (1,[(0,1,3),(1,1,3)]))) (RN (RL (4,[(0,0,1),(1,2,3)])) (RL (4,[(1,2,3),(0,5,1)])))) (RN (RN (RN (RL (4,[(2,1,2),(1,5,0),(0,6,4)])) (RL (4,[(2,0,4),(3,5,2)]))) (RL (4,[(3,0,4)]))) (RN (RL (1,[(0,3,4),(1,2,3),(0,5,2)])) (RL (2,[(0,3,4),(3,5,1)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (4,[(2,1,4)]))) (RL (4,[(1,2,4)]))) (RN (RN (RL (4,[(2,1,2),(0,5,4),(1,6,0)])) (RL (4,[(3,0,4),(3,5,2)]))) (RL (1,[(0,2,3),(1,5,1)])))) (RN (RN (RN (RL (1,[(2,1,2),(0,5,3)])) (RL (11,[(0,0,4),(1,5,1)]))) (RL (0,[(0,2,3),(0,5,0)]))) (RN (RL (10,[(3,2,3)])) (RL (4,[(2,2,3),(3,5,1)]))))) (RN (RN (RN (RN (RL (4,[(2,1,2)])) (RL (0,[(3,1,3),(3,0,1),(0,3,4)]))) (RL (3,[(0,2,4)]))) (RN (RL (10,[(0,1,4)])) (RL (3,[(3,1,2)])))) (RN (RN (RN (RL (4,[(0,0,2),(0,5,1)])) (RL (0,[(3,1,3),(0,3,4),(3,6,0),(1,7,1)]))) (RL (25,[(1,1,3)]))) (RN (RL (4,[(3,1,4)])) (RL (6,[(0,1,3),(0,4,2)])))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(1,0,1),(3,5,3)]))) (RL (4,[(3,0,1),(0,2,4),(0,1,4)]))) (RN (RL (4,[(2,1,2),(0,1,4),(3,6,2)])) (RL (0,[(0,2,3),(0,3,4),(1,0,1)])))) (RN (RN (RN (RL (1,[(0,3,4)])) (RL (25,[(3,2,3)]))) (RL (1,[(1,1,3),(0,5,4)]))) (RN (RL (11,[(0,0,1),(2,2,3)])) (RL (7,[(2,1,2)]))))) (RN (RN (RN (RN (RL (1,[(0,3,4),(1,1,2),(3,6,3)])) (RL (5,[(0,0,1),(0,5,4)]))) (RL (11,[(1,2,4)]))) (RN (RL (4,[(0,2,4)])) (RL (1,[(0,3,4),(3,5,1),(1,6,2)])))) (RN (RN (RN (RL (12,[(0,2,3)])) (RL (0,[(3,1,3),(0,3,4),(1,6,1)]))) (RL (4,[(0,1,4)]))) (RN (RL (0,[(0,3,4),(3,5,0)])) (RL (0,[(3,0,3),(1,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[(2,1,3),(1,5,0)])) (RL (10,[(2,1,3)]))) (RL (4,[(3,0,1),(0,1,4)]))) (RN (RN (RL (0,[(3,0,2),(0,2,3)])) (RL (4,[(3,0,4),(1,5,2),(0,1,6)]))) (RL (0,[(0,2,3),(1,0,1)])))) (RN (RN (RN (RL (7,[(0,0,2)])) (RL (4,[(0,2,4),(2,0,1),(3,6,4)]))) (RL (4,[(3,0,2),(0,1,4),(1,6,2)]))) (RN (RL (3,[(0,0,1),(0,3,4)])) (RL (1,[(1,0,2),(1,5,1)]))))) (RN (RN (RN (RN (RL (4,[(2,0,2)])) (RL (4,[(3,2,4),(3,5,1),(1,6,0)]))) (RL (8,[(3,1,2),(3,4,0)]))) (RN (RL (7,[(0,0,1)])) (RL (3,[(0,3,4),(1,5,2)])))) (RN (RN (RN (RL (3,[(0,0,2)])) (RL (4,[(3,0,4),(2,2,4)]))) (RL (4,[(0,1,4),(3,5,2)]))) (RN (RL (0,[(0,3,4),(0,5,0)])) (RL (4,[(0,0,2),(3,5,4)])))))) (RN (RN (RN (RN (RN (RL (7,[(1,1,2)])) (RL (4,[(3,0,4),(3,0,2)]))) (RL (8,[(3,0,2)]))) (RN (RL (5,[(1,2,4)])) (RL (11,[(3,1,2),(1,5,0)])))) (RN (RN (RN (RL (21,[])) (RL (4,[(3,0,4),(1,0,4),(1,6,2)]))) (RL (0,[(0,3,4),(0,2,3),(1,6,0),(2,7,1)]))) (RN (RL (10,[(3,1,3),(3,5,2)])) (RL (4,[(3,3,4)]))))) (RN (RN (RN (RN (RL (2,[(3,1,3)])) (RL (25,[]))) (RL (4,[(0,1,4),(0,5,2)]))) (RN (RL (4,[(3,0,1),(1,2,3)])) (RL (3,[(0,3,4),(2,5,1)])))) (RN (RN (RN (RL (1,[(0,3,4),(3,1,3),(1,6,2)])) (RL (0,[(0,3,4),(3,5,1),(3,6,0)]))) (RL (32,[(2,1,3)]))) (RN (RL (1,[(3,2,3),(3,5,1)])) (RL (8,[(0,1,3),(3,4,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (4,[(0,0,4),(1,0,2)]))) (RL (0,[(3,1,2),(0,2,3)]))) (RN (RN (RL (0,[(0,3,4),(3,0,2),(0,6,3)])) (RL (0,[(3,1,3),(3,5,2)]))) (RL (11,[(1,1,2),(0,5,0)])))) (RN (RN (RN (RL (4,[(0,1,2),(1,5,0),(3,6,4)])) (RL (4,[(1,0,1),(3,5,4)]))) (RL (1,[(1,1,3)]))) (RN (RL (3,[(0,0,1)])) (RL (0,[(1,0,1),(0,5,2)]))))) (RN (RN (RN (RN (RL (1,[(0,3,4),(1,1,2)])) (RL (0,[(0,0,3),(1,5,1)]))) (RL (8,[(0,2,3),(3,1,2),(1,5,0)]))) (RN (RL (0,[(0,3,4),(0,1,2),(3,6,0)])) (RL (7,[(2,0,3)])))) (RN (RN (RN (RL (11,[(0,0,2),(3,5,1)])) (RL (7,[(2,2,3),(3,4,1)]))) (RL (7,[(1,0,1)]))) (RN (RL (1,[(0,3,4),(2,5,2)])) (RL (24,[(2,0,2)])))))) (RN (RN (RN (RN (RN (RL (3,[(1,1,2)])) (RL (4,[(3,0,2),(3,5,4)]))) (RL (2,[(3,1,2)]))) (RN (RL (5,[(0,1,3),(0,0,1)])) (RL (0,[(0,2,3),(1,0,1),(0,6,3)])))) (RN (RN (RN (RL (4,[(0,1,2),(1,5,4)])) (RL (4,[(2,1,4),(0,2,4)]))) (RL (4,[(0,0,2)]))) (RN (RL (2,[(1,0,3),(0,3,4)])) (RL (4,[(2,0,3),(1,5,2)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(3,1,3),(3,5,0),(0,3,4)]))) (RL (11,[(2,2,4),(1,5,1)]))) (RN (RL (4,[(2,2,4)])) (RL (25,[(1,2,3)])))) (RN (RN (RN (RL (1,[(0,3,4),(2,1,2)])) (RL (11,[(3,1,4)]))) (RL (0,[(0,2,3),(1,5,1),(2,0,6)]))) (RN (RL (11,[(0,0,1),(2,0,1)])) (RL (34,[]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (1,[(1,1,2),(3,5,3),(3,6,4)]))) (RL (4,[(3,0,1),(0,1,4),(1,6,0)]))) (RN (RL (23,[])) (RL (0,[(0,2,3),(1,0,1),(0,6,4)])))) (RN (RN (RN (RL (8,[(3,1,2),(0,2,3)])) (RL (4,[(2,2,4),(2,0,1),(3,6,4)]))) (RL (4,[(1,0,2),(0,1,4),(1,6,2)]))) (RN (RL (10,[(3,1,3),(1,5,2)])) (RL (4,[(1,0,3),(1,0,2)]))))) (RN (RN (RN (RN (RL (1,[(3,2,3),(0,3,4),(1,1,2)])) (RL (4,[(3,2,4),(1,5,3)]))) (RL (4,[(3,0,4),(0,5,1)]))) (RN (RL (10,[(0,1,3)])) (RL (3,[(0,3,4),(3,5,2),(3,6,0)])))) (RN (RN (RN (RL (22,[])) (RL (0,[(0,3,4),(0,5,1)]))) (RL (4,[(0,1,4),(1,1,2),(1,0,2)]))) (RN (RL (10,[(0,3,4),(3,5,1)])) (RL (5,[(2,1,3),(0,0,1)])))))) (RN (RN (RN (RN (RN (RL (3,[(1,1,2),(0,5,3)])) (RL (0,[(3,0,1),(3,5,3)]))) (RL (3,[(2,0,1),(0,3,4)]))) (RN (RL (4,[(3,0,1)])) (RL (4,[(0,1,4),(3,0,2),(3,6,1)])))) (RN (RN (RN (RL (1,[(3,2,3),(0,3,4)])) (RL (28,[(0,2,3),(2,0,3),(1,5,2)]))) (RL (8,[(0,1,2),(1,1,2)]))) (RN (RL (4,[(3,2,4),(2,2,4),(1,6,0)])) (RL (6,[(0,2,3),(0,4,0)]))))) (RN (RN (RN (RN (RL (1,[(0,1,3)])) (RL (1,[(3,1,3),(0,3,4),(3,6,1)]))) (RL (11,[(0,0,2),(1,0,2),(3,5,6)]))) (RN (RL (10,[(2,1,2)])) (RL (0,[(3,0,1)])))) (RN (RN (RN (RL (4,[(1,0,2),(3,5,1)])) (RL (0,[(3,1,3),(0,3,4),(3,6,1)]))) (RL (29,[(0,0,3)]))) (RN (RL (4,[(0,1,4),(1,5,0)])) (RL (4,[(3,0,4),(1,0,2),(2,6,4)])))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (4,[(3,0,4),(0,5,2)]))) (RL (25,[(3,1,2),(3,4,3)]))) (RN (RN (RL (1,[(3,1,3),(1,5,2)])) (RL (4,[(3,0,4),(0,1,2),(3,6,0)]))) (RL (4,[(0,1,4),(1,0,2)])))) (RN (RN (RN (RL (4,[(0,1,2),(1,5,0),(0,6,4)])) (RL (7,[(0,0,3)]))) (RL (1,[(1,1,3),(0,3,4),(2,6,1)]))) (RN (RL (4,[(0,0,1),(2,2,3)])) (RL (4,[(1,2,3),(2,5,0)]))))) (RN (RN (RN (RN (RL (7,[(1,1,2),(0,4,3)])) (RL (11,[(2,1,2)]))) (RL (30,[(0,2,3)]))) (RN (RL (4,[(0,0,1),(1,5,2)])) (RL (11,[(3,1,2)])))) (RN (RN (RN (RL (4,[(3,0,4),(0,1,2),(1,5,6)])) (RL (0,[(0,3,4),(3,5,0),(1,6,1),(3,7,3)]))) (RL (14,[(0,0,2)]))) (RN (RL (4,[(1,1,4)])) (RL (28,[(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (5,[(3,2,3)])) (RL (8,[(3,1,2),(3,4,3)]))) (RL (0,[(0,2,3),(0,0,3)]))) (RN (RL (23,[(0,3,4)])) (RL (4,[(1,0,2)])))) (RN (RN (RN (RL (10,[(0,3,4)])) (RL (4,[(3,0,4),(2,5,1)]))) (RL (0,[(0,2,3),(1,5,0),(0,6,4)]))) (RN (RL (4,[(0,0,1),(3,2,4),(1,6,3)])) (RL (4,[(2,0,2),(1,0,3)]))))) (RN (RN (RN (RN (RL (17,[])) (RL (2,[(1,0,3),(0,1,3),(0,6,4)]))) (RL (11,[(0,2,4)]))) (RN (RL (25,[(1,1,2),(3,4,3)])) (RL (0,[(0,2,3),(0,3,4),(3,6,0),(1,7,1)])))) (RN (RN (RN (RL (0,[(0,2,3)])) (RL (7,[(1,1,3)]))) (RL (1,[(2,1,3),(0,3,4)]))) (RN (RL (22,[(2,0,3)])) (RL (4,[(3,2,4),(1,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[(2,1,3)])) (RL (4,[(3,0,4),(3,5,2),(1,0,2)]))) (RL (11,[(1,0,2),(0,5,4)]))) (RN (RN (RL (2,[(0,2,3)])) (RL (0,[(3,1,3),(1,5,0)]))) (RL (0,[(0,2,3),(1,0,1),(3,5,6)])))) (RN (RN (RN (RL (1,[(3,1,3)])) (RL (25,[(0,1,3)]))) (RL (1,[(2,1,2),(1,1,3)]))) (RN (RL (1,[(3,0,3),(0,3,4)])) (RL (4,[(1,0,3)]))))) (RN (RN (RN (RN (RL (6,[(0,2,3)])) (RL (0,[(0,0,3),(1,5,1),(0,4,6)]))) (RL (4,[(3,0,1),(3,2,4),(3,6,3)]))) (RN (RL (0,[(0,1,2),(3,5,3)])) (RL (0,[(0,2,3),(0,3,4),(0,6,0)])))) (RN (RN (RN (RL (1,[(3,2,3)])) (RL (11,[(2,2,4),(0,1,4)]))) (RL (1,[(0,3,4),(0,5,1)]))) (RN (RL (7,[(0,2,3)])) (RL (7,[(0,1,2)])))))) (RN (RN (RN (RN (RN (RL (11,[(1,1,2)])) (RL (4,[(3,0,4),(2,5,2)]))) (RL (3,[(2,0,1)]))) (RN (RL (4,[(2,1,2),(1,0,3)])) (RL (0,[(2,0,1),(0,2,3),(1,5,6)])))) (RN (RN (RN (RL (1,[(0,3,4),(1,1,3),(2,6,2)])) (RL (29,[(1,1,3)]))) (RL (11,[(1,0,2),(2,5,1)]))) (RN (RL (4,[(0,0,1),(3,2,4),(3,6,3)])) (RL (4,[(2,0,3),(1,0,2)]))))) (RN (RN (RN (RN (RL (3,[(0,0,2),(1,5,1)])) (RL (4,[(0,0,1),(1,5,4)]))) (RL (3,[(0,0,4)]))) (RN (RL (10,[(1,1,2)])) (RL (4,[(0,1,4),(3,0,4),(1,6,1)])))) (RN (RN (RN (RL (5,[(0,0,1),(0,1,4)])) (RL (4,[(3,0,4),(2,0,4),(1,6,2)]))) (RL (25,[(3,1,2),(1,4,3)]))) (RN (RL (7,[(2,0,1)])) (RL (0,[(1,0,1),(0,5,4),(3,6,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (4,[(2,1,3),(1,5,2)])) (RL (0,[(0,1,3),(1,0,1)]))) (RL (10,[(0,0,3)]))) (RN (RN (RL (0,[(3,0,2),(0,5,3)])) (RL (0,[(0,1,3),(1,5,0),(0,4,6)]))) (RL (4,[(0,1,4),(3,5,0)])))) (RN (RN (RN (RL (1,[(1,1,2),(3,5,3)])) (RL (4,[(3,0,4),(1,0,4)]))) (RL (4,[(0,2,4),(0,5,1)]))) (RN (RL (28,[(0,1,2)])) (RL (1,[(3,0,1),(1,5,2)]))))) (RN (RN (RN (RN (RL (4,[(0,1,2),(1,5,0)])) (RL (4,[(0,2,4),(3,5,1)]))) (RL (11,[(2,0,1),(2,2,3)]))) (RN (RL (11,[(0,0,1),(3,5,2)])) (RL (0,[(0,2,3),(0,3,4),(3,6,2)])))) (RN (RN (RN (RL (4,[(0,1,2),(3,5,0)])) (RL (0,[(0,3,4),(3,5,0),(3,6,1)]))) (RL (4,[(0,1,4),(3,5,2),(2,5,2)]))) (RN (RL (29,[])) (RL (28,[(3,2,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(1,1,2)])) (RL (7,[(3,1,2)]))) (RL (8,[(1,0,1)]))) (RN (RL (0,[(3,0,2),(0,2,3),(0,3,4)])) (RL (3,[(1,1,2),(0,5,4)])))) (RN (RN (RN (RL (4,[(1,0,2),(3,5,4)])) (RL (10,[(2,0,3),(0,3,4)]))) (RL (4,[(3,0,2)]))) (RN (RL (13,[(0,0,1)])) (RL (8,[(2,0,1)]))))) (RN (RN (RN (RN (RL (19,[])) (RL (1,[(3,1,3),(3,5,0)]))) (RL (11,[(2,2,4)]))) (RN (RL (5,[(0,0,1),(2,5,4)])) (RL (3,[(0,3,4),(1,5,1)])))) (RN (RN (RN (RL (15,[])) (RL (7,[(3,1,3)]))) (RL (31,[(2,1,2)]))) (RN (RL (11,[(0,0,1),(1,0,1)])) (RL (25,[(1,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,0,1),(3,5,3),(3,6,4)]))) (RL (2,[(3,1,2),(0,2,3)]))) (RN (RN (RL (0,[(0,2,3),(3,5,0)])) (RL (0,[(3,1,3),(3,5,0)]))) (RL (11,[(1,1,2),(0,5,4)])))) (RN (RN (RN (RL (1,[(3,1,3),(0,3,4)])) (RL (0,[(0,3,4),(3,5,0),(0,5,2)]))) (RL (2,[(0,3,4),(0,5,2)]))) (RN (RL (4,[(0,0,1),(0,2,4)])) (RL (1,[(1,0,2),(1,1,2)]))))) (RN (RN (RN (RN (RL (16,[])) (RL (25,[(3,1,3)]))) (RL (4,[(3,0,1),(3,5,4)]))) (RN (RL (10,[(0,3,4),(0,5,1)])) (RL (11,[(2,2,4),(3,5,0)])))) (RN (RN (RN (RL (4,[(2,1,2),(1,5,0)])) (RL (0,[(3,1,3),(0,3,4),(3,6,0)]))) (RL (7,[(3,0,2)]))) (RN (RL (4,[(0,0,1),(1,2,4)])) (RL (5,[(2,1,3)])))))) (RN (RN (RN (RN (RN (RL (2,[(0,1,4)])) (RL (0,[(2,0,1),(3,1,3)]))) (RL (28,[(2,1,2)]))) (RN (RL (4,[(3,0,4),(2,1,2)])) (RL (3,[(3,1,2),(3,5,0)])))) (RN (RN (RN (RL (11,[(2,0,1),(0,5,2)])) (RL (4,[(2,2,4),(3,5,1)]))) (RL (4,[(0,1,4),(0,2,4),(1,5,2)]))) (RN (RL (7,[(1,2,3)])) (RL (0,[(0,3,4),(1,1,3)]))))) (RN (RN (RN (RN (RL (1,[(1,1,2),(0,5,3)])) (RL (1,[(3,1,3),(0,3,4),(3,6,1),(1,7,2)]))) (RL (0,[(0,2,3),(1,5,0)]))) (RN (RL (1,[(1,0,1)])) (RL (1,[(1,1,2),(1,5,0)])))) (RN (RN (RN (RL (4,[(1,0,2),(0,5,1)])) (RL (7,[(2,1,3)]))) (RL (4,[(3,0,4),(2,0,4)]))) (RN (RL (11,[(2,0,1),(1,0,1)])) (RL (0,[(3,1,3),(0,3,4),(1,0,1),(3,6,7)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (4,[(3,2,4),(1,5,0)]))) (RL (8,[(1,1,2),(0,2,3)]))) (RN (RN (RL (5,[(0,0,1)])) (RL (0,[(0,1,3)]))) (RL (4,[(0,1,4),(1,0,2),(0,5,6)])))) (RN (RN (RN (RL (8,[(0,1,2)])) (RL (4,[(0,0,4),(0,1,4),(1,6,0)]))) (RL (3,[(0,0,4),(0,3,4)]))) (RN (RL (28,[])) (RL (4,[(2,2,3)]))))) (RN (RN (RN (RN (RL (4,[(0,1,2)])) (RL (0,[(3,1,3),(3,0,1)]))) (RL (3,[(3,2,4)]))) (RN (RL (0,[(0,1,2),(3,5,0)])) (RL (0,[(2,0,1),(0,2,3)])))) (RN (RN (RN (RL (1,[(1,2,3),(1,5,1)])) (RL (4,[(1,0,4),(2,2,4),(1,6,0)]))) (RL (1,[(1,2,3),(3,5,1)]))) (RN (RL (4,[(3,0,4),(3,5,1)])) (RL (24,[(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (7,[(2,0,2)])) (RL (0,[(2,0,1),(3,5,2)]))) (RL (0,[(3,1,2),(0,2,3),(0,3,4)]))) (RN (RL (11,[(2,0,2),(3,0,2)])) (RL (3,[(0,3,4),(1,1,2),(3,5,6)])))) (RN (RN (RN (RL (2,[(3,1,3),(0,3,4)])) (RL (29,[(2,0,3)]))) (RL (7,[(1,0,2),(0,4,3)]))) (RN (RL (1,[(3,1,3),(1,5,0)])) (RL (4,[(2,0,2),(1,5,3)]))))) (RN (RN (RN (RN (RL (3,[(0,3,4)])) (RL (4,[(3,0,4),(3,2,4),(1,6,3)]))) (RL (4,[(3,0,1),(1,2,4)]))) (RN (RL (10,[(1,1,3),(0,3,4)])) (RL (3,[(0,3,4),(3,5,2)])))) (RN (RN (RN (RL (0,[(0,2,3),(0,3,4)])) (RL (4,[(1,0,4)]))) (RL (1,[(1,2,3),(2,5,1)]))) (RN (RL (7,[(3,2,3)])) (RL (0,[(3,0,3),(0,3,4),(1,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (4,[(3,0,4),(1,0,2),(0,6,4)]))) (RL (4,[(2,2,4),(3,0,1),(0,1,4)]))) (RN (RN (RL (4,[(2,1,2),(0,1,4)])) (RL (11,[(2,1,2),(3,5,0)]))) (RL (0,[(0,2,3),(0,0,3),(1,0,1)])))) (RN (RN (RN (RL (4,[(0,1,2),(3,5,4)])) (RL (1,[(0,3,4),(1,5,1)]))) (RL (11,[(1,0,2),(3,1,2)]))) (RN (RL (4,[(3,0,1),(0,2,4)])) (RL (1,[(1,0,2),(1,5,1),(0,6,4)]))))) (RN (RN (RN (RN (RL (2,[(0,3,4)])) (RL (4,[(1,0,4),(1,5,1)]))) (RL (3,[(3,2,4),(0,3,4)]))) (RN (RL (10,[(3,1,3)])) (RL (0,[(0,2,3),(0,3,4),(1,6,0)])))) (RN (RN (RN (RL (4,[(3,0,4),(0,1,2)])) (RL (0,[(0,3,4),(3,1,3),(3,6,2)]))) (RL (1,[(2,1,3),(1,5,2)]))) (RN (RL (0,[(0,3,4),(1,5,0)])) (RL (0,[(0,3,4),(0,0,1),(3,6,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,0,1),(0,5,4)])) (RL (11,[(3,1,2),(2,1,2)]))) (RL (2,[(3,0,3)]))) (RN (RL (24,[])) (RL (4,[(3,0,2),(0,1,4),(3,5,6)])))) (RN (RN (RN (RL (3,[(3,1,4),(0,3,4)])) (RL (0,[(3,1,3),(0,3,4),(1,6,0)]))) (RL (1,[(1,2,3)]))) (RN (RL (4,[(3,2,4),(0,0,1)])) (RL (3,[(0,3,4),(0,5,0)]))))) (RN (RN (RN (RN (RL (4,[(3,0,4),(0,1,2),(1,6,0)])) (RL (0,[(3,0,3),(0,3,4),(1,6,0)]))) (RL (4,[(0,1,4),(1,0,1)]))) (RN (RL (27,[])) (RL (0,[(0,2,3),(0,3,4),(2,6,1)])))) (RN (RN (RN (RL (1,[(2,1,2),(3,5,3)])) (RL (7,[(2,1,3),(3,4,2)]))) (RL (1,[(0,3,4),(1,2,3),(2,5,2)]))) (RN (RL (4,[(3,0,1),(0,5,4),(1,6,0)])) (RL (4,[(3,0,4),(1,0,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (5,[(2,1,4)]))) (RL (11,[(1,0,2)]))) (RN (RN (RL (11,[(2,0,2)])) (RL (0,[(2,0,1),(0,5,3)]))) (RL (11,[(1,1,2),(2,5,0)])))) (RN (RN (RN (RL (2,[(1,1,3)])) (RL (4,[(3,0,4),(0,1,4),(3,6,0)]))) (RL (4,[(0,1,4),(1,5,2)]))) (RN (RL (4,[(3,3,4),(0,0,1)])) (RL (0,[(2,0,2)]))))) (RN (RN (RN (RN (RL (0,[(0,3,4)])) (RL (4,[(0,2,4),(1,5,0)]))) (RL (8,[(3,1,2),(1,4,0)]))) (RN (RL (4,[(0,0,1)])) (RL (7,[(2,0,3),(1,4,1)])))) (RN (RN (RN (RL (3,[(3,1,4)])) (RL (4,[(2,2,4),(3,5,0)]))) (RL (0,[(0,2,3),(1,5,1)]))) (RN (RL (11,[(0,0,1),(3,5,4)])) (RL (11,[(0,1,2)])))))) (RN (RN (RN (RN (RN (RL (4,[(2,1,3),(1,0,2)])) (RL (4,[(3,0,4),(3,0,2),(3,6,4)]))) (RL (8,[(3,0,1)]))) (RN (RL (2,[(1,0,1)])) (RL (4,[(0,1,4),(1,0,2),(0,6,4)])))) (RN (RN (RN (RL (4,[(2,1,4),(0,5,2)])) (RL (4,[(1,2,4),(0,5,1)]))) (RL (4,[(0,1,4),(1,5,2),(2,6,0)]))) (RN (RL (17,[(3,2,3)])) (RL (4,[(2,0,3),(3,5,2)]))))) (RN (RN (RN (RN (RL (2,[(0,3,4),(1,1,3)])) (RL (4,[(3,2,4)]))) (RL (11,[(3,2,4)]))) (RN (RL (25,[(2,1,2),(0,4,3)])) (RL (0,[(0,2,3),(0,3,4),(1,6,1)])))) (RN (RN (RN (RL (15,[(0,1,2)])) (RL (7,[(2,1,3),(1,4,2)]))) (RL (1,[(1,2,3),(0,5,1)]))) (RN (RL (4,[(3,0,1),(0,5,4),(3,6,1)])) (RL (2,[(0,1,3),(0,5,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(3,0,2)])) (RL (2,[(3,1,3),(3,5,4)]))) (RL (10,[(0,3,4),(0,0,3)]))) (RN (RL (1,[(0,1,3),(0,3,4)])) (RL (3,[(1,1,2),(0,5,3),(0,6,4)])))) (RN (RN (RN (RL (20,[])) (RL (4,[(0,1,4),(0,0,4)]))) (RL (4,[(3,0,2),(1,1,2),(3,6,4)]))) (RN (RL (4,[(3,0,1),(3,2,4),(1,6,3)])) (RL (4,[(1,0,2),(3,5,3)]))))) (RN (RN (RN (RN (RL (3,[(0,3,4),(0,0,2),(1,6,1)])) (RL (11,[(2,2,3)]))) (RL (4,[(3,0,1),(3,1,4)]))) (RN (RL (0,[(0,3,4),(0,1,2),(3,6,3)])) (RL (1,[(0,3,4),(3,5,1)])))) (RN (RN (RN (RL (4,[(0,1,4),(2,1,2),(1,6,0)])) (RL (7,[(0,1,3)]))) (RL (1,[(2,1,3),(1,1,2)]))) (RN (RL (4,[(2,2,4),(1,5,0)])) (RL (0,[(0,0,3),(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (14,[])) (RL (4,[(2,0,2),(3,5,4)]))) (RL (8,[(3,0,2),(0,2,3)]))) (RN (RL (4,[(0,0,1),(1,5,3)])) (RL (3,[(0,3,4),(3,1,2),(3,6,0)])))) (RN (RN (RN (RL (11,[(0,0,2)])) (RL (11,[(0,1,4),(2,2,4),(1,6,1)]))) (RL (0,[(0,2,3),(0,0,3),(1,5,0)]))) (RN (RL (7,[(2,2,3),(1,4,1)])) (RL (33,[]))))) (RN (RN (RN (RN (RL (4,[(0,0,4),(1,5,2)])) (RL (4,[(0,0,4)]))) (RL (25,[(0,1,3),(1,1,3)]))) (RN (RL (1,[(3,0,1)])) (RL (4,[(1,2,3),(0,5,1),(1,6,0)])))) (RN (RN (RN (RL (8,[(0,1,3)])) (RL (4,[(3,0,4),(1,1,4)]))) (RL (4,[(2,0,4),(0,1,4)]))) (RN (RL (11,[(2,0,1)])) (RL (5,[(2,1,4),(0,0,1)])))))))))))
def stop_t : Tabs := (654,175,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (3,1)) (RL (13,44))) (RL (33,57))) (RN (RN (RL (30,62)) (RL (26,59))) (RL (13,61)))) (RN (RN (RN (RL (33,32)) (RL (3,57))) (RL (26,62))) (RN (RL (6,62)) (RL (5,44))))) (RN (RN (RN (RN (RL (58,62)) (RL (41,9))) (RL (5,57))) (RN (RN (RL (43,57)) (RL (39,2))) (RL (16,8)))) (RN (RN (RN (RL (60,61)) (RL (16,40))) (RL (35,32))) (RN (RL (17,61)) (RL (43,42)))))) (RN (RN (RN (RN (RN (RL (60,62)) (RL (23,62))) (RL (11,47))) (RN (RN (RL (16,32)) (RL (33,2))) (RL (58,46)))) (RN (RN (RN (RL (39,47)) (RL (7,63))) (RL (3,9))) (RN (RL (56,61)) (RL (24,8))))) (RN (RN (RN (RN (RL (18,2)) (RL (48,40))) (RL (60,57))) (RN (RN (RL (4,2)) (RL (49,61))) (RL (41,59)))) (RN (RN (RN (RL (15,47)) (RL (18,42))) (RL (3,10))) (RN (RL (3,47)) (RL (5,0))))))) (RN (RN (RN (RN (RN (RN (RL (4,0)) (RL (18,32))) (RL (53,61))) (RN (RN (RL (4,32)) (RL (30,57))) (RL (36,40)))) (RN (RN (RN (RL (41,57)) (RL (6,34))) (RL (38,62))) (RN (RL (29,61)) (RL (12,46))))) (RN (RN (RN (RN (RL (56,57)) (RL (43,40))) (RL (29,57))) (RN (RN (RL (56,40)) (RL (41,0))) (RL (37,32)))) (RN (RN (RN (RL (16,1)) (RL (18,0))) (RL (14,62))) (RN (RL (37,1)) (RL (3,0)))))) (RN (RN (RN (RN (RN (RL (45,47)) (RL (31,47))) (RL (3,34))) (RN (RN (RL (22,62)) (RL (36,46))) (RL (37,57)))) (RN (RN (RN (RL (25,57)) (RL (12,57))) (RL (27,57))) (RN (RL (21,61)) (RL (35,34))))) (RN (RN (RN (RN (RL (4,44)) (RL (50,62))) (RL (20,0))) (RN (RN (RL (5,61)) (RL (56,46))) (RL (48,57)))) (RN (RN (RN (RL (36,32)) (RL (24,44))) (RL (6,44))) (RN (RL (18,62)) (RL (11,2)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (3,2)) (RL (14,47))) (RL (45,40))) (RN (RN (RL (45,57)) (RL (28,57))) (RL (19,57)))) (RN (RN (RN (RL (60,44)) (RL (4,61))) (RL (36,0))) (RN (RL (7,47)) (RL (6,32))))) (RN (RN (RN (RN (RL (36,44)) (RL (41,32))) (RL (27,59))) (RN (RN (RL (41,40)) (RL (39,34))) (RL (25,61)))) (RN (RN (RN (RL (16,2)) (RL (16,62))) (RL (37,61))) (RN (RL (35,47)) (RL (60,46)))))) (RN (RN (RN (RN (RN (RL (33,1)) (RL (24,0))) (RL (54,62))) (RN (RN (RL (14,46)) (RL (33,9))) (RL (16,57)))) (RN (RN (RN (RL (17,1)) (RL (11,1))) (RL (14,44))) (RN (RL (17,0)) (RL (35,2))))) (RN (RN (RN (RN (RL (12,44)) (RL (49,32))) (RL (12,0))) (RN (RN (RL (3,59)) (RL (55,62))) (RL (41,61)))) (RN (RN (RN (RL (4,1)) (RL (23,47))) (RL (3,42))) (RN (RL (11,59)) (RL (6,0))))))) (RN (RN (RN (RN (RN (RN (RL (16,0)) (RL (20,2))) (RL (41,47))) (RN (RN (RL (33,0)) (RL (31,59))) (RL (41,44)))) (RN (RN (RN (RL (45,61)) (RL (7,61))) (RL (51,59))) (RN (RL (43,59)) (RL (13,57))))) (RN (RN (RN (RN (RL (43,47)) (RL (48,2))) (RL (56,62))) (RN (RN (RL (6,2)) (RL (49,1))) (RL (41,1)))) (RN (RN (RN (RL (5,1)) (RL (18,40))) (RL (24,57))) (RN (RL (58,59)) (RL (4,8)))))) (RN (RN (RN (RN (RN (RL (49,57)) (RL (35,59))) (RL (4,40))) (RN (RN (RL (56,44)) (RL (37,44))) (RL (56,0)))) (RN (RN (RN (RL (17,57)) (RL (15,61))) (RL (35,0))) (RN (RL (48,32)) (RL (38,32))))) (RN (RN (RN (RN (RL (45,44)) (RL (3,32))) (RL (21,57))) (RN (RL (6,46)) (RL (56,32)))) (RN (RN (RN (RL (38,46)) (RL (26,57))) (RL (11,10))) (RN (RL (19,59)) (RL (12,8))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0 : List StP := [([w45,w70,w77,w90,w108,w116],[2,1,6,12,47,4,7,17,90,37,66,146,27,26,73,40,46,357]),([w70,w77,w90,w108,w116,w129],[11,1,12,2,24,19,7,6,53,41,57,34,15,47,4,357]),([w61,w77,w90,w108,w129],[19,7,1,3,15,4,24,2,12,16,28,20,22,48,13]),([w4,w27,w70,w77,w108,w116],[9,6,5,1,47,61,49,2,28,3,11,125]),([0x5555ff5f00000000,w70,w77,w90,w108,w116],[2,1,6,12,83,4,7,47,17,37,66,27,26,73,40,46,357])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w27,w41,w70,w77,w108,w114],[3,6,2,1,4,15,12,57,17,37,30,45,19,27,95,26]),([w5,w70,w77,w90,w108,w116],[1,12,47,4,9,7,11,2,6,36,90,19,26,73,46]),([0x0000aa0a00000000,w70,w77,w90,w108,w116],[1,12,47,9,7,11,2,4,36,6,19,26,73,46,415]),([w4,w69,w77,w90,w108,w116],[6,5,12,49,1,9,11,2,94,27,7,103,15,104]),([0xaaaa00a0aaaaaaaa,w70,w77,w90,w108,w116],[1,12,47,22,49,4,7,36,2,6,88,66,26,73,40,46,357]),([w59,w70,w77,w90,w108,w116],[1,12,47,22,49,4,7,36,2,6,88,66,26,73,40,46,357])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w27,w70,w81,w90,w108,w114],[2,1,8,15,4,6,3,17,35,37,30,27,45,26,18,388]),([w70,w77,w101,w108,w114,w124],[100,1,5,3,15,9,80,77,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w70,w77,w90,w108,w122,w129],[11,1,12,2,15,19,7,24,6,53,41,34,59,158,4]),([w69,w77,w90,w108,w115,w129],[1,7,3,15,65,2,12,19,6,30]),([w27,w60,w70,w77,w108,w116],[6,1,61,47,2,3,17,68,58,35,11,28,49,30,45,229,357,399])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w10,w70,w77,w90,w108,w129],[2,19,1,24,15,4,12,11,109,3,6,53,68,95,26,79,421]),([w13,w70,w77,w90,w108,w129],[2,19,1,24,15,4,12,11,109,3,53,68,95,26,79,321]),([w56,w77,w90,w108,w114,w129],[11,1,3,2,15,24,7,12,19,41,34,4]),([w11,w61,w77,w90,w108,w129],[1,7,3,4,12,42,2,19,15,30,24,102,27]),([w70,w79,w90,w108,w114,w127],[25,2,1,3,15,98,7,19,20,68,4]),([w14,w70,w77,w90,w108,w128],[2,1,6,3,12,10,4,47,17,109,37,27,148,26]),([w56,w77,w90,w108,w114,0xffffaa0affff0000],[11,1,3,2,15,24,7,12,19,41,34,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w35,w69,w70,w77,w105,w114],[1,15,4,58,34,5,3,7,2,30,40,36,544])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w40,w70,w79,w90,w108,w114],[2,1,3,4,68,43,16,7,15,27,175]),([w27,w70,w72,w77,w108,w114],[2,3,6,1,61,4,17,63,35,68,58,37,30,27,45,15,154,26,398]),([w27,w58,w70,w77,w108,w116],[6,1,61,2,57,3,17,68,58,35,11,22,49,30,45,229,357,399]),([w6,w69,w77,w90,w108,w116],[2,6,5,12,49,4,1,9,11,94,27,7,8,104]),([w6,w27,w70,w77,w108,w116],[9,6,5,1,49,61,3,28,2]),([0x0f0f5a5a0f0ff0f0,w70,w77,w109,w114,w135],[2,3,1,19,69,79,14,59,30,45,124,78,107,93,127,85,150,132]),([w70,w77,w88,w108,w114,w133],[100,1,15,12,2,19,3,16,40,68,95,41,45,50,34,59,73,108,4]),([w70,w77,w90,w108,w116,0xffffaafafffff0f0],[11,1,12,2,49,7,19,6,53,41,73,34,50,108,4,357])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BL stop_G5x2)) (BL stop_G5x3)) (BN (BL stop_G5x4) (BN (BL stop_G5x5) (BL stop_G5x6))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LL stop_B stop_W stop_I4 stop_G5x2_ok)) (LL stop_B stop_W stop_I4 stop_G5x3_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x4_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x5_ok) (LL stop_B stop_W stop_I4 stop_G5x6_ok))))
noncomputable def stop_G6x0 : List StP := [([w6,w69,w77,w89,w101,w109,w114],[5,10,1,162,2,4,18,14,3,12,8,30,93,27,163,92,151,81,78,439]),([w6,w69,w77,w90,w101,w108,w114],[5,15,1,2,4,25,18,12,8,27,7,77,6,3,435,326,443]),([w6,w27,w70,w79,w90,w108,w114],[15,8,5,1,3,28,4,25,50,11,2,22,6,114,131,140,54,18,307,470,465]),([w1,w70,w77,w90,w108,w114,w129],[2,1,24,15,11,12,7,19,3,53,41,34,6,59,4,534,264,536,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w2,w70,w77,w90,w109,w114,w123],[2,1,3,10,4,29,14,6,23,86,37,17,30,93,27,130,45,85,26,78,34,105,50,230]),([w27,w58,w70,w79,w90,w108,w114],[15,8,1,3,2,4,16,144,165,6,114,131,140,11,22,27,45,26,18,229,389]),([w6,w35,w69,w77,w90,w108,w114],[5,15,1,8,2,4,6,18,12,11,94,27,25,7,321,220]),([w6,w16,w69,w77,w90,w108,w114],[6,5,2,4,1,12,8,9,11,94,27,3,15,7,63,104,220,321,452,425,451,0]),([w6,w24,w69,w77,w90,w108,w114],[6,5,2,4,11,1,3,43,15,30,113,27,12,8,7,25,63,18,220,321,425,451]),([w50,w70,w77,w101,w108,w114],[1,15,4,20,5,100,3,21,12,2,9,7,77,13,80,59,320,286,496,497,0]),([w56,w69,w77,w90,w108,w114],[5,15,4,20,2,7,3,12,6,1,8,48,13,36,9,290,321,606,0]),([w13,w27,w70,w77,w108,w114],[6,2,1,57,48,9,3,11,4,5,42,7,12,28,44,22,13,307,225]),([w14,w70,w77,w90,w108,w127],[2,6,1,3,12,24,4,7,10,25,52,17,20,64,13,756,687,757,557])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w21,w35,w69,w77,w108,w114],[5,18,15,66,7,13,1,3,9,8,53,48,30,16,169,290,321]),([w6,w69,w77,w84,w90,w108,w114],[6,5,25,1,2,4,18,3,8,30,94,27,7,12,15,72,220,321]),([w6,w69,w77,w90,w108,w112,w114],[6,5,1,11,2,4,12,43,9,15,113,27,7,72,3,8,326]),([w11,w70,w77,w90,w108,w127,w135],[2,1,3,12,4,7,17,19,8,10,111,27,65,24,37,6,356,755]),([0xaa0aaa0a00000000,w56,w77,w90,w108,w114],[5,15,4,20,7,3,12,6,1,8,48,13,36,9,290,321,606,0]),([w60,w70,w77,w90,w108,w116,w135],[1,12,83,6,90,4,17,2,7,11,22,66,27,26,103,40,112,47,37,399,416,417,219,0]),([w4,w70,w77,w90,w108,w116,w135],[5,1,9,90,6,12,4,11,2,22,83,54,103,112,47,37,417,484,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w16,w27,w58,w70,w77,w108,w114],[1,6,61,3,2,4,57,17,35,30,45,15,68,58,37,11,22,63,27,26,229,307,400,0]),([w41,w70,w77,w90,w108,w114,w135],[2,1,12,4,42,7,43,8,10,6,3,66,27,26,40,15,412,404,0]),([w6,w27,w55,w77,w90,w108,w114],[1,2,4,3,6,15,11,7,17,25,18,30,113,27,35,37,50,26,63,396,465,442]),([w6,w27,w70,w77,w108,w112,w114],[9,6,5,1,15,3,50,28,4,43,2,22,11,54,61]),([w43,w69,w70,w77,w89,w109,w114],[1,14,18,10,8,12,19,5,2,7,23,30,3,36]),([w43,w69,w70,w77,w90,w108,w114],[1,12,21,19,5,9,15,18,2,7,8,36,264,190]),([w13,w69,w70,w77,w90,w108,w114],[1,9,39,12,21,7,2,6,4,5,19,36,27,72,412,321,0]),([w11,w61,w69,w77,w90,w108,w114],[6,1,3,7,42,4,12,2,39,15,43,30,133,27,26,9,49,617,0]),([w14,w70,w77,w90,w108,w114,w116],[2,1,12,24,9,5,6,11,36,7,57,4,414,787,788,556]),([w12,w70,w77,w90,w108,w114,w116],[2,1,12,24,9,5,11,6,36,7,57,4,784,787,788])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w58,w70,w79,w90,w108,w114],[1,3,15,98,5,16,4,2,76,28,18,11,13,388,389,392,227,390,391,0]),([w6,w69,w77,w90,w98,w114,w135],[5,3,21,12,4,2,1,25,18,10,14,27,71,7,142,29,441,258]),([w6,w70,w79,w90,w108,w114],[5,76,15,98,1,3,4,18,2,22,25,54,470,465]),([w6,w27,w70,w75,w90,w108,w114],[15,5,1,8,6,3,28,4,50,25,2,22,11,35,37,54,18,307,229,383]),([0x5a5a5a5af0f0f0f0,w70,w77,w109,w114,w135],[2,3,1,5,21,4,69,19,100,9,10,14,59,28,53,13,8,106,494]),([w11,w70,w77,w90,w108,w129],[2,1,3,12,4,7,25,19,39,24,52,20,13,555,558,357,0]),([w55,w70,w79,w90,w108,w114],[20,68,1,4,5,15,2,3,7,76,39,42,465,392,736,307,388,0]),([w70,w77,w90,w108,w114,w128,w135],[17,1,3,12,19,7,11,6,10,2,21,41,34,90,15,4,264,758,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w27,w58,w70,w77,w108,w112,w114],[6,1,15,3,55,2,4,12,17,43,11,22,30,27,95,45,26,61,229,307,397,0]),([w6,w16,w27,w70,w77,w108,w114],[5,9,6,1,3,57,28,61,4,63,2,22,35,45,15,11,54,0]),([w6,w55,w77,w84,w90,w114,w135],[1,2,4,7,3,25,18,17,111,168,10,30,27,102,26,12,15,35,6,349]),([w6,w16,w55,w77,w90,w114,w135],[1,2,4,143,6,10,7,12,17,111,27,21,167,3,83,102,26,63,37,414,220,442]),([w10,w70,w77,w90,w108,w114],[2,1,6,4,16,9,24,5,48,7,12,22,11,13,255,265,227,522]),([w10,w69,w70,w77,w89,w109,w114],[1,14,10,8,3,4,12,5,23,2,81,30,45,19,92,87,62,27,528]),([w10,w69,w70,w77,w90,w108,w114],[1,9,39,12,21,7,2,4,6,5,19,16,172,27,8,412,344,352,0]),([w70,w77,w88,w90,w108,w114,w129],[11,1,15,7,19,55,25,2,20,3,41,12,24,6,4,548,0]),([w18,w69,w70,w77,w90,w114],[5,6,8,9,65,15,2,1,58,7,104,21,136,484,225,326,580,579])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w27,w58,w70,w75,w90,w108,w114],[8,15,1,3,6,2,4,17,35,37,11,22,30,27,45,95,26,18,229,307,385,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w14,w70,w77,w90,w108,w125],[2,6,1,3,47,4,7,25,20,9,10,17,31,149,13,24,222,225,223,224]),([w45,w70,w77,w90,0xfa00f000ff00ff00,w114,w135],[2,1,3,8,4,7,18,17,31,10,14,30,27,26,24,349]),([w27,w70,w81,w90,w109,w114,w135],[2,1,10,4,8,17,56,3,14,31,23,30,27,45,26,86,18,69,382,394,0]),([w5,w70,w77,w90,w91,w108,w114],[1,15,11,7,4,24,25,18,21,2,16,12,6,20,26,3,321]),([w70,w77,w101,w109,w114,w124,w135],[100,1,5,3,9,10,14,75,77,21,2,34,103,4,0]),([w69,w70,w77,w90,w108,w114,w124],[1,3,21,5,6,2,9,15,20,36,7,30,39,321,430,491,0]),([w59,w70,w77,w90,w100,w108,w114],[7,15,4,24,22,1,36,16,28,25,59,6,88,26,3,18,307,795,346,480,770])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w62,w70,w77,w90,w108,w114],[8,19,1,28,5,48,9,6,16,13,2,18,36,12,321,227,503,298,296]),([w5,w70,w77,w90,w93,w108,w114],[1,15,35,11,7,4,24,12,18,21,25,2,17,6,20,26,3]),([w14,w53,w70,w77,w90,w108,w114],[1,3,24,12,4,2,7,10,6,55,11,71,37,17,26,9,260,321,324,817]),([w14,w68,w70,w77,w90,w108,w114],[1,3,24,10,5,17,4,28,22,6,7,36,35,82,37,2,9,321,226]),([w5,w70,w77,w90,w107,w114,w135],[1,3,10,11,7,2,4,23,21,17,20,29,30,26,78,40,35,105,62,182,703,480]),([w59,w70,w77,w90,0xfa00f000fa00fa00,w114,w135],[7,3,10,4,14,8,23,1,28,22,2,17,89,26,18,480]),([w59,w70,w77,w90,w107,w114,w135],[7,3,10,4,14,8,23,1,28,22,2,17,89,26,40,480])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w19,w45,w70,w77,w90,w108,w114],[2,1,24,4,10,17,7,56,3,6,31,82,30,27,26,18,346,351,348,349,307]),([w11,w69,w70,w77,w90,w108,w129],[1,3,12,7,2,19,39,4,65,15,11,6,5,27,49,321]),([w14,w70,w77,w90,w105,w114],[5,9,2,6,17,1,7,4,31,24,27,64,13,480,255,575]),([w14,w70,w77,w86,w108,w132],[2,1,47,5,40,25,6,4,12,10,9,7,17,101,49,3,286,259,222,688,257]),([w12,w70,w77,w90,w108,w116],[2,1,9,47,5,6,16,4,12,7,22,49,11,13,225,259,608,784,785,0]),([w14,w70,w77,w90,w108,w116],[2,6,1,9,47,4,5,16,12,7,22,49,11,13,225,259,608,414,786,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w2,w70,w77,w90,w108,w114,w125],[2,1,3,10,24,5,11,9,6,36,35,30,4,231,217]),([w2,w14,w70,w77,w90,w108,w114],[2,1,3,24,10,17,31,7,4,6,20,30,27,26,9,267,268,269]),([w5,w59,w77,w90,w108,w114],[1,3,15,7,4,11,12,2,36,24,16,18,21,28,13,5,9,6,118,25,321,421]),([w5,w70,w77,w90,w108,w129],[1,3,12,15,21,7,11,2,4,19,18,13,24,52,20,6,25,321,421,428]),([w8,w70,w77,w93,w108,w114],[2,1,24,48,16,5,4,9,6,35,12,110,7,11,13,3,307,396]),([w14,w55,w70,w77,w90,w108,w127],[6,1,3,12,7,19,2,39,17,4,11,24,133,27,49,759]),([w0,w5,w70,w77,w90,w108,w114],[1,15,2,3,7,11,4,6,21,24,71,35,37,17,59,20,30,26,40,321,480,425,432,344,307]),([w0,w59,w70,w77,w90,w108,w114],[1,15,16,3,24,4,7,17,22,28,6,35,37,2,89,26,40,346,795,403,480])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w70,w77,w90,w108,w114,w117],[16,5,1,3,15,4,6,8,9,11,19,2,28,50,13,297,296,227,230,298]),([w70,w77,w90,w109,w122,w129,w135],[11,1,12,2,19,7,8,18,23,14,21,53,41,34,40,10,135,230,0]),([w70,w77,w90,w104,w116,w135],[5,9,1,4,6,17,83,8,2,13,16,11,61,65,47,484,783,679,782,658,684,784])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w69,w77,w90,w108,w114,w119],[7,16,15,27,52,3,1,9,60,2,21,5,8,4,290,286,288,291,225]),([w5,w70,w77,w87,w90,w108,w114],[1,21,5,11,4,15,18,25,7,12,36,6,59,19,2,3,24,260]),([w69,w70,w77,w90,w108,w114,w118],[1,3,15,5,19,2,9,21,39,7,16,59,321,254,307]),([w35,w69,w70,w77,w106,w114,w135],[1,10,4,5,34,3,58,14,2,7,30,40,81,17,23,71,510,0]),([w5,w14,w70,w77,w90,w108,w132],[1,47,7,9,4,2,21,18,11,6,17,71,40,77,73,3,46,687,259,431])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w70,w77,w90,w108,w114,w118],[1,2,5,11,3,15,6,19,24,9,52,50,255,298,227]),([w8,w69,w70,w77,w101,w108,w114],[1,39,2,7,21,4,19,12,5,9,3,34,16,6,321,294]),([w35,w69,w70,w77,w109,w114,w131],[1,4,14,10,12,34,5,3,2,7,30,78,40,36,6,166,93,544,0]),([w70,w77,w90,w108,w114,w126],[50,118,25,5,3,15,9,22,1,6,24,20,229,226,228,731,732])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w2,w70,w77,w90,w108,w114],[10,25,17,24,1,3,20,6,5,4,31,9,28,228,226,230,229]),([w54,w70,w77,w90,w108,w114],[2,6,1,3,24,4,50,16,20,5,12,7,39,11,13,9,260,227,261,262,263,264,265]),([w8,w69,w70,w77,w98,w114,w135],[1,10,3,12,4,19,5,21,7,14,34,17,29,71,2,294]),([w35,w69,w70,w77,w108,w114,w132],[1,21,5,2,34,15,18,12,7,9,3,36,6,59,49,4,510,542,321,0]),([w14,w59,w70,w77,w90,w108,w132],[7,47,1,17,18,9,4,49,22,6,36,40,15,2,89,16,73,3,46,352,687,259])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w45,w70,w77,w84,w90,w108,w114],[2,1,6,4,16,7,18,3,24,35,27,26,12,55,80,257,353,354]),([w45,w70,w77,w90,w108,w112,w114],[2,1,6,4,7,42,43,12,10,15,66,27,26,80,3,40,24,307]),([w3,w27,w70,w77,w90,w108,w114],[1,6,3,2,8,15,7,4,17,42,50,19,35,37,30,27,26,18,219,307,465]),([w50,w70,w77,w90,w108,w114,w129],[1,15,19,7,11,24,20,2,3,21,9,25,12,30,41,4,254]),([w35,w70,w77,w90,w108,w114,w129],[2,1,5,24,15,19,6,12,11,25,3,53,34,59,4,447,324,264,0]),([w1,w26,w70,w77,w109,w114,w135],[2,1,69,8,12,19,3,79,23,107,30,45,124,18,35,17,58,127,85,132,59,550,0]),([w70,w77,w84,w90,w108,w114,w129],[11,1,7,19,6,2,25,20,24,3,41,12,15,72,108,4,552,307,480]),([w70,w77,w90,w108,w112,w114,w129],[11,1,2,7,19,6,12,15,55,53,41,72,3,34,24,4,307,447,0]),([w16,w70,w77,w90,w108,w114,w129],[2,1,19,6,11,12,24,7,3,15,53,41,57,34,108,4,484,534,536,264,553,307,0]),([w24,w70,w77,w90,w108,w114,w129],[2,1,11,20,6,3,15,19,7,55,12,24,30,41,57,4,534,536,448,554,307]),([w14,w56,w77,w90,w108,w114],[2,1,3,24,10,5,6,12,4,16,7,22,9,11,13,64,225,259,321,606]),([0x00f0fffff0f0f0f0,w70,w77,w90,w108,w114],[5,9,24,2,48,4,1,16,7,35,6,27,13,435,225,227,259]),([w70,w77,0xf0f00f0ff0f0f0f0,w109,w114,w135],[17,5,1,3,10,4,35,110,96,69,9,67,28,21,11,13,23,824])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w5,w70,w77,w90,w98,w114,w135],[1,3,10,12,4,7,25,2,18,21,17,19,29,26,15,270]),([w69,w77,w90,w108,w114,w115],[1,6,27,2,7,3,12,121,15,11,48,5,9,255,220,291,599,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w21,w69,w77,w90,w108,w114,w129],[7,15,1,2,3,19,25,9,39,94,20,53,41,4,220,324]),([w6,w69,w77,w89,w90,w109,w129],[2,1,10,8,19,14,3,92,4,25,18,129,30,160,6,86,45,85,26,81]),([w6,w69,w77,w90,w108,w129],[2,20,5,3,12,15,21,1,11,4,18,7,60,25,13,8,447,448,429]),([w70,w77,w90,w101,w108,w114,w129],[25,2,1,15,7,19,12,55,6,41,3,80,34,24,4,320,307,448,447,0]),([w20,w70,w77,w90,w108,w114,w129],[1,15,8,20,25,2,7,19,3,9,11,12,6,41,4,534,536]),([w15,w69,w77,w90,w108,w114,w129],[7,3,1,2,15,19,12,11,30,41,34,39,4,220,0]),([w66,w70,w77,w90,0xfa00f800fa00f800,w114,w135],[5,3,10,4,12,52,14,21,29,2,18,6,635]),([w11,w70,w79,w90,w108,w114],[2,1,3,68,16,5,4,39,7,98,22,76,11,145,618,388,391,357,465,392,390])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w58,w70,w77,w90,w108,w116,w135],[1,12,83,6,8,4,17,2,7,11,22,66,27,26,40,112,49,37,399,416,417,219,0]),([w6,w70,w77,w90,w108,w116,w135],[5,1,9,4,83,6,12,8,2,11,49,37,484,486,0]),([w5,w70,w77,w90,w101,w108,w114],[1,15,12,25,2,7,4,18,21,16,6,19,26,3,80,24,320,307,270]),([w26,w70,w77,w90,w108,w114,w129],[2,1,15,24,11,20,7,19,3,12,6,30,41,59,18,534,536,307]),([w70,w71,w77,w90,w108,w114],[5,9,4,19,1,15,7,8,221,435]),([w33,w70,w77,w90,w108,w114,w127],[2,3,10,64,11,6,1,12,19,52,7,35,34,4,653,227]),([w27,w70,w77,w90,w108,w114,w127],[2,1,8,15,11,3,6,7,19,20,35,30,41,4,231,307,0]),([w7,w59,w70,w77,w90,w108,w114],[1,24,10,36,7,4,16,3,22,28,82,18,2,88,26,9,226])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_G6x19 : List StP := [([w69,w70,w77,w90,w108,w114,w122],[1,12,21,5,9,6,15,18,2,8,36,7,4,264,431,540,0]),([w70,w77,w88,w109,w114,w133,w135],[100,1,14,10,12,2,19,3,16,40,68,85,41,45,86,58,34,29,65,78,4,116,6,0]),([w69,w70,w71,w77,w90,w108,w114],[1,9,15,4,12,19,7,8,2,5,39,16,6,586]),([w13,w14,w70,w77,w90,w108,w114],[2,1,9,24,10,12,7,42,6,4,37,27,26,712,778])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x19_ok : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
noncomputable def stop_G6x20 : List StP := [([w5,w70,w77,w84,w90,w108,w114],[1,11,7,4,6,18,25,2,3,24,36,19,26,12,15,72,433,353,307,354]),([w5,w70,w77,w90,w108,w112,w114],[1,11,7,4,6,2,12,43,9,21,36,15,19,26,72,3,24,434]),([w5,w16,w70,w77,w90,w108,w114],[7,2,4,6,1,12,24,9,11,36,19,3,15,26,57,46,435,321,358,425,432,0]),([w5,w24,w70,w77,w90,w108,w114],[7,2,4,6,11,1,3,43,21,36,15,19,12,24,30,26,57,18,436,359,307,425,432]),([w5,w35,w70,w77,w90,w108,w114],[1,21,5,12,15,4,2,18,7,36,6,59,19,25,3,53,27,24,435,431]),([w14,w18,w70,w77,w90,w114],[5,24,9,6,2,10,46,16,1,7,58,64,104,484,225,579,307,685,686]),([w59,w70,w77,w84,w90,w108,w114],[1,22,18,7,36,6,16,28,24,2,3,88,26,12,15,72,353,773,774]),([w59,w70,w77,w90,w108,w112,w114],[1,22,6,36,7,43,12,42,15,2,50,88,66,26,72,3,40,24,307]),([w5,w14,w70,w77,w90,w108,w129],[1,3,12,24,7,2,21,11,4,19,71,37,46,421,321])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x20_ok : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
noncomputable def stop_G6x21 : List StP := [([w36,w45,w70,w77,w90,w108,w114],[2,1,24,10,4,16,7,18,31,35,3,6,27,26,226]),([w8,w70,w77,w98,w114,w135],[2,1,8,75,32,38,16,5,3,12,4,19,6,7,77,13,34,509,510,511]),([w68,w70,w77,w90,w108,w114],[5,15,9,1,24,4,20,6,3,36,50,118,42,13,254,307,227,401,690]),([w63,w70,w77,w90,w108,w114],[24,19,1,28,5,48,9,6,16,13,2,18,36,12,321,227,298,264,745]),([w5,w7,w70,w77,w90,w108,w114],[7,21,24,2,1,3,11,6,4,36,19,82,18,30,26,9,286,270,321]),([w5,w70,w77,w86,w90,w108,w114],[1,21,5,12,11,55,82,4,7,25,2,36,19,3,18,40,260,431]),([w53,w70,w77,w90,w108,w114],[1,3,15,4,12,20,5,6,50,11,2,24,7,13,9,307,227,262,263,264,265])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x21_ok : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
noncomputable def stop_G6x22 : List StP := [([w69,w70,w77,w90,w105,w114],[5,9,4,6,20,1,7,15,3,21,2,13,480,255,575,576,0]),([w64,w69,w77,w90,w108,w114],[7,18,16,15,13,1,3,9,48,19,290,321,220,591]),([w14,w65,w70,w77,w90,w108,w114],[7,3,10,24,6,4,1,16,28,22,5,35,37,2,9,321]),([w14,w22,w70,w77,w90,w108,w114],[7,3,10,24,5,12,4,6,22,1,37,2,9,321])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x22_ok : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
noncomputable def stop_G6x23 : List StP := [([w14,w70,w77,w90,w109,w123,w125],[2,14,1,3,10,9,20,97,4,6,86,17,30,93,92,27,85,152,26,47,105,62]),([w8,w70,w77,w101,w108,w114],[2,1,4,16,80,12,5,48,9,6,7,22,77,13,3,255,320,512,496]),([w35,w70,w77,w109,w114,w118,w135],[2,3,1,5,9,11,10,59,23,8,30,4]),([w44,w70,w77,w90,w108,w114],[5,10,9,1,24,2,4,6,3,42,20,50,56,13,254,227,230,670]),([w37,w59,w70,w77,w90,w108,w114],[1,24,15,4,7,36,16,18,22,2,28,26,321,226])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x23_ok : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
noncomputable def stop_G6x24 : List StP := [([w33,w40,w70,w77,w90,w108,w114],[2,3,4,42,12,6,1,43,8,64,7,35,48,27,26,40,215,227]),([w27,w40,w70,w77,w90,w108,w114],[2,1,4,6,3,42,7,43,8,55,35,15,30,27,26,18,219,307,0]),([w70,w72,w77,w90,w108,w114,w135],[2,4,1,12,8,6,7,17,11,66,138,27,3,26,58,40,24,37,414,264,227,215,415,348,0]),([w70,w77,w90,w108,w114,w129,w133],[11,1,15,2,7,24,12,19,53,41,34,3,18,6,549,307,0]),([w27,w61,w70,w77,w90,w108,w114],[1,8,15,4,6,3,16,7,28,22,35,37,2,139,26,18,465]),([w5,w14,w70,w77,w90,w108,w134],[1,3,12,7,4,24,2,11,17,43,220])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x24_ok : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
noncomputable def stop_G6x25 : List StP := [([w16,w45,w70,w77,w90,w108,w114],[6,2,1,4,7,12,24,17,3,55,37,66,102,27,26,57,40,46,355,348,270,356,346,351,307,358,0]),([w24,w45,w70,w77,w90,w108,w114],[6,2,1,4,42,43,7,3,10,12,24,35,15,30,27,26,57,18,257,359,346,351]),([w70,w77,w90,w98,w114,w129,w135],[25,2,1,3,10,14,7,19,12,51,21,41,34,65,4,448]),([w70,w77,w90,0xff00fa00ff00f000,w114,w129,w135],[11,1,3,2,10,12,14,19,7,23,21,41,34,65,4,448]),([w69,w70,w77,w90,w108,w116],[1,9,49,4,8,20,5,6,12,2,7,13,225,320,609,608,610,484,0]),([w69,w70,w77,w90,w108,w114,w116],[1,12,8,9,5,6,2,39,36,7,4,484,321,264,610,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x25_ok : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
noncomputable def stop_G6x26 : List StP := [([w10,w70,w77,w90,w109,w129,w135],[2,19,1,10,4,23,12,14,8,11,109,3,53,68,85,26,86,79,421,0]),([w27,w70,w77,w108,w114,w116],[2,61,63,11,9,6,1,5,3,28,229,225,749,0]),([w14,w55,w70,w77,w84,w90,w114],[7,24,2,6,4,1,17,46,27,26,63,255,762]),([w14,w16,w55,w70,w77,w90,w114],[7,6,4,2,12,63,39,1,10,24,17,37,55,3,102,46,27,26,766,270]),([w14,w57,w70,w77,w90,w108,w114],[7,3,10,12,55,4,6,1,2,17,37,42,27,26,9,530,257,0]),([w14,w56,w70,w77,w90,w108,w114],[7,3,10,24,5,12,4,6,22,1,37,2,9,321]),([w14,w59,w70,w77,w90,w108,w134],[7,3,1,12,17,43,24,4,39,22,28,6,36,153,2,89,46,403]),([w14,w70,w77,w94,w108],[3,5,12,43,10,46,2,7,16,1,52,220,286,808,807,809])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x26_ok : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
noncomputable def stop_G6x27 : List StP := [([w9,w14,w70,w77,w90,w108,w114],[2,1,3,24,10,16,7,31,4,19,27,26,9,332]),([w61,w69,w77,w90,w108,w114],[8,7,28,22,48,42,9,2,1,18,13,16,121,321,220,291,326,0]),([w70,w79,w90,w104,w108,w114],[5,76,16,1,3,11,15,4,50,2,13,98,19,156,470,390,737,738,656,739,391]),([w27,w70,w77,w108,w116],[2,61,44,9,6,19,1,5,49,11,229,225,749,0]),([w16,w59,w70,w77,w90,w108,w114],[1,4,6,36,7,12,24,22,3,15,2,88,66,171,26,57,40,46,435,770,321,346,795,307,796,0]),([w24,w59,w70,w77,w90,w108,w114],[1,4,6,36,7,42,43,28,3,15,22,12,24,2,50,88,26,57,18,359,773,346,795])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x27_ok : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G6x0) (BN (BL stop_G6x1) (BL stop_G6x2))) (BN (BN (BL stop_G6x3) (BL stop_G6x4)) (BN (BL stop_G6x5) (BL stop_G6x6)))) (BN (BL stop_G6x7) (BL stop_G6x8))) (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BL stop_G6x11))) (BN (BN (BN (BN (BL stop_G6x12) (BL stop_G6x13)) (BL stop_G6x14)) (BN (BN (BN (BL stop_G6x15) (BL stop_G6x16)) (BL stop_G6x17)) (BN (BL stop_G6x18) (BN (BL stop_G6x19) (BL stop_G6x20))))) (BN (BN (BN (BL stop_G6x21) (BL stop_G6x22)) (BL stop_G6x23)) (BN (BN (BL stop_G6x24) (BL stop_G6x25)) (BN (BL stop_G6x26) (BL stop_G6x27))))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x1_ok) (LL stop_B stop_W stop_I5 stop_G6x2_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x3_ok) (LL stop_B stop_W stop_I5 stop_G6x4_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x5_ok) (LL stop_B stop_W stop_I5 stop_G6x6_ok)))) (LN (LL stop_B stop_W stop_I5 stop_G6x7_ok) (LL stop_B stop_W stop_I5 stop_G6x8_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LL stop_B stop_W stop_I5 stop_G6x10_ok)) (LL stop_B stop_W stop_I5 stop_G6x11_ok))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LL stop_B stop_W stop_I5 stop_G6x13_ok)) (LL stop_B stop_W stop_I5 stop_G6x14_ok)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x15_ok) (LL stop_B stop_W stop_I5 stop_G6x16_ok)) (LL stop_B stop_W stop_I5 stop_G6x17_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x18_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x19_ok) (LL stop_B stop_W stop_I5 stop_G6x20_ok))))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x21_ok) (LL stop_B stop_W stop_I5 stop_G6x22_ok)) (LL stop_B stop_W stop_I5 stop_G6x23_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x24_ok) (LL stop_B stop_W stop_I5 stop_G6x25_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x26_ok) (LL stop_B stop_W stop_I5 stop_G6x27_ok))))))
noncomputable def stop_G7x0 : List StP := [([w69,w70,w77,w89,w101,w109,w114],[1,4,8,2,75,10,5,19,14,3,7,12,164,13,21,44,81,286,525,313,526,527,492,0]),([w69,w70,w77,w90,w101,w108,w114],[1,4,2,15,19,12,5,8,7,13,6,3,255,496,452,504,435,321,320,532,0]),([w43,w70,w77,w90,w109,w114,w135],[5,10,33,1,9,19,8,2,6,18,21,52,524,568,567,569,179,501,316]),([w43,w69,w70,w77,w90,w109,w114,w135],[1,12,21,19,5,9,10,18,14,2,7,8,17,6,71,91,275,190,0]),([w13,w70,w77,w90,w108,w114,w135],[2,8,32,13,1,9,42,7,6,12,22,5,11,15,331,225,356,258,777,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w58,w70,w79,w90,w109,w114,w135],[8,87,5,76,1,16,2,28,10,4,14,18,11,13,382,385,200,387,386,179,384,0]),([w6,w70,w79,w90,w109,w114,w135],[5,1,3,10,14,25,4,8,87,76,28,18,21,29,11,13,2,387,383,469,457,382,384,182,0]),([w6,w27,w70,w75,w90,w109,w114,w135],[10,5,1,3,14,8,4,25,56,2,22,11,31,23,54,18,69,474,182,229,383,0]),([w20,w69,w70,w77,w90,w108,w114],[8,19,7,28,48,9,13,1,2,5,20,6,12,16,59,321,253,184,291,503,307,254,320,271,537,195,310,0]),([w27,w70,w79,w90,w108,w114],[15,4,16,1,8,19,5,11,6,114,229,255,392,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w21,w69,w77,w90,w108,w114],[6,1,22,15,8,7,3,19,5,2,25,30,9,255,195,325,220,311,321,0]),([w6,w69,w77,w90,w108,w114],[5,9,11,8,1,3,4,2,15,7,12,25,18,27,220,425,451,321,286,225,0]),([w10,w70,w77,w90,w109,w114,w135],[2,1,9,8,23,32,38,16,5,4,12,7,22,11,13,182,519,521,276,520,179,0]),([w70,w77,w90,w101,w108,w114],[1,2,4,5,12,15,6,25,13,8,3,24,255,452,504,496,0]),([w10,w69,w70,w77,w90,w109,w114,w135],[1,9,8,10,7,12,33,2,4,5,19,16,27,440,531,352,0]),([w70,w77,w88,w90,w109,w114,w129,w135],[11,1,10,14,7,19,2,51,3,21,25,20,41,12,78,23,65,4,547,178,0]),([w15,w69,w77,w90,w108,w114],[6,1,22,3,2,12,7,15,19,13,11,5,30,9,39,255,598,220,597,321,0]),([w69,w70,w77,w84,w90,w108,w114],[1,4,6,2,19,5,8,7,13,3,84,12,15,72,255,320,537,600,601,480,0]),([w69,w70,w77,w90,w108,w112,w114],[1,4,6,2,9,12,5,20,15,7,21,13,72,3,8,39,225,530,603,602,326,545,499,320,604,447,0]),([w18,w70,w77,w90,w114,w135],[2,136,1,21,6,5,8,112,10,58,9,11,61,46,331,225,484,230,0]),([w14,w70,w77,w90,w108,w114,w134],[1,2,9,31,17,7,6,24,5,11,4,255,220,801,802]),([w11,w61,w70,w77,w90,w108,w114,w135],[1,3,42,7,4,12,70,28,43,2,6,139,26,9,65,37,406,771,356,0]),([w70,w77,w94,w108,w114,w135],[5,9,1,2,3,11,43,173,15,331,220,225,0]),([w14,w59,w70,w77,w90,w108,w114],[24,1,28,5,9,17,4,10,22,16,2,266,346,270,795,403,286,259,815,257,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w20,w70,w77,w90,w108,w114],[1,4,2,15,6,8,5,3,25,36,12,19,9,255,253,195,310,227,0]),([w27,w58,w70,w75,w90,w109,w114,w135],[10,1,8,14,3,2,4,17,56,51,31,23,11,22,30,27,45,85,26,86,18,69,229,182,385,0]),([w6,w69,w77,w89,w90,w109,w114],[5,8,25,10,18,14,3,7,2,21,161,27,38,44,13,81,243,445,450,190,449,0]),([w50,w69,w70,w77,w90,w108,w114],[7,21,20,28,13,8,9,6,1,2,5,12,36,321,319,320,488,250,311,291,500,447,0]),([w35,w69,w70,w77,w90,w108,w114],[1,18,21,5,19,15,12,8,2,6,7,3,59,221,545,503,190,447,321,0]),([w16,w69,w70,w77,w90,w108,w114],[1,4,9,6,2,12,5,20,8,7,13,3,15,84,63,225,607,320,612,532,452,184,220,611,291,484,0]),([w24,w69,w70,w77,w90,w108,w114],[13,1,20,15,21,2,6,7,5,12,8,3,63,39,221,286,500,184,291,0]),([w52,w70,w77,w90,w108,w114],[5,1,9,15,3,4,6,2,22,36,11,8,221,733,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w46,w70,w77,w90,w108,w114],[2,3,13,9,6,1,5,50,8,11,221,253,0]),([w21,w35,w69,w77,w109,w114,w135],[10,5,18,14,107,1,13,3,9,53,33,8,170,32,30,16,194,318,322,323,0]),([w6,w27,w70,w77,w90,w108,w114],[5,15,3,8,4,1,25,6,60,18,50,56,44,2,22,35,54,13,254,229,307,462,431,334,475,225,0]),([w69,w70,w77,w90,w98,w114,w135],[1,4,8,2,10,19,5,3,12,7,21,14,13,33,286,530,513,515,516,509,529,0]),([w20,w35,w70,w77,w109,w114,w135],[1,10,4,5,2,3,19,69,8,9,53,12,14,59,18,32,13,106,17,23,30,318,323,313,317,533,0]),([0xaa00a000aa00a000,w70,w77,w90,w106,w114,w135],[1,4,14,7,20,9,29,5,6,3,17,2,10,32,13,255,303,203,206,677]),([w27,w70,w77,w108,w112,w114],[2,6,1,4,9,11,5,15,3,61,55,225,307,748,397,747,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w70,w77,w90,w109,w114,w123,w125,w135],[17,1,5,3,9,10,11,20,21,6,30,2,90,15,4,29,216,244,0]),([w27,w58,w70,w79,w90,w109,w114,w135],[10,8,1,14,3,2,4,56,17,51,16,120,87,11,22,27,45,86,18,69,229,200,393,0]),([w6,w35,w69,w77,w90,w109,w114,w135],[5,21,1,2,4,14,18,10,12,11,27,71,25,7,142,92,318,445,187,444,0]),([w6,w33,w70,w77,w90,w108,w114],[31,10,56,64,60,18,12,2,22,7,54,465,463,461,227]),([w50,w70,w77,w101,w109,w114,w135],[4,1,2,12,10,21,5,7,20,3,9,77,14,13,29,75,38,8,495,286,313,493,0]),([w70,w77,w90,w109,w114,0xffffa8a8ffffa8a8,w135],[3,10,8,17,14,9,5,25,23,20,52,7,29,6,4,534,621,623,318,212,622]),([w70,w79,w90,w108,w114],[16,3,15,4,98,20,2,5,1,68,11,76,227,390,307,392,655,0]),([w27,w70,w75,w90,w108,w114],[48,2,13,1,19,8,5,11,35,229,255,742,734,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w27,w58,w70,w77,w90,w108,w114],[1,15,8,2,5,6,4,16,3,17,18,56,44,48,35,11,13,396,253,229,307,378,352,343,184,225,0]),([w58,w70,w77,w84,w90,w108,w114,w135],[1,3,17,4,7,18,16,6,8,2,11,22,27,26,12,10,99,35,24,255,219,409,410,349,395,0]),([w58,w70,w77,w90,w108,w112,w114,w135],[1,6,12,10,17,4,7,67,43,42,2,11,22,66,27,26,99,3,40,8,15,307,397,413,411,219,257,0]),([w16,w58,w70,w77,w90,w108,w114,w135],[1,6,2,4,12,8,7,17,3,10,11,22,66,138,27,26,58,40,24,37,414,219,356,400,258,346,408,343,418,286,0]),([w24,w58,w70,w77,w90,w108,w114,w135],[1,2,4,3,42,43,7,10,6,67,12,8,11,22,30,27,26,58,18,35,15,221,307,346,408,381,419,0]),([w6,w55,w77,w90,w108,w114,w135],[5,1,3,12,11,4,70,18,10,6,60,2,17,27,25,13,15,356,220,479,465,442,0]),([w6,w70,w77,w84,w90,w108,w114,w135],[5,1,3,11,4,18,8,6,28,25,2,22,54,12,10,99,35,24,480,356,481,468,0]),([w6,w70,w77,w90,w108,w112,w114,w135],[5,1,6,9,10,12,11,4,43,21,2,22,54,99,3,8,15,356,220,482,483,0]),([w6,w16,w70,w77,w90,w108,w114,w135],[5,1,6,9,8,12,11,4,2,22,3,10,54,58,24,37,484,356,485,425,476,334,0]),([w6,w24,w70,w77,w90,w108,w114,w135],[5,1,3,25,4,43,10,6,28,21,11,2,22,12,8,54,58,18,35,15,307,220,356,487,425,476,379,0]),([w70,w77,w90,w98,w114,w135],[17,1,4,6,5,3,10,8,2,25,29,51,207,514,441,515,513,0]),([w1,w70,w77,w90,w109,w114,w129,w135],[2,1,21,23,14,10,12,11,7,19,8,3,53,41,34,4,534,275,535,178,0]),([w27,w55,w70,w77,w90,w108,w114],[13,1,20,6,3,5,2,15,7,35,63,39,221,255,253,396,746,0]),([w16,w27,w70,w77,w108,w114],[2,61,13,3,1,9,6,19,28,5,63,11,35,45,15,229,225,750,0]),([w55,w70,w77,w84,w90,w114,w135],[1,4,2,8,5,31,7,19,84,6,13,3,17,12,15,255,761,509,349,654,0]),([w16,w55,w70,w77,w90,w114,w135],[7,20,13,5,6,10,143,2,12,17,70,8,84,21,1,3,63,509,225,764,414,763,765,654,0]),([w57,w70,w77,w90,w108,w114,w135],[1,12,21,19,6,5,3,13,17,67,20,7,9,42,2,15,356,763,509,307,215,227,262,402,257,465,775,0]),([w56,w77,w90,w108,w114,w135],[1,2,3,4,5,11,12,10,6,20,8,9,15,225,219,217,780,356,290,0]),([w56,w70,w77,w90,w108,w114,w135],[5,4,1,12,10,20,3,8,6,32,13,2,9,15,290,356,605,546,217,781,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w33,w58,w70,w77,w90,w108,w114],[48,44,64,2,13,16,12,18,7,11,373,376,378,377,331,217,225,0]),([w6,w69,w77,w90,w101,w109,w114,w135],[5,10,1,2,4,14,18,25,12,8,27,7,77,11,3,440,316,443,0]),([w6,w27,w70,w79,w90,w109,w114,w135],[10,5,1,3,14,8,4,25,56,2,22,11,120,87,54,18,69,471,472,473,0]),([w33,w55,w70,w77,w90,w108,w114],[19,31,10,2,12,4,20,9,39,7,42,465,652,377,651,654,389,376,0]),([w67,w70,w77,w90,w106,w114,w135],[5,14,4,1,10,20,9,7,29,6,21,17,3,2,13,303,286,203,206,207]),([w3,w11,w70,w77,w90,w108,w114,w135],[1,3,12,7,2,4,17,42,43,8,111,27,26,9,37,804,356,0]),([w5,w14,w70,w77,w90,w108,w114],[5,9,39,7,12,1,3,2,25,24,4,17,220,425,266,268,259,286,478,432,324,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w14,w70,w77,w90,w109,w125,w135],[2,1,3,8,4,7,25,20,33,32,9,23,31,17,13,117,14,216,232,234,235,233,236,0]),([w5,w70,w77,w90,w91,w109,w114,w135],[1,10,11,7,4,18,23,8,14,25,21,2,16,12,20,29,26,3,318,426,0]),([w69,w70,w77,w90,w109,w114,w124,w135],[1,3,10,5,20,21,14,2,9,33,7,17,90,243,318,178,0]),([w8,w14,w70,w77,w90,w108,w114],[5,9,2,24,7,16,10,1,11,221,220,593,713,683,266,0]),([w0,w14,w70,w77,w90,w108,w114],[17,1,24,4,2,3,10,5,7,22,11,31,82,28,9,255,202,593,268,226,692,270,184,556,266,0]),([w59,w70,w77,w90,w100,w109,w114,w135],[7,10,4,14,17,1,8,23,22,16,28,25,26,18,318,243,822,346,403,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w62,w70,w77,w90,w109,w114,w135],[8,19,1,28,29,5,9,13,32,16,2,14,33,17,12,23,318,313,587,179,176,588,305,565,299,0]),([w14,w70,w77,w90,w108,w132],[2,6,1,47,17,9,4,7,18,10,5,73,3,46,255,202,222,688,190,0]),([w14,w25,w70,w77,w90,w108],[3,5,12,18,24,2,49,1,4,16,7,37,27,26,9,220,642,259,722,687,663,224,683,225]),([0xaaaaa0a0aaaa0000,w70,w77,w90,w109,w114,w135],[7,21,20,23,28,13,9,1,38,8,17,96,6,5,16,318,531,337,564,566,179,176,728]),([w5,w70,w77,w90,w93,w109,w114,w135],[1,10,31,11,7,4,18,2,12,14,23,21,25,8,17,20,29,26,3,426,0]),([w14,w53,w70,w77,w90,w109,w114,w135],[1,3,8,12,2,7,4,21,23,11,51,20,14,17,26,9,62,272,318,324,817,0]),([w14,w68,w70,w77,w90,w109,w114,w135],[1,3,8,5,10,17,33,4,23,28,22,7,31,20,14,2,9,62,245,318,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w70,w77,w90,w109,w114,w117,w135],[5,10,9,1,4,16,8,14,3,19,2,11,29,21,13,252,300,194,176,179,292,0]),([w70,w77,w97,w99,w114,w135],[2,13,1,6,5,16,34,14,78,200,286,204,338,337]),([w70,w77,w90,w106,w114,w130,w135],[14,17,5,13,3,10,29,8,6,16,11,9,4,209,303,203,205,182,638,639]),([w28,w70,w77,w90,w108,w114],[5,39,16,4,7,3,2,1,19,12,34,220,219,665,667,666]),([w14,w70,w77,w90,w108,w134],[2,6,1,3,12,17,7,24,4,43,5,39,46,255,801,756,802,257,0]),([w14,w17,w70,w77,w90,w108],[43,1,2,3,4,12,17,7,52,13,37,46,10,27,24,255,220,814,813,800,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w2,w70,w77,w90,w109,w114,w125,w135],[2,1,3,21,5,11,9,10,29,17,31,20,14,30,90,4,97,247,183,212,216,0]),([w5,w59,w77,w90,w109,w114,w135],[1,3,10,7,4,11,14,12,2,18,17,8,23,16,21,13,25,5,38,9,119,130,318,422,421,423,0]),([w70,w77,w90,w108,w114,w120],[5,1,2,3,4,9,15,8,22,11,30,221,254,261,0]),([w8,w70,w77,w93,w109,w114,w135],[2,1,8,23,32,38,16,5,4,9,110,31,12,7,11,13,3,182,715,347,716,284,508,0]),([w0,w5,w70,w77,w90,w109,w114,w135],[1,10,2,3,7,11,4,14,21,23,31,56,17,20,29,30,26,78,40,105,243,318,425,424,344,182,234,0]),([w0,w59,w70,w77,w90,w109,w114,w135],[1,10,16,3,4,14,7,8,23,17,22,28,31,56,2,89,26,40,243,346,822,403,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w2,w14,w70,w77,w90,w109,w114,w135],[2,1,3,21,17,31,7,8,4,10,23,20,29,30,27,26,9,62,269,279,280,243,0]),([w5,w70,w77,w90,w109,w129,w135],[1,3,12,10,7,11,2,4,14,21,23,19,18,13,38,52,20,135,25,8,318,427,429,421,0]),([w14,w70,w77,w90,w108,w114,w132],[2,1,6,24,17,9,7,5,11,10,4,255,220,202,688,266,689,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w19,w45,w70,w77,w90,w109,w114,w135],[2,1,10,4,17,7,18,3,8,56,23,14,30,27,26,266,350,346,345,348,0]),([w14,w70,w77,w90,w106,w114,w135],[2,1,8,9,17,7,3,4,32,31,33,13,27,23,255,303,203,206,0]),([w14,w70,w77,w86,w109,w132,w135],[2,1,8,5,40,25,4,9,91,32,23,17,7,31,67,34,101,159,22,13,3,286,697,234,698,232,696,0]),([w14,w70,w77,w90,w109,w114,w131],[5,8,2,32,6,1,23,16,4,7,3,137,9,27,33,13,117,243,286,581,266,699,0]),([w70,w77,w90,0xff00f000ff000000,w114,w135],[1,2,4,3,5,10,11,33,6,9,22,13,21,8,255,480,729,209]),([w14,w70,w77,w90,w93,w108,w114],[2,1,24,4,5,31,12,11,35,6,10,22,3,255,266,642,260,816,0]),([w14,w70,w77,w90,w107,w114,w135],[2,1,4,3,8,17,32,5,7,31,22,33,11,23,13,9,14,28,255,702,701,209,704,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([0xaaaaa0a000000000,w70,w77,w90,w109,w114,w135],[7,21,20,28,6,13,9,33,1,8,17,96,5,16,12,29,318,563,562,237,566,179,176,538,564,565]),([w69,w70,w77,w90,w106,w114,w135],[1,4,9,10,7,20,3,21,5,14,2,13,38,255,303,574,206,205,0]),([w64,w69,w77,w90,w109,w114,w135],[8,19,7,1,3,9,14,2,13,16,32,33,96,318,187,588,313,590,289,589,0]),([w8,w69,w70,w77,w90,w108,w114],[5,39,9,7,4,19,15,1,20,8,221,220,321,0]),([w70,w77,w90,w92,w108,w114],[5,3,1,12,4,20,17,24,11,6,220,642,307,720,259,719]),([w70,w77,w90,w93,w108,w114],[1,2,4,15,5,24,11,35,22,6,3,255,435,642,816,712,0]),([w14,w65,w70,w77,w90,w109,w114,w135],[1,3,8,5,10,16,33,4,23,28,22,7,31,19,14,2,9,62,242,318,0]),([w14,w22,w70,w77,w90,w109,w114,w135],[1,3,8,5,10,12,25,4,51,22,7,23,19,14,2,33,9,62,426,318,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w29,w70,w77,w90,w106,w114,w135],[28,38,10,2,60,23,9,6,17,1,5,123,20,208,209]),([w70,w77,w90,0xff00f500ff00f500,w114,w135],[2,13,1,23,11,5,8,6,128,20,303,200,286]),([w70,w77,w90,w97,w114,w135],[2,13,1,23,5,16,8,6,20,200,286,338,204,337]),([w36,w45,w70,w77,w90,w109,w114,w135],[2,1,8,4,16,7,18,10,3,23,6,27,26,266,347,0]),([w27,w70,w77,w108,w114,w132],[17,1,9,6,5,15,20,8,3,18,11,61,4,255,202,254,675,676]),([w70,w77,w90,w105,w114,w135],[1,2,4,3,9,5,22,11,10,8,15,255,331,480,0]),([w70,w77,w90,w107,w114,w135],[17,1,4,6,5,3,10,22,8,11,14,29,9,23,207,573,209,705,701]),([w14,w70,w77,w86,w90,w108,w114],[5,25,55,2,1,31,12,4,6,64,10,82,22,13,3,266,255,665,259,270,268,257,190,0]),([w70,w77,w90,0xff00f000f000f000,w114,w135],[5,1,2,4,3,8,16,14,9,6,20,29,303,573,209,821,182])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w69,w70,w77,w90,w109,w114,w131],[5,10,9,33,6,4,21,20,1,7,3,137,2,14,96,13,243,286,581,582,583,0]),([w67,w70,w77,w90,w108,w114,w135],[1,4,3,21,20,7,6,13,8,2,44,15,255,220,356,215,227,465,0]),([w68,w70,w77,w90,w109,w114,w135],[5,10,9,1,4,14,20,3,21,17,29,119,13,252,700,182,566,176,179,0]),([w64,w70,w77,w90,w108,w114,w135],[5,18,10,1,13,3,9,32,2,6,16,15,290,356,220,190,217,708,0]),([w63,w70,w77,w90,w109,w114,w135],[8,19,23,1,28,5,9,13,32,38,16,2,18,17,318,744,275,242,179,176,305,588,0]),([w5,w7,w70,w77,w90,w109,w114,w135],[1,10,3,2,7,8,11,4,9,21,17,19,6,31,18,14,30,26,24,37,62,281,318,286,178,0]),([w5,w70,w77,w86,w90,w109,w114,w135],[1,10,5,31,11,4,23,12,67,51,7,21,25,2,17,19,6,3,18,40,62,272,431,0]),([w53,w70,w77,w90,w109,w114,w135],[1,3,10,4,14,12,20,5,11,2,21,29,7,13,8,9,182,826,827,176,179,274,275,276,277,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w69,w70,w77,w89,w109,w114,w132],[5,10,23,1,8,2,18,7,74,20,3,81,14,6,21,44,82,4,243,286,572,571,202,0]),([w69,w70,w77,w90,w108,w114,w132],[1,6,2,8,18,9,7,20,21,5,4,255,220,202,578,321,0]),([w44,w70,w77,w90,w109,w114,w135],[5,10,9,1,4,23,2,8,17,3,20,29,56,21,14,13,252,668,176,179,318,669,566,0]),([w14,w70,w77,w90,w109,w114,w120],[2,1,3,8,32,23,5,14,4,16,9,33,29,11,7,28,22,13,117,593,234,711,266]),([w37,w59,w70,w77,w90,w109,w114,w135],[1,8,4,23,10,14,7,17,16,18,22,2,28,26,318,245,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w70,w77,w90,w109,w114,w123,w135],[5,10,9,1,4,14,20,8,17,3,25,6,2,21,38,13,29,243,241,176,179,216,240,0]),([w8,w70,w77,w101,w109,w114,w135],[2,1,8,75,16,5,4,9,19,12,32,38,77,13,7,3,313,182,506,507,505,493,508,189,0]),([w70,w77,w90,w108,w114,w121],[5,1,2,3,15,24,11,9,28,37,19,4,221,254,307,0]),([w7,w70,w77,w93,w109,w114,w135],[2,1,8,32,4,16,31,12,5,35,23,110,3,9,7,11,13,14,28,147,286,234,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([w9,w14,w70,w77,w90,w109,w114,w135],[2,1,3,8,16,7,10,31,4,23,19,6,27,26,9,62,332,252,0]),([w70,w77,w90,w108,w114,w129],[5,9,1,3,11,2,15,24,6,19,25,20,4,220,534,536,307,558,0]),([0xaaaa2020aaaa2020,w70,w77,w90,w109,w114,w135],[3,10,8,20,14,4,1,2,5,9,23,6,16,28,346,318,629,337,631,632]),([w70,w77,0xf000f0f00000f0f0,w108,w114,w135],[5,9,1,3,17,4,20,10,2,6,16,220,219,811,812,810,217])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_G7x20 : List StP := [([w40,w70,w77,w90,w108,w114,w135],[2,1,5,3,4,12,16,18,8,6,84,67,13,405,406,215,227,219,307,407,0]),([w3,w70,w77,w90,w108,w114,w135],[1,12,22,8,5,32,3,17,18,6,25,7,2,13,9,42,21,19,15,356,477,478,227,215,307,219,430,465,0]),([w69,w70,w77,w89,w90,w109,w114,w129],[1,10,8,5,14,3,2,23,19,33,92,87,75,81,20,4,243,286,313,0]),([w69,w70,w77,w90,w108,w114,w129],[5,9,15,1,3,2,19,7,12,8,20,4,220,534,536,321,320,286,430,559,0]),([0xaaaaaa00aaaa0000,w70,w77,w90,w108,w114,w135],[1,4,3,12,2,7,19,17,13,10,6,32,15,255,220,356,215,227,402,465]),([w61,w70,w77,w90,w108,w114,w135],[1,28,22,8,5,32,6,9,42,18,13,2,15,356,406,403,227,215,307,219,404,465,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
noncomputable def stop_G7x21 : List StP := [([w70,w77,w90,w109,w114,w129,w133,w135],[11,1,8,23,2,7,12,14,10,19,53,41,34,3,18,531,182,430,324,0]),([w5,w69,w70,w77,w90,w108,w114],[7,12,21,22,8,1,3,18,13,19,11,321,220,425,352,291,286,320,432,0]),([w11,w55,w70,w77,w90,w108,w114,w135],[1,3,12,4,7,2,17,70,10,19,42,8,174,27,26,9,83,39,37,6,258,356,767,257,768,0]),([w70,w77,w90,w108,w116,w135],[1,2,4,5,9,11,12,83,6,13,47,225,219,610,416,217,0]),([w70,w77,w90,w108,w114,w116,w135],[1,2,5,9,12,11,70,6,8,10,24,225,219,416,217,610,356,414,556,0]),([w70,w77,w90,w108,0xff0f00000f0f0000,w135],[5,9,1,3,17,4,20,10,2,6,16,220,219,790,791,789,217])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
noncomputable def stop_G7x22 : List StP := [([w2,w70,w77,w90,w109,w114,w135],[10,25,17,1,8,3,33,5,4,20,31,29,9,14,228,245,246,229,0]),([w54,w70,w77,w90,w109,w114,w135],[2,1,3,8,4,23,20,12,16,5,32,29,7,13,9,11,278,272,273,176,179,261,274,0]),([w70,w77,w99,w108,w114,w135],[2,13,5,1,9,3,16,34,15,331,214,257,337]),([w35,w69,w70,w77,w109,w114,w132,w135],[1,21,5,34,2,14,10,18,12,9,7,3,17,103,4,91,543,318,510,0]),([0x00ff0fff00000000,w70,w77,w90,w114,w135],[17,56,1,24,5,10,3,22,2,21,8,11,13,9,6,15,50,207,573,682,681,209]),([w14,w59,w70,w77,w90,w109,w132,w135],[7,10,1,17,9,4,8,91,18,22,97,20,40,14,2,89,16,3,116,134,62,232,352,695,234,0]),([w8,w27,w70,w77,w108,w114],[2,1,57,13,48,9,6,3,19,28,5,11,35,45,20,221,254,673])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
noncomputable def stop_G7x23 : List StP := [([w70,w77,w90,w108,w114,w125,w135],[5,1,2,9,3,25,8,10,6,15,221,220,0]),([w70,w77,w90,w108,w114,w119,w135],[1,60,10,16,22,5,3,7,9,6,8,15,295,255,220,0]),([w70,w77,w90,w109,w114,w118,w135],[16,5,1,3,10,14,9,19,8,23,11,2,52,21,29,182,306,292,305,176,179,0]),([w8,w69,w70,w77,w101,w109,w114,w135],[1,8,4,7,19,12,2,33,10,9,5,3,34,14,16,29,71,313,318,0]),([w70,w77,w90,w109,w114,w126,w135],[21,119,25,14,5,3,9,10,22,1,23,8,229,245,730,228,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x23_ok : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
noncomputable def stop_G7x24 : List StP := [([w69,w77,w90,w109,w114,w119,w135],[1,60,8,27,2,16,10,7,3,52,14,9,33,21,5,96,286,194,287,288,289,0]),([w38,w70,w77,w108,w114,w135],[5,1,18,9,3,13,10,16,2,6,15,294,341,217,257,219,342,340]),([w5,w70,w77,w87,w90,w109,w114,w135],[1,10,5,11,4,18,23,21,14,25,7,12,17,19,6,2,3,8,318,272,0]),([w69,w70,w77,w90,w109,w114,w118,w135],[1,3,10,5,8,19,14,2,9,33,7,16,252,318,182,0]),([w0,w70,w77,w90,w108,w114],[17,1,4,15,5,6,3,22,24,11,35,37,9,255,202,254,691,692,227,0]),([w5,w14,w70,w77,w90,w109,w132,w135],[1,10,7,9,4,2,11,18,97,21,8,17,40,116,134,62,187,695,234,431,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x24_ok : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
noncomputable def stop_G7x25 : List StP := [([w21,w69,w77,w90,w109,w114,w129,w135],[7,10,1,2,3,19,14,9,25,21,33,93,20,53,41,65,4,324,187,0]),([w70,w77,w90,w101,w109,w114,w129,w135],[25,2,1,8,14,7,19,12,10,51,41,3,34,75,23,4,313,182,430,437,523,0]),([w5,w69,w70,w77,w89,w90,w109,w114],[1,10,14,3,8,7,4,2,23,21,5,18,6,19,92,75,62,129,30,27,81,286,313,352,281])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x25_ok : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
noncomputable def stop_G7x26 : List StP := [([w6,w69,w77,w90,w109,w129,w135],[2,20,5,3,12,10,1,4,14,21,11,18,7,60,25,13,38,8,187,446,429,0]),([w20,w70,w77,w90,w109,w114,w129,w135],[1,10,8,14,20,25,2,7,19,3,9,51,11,12,23,41,4,534,535,243,0]),([w70,w77,w90,w108,w114,w127,w135],[5,9,1,3,17,25,8,19,6,32,2,52,20,4,220,614,754,215,227,219,307,356,0]),([w55,w70,w77,w90,w108,w114,w127,w135],[1,3,12,19,7,17,2,70,11,41,34,15,220,356,614,0]),([w70,w77,w90,w108,w114,w115,w135],[3,5,9,1,10,42,11,6,7,655,770,255,771,0]),([w7,w14,w70,w77,w90,w108,w114],[2,1,24,10,16,7,3,11,5,6,4,22,9,31,35,28,221,201,270,266,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x26_ok : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
noncomputable def stop_G7x27 : List StP := [([w45,w70,w77,w90,w108,w114],[3,10,5,1,64,9,56,2,16,6,18,270,257,346,351,307,266,348,0]),([w50,w70,w77,w90,w109,w114,w129,w135],[1,10,19,7,11,3,2,9,21,14,23,20,25,12,51,30,41,65,4,252,0]),([w35,w70,w77,w90,w109,w114,w129,w135],[2,1,5,21,23,14,19,10,12,11,8,25,3,53,34,4,437,178,286,324,0]),([w11,w69,w70,w77,w90,w108,w114],[5,9,39,7,12,2,1,3,4,6,8,27,13,220,255,619,405,499,320,618,616,0]),([0xaa00aaaa0000aaaa,w77,w90,w108,w114,w135],[5,3,4,1,2,20,15,655,220,255]),([w0,w70,w77,w86,w109,w114,w135],[2,1,5,25,10,67,3,4,31,12,33,82,9,34,28,21,13,19,6,69,286,234,828,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x27_ok : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
noncomputable def stop_G7x28 : List StP := [([w14,w51,w70,w77,w90,w108,w114],[5,9,2,31,7,24,17,55,11,1,16,221,220,266,0]),([w14,w21,w70,w77,w90,w108,w114],[1,6,22,10,25,64,16,7,3,5,31,2,255,220,195,266,268,0]),([w69,w70,w77,w90,w109,w114,w122,w135],[1,9,10,5,12,18,21,14,2,7,8,17,4,91,524,275,539,431,313,0]),([w69,w70,w71,w77,w90,w109,w114,w135],[1,9,10,4,19,7,12,2,14,8,5,70,33,29,586,313,0]),([w69,w70,w77,w90,w108,w114,w134],[1,9,43,52,3,6,2,7,39,12,8,5,4,255,220,613,615,499]),([w66,w70,w77,w90,0xfafaf8f8fafaf8f8,w109,w114,w135],[5,10,4,14,52,12,17,6,21,29,16,25,3,8,18,634,318,339,336,179,636,0]),([w14,w55,w70,w77,w90,w108,w114],[5,9,31,39,7,4,2,1,6,12,17,10,27,13,220,255,746,651,268,267,259,769,0]),([w14,w15,w70,w77,w90,w108,w114],[1,9,11,121,31,7,22,6,39,28,13,10,2,255,220,772,267,268]),([w70,w77,w84,w90,w104,w114,w135],[2,1,11,4,8,3,5,6,10,21,44,84,13,58,15,35,24,480,255,658]),([w14,w70,w77,w84,w90,w108,w114],[2,1,6,4,17,5,24,7,22,11,13,3,64,12,55,80,255,259,600,349,0]),([w14,w70,w77,w90,w108,w112,w114],[2,1,6,4,55,10,5,16,9,7,12,22,11,13,39,80,3,24,286,225,602,266,779,556,270,267,0]),([w16,w70,w77,w90,w104,w114,w135],[5,16,10,9,1,4,2,11,21,3,67,6,8,84,13,61,65,24,484,679,793,751,792,658,0]),([w14,w16,w70,w77,w90,w108,w114],[2,1,9,6,4,12,5,16,24,7,22,11,13,3,55,64,57,225,259,414,794,611,270,184,268,266,257,797,0]),([w14,w24,w70,w77,w90,w108,w114],[2,1,55,10,17,5,11,6,7,4,22,3,12,24,57,221,286,184,268,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x28_ok : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
noncomputable def stop_G7x29 : List StP := [([w5,w35,w70,w77,w90,w109,w114,w135],[1,10,5,12,2,4,18,21,23,14,7,17,19,6,25,27,8,318,440,0]),([w5,w14,w70,w77,w90,w109,w129,w135],[1,3,12,10,7,2,11,21,8,24,187,421,318,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x29_ok : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := rfl
noncomputable def stop_G7x30 : List StP := [([w5,w70,w77,w90,w101,w109,w114,w135],[1,10,12,25,2,7,4,18,14,21,16,19,29,26,3,8,75,23,524,313,182,344,0]),([w70,w71,w77,w90,w109,w114,w135],[5,70,9,33,8,2,1,4,16,20,7,14,13,440,584,313,585,179,586,0]),([w33,w70,w77,w90,w104,w108,w114],[9,2,48,13,11,3,7,16,64,19,157,463,657,656,658,659,464,660,225]),([w11,w33,w70,w77,w90,w108,w114],[42,31,8,56,12,2,39,22,9,16,11,46,618,661,225,376,662,465,377,464]),([w7,w59,w70,w77,w90,w109,w114,w135],[1,8,17,7,10,4,33,3,23,16,22,28,31,18,14,2,89,26,9,62,245,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x30_ok : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := rfl
noncomputable def stop_G7x31 : List StP := [([w5,w70,w77,w90,w108,w114],[5,9,15,1,6,4,3,11,7,12,24,2,18,36,19,25,220,425,432,321,307,403,0]),([w26,w70,w77,w90,w109,w114,w129,w135],[2,1,10,14,11,8,23,7,20,19,3,12,30,41,18,534,535,551,182,0]),([w27,w70,w77,w90,w104,w108,w114],[17,15,56,5,6,1,11,3,2,35,50,44,13,61,55,255,254,219,656,751,475,752,0]),([w11,w27,w70,w77,w90,w108,w114],[2,1,3,6,5,4,16,55,22,7,8,11,15,35,39,221,255,253,396,0]),([w59,w70,w77,w90,w108,w114],[5,9,1,28,24,4,48,6,22,36,16,18,2,220,346,795,321,307,770,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x31_ok : K true stop_T stop_t 6 stop_D6 stop_G7x31 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BN (BL stop_G7x8) (BL stop_G7x9))) (BN (BL stop_G7x10) (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BL stop_G7x13)))) (BN (BN (BN (BN (BL stop_G7x14) (BN (BL stop_G7x15) (BL stop_G7x16))) (BN (BL stop_G7x17) (BL stop_G7x18))) (BN (BN (BL stop_G7x19) (BL stop_G7x20)) (BL stop_G7x21))) (BN (BN (BL stop_G7x22) (BN (BL stop_G7x23) (BL stop_G7x24))) (BN (BN (BN (BL stop_G7x25) (BL stop_G7x26)) (BL stop_G7x27)) (BN (BN (BL stop_G7x28) (BL stop_G7x29)) (BN (BL stop_G7x30) (BL stop_G7x31)))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)))) (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x11_ok) (LL stop_B stop_W stop_I6 stop_G7x12_ok)) (LL stop_B stop_W stop_I6 stop_G7x13_ok)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x14_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x15_ok) (LL stop_B stop_W stop_I6 stop_G7x16_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x17_ok) (LL stop_B stop_W stop_I6 stop_G7x18_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x19_ok) (LL stop_B stop_W stop_I6 stop_G7x20_ok)) (LL stop_B stop_W stop_I6 stop_G7x21_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x22_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x23_ok) (LL stop_B stop_W stop_I6 stop_G7x24_ok))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x25_ok) (LL stop_B stop_W stop_I6 stop_G7x26_ok)) (LL stop_B stop_W stop_I6 stop_G7x27_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x28_ok) (LL stop_B stop_W stop_I6 stop_G7x29_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x30_ok) (LL stop_B stop_W stop_I6 stop_G7x31_ok)))))))
noncomputable def stop_G8x0 : List StP := [([w46,w70,w77,w90,w109,w114,w135],[2,21,13,3,9,1,5,14,11,29,51,8,229,249,251,189,0]),([w70,w77,w90,0xf5f5f5f500000000,w109,w114,w135],[4,2,1,5,3,31,6,10,25,13,74,21,8,14,286,194,308,312,195]),([w6,w27,w70,w77,w90,w109,w114,w135],[5,10,3,14,4,1,8,25,60,56,44,18,2,21,22,29,23,54,13,252,431,468,229,182,420,457,454,467,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w6,w33,w70,w77,w90,w109,w114,w135],[44,13,38,60,1,10,18,2,22,7,14,25,54,115,8,74,458,461,460,457,459,200,0]),([0x0000fcfc0000fcfc,w70,w77,w90,w109,w114,w135],[17,10,38,9,44,4,16,5,7,8,23,11,45,6,293,184,625]),([0x0f0f0c0c0f0f0c0c,w70,w77,w90,w109,w114,w135],[10,20,14,16,13,7,2,5,3,11,1,8,23,6,183,184,644,645,182]),([w70,0xcfcfcccccfcfcccc,w90,w109,w114,w135],[3,26,5,1,2,20,6,16,10,14,8,187,184,643]),([w70,w79,w90,w109,w114,w135],[2,4,1,3,20,16,10,8,87,5,28,11,14,76,735,734,179,384,182,387,0]),([w27,w70,w75,w90,w109,w114,w135],[2,32,13,3,5,1,20,14,8,11,51,31,23,69,229,740,182,741,734,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w33,w58,w70,w77,w90,w109,w114,w135],[44,32,8,2,13,74,16,18,128,7,14,11,1,38,115,373,370,374,372,375,331,183,0]),([w27,w58,w70,w77,w90,w109,w114,w135],[8,5,2,51,32,1,16,4,3,17,56,44,18,23,11,13,38,347,352,249,395,229,182,360,374,368,184,0]),([w69,w70,w77,w89,w90,w109,w114],[7,10,20,13,5,14,3,6,23,21,75,2,8,33,313,596,238,184,449,243,0]),([w69,w70,w77,w90,w108,w114],[3,4,5,15,12,20,1,6,8,7,2,9,258,184,291,220,546,0]),([w70,w77,w96,w109,w114,w135],[3,13,76,1,2,34,6,16,10,14,84,187,184,646]),([w70,w77,w90,w96,w109,w114,w135],[10,84,5,2,23,1,13,20,16,6,14,187,184,646]),([w5,w14,w70,w77,w90,w109,w114,w135],[5,9,10,33,1,8,7,12,3,21,2,25,23,4,17,187,478,425,266,280,234,286,424,324,431,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w20,w70,w77,w90,w109,w114,w135],[8,19,1,2,13,5,3,25,14,32,9,17,12,23,29,51,182,311,248,249,309,195,179,176,189,0]),([w50,w69,w70,w77,w90,w109,w114,w135],[7,21,20,28,13,9,14,1,2,8,33,5,12,23,318,271,313,490,498,311,250,243,249,238,0]),([w35,w69,w70,w77,w90,w109,w114,w135],[5,10,18,14,1,8,2,12,19,13,7,33,3,313,444,538,240,317,541,524,503,318,0]),([w67,w70,w77,w90,w109,w114,w132,w135],[1,8,14,7,18,10,6,17,20,23,5,9,4,286,187,200,301,0]),([w52,w70,w77,w90,w109,w114,w135],[21,5,1,4,20,14,3,17,9,2,11,8,51,229,249,304,189,0]),([w27,w70,w77,w90,w108,w114],[2,1,15,4,8,5,6,3,11,19,28,20,255,229,184,253,230,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w21,w69,w77,w90,w109,w114,w135],[1,22,8,2,16,3,14,32,7,19,13,9,25,5,33,71,107,286,315,187,195,314,311,318,0]),([w6,w69,w77,w90,w109,w114,w135],[5,8,9,11,33,1,3,10,7,12,25,2,27,4,18,187,442,431,425,438,318,286,0]),([w70,w77,w90,w101,w109,w114,w135],[1,2,4,5,8,25,14,12,10,29,3,75,51,182,503,439,502,504,493,189,0]),([w33,w70,w77,w90,w108,w114],[17,31,10,19,64,4,16,9,11,7,227,371,377,331,217,655,0]),([w70,w77,w90,w106,w114,w132,w135],[17,1,6,8,5,11,9,10,18,20,14,23,34,4,207,286,200,303,577,205,0]),([w14,w59,w70,w77,w90,w109,w114,w135],[1,8,28,5,9,33,4,32,17,23,14,2,16,62,266,281,403,346,822,286,234,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w70,w77,w90,w95,w109,w114,w135],[16,10,14,20,4,28,5,7,60,1,8,23,6,183,180,184,181,182]),([w21,w29,w77,w90,w109,w114,w135],[22,8,6,38,20,16,5,10,3,2,60,9,123,28,23,125,25,195,192,194,193,191,177]),([w51,w70,w77,w90,w108,w114,w135],[1,5,10,20,6,4,3,9,7,21,2,16,11,8,15,221,258,257,190,0]),([w21,w70,w77,w90,w108,w114,w135],[1,22,8,6,5,3,10,4,9,2,16,25,15,255,331,258,257,190,0]),([w58,w70,w77,w90,w103,w109,w114,w135],[8,23,17,38,9,10,4,16,7,11,1,18,6,346,361,364,365,360,363,182]),([w30,w58,w70,w77,w90,w109,w114,w135],[10,44,8,38,16,4,6,2,18,1,12,14,7,3,11,23,126,346,366,367,368,369,200]),([w58,w70,w77,w89,w90,w109,w114,w135],[8,5,1,17,23,32,18,3,2,16,11,6,44,13,74,14,350,368,352,238,381,184,380,286,360,374]),([w58,w70,w77,w90,w108,w114,w135],[5,9,1,3,8,32,4,2,16,6,18,11,15,257,258,352,346,408,184,215,286,219,225,343,0]),([w6,w70,w77,w90,w103,w109,w114,w135],[8,14,9,5,6,10,4,11,2,22,29,25,54,1,18,453,425,362,420,363,182]),([w6,w30,w70,w77,w90,w109,w114,w135],[10,14,9,4,6,25,1,18,44,2,22,29,7,3,54,126,455,425,454,456,200]),([w6,w70,w77,w89,w90,w109,w114,w135],[5,10,23,25,18,1,3,13,2,21,22,6,60,54,44,74,14,243,454,431,379,380,466,286,457,420,0]),([w6,w70,w77,w90,w108,w114,w135],[5,9,1,3,10,4,11,8,6,18,2,22,25,54,15,220,431,425,476,219,286,225,334,0]),([w69,w70,w77,w90,w101,w109,w114,w135],[1,4,8,2,10,19,5,12,14,7,13,33,3,286,503,502,493,504,313,440,318,0]),([0xa8a8a8a8a8a8a8a8,w70,w77,w90,w109,w114,w135],[21,20,29,3,4,17,14,11,8,9,23,6,363,184,365,620,189,0]),([w49,w70,w77,w90,w109,w114,w135],[10,4,3,14,5,12,1,9,16,25,8,23,6,194,184,626,200]),([0x0a0a0a0aaaaaaaaa,w70,w77,w90,w109,w114,w135],[4,14,10,5,1,3,28,16,13,2,8,23,25,38,6,194,286,725,195,724]),([w55,w70,w77,w90,w108,w114,w135],[1,3,4,5,12,20,10,6,7,2,70,9,746,221,753,255,220,760,356,0]),([w15,w70,w77,w90,w108,w114,w135],[28,22,1,42,10,11,2,6,5,9,70,15,655,255,258,546,257,0]),([w70,w77,w84,w90,w108,w114,w135],[1,2,4,5,3,11,8,6,12,10,99,35,24,255,409,537,219,410,217,743,0]),([w70,w77,w90,w108,w112,w114,w135],[2,13,1,6,5,22,9,12,10,11,67,99,3,8,15,331,225,763,434,257,0]),([w16,w70,w77,w90,w108,w114,w135],[2,1,4,5,9,11,12,6,8,22,3,10,58,24,225,219,400,418,607,184,258,215,434,257,217,0]),([w24,w70,w77,w90,w108,w114,w135],[2,1,13,5,3,20,10,6,11,67,12,8,58,35,15,221,286,500,184,215,354,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w20,w69,w70,w77,w90,w109,w114,w135],[8,19,7,28,9,14,13,1,2,32,33,5,20,12,318,311,488,249,313,184,289,182,252,271,503,238,195,309,0]),([w27,w70,w79,w90,w109,w114,w135],[10,4,16,14,20,5,1,8,3,51,11,120,87,69,229,734,182,387,740,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([w70,w77,w90,w109,w130,w132,w135],[17,29,6,122,10,13,14,8,101,18,20,52,1,26,34,3,202,200,638,196,637]),([w70,w77,w90,w109,w114,w130,w132,w135],[17,29,6,5,11,8,2,9,10,23,13,202,200,187,638,196,178,0]),([w25,w70,w77,w90,w109,w130,w135],[3,10,14,16,23,11,122,8,101,4,18,38,6,642,187,641,622,638,327]),([w32,w70,w77,w90,w109,w132,w135],[2,6,1,7,18,8,20,122,4,23,13,202,200,649,187,178]),([w70,w77,w90,w109,w113,w132,w135],[1,2,6,29,11,8,5,9,4,21,18,13,19,97,286,187,694,693,198]),([w8,w14,w70,w77,w90,w109,w114,w135],[5,10,33,16,7,9,11,8,1,2,32,13,187,234,714,593,717,713,594,279,683,266,0]),([w0,w14,w70,w77,w90,w109,w114,w135],[2,1,8,32,4,17,3,5,11,33,7,9,22,23,13,31,14,28,286,713,593,202,280,245,706,347,281,184,266,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w14,w70,w77,w90,w109,w132,w135],[2,1,17,4,9,18,8,91,32,7,23,5,34,14,3,62,286,683,232,202,696,190,189,0]),([w14,w25,w70,w77,w90,w109,w135],[3,1,7,2,8,16,4,32,18,31,97,19,27,26,9,91,187,224,721,642,234,723,663,695,683,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w28,w70,w77,w90,w109,w114,w135],[5,3,2,1,4,7,11,67,32,33,34,187,663,666,178,665,664,0]),([w14,w70,w77,w90,w109,w114,w132,w135],[2,1,8,32,9,7,33,16,5,11,23,4,286,187,683,696,202,178,266,689,190,0]),([w70,w77,w90,w109,w114,w120,w135],[2,21,13,3,9,5,1,22,11,30,10,14,8,23,229,710,252,261,0]),([w70,w77,w90,w109,w114,0xfffff0f0ffff0000,w135],[1,2,3,6,5,33,11,9,10,18,20,8,4,286,727,243,202,726,178,0]),([w14,w70,w77,w90,w93,w109,w114,w135],[2,1,8,5,4,33,11,23,32,31,12,14,22,13,3,266,286,776,272,825,642,234,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_G8x10 : List StP := [([0x00000a0a00000a0a,w70,w77,w90,w109,w114,w135],[1,4,14,6,60,16,10,3,13,2,22,21,44,38,286,187,302,179,176,0]),([w70,w77,w85,w90,w108,w114,w135],[5,1,25,67,2,3,12,4,9,20,34,15,221,220,663,0]),([w67,w70,w77,w90,w109,w114,w135],[5,14,3,4,1,23,10,20,7,17,8,2,6,187,301,472,566,182,630,179,356,368,0]),([w70,w77,w90,w106,w114,w135],[17,5,1,3,10,13,9,6,8,20,2,14,21,11,29,23,30,678,303,331,205,255,0]),([w64,w70,w77,w90,w109,w114,w135],[10,14,5,18,1,3,13,16,9,6,194,187,708,183,707,190,0]),([w8,w27,w70,w77,w109,w114,w135],[2,32,13,1,3,106,38,9,19,5,11,31,30,45,8,20,23,229,676,252,673,508,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
noncomputable def stop_G8x11 : List StP := [([w0,w70,w77,w90,w109,w114,w135],[17,1,4,5,3,2,22,10,11,14,31,19,6,29,8,9,23,182,261,201,252,202,706,179,176,691,0]),([w8,w70,w77,w90,w108,w114,w135],[1,5,2,9,4,8,10,6,16,22,7,11,20,79,15,221,220,577,190,0]),([w25,w70,w77,w90,w108,w114,w135],[2,8,11,1,3,12,9,4,5,79,15,255,220,331,184,215,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x11_ok : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
noncomputable def stop_G8x12 : List StP := [([w14,w51,w70,w77,w90,w109,w114,w135],[5,10,51,2,9,7,17,1,31,8,21,4,16,27,33,13,187,234,283,271,256,282,266,279,280,0]),([w21,w70,w77,w90,w109,w114,w130,w135],[10,14,8,5,13,3,52,23,16,38,101,6,4,195,187,329,327,182,191,194,330]),([w14,w21,w70,w77,w90,w109,w114,w135],[1,8,32,33,25,9,7,22,31,23,16,5,2,286,187,333,195,194,191,266,280,0]),([w5,w70,w77,w90,w109,w114,w135],[5,9,10,1,3,22,14,7,12,2,23,21,38,17,19,25,8,18,187,344,425,424,431,178,318,182,0]),([w66,w70,w77,w90,w109,w114,w135],[3,4,14,10,12,52,29,8,5,18,6,16,187,184,636,183,182,360,318,0]),([w70,w77,w90,w108,w114,w134,w135],[1,2,3,43,6,11,70,5,19,9,141,24,4,255,655,220,556,803,0]),([w14,w70,w77,w90,w108,w114],[2,1,3,24,10,5,6,16,4,12,7,22,9,11,184,220,268,556,0]),([w59,w70,w77,w90,w109,w114,w135],[5,9,10,1,28,18,22,14,8,23,38,2,17,16,187,403,346,822,352,178,318,182,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x12_ok : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
noncomputable def stop_G8x13 : List StP := [([w70,w82,w90,w109,w114,w135],[3,4,5,1,2,18,6,16,10,14,8,184,335,328,189]),([w45,w70,w77,w90,w109,w114,w135],[1,3,22,5,2,9,8,32,74,18,16,51,352,348,281,189,345,346,178,182,266,0]),([w70,w77,w90,w109,w114,0xffff3030ffff3030,w135],[2,44,29,21,11,9,5,18,20,8,23,1,10,14,6,200,184,628,455,0]),([w70,w77,w90,w104,w108,w114,w135],[5,9,1,17,3,4,10,6,2,11,8,141,15,220,255,799,800,798,556,219,751,0]),([w7,w14,w70,w77,w90,w109,w114,w135],[2,1,8,16,32,7,3,4,33,9,5,22,11,23,13,31,6,28,234,593,689,201,709,242,823,350,281,280,266,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x13_ok : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
noncomputable def stop_G8x14 : List StP := [([w29,w70,w77,w90,w109,w114,w132,w135],[2,8,23,60,38,5,6,9,20,4,202,200,187,199,196,178,188,0]),([w70,w77,w99,w109,w114,w135],[5,10,14,1,4,9,3,2,6,29,21,34,13,197,337,331,189,0]),([w70,w77,w90,w99,w109,w114,w135],[2,13,1,6,8,200,286,337,197,189,0]),([w69,w70,w77,w90,w109,w114,w132,w135],[1,8,9,18,2,33,7,20,10,5,4,286,187,561,570,202,201,178,318,0]),([w70,w77,w89,w109,w114,w132,w135],[1,2,5,6,11,74,8,9,18,3,10,20,31,14,286,672,243,202,178,671,0]),([w70,w77,w90,w108,w114,w132,w135],[1,2,6,9,11,8,5,10,18,20,34,15,4,255,331,220,219,190,0]),([w70,w77,w90,w109,w114,w121,w135],[2,21,3,14,5,1,23,56,9,19,28,11,10,8,4,229,691,252,182,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x14_ok : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
noncomputable def stop_G8x15 : List StP := [([w70,w77,w90,w109,w114,w125,w135],[5,1,14,23,25,10,9,2,3,20,8,6,187,213,183,212,216,178,0]),([w70,w77,w90,w109,w114,w119,w135],[5,10,14,1,60,22,16,52,7,9,3,6,4,293,187,285,292,0]),([w27,w70,w77,w109,w114,w132,w135],[17,1,5,9,20,2,8,3,18,14,32,11,106,34,23,29,4,182,673,201,252,202,674,196,676,0]),([w14,w70,w77,w86,w90,w109,w114,w135],[5,25,67,2,1,33,4,31,12,23,32,6,22,3,62,266,234,818,665,426,829,776,190,224,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x15_ok : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
noncomputable def stop_G8x16 : List StP := [([w38,w70,w77,w109,w114,w135],[10,14,5,1,18,9,3,4,16,2,6,284,340,183,189,339,178,0]),([w8,w69,w70,w77,w90,w109,w114,w135],[5,10,33,4,9,19,1,7,14,8,2,20,32,13,187,313,592,593,595,594,318,489,0]),([w70,w77,w90,w109,w114,w131,w135],[2,13,1,5,3,9,22,11,10,6,8,14,331,680,243,244,0]),([w70,w77,w90,w92,w109,w114,w135],[5,1,3,2,4,16,10,8,20,74,187,721,719,642,718,182,0]),([w70,w77,w90,w109,w114,0xfffff0f0f0f0f0f0,w135],[5,1,8,17,6,4,2,9,21,27,29,13,187,182,239,201,820,179,0]),([w70,w77,w90,w93,w109,w114,w135],[1,2,4,8,23,5,11,31,22,10,14,29,3,182,776,721,440,642,825,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x16_ok : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
noncomputable def stop_G8x17 : List StP := [([w70,w77,w90,w109,w114,0xffff2222ffff2222,w135],[3,10,29,11,22,2,20,6,25,8,188,184,187,186,178,182]),([w70,w77,w90,w109,w114,w129,w135],[5,9,10,1,3,11,23,2,38,8,25,19,20,4,187,430,534,535,324,178,182,0]),([w69,w70,w77,w90,w109,w114,w129,w135],[5,9,10,1,3,8,33,2,19,7,12,20,4,187,430,534,535,324,318,313,286,0]),([w5,w69,w70,w77,w90,w109,w114,w135],[7,12,21,22,14,1,3,18,8,13,38,19,11,318,187,560,425,431,352,289,286,313,424,0]),([w70,0xc0c0f0f0c0c0f0f0,w77,w109,w114,w135],[3,4,10,14,16,1,11,7,6,8,34,187,184,647,178]),([w11,w70,w77,w90,w108,w114,w135],[2,1,3,12,5,13,16,70,6,7,8,22,9,11,65,221,220,806,255,805,405,556,0]),([w17,w70,w77,w90,w108,w114,w135],[3,5,2,1,43,8,4,19,65,15,655,220,255,184,258,215,803,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x17_ok : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL stop_G8x2)) (BN (BN (BL stop_G8x3) (BL stop_G8x4)) (BN (BL stop_G8x5) (BL stop_G8x6)))) (BN (BL stop_G8x7) (BL stop_G8x8))) (BL stop_G8x9)) (BN (BN (BN (BL stop_G8x10) (BL stop_G8x11)) (BN (BL stop_G8x12) (BL stop_G8x13))) (BN (BN (BL stop_G8x14) (BN (BL stop_G8x15) (BL stop_G8x16))) (BL stop_G8x17))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LL stop_B stop_W stop_I7 stop_G8x2_ok)) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x3_ok) (LL stop_B stop_W stop_I7 stop_G8x4_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x5_ok) (LL stop_B stop_W stop_I7 stop_G8x6_ok)))) (LN (LL stop_B stop_W stop_I7 stop_G8x7_ok) (LL stop_B stop_W stop_I7 stop_G8x8_ok))) (LL stop_B stop_W stop_I7 stop_G8x9_ok)) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x10_ok) (LL stop_B stop_W stop_I7 stop_G8x11_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x12_ok) (LL stop_B stop_W stop_I7 stop_G8x13_ok))) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x14_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x15_ok) (LL stop_B stop_W stop_I7 stop_G8x16_ok))) (LL stop_B stop_W stop_I7 stop_G8x17_ok))))
noncomputable def stop_G9x0 : List StP := [([w33,w70,w77,w90,w109,w114,w135],[2,44,13,32,20,28,38,8,74,16,11,9,7,14,1,115,371,650,179,183,331,372,0]),([w27,w70,w77,w90,w109,w114,w135],[2,1,4,3,11,5,32,20,16,14,8,19,23,29,51,743,190,229,249,184,182,176,189,178,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w69,w70,w77,w90,w109,w114,w135],[1,3,4,2,12,20,5,10,7,8,33,9,546,190,187,289,184,177,178,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_G9x2 : List StP := [([w29,w70,w77,w90,w109,w114,w135],[28,22,8,2,6,38,9,5,10,60,20,17,23,184,185,177,187,176,178,183,0]),([w51,w70,w77,w90,w109,w114,w135],[7,21,20,29,13,17,23,2,3,1,9,5,8,16,11,6,178,177,211,256,183,187,271,179,0]),([w21,w70,w77,w90,w109,w114,w135],[7,10,4,14,1,23,3,9,5,8,22,13,38,16,25,32,6,177,210,331,187,178,176,179,190,194,0]),([w58,w70,w77,w90,w109,w114,w135],[8,23,5,9,38,1,3,17,4,2,32,18,11,16,13,6,189,177,343,360,352,179,176,178,0]),([w6,w70,w77,w90,w109,w114,w135],[5,9,10,14,1,3,4,11,18,6,29,2,21,22,60,25,54,13,8,187,334,420,431,179,178,0]),([w70,w77,w90,w103,w109,w114,w135],[4,17,8,44,6,20,5,14,12,10,7,16,11,9,29,45,3,23,184,624,178,365,182,176,189,0]),([w30,w70,w77,w90,w109,w114,w135],[16,10,4,20,14,29,8,1,44,11,7,9,23,6,184,178,627,176,367,189,0]),([w70,w77,w89,w90,w109,w114,w135],[5,16,10,20,1,13,2,3,6,11,74,8,14,178,190,354,238,184,380,189,0]),([w70,w77,w90,w108,w114,w135],[17,5,1,3,4,20,12,10,8,6,16,11,9,2,15,190,184,215,258,230,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x2_ok : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
noncomputable def stop_G9x3 : List StP := [([w70,w77,w90,w109,w114,w130,w135],[3,17,10,13,6,5,29,16,52,9,11,14,8,23,184,633,187,176,183,178,0]),([w32,w70,w77,w90,w109,w114,w135],[3,8,11,23,2,38,13,5,10,4,1,16,7,155,101,6,187,184,648,178,0]),([w70,w77,w85,w90,w109,w114,w135],[5,67,51,25,2,1,3,4,29,21,44,13,9,20,34,6,187,178,518,663,640,179,183,0]),([w70,w77,w90,w109,w114,w132,w135],[17,1,6,5,14,9,11,8,2,18,10,23,20,29,16,21,34,577,331,187,178,196,201,179,0]),([w8,w70,w77,w90,w109,w114,w135],[16,7,10,14,4,2,19,5,9,1,23,11,8,20,79,6,178,517,187,183,508,593,179,577,0]),([w25,w70,w77,w90,w109,w114,w135],[8,23,5,2,1,11,3,38,44,31,9,4,18,32,79,6,187,218,331,176,179,577,190,178,0]),([w70,w77,w90,w109,w113,w114,w135],[5,9,8,14,17,1,3,11,4,21,6,16,29,23,187,751,190,184,819,178,0]),([w14,w70,w77,w90,w109,w114,w135],[2,1,3,4,16,5,8,32,9,7,31,22,33,11,23,556,190,187,184,280,178,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x3_ok : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BL stop_G9x0) (BN (BL stop_G9x1) (BN (BL stop_G9x2) (BL [])))) (BL [])) (BL [])) (BL stop_G9x3))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LN (LL stop_B stop_W stop_I8 stop_G9x1_ok) (LN (LL stop_B stop_W stop_I8 stop_G9x2_ok) levelEmpty))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I8 stop_G9x3_ok))
noncomputable def stop_G10x0 : List StP := [([w70,w77,w90,w109,w114,w135],[17,1,3,4,6,5,20,9,2,10,14,16,11,29,13,8,23,21,230,177,176,190,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (1585032851382860024 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0x15ff2afafffff8f8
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
    let r0 : Row := ⟨4, by decide⟩
    let r1 : Row := ⟨44, by decide⟩
    let r2 : Row := ⟨45, by decide⟩
    let r3 : Row := ⟨47, by decide⟩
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

def witness : Circuit := ⟨[⟨.or, [0,4]⟩,⟨.or, [2,4]⟩,⟨.or, [1,5]⟩,⟨.and, [6,8]⟩,⟨.and, [0,4]⟩,⟨.and, [1,2]⟩,⟨.or, [10,11]⟩,⟨.not, [12]⟩,⟨.and, [13,9]⟩,⟨.and, [3,5]⟩,⟨.not, [15]⟩,⟨.and, [16,7]⟩,⟨.or, [17,14]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129671__k13

theorem PEqualNP.Outside.V_meta_129671__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1585032851382860024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1585032851382860024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129671__k13.LB.upper, PEqualNP.Outside.V_meta_129671__k13.LB.lower⟩
