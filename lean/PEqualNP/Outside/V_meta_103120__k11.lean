import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103120__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xfffffffff000f000f0f0f0f000000000fffffffff000f000f0f0f0f000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfafaf0f080800000fafaf0f080800000fafaf0f080800000fafaf0f080800000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffffffffcccfcccf0f0f0f000000000fffffffffcccfcccf0f0f0f000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff00f000fff0f0f0ff000000ffffffffff00f000fff0f0f0ff000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffaf0f0ff800000fffaf0f0ff800000fffaf0f0ff800000fffaf0f0ff800000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffccfcccffccfcccff800000ff800000ffccfcccffccfcccff800000ff800000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffccccccccfafaf0f080800000ffffffffccccccccfafaf0f080800000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffff00f000fffaf0f0ff000000ffffffffff00f000fffaf0f0ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffccfcccfff0f0f0ff000000ffffffffffccfcccfff0f0f0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffccfcccfffaf0f0ff800000ffffffffffccfcccfffaf0f0ff800000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(4, 36), (12, 44), (12, 76), (32, 36), (32, 96), (40, 44), (40, 104), (64, 96), (68, 76), (68, 100), (72, 76), (72, 104)]
def r1sG : List Nat := [4, 12, 12, 32, 32, 40, 40, 64, 68, 68, 72, 72]
def r2sG : List Nat := [36, 44, 76, 36, 96, 44, 104, 96, 76, 100, 76, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [44033217683492, 74938795697248]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000000000000888800000004400000044000000440000004402020000020200000202000002021111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c66307f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd6672ffd4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (7, 23), (7, 39), (17, 49), (19, 23), (19, 51), (20, 52), (21, 23), (21, 53), (22, 23), (22, 54), (32, 36), (33, 37), (33, 49), (34, 38), (35, 39), (35, 51), (48, 49), (48, 52), (50, 51), (50, 54)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 17, 19, 19, 20, 21, 21, 22, 22, 32, 33, 33, 34, 35, 35, 48, 48, 50, 50]
def r2sG : List Nat := [36, 37, 38, 23, 39, 49, 23, 51, 52, 23, 53, 23, 54, 36, 37, 49, 38, 39, 51, 49, 52, 51, 54]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [38513292030244, 38564630307889]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x218af864
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff0000aa00aa00aa00aaff00ff00000000f000f000f000f0cc00cc00cc00ccaa000000aa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0ff006c6faffc000007c7f38c6e0006e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e4ff42ecefaffeb6f4dfd7f38d6e2c8ee8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000444400004444, 64, 66)] (by decide +kernel) (by decide +kernel) low_108

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11110000111100001111000011110000, 8, 24)] (by decide +kernel) (by decide +kernel) low_108

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 16, 24)] (by decide +kernel) (by decide +kernel) low_55

namespace S_95
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (6, 70), (7, 23), (7, 71), (8, 24), (9, 25), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (16, 24), (17, 25), (18, 26), (18, 82), (19, 23), (19, 27), (19, 83), (20, 28), (21, 23), (21, 29), (22, 23), (22, 30), (22, 86), (64, 66), (65, 67), (68, 70), (68, 76), (69, 71), (69, 77), (72, 74), (72, 76), (72, 88), (73, 75), (73, 77), (73, 89), (80, 82), (80, 88), (81, 83), (81, 89), (84, 86), (84, 92), (85, 87), (85, 93)]
def r1sG : List Nat := [2, 3, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 19, 20, 21, 21, 22, 22, 22, 64, 65, 68, 68, 69, 69, 72, 72, 72, 73, 73, 73, 80, 80, 81, 81, 84, 84, 85, 85]
def r2sG : List Nat := [66, 67, 70, 23, 71, 24, 25, 26, 74, 27, 75, 28, 76, 29, 77, 30, 78, 31, 79, 24, 25, 26, 82, 23, 27, 83, 28, 23, 29, 23, 30, 86, 66, 67, 70, 76, 71, 77, 74, 76, 88, 75, 77, 89, 82, 88, 83, 89, 86, 92, 87, 93]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [93523235969100, 93524141938711, 80629741328460, 80329093628492, 92419429439820]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 2
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x98af05e445571a0d
  | 6, 0 => 0xf9cd726adc0183aab6d73b309f22d60d981c673a755dd77037a98d652045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0fffaa000000000000ffaa0000f0f0f0f000000000f0f0f0f0ffff000000000000ffff0000ff00ff0000000000ff00ff00cccccccc00000000ccccccccf0f0f0f000000000a0a0a0a0ffffffff0000000000000000
  | 0, 1 => 0xa0a0a0a000000000a0a0a0a00000ffff000000000000ffffffffffff00000000aaaaaaaa55555555000000005555555500ff00ff0000000000ff00ffaaaa000000000000aaaa0000aaaaaaaa00000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x635205432105
  | 6, 0, 0 => 0x4352e0643528063528d064352c064352b064528a0643529064328706
  | 7, 0, 0 => 0x4352806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc303f807e3cc0001b900000f003cfc07f81cff000fff8000000fc00007ffe000000e3e7879ff003c18066018fffff00000000
  | 0, 1 => 0xc00301806601800fff0007fffffffff1b96665a331cde46999a5ff03ffff8001fcc0001b900000cce321b96665a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfb43037807e3ee9007fbaaae8f04bcfc87f81cff900fffaaae8aafe8553fffe055257ebe7879ff04bcb887701cfffff82455517
  | 0, 1 => 0xc043038866018006ff00055517fffffbbd7775f331cdc46999a555017aac0001fcc8003b922248cce323b96665a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 36), (5, 37), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (17, 49), (18, 82), (19, 23), (19, 51), (19, 83), (20, 52), (21, 23), (21, 53), (22, 23), (22, 54), (22, 86), (32, 36), (32, 96), (33, 37), (33, 49), (33, 97), (34, 38), (34, 98), (35, 39), (35, 51), (35, 99), (48, 49), (48, 52), (48, 112), (50, 51), (50, 54), (50, 114), (64, 66), (64, 96), (65, 67), (65, 97), (68, 70), (68, 100), (69, 71), (69, 101), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 116), (85, 87), (85, 117)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 7, 17, 18, 19, 19, 19, 20, 21, 21, 22, 22, 22, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 48, 48, 48, 50, 50, 50, 64, 64, 65, 65, 68, 68, 69, 69, 80, 80, 81, 81, 84, 84, 85, 85]
def r2sG : List Nat := [66, 67, 36, 37, 38, 70, 23, 39, 71, 49, 82, 23, 51, 83, 52, 23, 53, 23, 54, 86, 36, 96, 37, 49, 97, 38, 98, 39, 51, 99, 49, 52, 112, 51, 54, 114, 66, 96, 67, 97, 70, 100, 71, 101, 82, 112, 83, 113, 86, 116, 87, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [55070390956324, 36649075884640, 38848098149425, 38848301187680, 20921376121879]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 5
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf42d18c4e2ed2208ddae31f09d00e519414c5f11
  | 6, 0 => 0xfee325e5eda32f29e8643f1164980b2960f6a6645c0cb7b04c026c32
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00cc00cc00ff00ff00cc00cccc00cc00cc00cc00cc00cc00cc00cc5500ff005500ff005500ff005500ffff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0aa000000aa000000aa000000aa0000330033003300330033003300330033ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff000000ff000000ff000000ffff000000ff000000ff000000ff0000aa00aa00aa00aa00aa00aa00aa00aa0f000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x462905362805743205436505432105
  | 6, 0, 0 => 0x4b6a906b36a80674b3a06436ac064b3620604362054b3a106
  | 7, 0, 0 => 0x4b36a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffe3df30000e3e0e3df333ffffffe45ff0000ffff00000f0f00000fc1fccc0000001ba00ffff1c1f1c20cffff000000000
  | 0, 1 => 0xff03ff001ffff00fc00ffe00cccc039c1bbca0f0fffff03e03ffff0000fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffff5555e3e0ebdf333ffdaf7c45bfaaaaffff5529cf0f048a5fc9fccc0025083ba40aaaa1c1f1420cffff925282523
  | 0, 1 => 0xff02f7001bfff00fd08ffe40cccc279c3bbca0f0fb75a0360355550000aad63
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe9966a87c927bc4f5bdc01e9
  | 6, 0 => 0xd3ddc97066c2c4d166920f0a56381393
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (8, 24), (9, 25), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (16, 24), (17, 25), (17, 49), (20, 28), (20, 52), (21, 29), (21, 53), (32, 36), (32, 96), (33, 37), (33, 49), (33, 97), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (48, 49), (48, 52), (48, 56), (48, 112), (64, 96), (65, 97), (68, 76), (68, 100), (69, 77), (69, 101), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (80, 88), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117)]
def r1sG : List Nat := [4, 5, 8, 9, 12, 12, 12, 13, 13, 13, 16, 17, 17, 20, 20, 21, 21, 32, 32, 33, 33, 33, 40, 40, 40, 41, 41, 41, 48, 48, 48, 48, 64, 65, 68, 68, 69, 69, 72, 72, 72, 73, 73, 73, 80, 80, 81, 81, 84, 84, 85, 85]
def r2sG : List Nat := [36, 37, 24, 25, 28, 44, 76, 29, 45, 77, 24, 25, 49, 28, 52, 29, 53, 36, 96, 37, 49, 97, 44, 56, 104, 45, 57, 105, 49, 52, 56, 112, 96, 97, 76, 100, 77, 101, 76, 88, 104, 77, 89, 105, 88, 112, 89, 113, 92, 116, 93, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45137041055780, 45445269428273, 44342472171812, 36649179032672, 80320877569100, 45446279993393]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xce189fc08b63455073bf584e3d78b30f20e0c8c4
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f2323232323232323232323232323232cccccccc00000000cccccccc000000033330000333300003333000033330000cc88cc88cc88cc88cc88cc88cc88cc8b3003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0x33333333000000003333333300cc00cc00cc00cc00cc00cc00cc00ce2222222222222222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4218a065418906542870654261065432106
  | 7, 0, 0 => 0x5421806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc3fffe1c0cfce3e0e39fbfb00000fffe0000ff000f001fc00ccff20ff99bfe00fc00fc003fcf003c0001e3f3fffff00000000
  | 0, 1 => 0xfffff0001ffffff03ff03ffc03cce320e399b8a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd83ddb41c0cfce7e3e7bfbfbaa92bffff5123ff480f491fc9cddff65ff9bffe55fd44fc0affcf027c224be3f3fffff89240240
  | 0, 1 => 0x556d40000aedcaa02bb03f5003cce321e399b8a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf684b93e
  | 6, 0 => 0xf476c5d5d61221bdc3e03a50aed23dd2328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x17
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(2, 66), (4, 36), (6, 38), (6, 70), (8, 24), (10, 26), (10, 74), (12, 28), (12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (16, 24), (18, 26), (18, 82), (20, 28), (20, 52), (22, 30), (22, 54), (22, 86), (32, 36), (32, 96), (34, 38), (34, 98), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 66), (64, 96), (68, 70), (68, 76), (68, 100), (72, 74), (72, 76), (72, 88), (72, 104), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 10, 10, 12, 12, 12, 14, 14, 14, 16, 18, 18, 20, 20, 22, 22, 22, 32, 32, 34, 34, 40, 40, 40, 42, 42, 42, 48, 48, 48, 50, 50, 50, 64, 64, 68, 68, 68, 72, 72, 72, 72, 80, 80, 80, 84, 84, 84]
def r2sG : List Nat := [66, 36, 38, 70, 24, 26, 74, 28, 44, 76, 30, 46, 78, 24, 26, 82, 28, 52, 30, 54, 86, 36, 96, 38, 98, 44, 56, 104, 46, 58, 106, 52, 56, 112, 54, 58, 114, 66, 96, 70, 76, 100, 74, 76, 88, 104, 82, 88, 112, 86, 92, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [92419479705676, 44342455328804, 79225675719756, 92539604575328, 79526455679052]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fcec9dcc0d1ade52d5477c76deb4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaab555555555555555400000000000000000000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444444444444444444444
  | 0, 1 => 0x15401540154015401540154015401542828282828282828282828282828282d5555555444444445555555544444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4310a664320966843216632107665432106
  | 7, 0, 0 => 0x4321066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe0001ffffffffe0000000000001fffffffff0001fffe00000fc01f801fe00003c007e001ff0e0380001f1f8e0001c719cdc6d
  | 0, 1 => 0xfc3ff81ffe00f1fc7fffe0e0710001ffffcdc6d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dda00015f6f9ffff2495092490000db6af6db69225fffea0906fd01fa41fe4b04bd097e057ff0e0b8492bf1f8e244bc719cdc6d
  | 0, 1 => 0xb42f681fa800f1f47b6d40e071b66fffffedd6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74d37497c9a2731a4e557adc5114e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x12
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 36), (5, 37), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (8, 24), (9, 25), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (17, 25), (17, 49), (18, 26), (18, 82), (19, 23), (19, 27), (19, 51), (19, 83), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (22, 86), (32, 36), (32, 96), (33, 37), (33, 49), (33, 97), (34, 38), (34, 98), (35, 39), (35, 51), (35, 99), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 49), (48, 52), (48, 56), (48, 112), (50, 51), (50, 54), (50, 58), (50, 114), (64, 66), (64, 96), (65, 67), (65, 97), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (72, 74), (72, 76), (72, 88), (72, 104), (73, 75), (73, 77), (73, 89), (73, 105), (80, 82), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 22, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 48, 50, 50, 50, 50, 64, 64, 65, 65, 68, 68, 68, 69, 69, 69, 72, 72, 72, 72, 73, 73, 73, 73, 80, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85]
def r2sG : List Nat := [66, 67, 36, 37, 38, 70, 23, 39, 71, 24, 25, 26, 74, 27, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 25, 49, 26, 82, 23, 27, 51, 83, 28, 52, 23, 29, 53, 23, 30, 54, 86, 36, 96, 37, 49, 97, 38, 98, 39, 51, 99, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 49, 52, 56, 112, 51, 54, 58, 114, 66, 96, 67, 97, 70, 76, 100, 71, 77, 101, 74, 76, 88, 104, 75, 77, 89, 105, 82, 88, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [55070390956324, 93524141938711, 93523235969100, 55341024228401, 24271702270999, 21257022882327, 21075658545201, 93523286300748, 45446278701092, 47343746619174, 93643493950048, 47344656075812, 47343744790821, 38513292030244, 93523754948684, 47343746499108, 21075658023985, 36649210102368]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 57
  | 7 => 491
  | 8 => 449
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe5b019735b9d5f3229d66512
  | 6, 0 => 0xfc4067e8f4cff58dede6bb6ddeb2323bd9083fe0d12d4ba0cec4ab29cde65654c8ec9721bff89cacbcc8b50eb4418bd9b40999b9add34202a979e408a2c654b69fa72c189f2a386e9e1745f4931f1917928e005d909ac1068fd5198d8d3448cd8cf978fa883b21f481002d48805dd33c7e59e26a7555acf56656fdac5f4454465c93bafc56ebe03853155e8350c0888d4e1fb7cd4e0c4680492690f4491f834c45bc6a63457b5a813e17ade13701c37136460b2d35a0d963347aed522db325ee242868b72381e19022ffb62f1f9fbf791e068f561dc6c33b1d7f29fc0cfae75401398ec1
  | 7, 0 => 0x1dc56f2a1d2110ea1d18c2e81d04ddf91cfaceec1c1b4f211be5404a1be51b771b5f839e1ae3db291a03af3919f6e381194dd8bf1931313f191b9f8b1874ded0180bc52117f36915175e0d31173fb097166030cc160187df15a62dff14415da4143cdd421385109f13608136135023381250a6cc1217d218119c0c821181a7f20e150fb00e0908ff0dffa8a60cefce3c0ca2e5a90c33e2950bc6899d0b5ed7e60a8a9ccb0a35e04f09e815d90975d7d209451ef70909518d089a90f10854b33407ce088006d022140665b10d065e6867061fa53005d95f5205b0d54a04cf7e76049e4094034829b802af43b6029be8b601f2ab5901574ffd0108cdc200e34541
  | 7, 1 => 0x46115abb4603dc3045d8022044c5664a449aec0f446036eb428bfec1428aa71b425cbab840b0f8cf4062e765405f465d401d5ec23e9e3d9f3e5784fc3e453cd83cc63f523cabcc2d3bd3869b3bac22e33af7f12a3a14a5ed39529d4539170136390d6cb5390a1faa3901eade37ccf382371bbcba3704460636bd191835d2ac5935287d6332c06a06328181fc300dcf042fa77c282ea2529b2e5488252de1a7bd2dcef4e22d054bb12cc663a72cb0f75e2b2ee6b12b00135a293bf0c22902bd3828e73446289969d02891e9e227e4ecb627de9f9a279c0d67276fbca3268b5817257f3708249ed59223daaaca22fa8dcb21f97daf21bf37781f545e271f0aba11
  | 7, 2 => 0x6ac05b6869be3a4969b666e96931d8966903158268f20d4768a99dbe6881048667f8662167501ccf67429e4466c92d0466b904216546d6d464c513706489d10e63da69666348162062c5b0006119dcfd610e0eaf60e70ced604d690f5fd8f5d75f970d8c5f57bf115f4173ee5e1f4b115e0501665cc5affb5c5e68305bf3cfaa5af9d14a5ae63bb05a7aa1765a3f1ea55a25d20559b6305d58b51e2457896fd0577b60b057105f8756cf2e8f563011c755fa010c55e5f96d556ef3b3547a4150528bda6c518a81b5517d032a5171bdfd513f5bdf50196fce4f9b58fd4f6d14b64ee0a3f94e6ece624b8645984af7ca6348fb6fdc48471d164767001746e29980
  | 7, 3 => 0x91a06b6c9162ab09912a35409110daea90e33b3890864efd901abae78fd9e90b8f8198448f0e14ce8ec594d28ec54b3f8d32f1478d20592c8b25766d8949439f88bc8d9a87ef607b87741d35875bae16862eae2a84b01284837e504a83134f628156f9b57f6643967f0fd0997e44617c7e0913087d6c15fc7d58310d7d475ee27b6994847b0c71ee7ae2d6c2785591a8776d562d76f61fc276f2570575ae762f75ad67497555acf5752fe18f74ffc07c737b8eb173405c567318b35072b15712727926fc71d4fb0671a13f9a713c407e70dabdf170abd6ca708c04e06e93a4626e8dae2d6cf638bd6c7422766c6df3a36c5f0b096be197186bdbbe3f6b4f0bcc
  | 7, 4 => 0xafc067caafb28417afabdab9afa095e0ae8de99eadc1bc9cadb6327dac5bd2c7ac1622fbab739c09ab5dbfffab192b4bab064891aadd1ef4aa8805b3aa3945d7a9e05fcaa994c2c5a96ea61da8d2cb49a8c8c70fa8b2df49a8069e47a6d67604a664adcfa6572f44a5b5c75aa54b9c4ea544fc09a4d3afe8a48c7509a47c2b62a454e127a3f43a8ba3d9a470a2d4b0bba1d88848a1c4a359a16f16eaa0a7deefa08d7b9c9f25729f9eecf1c19ee33ce79e176ecb9d39b84f9d1992669d12b76f9c1e7cf09b767365998e81dc996a544a993a6305975b89c19757991a972589099725561796c5f82596416d5295ec23b494d56bb394c26a99929e47d191bbdcff
  | 7, 5 => 0xce30afc8ccb1f89dcc478247cc34ea2ccb735301cb4a570dcb214f4fcad384d9cad1201bcac3a190c963e4c0c945605bc906c22ac7a06190c6380503c5baed76c56630fac537b917c5186684c4c73bf0c4c30ea2c42d7bd6c3eaac78c3a8c66bc38757b6c2a73ab7c21f11bec1af5cdcc18604b2c13a6001c1275bc5bfdc2143bea16afebe86551cbdd6c696bdcc3961bda6d551bd767ab2bd3034d4bc98177ebbc40b66bb45ae94bae7df74ba7e2584ba2102eeb9b52887b94cd0e8b89a4bd5b86da8c8b864182bb6ec5d83b6a0808bb56e394bb55bb435b558a759b422a4b6b3dd09e5b3577ba1b2df2d80b2d23b4ab25f9167b12eba5eb11291a2aff5525c
  | 7, 6 => 0xe7c77049e7ab29c5e7911db5e776c717e7640347e69d1a69e68f466ce5eb0704e5d3c32de5cf861ae5a6d24de4c33287e4b88c32e4721336e407cce0e3e840e8e3e5fccbe3e02e5be36fac04e2e25028e2cfbbefe21090ece20967a4e0f8803fe05bc80edfca0baede4f25d3dd749ccbdd5c091fdcae06e2dc9f5b07dc61a627dc4e494fdbbbd8b2db2d4183d9c529f5d9a51b08d8726130d74b9fccd6ecf6dfd6e35804d6724d8dd654ba97d600ba5dd5e8cc24d57f5945d4d97a80d44bf036d42cda16d4279a42d40d082cd3e9fcb3d33c15ccd2c617f7d275bea4d227c0c0d1f00881d126340dd008803ecfe00e55cfba7bf0cf8fac33cf007eb0ced644e2
  | 7, 7 => 0xfd8d0b63fb9fd784fb7b65c8fb0291e7fa6d2ca9fa0eb0fff9494da8f939f38bf905cab7f8452433f7aedcd5f79672f5f778a92bf6be1b59f5c805f0f5708b31f55daa45f3e65ab9f39be306f2f19ae5f2cfa4faf264f621f0b3f493f0a15c78efeb3a30ef90d4e8ef57b508ef189e53eefdf988ee5c41c7ee293e05edb1d2a7ed853575ed828e9eecdf4bdaec25c5f2ec1a55b1ebbb41e9eb886d45e9d2a346e99c96b3e984d8d0e878d51f
  | 8, 0 => 0x22643afd224ab55921fceae3213adaef20d44a151f62a8161f598dcd1dedaf2f1d6b14241d29cf891cf51ab41ca7503e1b5837d81b37b0251b2c93f61b23c1681ab0bdc01a69146e19adf71319056fde18d249fc18c949bb182316f117beeb9215ecdf7b155b231b14e4c63814d8760713e066d313e03d4013b9b29913a6229013172ba7127e0843120d0f3e1203cd3d12034bf411afeca811aa665d1147512f10cf47f7100673930fd78a7a0ebf39420e6e27760dc84fe20d82bce40d7d6c860c5d09e50c51f0e90a7b81a90a79ceff0a6e173a072f7f9a06313f6305dedabf04e2615e04c0635403c5ab7203b7b653030285c3029f3d030061b50300274461
  | 8, 1 => 0x44fac76444e8ce4a44cc331244542e9c4210a9cf416b83fa412b806d4129e34b411db98440fbaa5140bb73743fa2db913f565a033ee651823e95daab3e70b6583d5b38783d4090303d0801793ceb48163bef7fd43b772aa23ac240543a5d6d8d38bf936638b59803379bce5137839df33758d8c136703f89360b2631351f28e7346eef693415ef4933fa8a6f33dd33093380ffa7333debc032624d2e316461b02ee480802ecb0af82ecb07db2e5ad0f42d9c2f0a2d3767d92cfa0dc62c05ae5b2b78e66d2b7606152b1fd4852adb030f2a4383fa2a23fcd82a134ad92946da27292cd5a02770017726e769e82629e4ba25eb3ab625050bbd24582c8423c3d3e6
  | 8, 2 => 0x6341849a6256236e61da8d7c61c4ca0961aab76f6176ff9360de9ed75fe8db155f09e6af5ec4e5225e76f40d5e46c38d5e2929975e10b92b5df314645d2be6265d220a4f5cf92bd15c5e68305c09abb45bbbe13e5b5f44915b104e755abc8ed05a3189ca5a2ad2705a10bfd659e3bf5458afec95582b812f57f54dac56dcfc7455cccda355802c59551bf51d546fb41b52f4ce4052c74340529792315169f3c24fd860234f3dc68f4f23b3f54f0792e54ef8d9b44ea4dd984d8b8bdc4d4d1ae64c976bcf4c197ce34beff0934bc1e32f4a80849f4982a83a4881287347aa86504763d5124747e7a84729fcca46a7880d460f7327455186bb454ab35b451b37f9
  | 8, 3 => 0x8679d8ee863e8dca8494356b84554d618379858d8319792382b4986e82912c53814eb24380bf2f2980761e008059a2528028538a7ee8f9c37e64327c7e439ce07e29734e7dbe67387cc55b347be06ce07b6994847b4f81ea7b0410d47adff66a7a8977857a4a86af79eac4a479925e63796de2c7781bbe8877180559770394487610422375ae762f75a33844757c98e9756a51b37433b9e773f2d57473d6544573c806ee739aba4d733d97b772b08f1671e3484c6fe334a96ece9a516def1a866ddf9bf86ccba2d86ca5b7746c2af9786aef6af06aad1ab56a971b2969df9086698745fb686b79bd67c3833566a00faf6684927765a3f96a63e72fb763557357
  | 8, 4 => 0xac0707d9abb93d63aba72f48aaab0016a90a9eb1a8fc6209a787170ba7325707a6c36e48a641cd3da46d1040a3a5a005a2dc573ea22ad984a1893cd7a1227608a01ea3699fdffdca9f7083209f665d639ee876949e71833a9e6b37349ddc40279d5b548d9d4346a79cf57c319c702a6a9c5450049ac5a49b9a24df759a1ae87b99f3538199eba47299d191d898a02c33988a940b9856c76d97ac487c971b78fa969dce7695a94f0e95244d069430861d93ef512a925af4c592586433916cbbed9089b0019016997d8d8d8c8c8d3fc2168bd5dd3d8b46ae338af104c38abc432d8a2e6d018a2c30a9891d8b73890870db879fc4ff878f7c00873abcfc869920c3
  | 8, 5 => 0xd744e4e4d56a2110d553ab03d4289873d4029aa7d303e22acf7e006acf1e1ca8ce077de0cd75390ecd3d5fe9ccaea0ebcb9ed109cb510693cb4a5d35cb10881bcb078035caea6e3dcaa8a944ca6f605dc963e4c0c954b4f9c949d226c6160ec4c5abd254c50d2899c4c3a943c4852277c3c94e1ec3a8c66bc31a71ffc1d0a481c1c7c6d9c01f313fbffa6377bf043721bea0b357be91cc00be47eddbbceb6dddba7e2584ba6412eaba5dd02cb94a71c2b917cd8fb8df237ab8a6039ab89cf869b7f3667ab7bcff6cb7304f88b6e81122b6d8d75bb5f3d32ab5ae34cbb2eae545b2c3d893b2716118b1b07a29b12b8a76afe6373aac905a35ac857047ac4113c9
  | 8, 6 => 0xff1600c5fe1aa226fdf39789fde618fefd6648a9fcfd74c7fc53be82fc519ce6fc481500fbfa4a8afbd7cab9fbb7c077fba678c4fb688e2afa7fc083fa3b72c5f9eda84ff7705476f5fca222f5d284e5f52ca743f4ae1d67f4a87c20f43ab31cf2d80fa1f1714c2bf1551f9cf0fa02bdf0f93e04f0c94cbfef56e089ef463ff4eee682d4ee9ef714ee18f3a5ec02065ceb9a0147e9c11186e955a311e92f5526e81538b7e7b46f4be7a23e5ee65117a9e646e807e5439b84e4ee52bee231d891e1e9a166e19a597cdffc3c88df7e4a35df333469deea97d0ded08536dd2676c2db9cc1d4d9d02d79d980a4dad92f797bd8bf007fd86244efd76b586dd7575791
  | 8, 7 => 0xff958801
  | 9, 0 => 0xf4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2be137c31b777c4cfb398956eb34acaf8ac905a35abfe9dd5aa83b7faa11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc4328eb013dd5d1c136c21e2330be63352efa42272a92cbe4227957f71b37b025120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffccccccccaaaa000088880000fffffffff0f0f0f0ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ffffffffccccccccf0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffffff00ff00ffffffffff00ff000055ffff0055ffff0055ffff0055ffffffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000fffaf0f0fffaf0f0fffaf0f0fffaf0f0ffffffffffffffffffaa0000ffaa0000fffffffffffffffff0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc
  | 0, 2 => 0xffffffffcccccccc0000000000000000ffffffffccccccccffffffffccccccccffff0000ffff0000ffaa0000ffaa0000ffffffffccccccccaaaaaaaa888888880000000000000000ffffffffffffffffffaa0000ffaa0000ffaa0000ffaa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffffffff
  | 0, 3 => 0xffff0000ffff00000000ffff0000ffffffffffffffff0000ffffffffffff00003333333333333333333333333333333300000000333333335555555577777777ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff0000aaaa0000aaaa00000000ffff0000ffff0000ffff0000ffffffffffffffffffffaaaaaaaa88888888
  | 0, 4 => 0xcccccccccccccccc8888888888888888ffffffffccccccccffaaffaacc88cc88ffaa0000ff880000ffaa0000ff880000ffffffff00000000fafafafa00000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffffaaaa0000aaaa0000000000003333333300000000333333330000000000ff00ff0000000000ff00ff
  | 0, 5 => 0xfffffffffcfcfcfcf0f0f0f0f0f0f0f0ffffffffffaa0000ffffffffffaa0000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fafaf0f0fafaf0f0aaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0aaaaaaaa88888888aaaaaaaa88888888f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f0f0f0f0f0f0f00000000000000000
  | 0, 6 => 0xffaaffaaffaa0000ffaaffaaffaa0000fffff0f0fffff0f0fffff0f0fffff0f0fffffffffffffffff0f00000f0f00000ffffffffffffffffaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fffffffffcfcfcfc000000000000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 7 => 0x33333333333333332222222222222222aaaaffffaaaaffffaaaaffffaaaaffff00000000000000005555555555555555aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaa0000aaaa0000aaaa0000aaaa0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffaaffaaffaaffaaffaaffaaffaaffaa00000000000000000055005500550055
  | 0, 8 => 0xff00f000ff00f000ff00f000ff00f0005555555555555555555555555555555500550055005500550055005500550055f0f0f0f0f0f0f000f0f0f0f0f0f0f000cccccccccccccccccccccccc88888888aaaaaaaaafafafafaaaaaaaaafafafafcccccccccccccccccc88cc88cc88cc88ffffffffffffffffffaaffaaffaaffaa
  | 0, 9 => 0x55555555444444445555555544444444fffff0f0fffff0f0fffff0f0ffff0000ffff0000ffcc0000ffff0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ff00ff0fff00ff0fff00ff0fff00ff0fffffffffffccffcc0000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 0, 10 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00fffffffff0f0f0f0fffffffff0f0f0f0fffff0f0fffff0f0ffff0000ffff0000aaaaa0a0aaaaa0a0aaaa0000aaaa0000ffff0f0fffff0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff55ff55ff55ff55fffafffafffafffafffafffafffafffaaaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 11 => 0x55555555505050505555555550505050ccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c000000f0f00000f0f0000ffff0000ffffffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f000f000f0f0f0f0f000f000
  | 0, 12 => 0xccccccccccccccccccccffffccccffff0000ffaa0000ffaa0000ffaa0000ffaaaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8fafafafafafafafafafafafaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa00000000000000000000aaaaaaaaaaaaaaaa33333333333333333030303030303030
  | 0, 13 => 0xaaaaafafaaaaafafaaaaafafaaaaafafaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa888855550000555500005555000055550000aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0affaaffaacc88cc88ffaaffaacc88cc88f0f00000f0f00000f0f00000f0f0000000ff00f000ff00f000ff00f000ff00f0
  | 0, 14 => 0xffffffaaffffffaaffffffaaffffffaaffff0055ffff0055ffff0055ffff0055ffffffffffff0000aaaaaaaaaaaa0000f0f0f0f0f0f0f0f0a0a00000a0a00000ffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000ff00ff00ff00ff00ff000000ff000000afafafafafafafafaaaaaaaaaaaaaaaa
  | 0, 15 => 0xffaaff00ffaaff00ffaaff00ffaaff00ccccccccccccccccddddddddddddddddaaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffffffffffffcccccccccccccccc8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8afafafafafafafafafafafafafafafafaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffffffff0c0f0c0fffffffff0c0f0c0
  | 1, 0 => 0x55555555555500005555555555550000cccccccccccccccccccc0000cccc000000000f0f00000f0f00000f0f00000f0fffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaffffaaaaffffffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0f0f00000f0f00000
  | 1, 1 => 0x5050505050505055555555555555555aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffff0000ffaa0000ffff0000ffaa0000f0f0f0f0f0f0f0f0f0f0f0f000000000005500ff005500ff005500ff005500fffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffeeeeeeeeaaaaaaaaaaaaaaaa33333333333333333333000033330000
  | 1, 2 => 0xf0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafaffee0000ffee0000ffee0000ffee0000ffffffffffffffffffffffffccccccccaaaaffffaaaaffffaaaaaaaaaaaaaaaa00000f0f00000f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0aaaaaaaaa0a0a0a0ffffffffffccffccff00ff00ff00ff00
  | 1, 3 => 0xffffffffffff0000ffffffff00000000fafafafafaaafaaafafafafafaaafaaaffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffffffffffffff5555000055550000aaaaaaaaaaaaaaaaaaaaaaaa88888888f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffff0f0fffff0f0fffff0f0fffff0f0f
  | 1, 4 => 0xffffffffffffffffccccccccffff0000cccc0000ff00ff00ff00ff00ff00ffffff00ffffffffff00ffffff00ffaaff00ffaaff00cccccccccccccccccfcfcfcfcfcfcfcff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffaaffaaff88ff88ffaaffaaff88ff88ffffffffffaaffaaffffffffffaaffaa
  | 1, 5 => 0xff00ff00ff00ff00ff000000ff0000fffffffffffffffffafafafafafafafaffffff00ffffff00aaaaaa00aaaaaa00cccccccccccccccccccc8888cccc8888ffffffffffffffff0055005500550055ff55ff00ff55ff00ff55ff00ff55ff00aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffccccffff0000ffff0000
  | 1, 6 => 0xfffff0f0fffff0f0aaaaa0a0aaaaa0a000000000000000005555ffff5555ffffffffffffffffffffffffaaaaffffaaaa55555050555550505555505055555050cccccccccccccccc888800008888000000000000000000000f0f0f0f0f0f0f0ff0f0f0f0f0f00000f0f0f0f0f0f00000fffffffffcfcfcfcfffffffffcfcfcfc
  | 1, 7 => 0xccccccccccccccccc8c8c8c8c8c8c8c8ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0ffffffffffffffffff00ff00ff00ff00ffffffffffffffffffaaff00ffaaff00ffffffffccccccccffffffff88888888ffaaffaaffaaffaaffaa0000ffaa0000fffa0000fffa0000fffa0000fffa000000000000000000000000ffff0000ffff
  | 1, 8 => 0xafafafafafafafafafafafafafafafaffffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5555555555555555555500005555000055555500555555005555550055555500ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000fcfcfcfcfcccfcccfcfcfcfcfcccfccc
  | 1, 9 => 0xf000f000f000f000f000f000f000fff0fff0fff0fff0fff0fff0fff0fff0f00000000555555550000000055555555000000000f0f0f0f000000000f0f0f0fffffaaaaffffaaaaffffaaaaffffaaaaffffffccffffffccffffffccffffffccffccffccffccffccffccffccffccffccffffffffeeeeeeeeffffffffeeeeeeee
  | 1, 10 => 0xfffffffffff0fff0fffffffffff0fff0ffffffffffffffffffffffffaaaaaaaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000000000000000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff0000ffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffccccffffccccffffccccffffffff0f0f0f0fffffffff0f0f0f0f
  | 1, 11 => 0x50505050505050505050505050505050000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefe000000000000ffff000000000000fffff0f0f000f0f0f000f0f0f000f0f0f000ffffff00ffffff00ffffff00ffffff00ffffffffffccffccffffffffffccffcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 1, 12 => 0x330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc000000ff000000ff000000ff000000ffffffffffffffaaaaffffffffffffaaaa0303030303030303030303030303030300000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 1, 13 => 0xffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffafafafafffffffffafafafa
  | 1, 14 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0fffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfccccccccccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc0b0a020908600070302060550004030201005
  | 6, 0, 0 => 0xc120206210d6000c120608200d6000c020608001f60c0a12020906087001e0f1206080d6000f0c12061d0d6000c0302061c0d6000c1b06081a0d6000c020614190d6000f0c1506080d6000c0302061817600160c1502060d6000c030214110d600130c0206080e60012020811100d6000f0c06080e0d6
  | 6, 0, 1 => 0x160c1202110d6000206080e100d6000703020601006000c150208110d6000c030206140d6000c030201002860016071202060d6000c0208110e0d60003022406270d6000c032602060d600130c1202061d600130f0c120608600160c2502060d60013160c12020660003022408230d6001607030206226
  | 6, 0, 2 => 0xc0b120209080d7001604030209006001202061d100d600160703022f006002e0f1206080d600130c1202081160015020608100d6000c12022d080d6000c030206050d60c0b0a0206080d7000c030209082c6000c03022b0017600070302062a176000c12021d110d6000f0c1208110d6000c022908000d6
  | 6, 0, 3 => 0x160c02060e0d60007030206140d6000f033706080d600130c030206146000c36023508346000c03020800336000c03023200316001312020608106000c030614300d6
  | 7, 0, 0 => 0x130c39120206087000c03020641340d700160c034002060d7000c12020608340d7000c03060027300d7000c030206003f0d700130c030206083e7000c0302083d110d7000c0302063c210d700130c0206083b197000c0306083a300d700160c020011190d7000c03390206270d7000c03020608380d70000130c120206086000c030209001d287
  | 7, 0, 1 => 0xc08001130190d7000302060822100d7000c034002061d0d7000c03400206270d700160c030206450d7000306083b30100d700160c030234110d7000f0c034006080d7000c0206083d190d7000c02001d11190d7000c39020811190d7000c03024408000d700160c03062a300d7000c03020643340d7000c03020608420d7000302063b1d100d7
  | 7, 0, 2 => 0xc02063427190d7000c034b0608000d7000206083e19100d7000c03083411300d7000302084611100d7000c0302082a110d700160c030206004a7000302490800100d7000c0302061d450d7000302060848100d7000c0302341d110d700160703020906007000c03023427110d7000c03470608460d7000f0c030608450d700160c020634190d7
  | 7, 0, 3 => 0xc03520206080d7000c51120206080d700160c030206500d700160c034706000d7000c06083430190d7000206084619100d700130c03020600277001202060800100d7000c0302062a210d700160c0302064f0d7000c4e020608000d700160c4d0206000d700160c03020600317000c03024c08000d7000c0206341d190d700130c030206083a7
  | 7, 0, 4 => 0x302001d11100d7000339020811100d7000c03060850300d7002e0c120206080d7000c020608005c0d700160c5b0206005a7000c03595808000d7000c03020857110d700560c120206080d7000c034706001d0d700130c02080011197000c03120208110d70013030206083b107000c55020608540d7000c03020800530d70013160c0302062a7
  | 7, 0, 5 => 0x16070302062a0d700130c02060834197000608003019100d7000c03020861110d7000c03020600600d7000206001d19100d7003902060819100d700130c03020608457000c030206085f0d700130c03020834117000308001130100d7000c03020600140d7000c03025e00110d700160c03025d000d700030206083d100d7000c0302090608227
  | 7, 0, 6 => 0x160c030646300d7000c03060800680d700040c03020908007000306083430100d7000c03020667000d7000c0302065e340d7000c02060800660d70013160c03020661700160c030206650d7000c030209083b287000c03026406080d700030206341d100d700160c03022b000d700160c030206630d7000302063427100d7000c03020862110d7
  | 7, 0, 7 => 0x160c0302061a0d700160c0302066c0d7000c0302086b110d7000c0302083e110d7000c15020608340d7000c0306461d300d700130302080011107000c12020906080d7000c02083b11190d700130c030206611d700160c036a02060d7000c36026908340d700000c120208110d6000c030206631d0d700130c03020608507000c5b120206080d7
  | 7, 0, 8 => 0x13160c030206467000c0306081a300d7000c0306086c300d700130302060834107001e0f033906080d7000f0c0339061d0d7000302065e00100d700160c0302066e0d7000c03020646210d7000c0a120206080d7000c030206082c0d7000302060857100d700160c0302066d0d700130206080019107000312020608100d7000c39120208110d7
  | 7, 0, 9 => 0xc03020027110d7000c0306086e300d7000c03020608750d7000302060862100d700130c030206461d7000c03390608200d70c0302060822740d8000c0302083a110d700730c720206000d7000c03710608620d7000c030206083c0d7000c03020870110d7000c55020608460d7003602690800100d7000c030206086f0d7000302060861100d7
  | 7, 0, 10 => 0x160c02062a190d7000c030a0206080d7000c1202067c080d7000c03390206210d7000302083b11100d700160c550206000d7000c0302087b110d7000c03027a79080d7780c03020608000d8000c0209080019287000c77120206080d700160c03022a110d700130c03060846307000c034706083b0d7000c030206083d0d7000c76020608000d7
  | 7, 0, 11 => 0xc03710608460d700130f0c033906087000c0302067e340d700030206083e100d700160c0302067d0d70013160c030600307001607030206460d7000c550206001d0d7000c03370206080d700130c030206081a700130c030206086c7000206083b19100d7000c03400208110d7000c03060030210d70013160c033902067000012020608100d6
  | 7, 0, 12 => 0xc0302063508347000c02083411190d700840c120206080d7000c03020608830d7000f0c037f06080d700130c030206086e700130c0306001d307000c03020608820d7000c81120206080d7000c03020811450d7000c40020608190d7000c36028008000d700130c033902061d700160c037f02060d7000c03022d08000d7003912020608100d7
  | 7, 0, 13 => 0x130c0206080019700130c03020600217001607033902060d7000c034706086e0d7000c03068600300d7000302240608340d7000c03020600880d700130c0302080011700160c037106000d700000c030206140d6001604030206000d7000c03020608870d7000c037f02061d0d7000c03390206860d7000c02690800850d7000c02060845190d7
  | 7, 0, 14 => 0xc39020608660d7000c5b020800115a700160c03063b300d7000208001119100d7000c0302098c08007000c030206088b0d7000c03028a32000d7000c47060800190d7000c36120206080d7000302060027100d7001607030600300d700160c030206890d700030209080010287000c03020850110d7000c03470800110d7000c037106001d0d7
  | 7, 0, 15 => 0x160c030246110d7000302060845100d7000703020600210d7000c0306088e300d7000c030206221d0d7000302083411100d7000c12027a06080d7000c8d390206080d700160c030249000d7000c03063b1d300d7000c03020608140d700160c030206480d700130c0302068600700130c037f0206087000340020608100d700160c030206220d7
  | 7, 1, 0 => 0xf0c120608000d7000c02060893190d7000c0302063b210d700130c03020861117000c0302461d110d700160c020646190d7000c03020863110d7000c03020800920d700160c120206000d7000c03020608910d7000206083419100d700160c039006000d700131607030206007000c03060822300d700160c02063e190d7000c030206088f0d7
  | 7, 1, 1 => 0xc98020800970d7000c02060896190d700160c033902110d7000c06084630190d7000302060850100d7000347060800100d7000c95390206080d7000c550206083b0d700940c0302060017700130c0206086119700160c0302063c0d7000c03390206410d7000c06083e30190d70013160c0302063b7000c03084611300d7000c02060863190d7
  | 7, 1, 2 => 0xc03400206410d700160c390206190d7000c40120206080d7000f0c033908110d7000c039d0206080d700130c0306083b30700160c030011300d700130c030206088e7000c0302081a110d7000c0302086c110d7000c03028a9c000d7000c030206089b0d700160c0302069a0d700130c0302063b1d7000c03027a99080d700160c0302063d0d7
  | 7, 1, 3 => 0xc0302086e110d7001e0c120206080d7000c12020608450d7000c03001d11300d7000f0c390608190d700160c060030190d700a00c120206080d7005b02060800105a7000c0302063d1d0d7000c0339021d110d7000c76390206080d700169f030206000d7000c030206273d0d7000c0302067e3d0d700130c03020608227000c03029e06080d7
  | 7, 1, 4 => 0xc03a40206080d700130c1202060800700160c030634300d7000c030206a3000d7000c037106083b0d7000c06001d30190d7000c0b120206080d700000c0206080e0d600130c0206083e1970016070302063b0d700130c03020846117000c0302a208340d7000c0302067e000d7000c3902061d190d700160c03a102060d7000c0306083d300d7
  | 7, 1, 5 => 0xc03a60206000d7000c0306341d300d7001303020608611070013160c03020011700030206461d100d7000c03063427300d7000c030206343f0d7000c76020608450d7000302060863100d7000c0339022d080d7000c390206080e0d7000c02080011190d7000c03020011210d7000c12028a06080d7000c03a50608000d700130c02060846197
  | 7, 1, 6 => 0x130c0302001d117000c03020608a90d700130c0339020811700070c0302060822700160ca80206000d700160c030206180d7000c03020601000d7000c03020834110d70013160c02060019700160c031202060d7001603020600a70d7000c5b0206081a0d7000306084630100d7000c55020800110d7000c0306082a300d7000c02060019210d7
  | 7, 1, 7 => 0xc030206ac340d70013160c030206347000c03028600110d7000c037f0208110d7000c03020608ab0d7000c03aa0206080d700130c0206001d19700130c3902060819700030206081a100d700030206086c100d7000c02060834190d700130c03080011307000c03020634210d7000f0c031206080d700160c030206570d700130c030206083d7
  | 7, 1, 8 => 0x30206086e100d7000c0302062a0d177000306001d30100d7001607030200110d700130c03020634277000c030206084f0d7000c03060800af0d7000c033902065e0d7000c7f020608190d700160c360269000d7000c0302095e0028700033902061d100d700160c030206610d7000c0302ae08230d700130c06080030197000c03020608ad0d7
  | 7, 1, 9 => 0x160c03023b110d7000c71060800190d7000c03020686340d7000c03020800b2287001607020600190d7000c36390269080d70013030206084610700130c030206082a700160c030206140d7000c3602b108000d7000c03065e00300d7000c03710800110d700000c150206080d600160c030206620d700b00c030232000d700130c030206341d7
  | 7, 1, 10 => 0x130c03120206087000c03020608b70d7000c03020608b60d7000c03025d08000d7001607030206340d7000cb50206081a0d700160c02063b190d7000c03060862300d7000c12020608110d70000160c1202060d600070c120206080d7000c03020608b40d7000c0302ae06270d7000c39150206080d7000c36690800300d7000c03020622b30d7
  | 7, 1, 11 => 0xc03083b11300d7000c40150206080d7000c03ba0206080d700130c0302060857700000c1202061d0d6000cb9390206080d700160c391202060d7000c0302088e110d7000c02060800b85a7000c03027a08230d7005502060800100d700000f0c1206080d6000c36023508000d700160c0302063e0d7000c03020634140d7000c03023b1d110d7
  | 7, 1, 12 => 0xc03020848110d7000c03022b08000d7000c0302090846287000c391202061d0d700130306080030107000c03710686000d7000c06083b30190d7000c03510279080d7000c03bc0206080d700130c0302065e00700bb0c030206340d7000f0c391206080d70013030206001d107000c03020822110d70013033902060810700160703020600177
  | 7, 1, 13 => 0x160c03022f000d7000c12020800110d700130c03020608627000c03020608960d7000c0302c006000d7000c030206bf340d7000c03be0206080d7000c03027a06270d7000c02083e11190d7000c12020679080d700130c36026908007000302068600100d700037f020608100d7000c0306083e300d7000c03bd020608227000c02060822190d7
  | 7, 1, 14 => 0x130c0302083b117000c03020608c40d7000c0302a208000d7000c03020608c30d7000371060800100d7000c36476908000d700160c0302090028700160c120206080d7000c03020800c2c17000c036a0206080d7000c02084611190d7
  | 8, 0, 0 => 0xc03c6020608000d8000c03020800110d70c027a060800190d80c5b03020608000d800130c03020608467000c0306001d300d7160c030206c5000d80c0302068008000d80c3603020608340d80c03027a0800110d81e0c030206083b0d80c0302069908000d8000c033902061d0d7160c03020608460d8000f0c033906080d70c0306080011300d8
  | 8, 0, 1 => 0xc0339020800110d80c03bd020608460d8000c02060800190d70c03020800110d2880cca03020608000d8000c03020600210d70c0306c50800300d80c365b020608000d80c0302060800b80d803c902060800100d8c80c03020608000d80c0302090608000d80c0339020679080d80c03028a06083b0d80c03020608c7000d80c03390206c5080d8
  | 8, 0, 2 => 0x160c03020634000d8360302060800100d80c0302060800cd0d8160c03060800300d80c3902060800190d8000c55020608000d7130c030206083b0d80c02060800190d288130c03020608001180013160c0302060070c0302060800cc0d8160c03390206080d8160ccb030206000d813070c030206080080c03020608003d0d80c03027a0608340d8
  | 8, 0, 3 => 0xf0c03bd0608000d80c03020634001d0d80c0339020608340d80c0302063400270d800130c03060800307b0160c030206000d80ccb03060800300d8d00c03020800110d8160c03bd0206000d80c0302060800cf0d800130c030206001d700130c033902060870c03ce020608000d8000c03020608340d70ccb03390206080d80c0302063208000d8
  | 8, 0, 4 => 0x1607030206000d70c7703020608000d80c0302060800210d80cb503020608000d80c030206d208000d89f0c03020608000d81e0c02060800190d80c3602066908000d803027a060800100d8130c030206c508008160c030206000d5a80c0306083400300d8160cd1030206000d80c03bd0206001d0d81e0c03020800110d8000c037f0206080d7
  | 8, 0, 5 => 0xc030206083b110d80c028a060800190d80c5b03020608620d800160c0302063b0d7130c03d30206080081e0c03020608340d8070c030206083b0d80cd103060800300d8560c03020608460d813160c030206080080c03c9bd0608000d80c03028a0800110d80c030209065e000d80cd103390206080d80c0340020608340d8160c030206000d178
  | 8, 0, 6 => 0xc0302069c08000d80c03028a0608340d8160c03020600190d8560c030206083a0d8130c0302060834008000c0302063b1d0d70c0381020608000d80c03020608d5000d80c0351390206080d8130c03020800110d80c0302060800850d8033902060800100d80c0302060800b20d80302060800100d288130c030206d408008130ccb03020608008
  | 8, 0, 7 => 0xc0302060800230d8160703020608000d80cda03020608570d80c0339020608190d8d90c03020608000d8560c030206001d0d8000c03020608220d70c0302060800a70d8560c03390206080d80c0302d80800110d8d70c03020608000d81e0c5b020608000d8000c0306083b300d7d60c03020608340d80c0302068c08000d8130c02060800190d8
  | 8, 0, 8 => 0xc0206080019de0d80c0302dd0608000d80c0302090608460d80c03c9028a06000d8000c0206083e190d7000c03020846110d70c0306080030190d80c5b03020608460d8000c03024908000d70c0302060800dc0d8130cd103020608008000c03020608480d70c0302ae0608000d80c030206db08000d8560c03060800300d894160c030206000d8
  | 8, 0, 9 => 0xc3912020608000d81e0c030206088e0d800130c030206083b700160c030200110d7070c03020800110d803028a060800100d8160c5b030206000d80c030209060800288e10c03020608000d8000c02060846190d70c0359020608460d8000c12020608000d7e00c03020608000d80c0302060800df0d80c3603020608000d8160c030206083b0d8
  | 8, 0, 10 => 0x130302060800100d80c0302060800e20d8000c030206083d0d7000c0302001d110d7000c03390208110d70c3603590208000d813560c030206080080c0206080011190d80c5b030206001d0d800160c020600190d7160c03590206000d80c5b03390206080d8070c02060800190d80c3603020908000d8c8160c030206000d8160c03020906000d8
  | 8, 0, 11 => 0x160c03020632000d80c0309060800300d8070c03020608340d8000c0206001d190d70c03590206001d0d8000c39020608190d7730c03020608000d8000c03080011300d70f0c03590608000d8e40c03020608000d80c03020906001d0d8130c03020608001980c0339020906080d80c5b03060800300d80c0302060800e30d80c03bd0206083b0d8
  | 8, 0, 12 => 0x160c03020800110d80c0302060800e70d80c03020608341a0d80c0302067c08460d8000c030206341d0d70ce603020608000d8160c03020669000d8000c03020634270d70c03020800110dc180c9803020800110d80cda03020608460d80c0302060800e50d80c0302c50800110d8000c06080030190d70c0302060834110d800160c030206340d7
  | 8, 0, 13 => 0xc0306690800300d800130c030208001170c0340020608000d8d00c03020608000d80c030206c508340d80ccb03020800110d80f0c03020608460d8130c5b030206080080c0302080011970d8160c02060800190d8160c03020600210d8160cda030206000d80c0339020669080d80c030206b108000d8000c03060834300d7000302060846100d7
  | 8, 0, 14 => 0xc0302063508000d80c03bd020800110d8160c03020608340d80c0302060800450d800130c02060800197130c03590206080080c0302083400110d80c7703390206080d8000c03120206080d70cda030206001d0d8a00c03020608000d8560c030206083b0d8030206080011100d8130c0302090608008160c0302067c000d8e80c03020608000d8
  | 8, 0, 15 => 0xf0c030206001d0d80cd103020800110d800130c03020608347000306080030100d70cbd02060800190d80ccb03020608340d81e0c36020608000d80c03067c0800300d80c0339120206080d80c0206083400190d800030206001d100d70c03c9020608460d8000339020608100d7840c03027a06080d80c033902067c080d80c0302e90608000d8
  | 8, 1, 0 => 0xc03028a0908000d80c0302060800200d8840c030206001d0d8840c03390206080d8130c0302066908008160c03c90206000d8030206c50800100d80c3603020608460d8d9160c030206000d80c0381390206080d80ceb03020608000d8000c36026908000d71e0f03020608000d8d60c03020608000d80c03020800110d5a80cea03020608000d8
  | 8, 1, 1 => 0xc03ed020608000d8000c0206083b190d70c03590206083b0d8cb0302060800100d80c030206d808000d8130c0302067c0800800000c120206080d6ec0c03020608000d80c03020906083b0d8160c36030206000d80cd103020608340d8000c0302083b110d7130cda03020608008070c03020906080080c5b030206083b0d8840c03060800300d8
  | 8, 1, 2 => 0x130f0c03020608008560c02060800190d8030206083400100d80c0302065808000d8160c03720206000d8000c39120206080d70c0302060800de0d80c030206f008000d80c0302080011190d80c36030206001d0d80c3603390206080d80c02060800190def8000c030206083e0d7ee0c03020608000d8560c03020800110d800130302060800107
  | 8, 1, 3 => 0xc03027a06001d0d80c0339027a06080d80302060800100d5a8d10302060800100d8560c03020608340d873160c030206000d80c03020800c2110d813840c030206080080c03020608460d2880c0302060863000d8160c03027a06000d80cd103c90206000d80cf103020608000d803bd02060800100d80cd15b020608000d80c3603060800300d8
  | 8, 1, 4 => 0xcf203020608000d80f0c03390608000d80c0302090800110d8130c36030206080080c0302067c083b0d80c030208c700110d800160c0302062a0d70c5b03020800110d8160c03390206000d80cda030206083b0d8160c030206000d288000c03020908002870c037a060800300d80c0302060800110d8130c03c90206080080c0302060834190d8
  | 8, 1, 5 => 0x30206080019100d80c5902060800190d80c9803020608000d80c0302067908000d80f0c030206083b0d80c3603470608000d8000c03400206080d70c0209060800190d8000c02080011190d70c0359020800110d80c03390206001d0d80c030206001d0d2881e0c03020608460d80c5b03bd0206080080c5b02060800190d800030206083b100d7
  | 8, 1, 6 => 0xc03c90206083b0d80c0302690800110d80c03f4020608000d80c5b03020686000d8000c02060834190d7a00c03390206080d80c0359020608340d80c0302090608340d8130c03027a06080080c0340390206080d8f30c03020608000d8000c03020608450d70c03ce020800110d8000c03020834110d70c03028a0608460d80c5b03020608340d8
  | 8, 1, 7 => 0xb00c03020608000d80c36030206083b0d80c0339028a06080d80c5b03710608000d8130c03390206080080cda03020800110d81e0c03060800300d8160c030206082a0d8160c03028a06000d8130c03020608460d800130c030206080070c030206d408000d81e0c030206001d0d81e0c03390206080d80c0339020608450d80c03020608343d0d8
  | 8, 1, 8 => 0xcda03020608340d80c030206d208340d8130c030206001d0d8000c5b020608005a70f0c03020800110d8000206080019100d7035902060800100d80c02067c0800190d8030209060800100d80c0302066908340d80c038a060800300d8000302080011100d70cda02060800190d813160c030206000d80c03027c0800110d85b0302060800100d8
  | 8, 1, 9 => 0xc03020608630d70c03f5020608000d80f0c03020608340d8840c02060800190d80c03c9020800110d80c0302060846110d80c0351020608000d800160c030206460d7000302060834100d7070c03020608460d80c0302490608000d80c0302067c08340d8840c03020800110d8131e0c030206080080f0c02060800190d80cb503020608340d8
  | 8, 1, 10 => 0x70c03390206080d8da0302060800100d80c3603020800110d80cf703020608000d8840c03020608340d8160c03020600110d8000c03060846300d7040c03020608000d8f60c03020608000d80c030206083b0d2880cc902060800190d80c36030206086e0d800130c03020608617000c030206461d0d7030206690800100d8130c03028a0608008
  | 8, 1, 11 => 0xc0302060800c20d8070c03060800300d8000c030206081a0d7000c030206086c0d70c0302ae0608340d8940c03020608000d8560c03020908000d80c0302060834230d80c030206001d110d80c0339020608110d80302067c0800100d80c3602060800190d80c5503020608000d800160c033902060d70c03c9020608340d8070c030206001d0d8
  | 8, 1, 12 => 0x160c030600300d7
  | 9, 0, 0 => 0xc03020608000d70c03027a0608000d80c3603020608000d80c03c9020608000d8840c03020608000d80f0c03020608000d8000302060800100d70c0302067c08000d80cda03020608000d80c0302066908000d8000c03020608340d7000c02060800190d70c0359020608000d80c0302090608000d8000c03020800110d70c5b03020608000d8
  | 9, 0, 1 => 0x130c030206080070ccb03020608000d8160c03020608000d80c030206c508000d8000c03060800300d7000c030206001d0d7000c03390206080d70c0302060800110d800160c030206000d7070c03020608000d8000c03020608460d7130c03020608000d80c03028a0608000d81e0c03020608000d80c0339020608000d80c03020608000d288
  | 9, 0, 2 => 0xc0302060800190d8560c03020608000d8000c030206083b0d70c03020608000d5a80cd103020608000d80c03bd020608000d80c0302060834000d8
  | 10, 0, 0 => 0xc03020608000d7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffff000000000007e0007e000000007fc01ffe07f000000000000000001e00000001f8001f87ffffffe00000000000fff00003fc00000ffffc0000000007f80001ffe0000001ffff800000000000000003c000fc003e1c71e1c60071c7381cf371c65ca
  | 0, 1 => 0xff003fffffff00003ffff000e3fffffffffffff8c33ffffffffffffff000000000000000000000000007ffffffe00000000000ff800fc00000000fff9bffc0fe7ffffffe0000000073cc0000003fffffff00000003fe00fff03f80000000787e07c1e0fc7e079f3
  | 0, 2 => 0x1ffffffff83f1f81e7cfffc00000000000039e6000000000000000071c73800f070061c200000003fffffffffffffffffff1c000000000000073cc00000000fffc0ffffffffc01ff000fc07fffffff80000001fffffffffff
  | 0, 3 => 0xfff0000003fffff00003fffffffff80001fffffffffffe0000003fffffff0f03f07c3e0703f0c19fffffffff8e38c7ff0f8ff9e3d000ff000038e000000038e32007ff800000000000073cc0000000003ffff00fffffc0000ffffffffffffff8071c73800f070061c2
  | 0, 4 => 0x380380007838030e10000000001fffce003c1f81e70800000000000000001e0000000000000000071c73800000000000fc000fc000000000e0038e00e47ffffffe0000000073cc0000003fffffff000000003e0703f0c19ffe01ff80000001ffff80001ff
  | 0, 5 => 0xfc000fc00000000ff803ffc0fe71c00001fffffff873cc00000038000380000000003800fff0391ff001f8000000001cf30000000fc000fc00000000f0003f000f80000000001c71ce003c1c01870bf03fc0f00fffffffe00000fc07f8001f80000000000000000000
  | 0, 6 => 0xe380000003fff9c0e7980000007ff807e1fe000007ffffffe07f3fffffff00000003fe000000001fffffff8071c7381cf371c65cafc000fc3fffffff007fc003f0180000000000000078001f8007c3f0003f00000000000000000001ffe01ffff8007ffffff80001ff
  | 0, 7 => 0xfffffffc000e01c0e0180e020471c7fffe01fffff873cdffffffc0000000ff1c718fc6191c7346bfffffff8071c7381ff3f1fe7cee380000000000000e7980000007000070001c71ce07001c7007238e3ff8c00fffe7039e6fffff9400000007f8000c7e30c8000035
  | 0, 8 => 0x3ffc0000e3878e7fe38e31f8c3238e68d471c0073ff00018fc619000006bf80000000000001ff007ff800000000003c3f03e0007838030e171ffff1e01c71ce073ffc71ff2c000000000fc0e0001e0fc0f385fffffff807fff381cf37ffffca
  | 0, 9 => 0x3fc71c63f0060700c18fff807e1fe000007fffe00000000000000ff000003c1f80000001f8001f800000001ff000000000000ff03c03fffff00003ffff018007f8000000000000000000003ffc03f000000003fe00fff03f9fffe1c60071c7381cf371c65ca
  | 0, 10 => 0xe38f0000038e0000e79b8e32007e0007e1fffffffffc01ffe07f3ffc03f0ff000003ffff0000001c7001c0000000001cf30000000fffff03ffffffff007fc003f018007f801ffffe31f8c33ffff8d7fe3fffc00fffe73ffe6ffffffdc700000007007001cf370061c2
  | 0, 11 => 0x1c0001c3fc71c63f180071c01a00000000000000078001f8007c0000000000000003c000fff03e0001fe07807ffffe00007fffffffffffffffc00000ffffc0000007ff800000000000000000000003f03fff000fff003fe00ffffff800000000000000000007ff8000
  | 0, 12 => 0x3c3ffffff07e3ffffff8007ff1801fffce00001fffff2b800038000e38e7039e0e38c395ff1e1fe0071c7381cf371c65caff8f0ff0038e39c0e79b8e32e571c787180000000073cc0000000000000000e38e7039e6e38cb95fffffff800000001f0001f800c
  | 0, 13 => 0xe38ffe3c03fffff0e79b8e3fe5f1c007000000000073cdc7007238e0000000e38e7039e6e00c38438e00007f800001e30c8000000e38f0030038e39c0e7980032010000000001fffce003c1f81e70bf00000000000003fe000000001ffe01f87f800001ffff80001fc
  | 0, 14 => 0xfffffe33fffff9cfffffffffe57ff800e7fe00031ffffe00000d7ffc000000e38e7039e60000001f8001f8000000001c000000000fff00003fffffffffffff03cf980000001fe00000783f00000000003fc000000000000000000001c7fffc78071c7381cf371c65ca
  | 0, 15 => 0xe38ff00003ffc000e79bffff0000000001fff8ff1f8ff3f8fefdc003c00000e38e7001e0e38cb85ffffffff87e07c1e0fc7e079f3038f0030038e39c0079b8032e17fc787f801c71ce7ffcdfff97fb8000380000000003800fff039000000007fffffffe0007ff81f0
  | 1, 0 => 0x1c700003fc71c63f186400000000000001e000000783f00000000003fc0f00fffffc0000000fc07c71e1c67ffffffe1cf371c65cae38f0ffc038e3ff0e79b8e32fff1c7871801fffff873cdfffffff8e3ff8cf0fffff3f9feffffff7f8001f800000001ff000000000
  | 1, 1 => 0x70f00ffc71c63f186471cd1af1c0000001c71ce073cc00000038e00000ff00000039e60000001f8001f800000000000000000001c700ffffc003fff18640000fffe0007e1e1f81f07fff1fffe7ff8e3c38c00e38e7039e6e38cb95fffffff878000001f038000000
  | 1, 2 => 0x3f00003fc00000007fc00000071c787f801c71ce073cdfff97fb8e00000f0000003f9fe0000001fffffffffffffffe0fc7e079f3e38ffffc038e39c0e79b8e32e50007f81ffffffff803fe001f80ff0003f000e38e703800e380390001fe00007ff80000007fffe00
  | 1, 3 => 0xfff00003fffffff0000000000071c7871801c71ce073cdfff972b8e003800000000039e6fff0390000000000000001e0007ff81f0fffffffffc00000f186400000071c7871801c71ce003c1c01870b8000380000000003800e380391ffffe07ffffffffffff8007e03
  | 1, 4 => 0xfffffffffff80000001fe00000783f00000000003fc0000fffffc0000fffffffffffe00007ff8001cf37fffe0000000003ffffffff07fff03ff9fe0007e0000000007001c700720003fc0000fffe7001e0fffff85c71ffc67ffffffe1cf37ffffca
  | 1, 5 => 0xfff00ffffc00000ffffc0000007ffffffe01c71ce7ffcdfff97fbffffc0000e3800039e6e38c800000000078700701e0fc70061c2fffffffffc00063f186400001a8e3ff801ffffe0078c33ffff8038e3ffff00e38e7039e6fffffffffe00007f800001ffff8000000
  | 1, 6 => 0xfff00fc000000000e79b8e00e400000001ffffffff8c33ffffffffffffffffe38e73ffffe38cb9438e00387f800001e30c8e380340000000000000000078000000000000001fffffff803fe001f80ff00000000000003fe000000001f8001f87ffffffffffc7fff9ff
  | 1, 7 => 0x380380f0783f030f97000070001fffce07001ffe0723fffffff00fff0000000ffffc01fffffff807ff8001cf37fffe0000000003fffffff007838030e171c7ff180000000073cc0000003fe0000000000003ffe600000000000000007ffffe00007ffffff
  | 1, 8 => 0xe3fffe3ffffffff0e7ff8e3fe5fe07ffe1e1ffff07fff1fffffff8e3c38cf0ff8ff3f9feff8fbf638e1e39ff800001e30c80000001c70f003fc71c00f186471cd007ffffffffffffff803fe001f80c0fffc0f00000000000000000000000000787e07c1e0fc7fff9f3
  | 1, 9 => 0x3f0003ffc003ff007fc00000181fff81ffffffff803ffffff80c71c3c7300000003c6191c7346a07ffe078000000000ff8007e03ffff0e33ff8e39cfffff8e32e57ffff801ffffff07fffffffffcc003fc00f0ffff83c1f8fffffe7c71e1c67ffffffffcff7fc7dfb
  | 1, 10 => 0xfc0fffc3fffffffff803fffffe7ffffffffffffff873cdc71972bf0003f000000003c000fc003e0000000000000001ff007ff81fc00000003fc00000ffffc0000007fffffffe1ff1fe7f3fdff1f7efffc0000fffc0f83fffffc0f3e607ffe07fffffffe00ff8007e03
  | 1, 11 => 0x70f00ffc71c6300064000d00800007e0000000000001ffe07f3fe3c3fcf0ff8ff3fffeffffbfe001ffff8000000000007fffffffc0000000000000ff803ffc0007ffff801ffffe007ffffffff800003fc00ffffffffc1f8fffffe607ffe07ffffffffe0fffe07ff3
  | 1, 12 => 0xfff00ffc3c0001f0f81c0000067ff807e1fff81f07fffffffe7fc00003ff00000ffc000000003fffffe1c67ffffffffffff1c65ca03fff03c3c0fc1f0001c000300000000001e07e0f87c0e07e1833ffffffffffffffffe00fff03f9ffffffffffffffe00007fffe00
  | 1, 13 => 0xffffc0000000000000000007e000001fffffffffc000000003ffffffff0ffff83c1f8fffffe7ffffe007fffffffffffffffe00ffff0ff3ff8e39cffffffff2ff7ffffffffff81f07fffff81e7cfffffffff0fc0f83fff8ffff3ffff1e1fe7ffffffffff37ffe5fe
  | 1, 14 => 0xffffffffffffc00fffffffff007ff807e1ffffffffffffffe07f3f03fc0000fff003fe00ffffc01fffffff807ff801ff007fffffcfffffffffffffffffffc0000007ffffffffe000007ffffffe07f3ffffff0fffff003ffffffffff9f8001f8787e07c1e0fc7e079f3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffffc96536da8dffe0117e04449252ffc41ffe07f2db666df99d34d6a69f4b00e2c7fc955fd7fffffff92426db01bcfff44003fd24908ffffc9257202497fa4089ffe0012497ffff802db666dfaab6dbdfed30fd2a3ffc71e1c608f1c7383cf371c65ca
  | 0, 1 => 0xdb6ffdabfffffff6db3fffff4e0a2ddfff556db7be0821b6d46fffffffff8892494a0110924a24724911257ffffffe9242249009cffa66fc1ddb6dadfffbfffd7fe7fffffffbbb6dad5f7ff6dbfd8ffffffffaab6dbdfff30fffa3fe492224af87e07c1e4fc7e079f3
  | 0, 2 => 0xb6d99b7e224925280442402891db6ccdbfffffffffdbf9fa5e7ffffd1000dd492422fbff2495c816db336fccf9e7bd34fa78871eb00000001ddb6dad7fbbdb6d76e75d22000aa924841f7de492b9000ff740fdddb6d6801df000fc06db6eeda800000016dbddb6ff63
  | 0, 3 => 0xfff4400220924a58044124804e7ffe6495fffffffffffedb6bb736dbbb6a0f03f07c360703f0c18924cc9033061842cb058778e14492ff48113ef8002492fdf7f007ffa200132820844f3ec4109100002efff00b6dbdc0000db6a37ffffffffccf9e7bd34fa79a71eb
  | 0, 4 => 0x2491125643c03c0927c3c038f1db6ccdbfbbfffef5d3f9fa5e7afae9100055492420fbef2495c8124911255dfbeffe9242249009cfc022fc000820849e083cf00f47fffffff33a69ad4f3ed659d58d249992000000000120302d0c00492004a8000000124980000163
  | 0, 5 => 0xfedbbffeaadb6f7ffcc3ffe8fffdf66495fffffffbffdedb6bb73e008be022249295fe20fff03b9ff0c5f808a082113cf35962560fc022fc088924a5fb083fd80fe5144851823c71ce0d3c9c21872bf02640f2292494bfe20249a087f8045f80000000100004920120
  | 0, 6 => 0xebacc82157fff9c3efbdb6d7647ffb37e1fedb6d6fffffffebff3fffffffaa92494bff30b6da2c7fffffffccf9e7bd3cfb79e75ebfc022fc155249088033e4917905a0005a04449252fd841fa407f3fb6efff8892494a0110924a2476da016fdd8007ffb6da00001ff
  | 0, 7 => 0xdb6eeda8240f01e0c0180f020471c7dffe23efbff8f3cdf7dd7fc0000000660c308586090c31429d75edd608f1c7383df3f1ee7cae384000045041081e7988212207105071023c71ce0f149c700723aebffac55fffe70fbeffffff9400000001100004282000000014
  | 0, 8 => 0x4926648111b6c002492fffd7000e3878e7dc38e31f0c3238e68d45140053aa00018f0410000006bf8045b01112494bff107ff80dc24911257c3f03e0d27c3e038f9f1dfaf1a23c71ce0f3ffc71ff2c9244495d0fc0f02c9f8fc0f3c7fffffffeeffffbd7dfffffffeb
  | 0, 9 => 0x1450914fb871c63e1060708c1afffb37e1fedb6d6fffffffebff3ffd1000ff492423ffff2495c81f8045f81112494bff107ff81fc492ff4bd13ffe522492fffff01ffffffff112492940221249448fffd9bf0aa249297ff30fff03f9fffe9c64cf1c7393cfb71c65ca
  | 0, 10 => 0xe38f0400478e1081e79b8e32207f2557f5fffffffffd49ffe07f3ffd9bf0ff492423ffffb6d5ec1c70c1c008a082103cf35142540fffdd03f776db5a8077c003f01a497fa40cdffe10b2c97ffff853febfffc77fffef7ffefffffffdc70a04208f087103cf370465c2
  | 0, 11 => 0x1c40a1cbb871c63e180071c01a1248892b416817079261f8147cff008bf022249297fe20fff03f80013207805b6dee0000249509fffffffffff6db5affffedb7fb1fffa20011000000402200000003f4bfff066fff297fe6bffffff9b0045b01112494adb007ff809c
  | 0, 12 => 0x24911257c3f27e5f27e3f4bcff8005df58016db4a00001b6d462b8a2c38c11e38e7079e4e38c395ff1e5fe19f3cf7bbef37df65feff8f2ff0478e39c9e79bcf32f571c78718238618c0f3cd451950800000001161863078e66184991b6dddb50501682e1b0001f800c
  | 0, 13 => 0xe38f9e3c47cf3de1e79b8e3ae5f1c3070022c30c60f3cdc7097238e3428c11e38e7079e6e18cb9438e080077041001c30c8208a00e38d0030470c3181e7988232215144cd18abfffce1d3d9fa5e72bf00000022000003fe2024900816da01685d80035bb6da00001fc
  | 0, 14 => 0xfffffeb3fffff9cfffffffffe57ffa20a7fe924b5ffffe492b9d7fff324a99f3cf7a79f66184991f8045f8000000013c105960160fffddb7ffffffffffffff6ffffdb680001fe924847dbf8480a10124bfd2044db6000924bb6dfc01c7ffbc7ccf9e7bc3cfb71c75cb
  | 0, 15 => 0xebaff48157ffd083efbfffff201248892bedf87f0f9ff3f87efdf8e3c38c11e38e7079e6e38cb95ffffffffc7f27e5e4fc7f279f3238d0230478c3981279b8032e17fc797f867cf3defffcdfff97fba008ba000249210fa20fff0391fc955fd7fffffffff527ff81fc
  | 1, 0 => 0x1c70c10bb871c63e186430c50a1248892be1b01a0793f1681e58c002640f009249480000000a007e79f1e77ffffffebef375d65dee38f0f7c478e3ff1e79b8e32fff1c7871823cf3de8f3cdd75977bbefffbdf5fffff3fbffffffff7f8045f811000001ff105b68160
  | 1, 1 => 0x70d00fb871c636186430cd0af1c6041023c71ce0f3ccc309323ef91000ff492421ffef2495c81f8045f81112494b92006db01bc14500b7ea8002f7c10400000dffe499febe5f93f2ffff1fffe7ffdf7e7df99f3cf7a79f6f38ebd7b6dddb50781b0341b038168600
  | 1, 2 => 0x3f4400375249080077c00170071c797f823cf3de8f3cdf7d97fbbed1000f5492423fbff2495c81ffffffffffffffff6fe7fb79ffe38fbffc47cf3de1e79bcf3af58004c81eabb6dad0019e001f80ff92abfa99f3cf7a78a4f3c03d1fffffffe67ffca549adfffff23
  | 1, 3 => 0xfffcc92bfffffffc965124804e7dc797d867cf3debffcdfff977bae99ba0556db630fbeffff5f90d8044d810124941ed107ff81f0ffffffffba69a52e1c66596d91f1c7871823c71ce0d3c9c61872bc0083c0222492957c20eba03b9fffba07ffedb6b5ffff924fe43
  | 1, 4 => 0x369ac9257205b6ccdbfffb6dad7dbf9681e58d24bfd2044fff294924bffffd39ffffe906efffa117dffffffe4024911257d7f4be8f27fff03ff9fe0117e04449252ef841f7c07f3aebffac55fffe70fbeffffff95f7dfff77ffffffefff7fffffde
  | 1, 5 => 0xb6d00b7eec0035adb6d00000b1ffffffff77efbfffffedfffd7ffffffd2099f3c42279f6f3ce880492224af87c0781e4fc7a079e3fffffffeaa49273c144249289baebffa41ddffe0072cb7ffff8038e3cfbd11e38e7079e6f3cebd7fffbb6fffedb6b5ffffda4ff63
  | 1, 6 => 0xfff66fc2658618c9e7dbcf12f400000000cc59652b0c129a62a73ffffffffffbef7bfffff7dffd638e0c3877061843c30c8e38a34249112564340340927c2c038b180000000aa924840019e000b803f00024022249297fe206db01b9fdb77fffffffffffffe7fff9ff
  | 1, 7 => 0x24911256c3d03e0f27c3f038f9f5055750abfffce1f549ffe0723fffffffccfff94a935bffffe47fffffffeefffeb57dfffffff63b6d99b7ffffffffdb7d3e4b8fff5d7ff58abb6d8c1f7df6dbfd0bfe9100077492423ffef2495c8000000000012494a0000249009c
  | 1, 8 => 0xe3ffde3f77efbde1e7ff8e3fe5fedfffebedffff2ffff7fffffff9e7c79df1ff8ff3f9feff8fbf638e1e39f70c3085c30c8a29a211c70f083b871c00e186471cd007fffffffbbb6dad403bf249fc8c0ff740f889249480110000a007f9267faf97e4fcbfffc7fff9ff
  | 1, 9 => 0x2d0003e640035a00650000001a5fffa5fbbfffad127bfffff80c30c1c310000000282191453442036aa028000000000ad8007e03ffff4e33ffaeb9cfffff9e77e57ffffb6bffffff47fffffffffcdb6ffdb5f4ffff83dbfbfffffe7efbf3effffffffffeff7fd7dff
  | 1, 10 => 0xff6fffebfffffffffbbffffffe7ffffffffffffffefbedf7dd7fff008bf020240283c820fe403e000000001112494aff1036d80dc00000001dd249087fbbc9257207ffffffff3ff9ff7f3fdff9f7efffd5495fffd2fa3fffffc9ffe727fbb27fffffffe92efa497e9f
  | 1, 11 => 0x70d00f306184200064000d00800117e0004925280001b6c06f3fe7cffdf3ff9ff7fffeffffbfe00066da8000000000004925123fc0224808892400ff883ffc0207ffffa41ffffe847ffffffff903fffffffffffffffffffffffffe4ffba4ffeffb7f5e4fffe07ff3
  | 1, 12 => 0x924009282c0001f090100000067ffbbfebfffb7f6fffffffffffc00002df00000bdc0000000037fffff9e77ffffffffffff7defde036cc028340d81a0001c000300000000000e0360686c0e0361833fffffffffffffffffb4fffa3fffffffffffffffffdbeffffffbf
  | 1, 13 => 0xbbffc024925200002492891ff244495fffffffffd48db60373ffffffffcffffcbdbfbfffffe7fffffb57fffffffffffffffedcffff6ff3ffbefbdffffffff7ff7ffffffffffedfd7fffffdbffcfffffffffafedfdffff8ffff3ffff9f5ff7ffffffffff37ffe5fe
  | 1, 14 => 0xfffffffffffff5afffffffffb1ffff77f5ffffffffffffffebff3f4bfd2066fff003fe6bffffc81ffffffff77ffdefffbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0fffff6b7ffffffffff9f9267faf87e07c1e4fc7f279f3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 248 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 248 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 248 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 248 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 69
  | 7 => 625
  | 8 => 655
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe65428dde4f6f84fe4c531f4e4c33287dfca0baeded1a7a1d5e8cc24d31d94fbcaad4e53c1813e13b978ca80b820bb3ab7e43eaab6893e44b422a4b6b1ded2e7b1a0bb19ae48bf2aaca79440ab1220e7a1e07b43a1951a429d01546197d678fa97ac487c9677d8fd93b448ee85380cea8344ba6b7aee6e3978bdf46a7198e2ad6489d10e618e4d9d615b11f060851f7d5a06285357a1d9da56f6aaae549fb7ee4e303c22432de64f42333587401d5ec23f45516a3afaed73384c9156369e98473360f5da3022b4692ce0f5b9297fb65025a086ef259638ff2490ac8520c922ba14d380b112dbdb5f123225fb0a17cc2208b288a007b98ee203da5f810108cdc2
  | 6, 1 => 0xfe6ae497f739adcaefc9a159e7640347e759b557
  | 7, 0 => 0x185335d2181c0ca316d9da46155b231b13b0aa69137d159a136dfdc7130fd46b1297dbf81295148f12373fbc12344f22120d0f3e11ded8071198e55d1104bc0410e7060f10d0e741105fae6e0fd0eae90f951dac0eea8c280eda3acc0e657e930df55ab60d95bd550d69f8b30cf315b10c51f0e90bf766050b6823d50b1f9a650a9c659f0a91bd830a6e173a09380fd40918becb08ff05a50891d3ec0857419007f001d1074f5184073ebfe6073101d60703f3cf067b72fa06702c4b0653c13a04c274a204bc7839049def260488472a02f837d302d6b5970285c8da025be68501701e9d01520e1400ddacaa00d3eb2400bd49f700babb9b00957acb00173993
  | 7, 1 => 0x2f3605002f2ce4cc2ee83a8a2d8fa4172d5390b72d3c4e342ce16d0d2cb9b1a42c89e7172c76e7bc2c46766c2bb265cd2ba205482aff62512a9d141729e3487528b5ac2028a985ec27e6dd3527a473212792ed33274327e327085b0226bde4b6265d76572604191425b64e9e255ab8c6254d36b02523cb9b252081eb24510b1c2449b05c23d66c0123c3d3e623aa150623693f0e231151c222ee67972277646121fc0c0b214d3cad20e5525020e38a6120d44a152086e9f02014f6c61f83d1e61e7de7211e107f421cf51ab41cbc460c1caf01861ca7503e1c2ddfdb1bf5e1041bcad3701bbca6341b61e0a31b37b02519a372361935201219011df918c949bb
  | 7, 2 => 0x470492d146a7880d46510cc945d30e8d45be6a7d459003fa449cab7f4490283043dcc8b4428814b9427d6d00420c42fc412b806d4128b858406ff8b64062af313ea6761b3e9706b43e64f3fa3e43a00d3e06d4c33da1925e3d9c9b3a3d6d90453c766e513c3132a73c1464d73bdd40a63bc6ce883b8dcaae3b6fa6533b6da7023a98b8af399a680e399419c3395d73d2393e2975390e57c438b4604b3798d13936e9b4de36d70d0735c8ed59359441ce35179ab533f4f10c33a2557d3347b6d53315346132c021e832607e9c3245056c31ddb2e431d426d3313f2de730ea050630e893b330e2f8b830be633530b02ba73083e3a13032fbe92f81dc8a2f7bea18
  | 7, 3 => 0x61c4ca096176ff9361109d0b6107235260b4ef9f607552795ff81b615fe8db155e5e39bd5e2af37d5e168d085d448e255d2738d75c09abb45bc1c96e5bbbe13e5b5bdba75a2ad27059f643b959c0a235596405e75843081a577cac4657070c4f56996fef566cd1dc564a25305644c5d055601229551bf51d546fb41b5205269551b27c0b4fe2b4ad4f794c924f3dc68f4f29e0d14eff78564e55f4f74deb8f024dab52544da4a55e4d9dd3c94d5727714cc975b84cbfb1264c9e3ebe4c9b77ea4c87408b4bb054c54b4b224f4b49022a4ad4bf8d4a80849f49d14abc49a100fa4982a83a48eba98648d1af4748a7e7ea487f7835483e998a4763d5124740aba6
  | 7, 4 => 0x80b06233806297bd7f7740317f570ff07ebd748f7d2cd0197cf9946c7cea88a37c23a1f97bc7bc8f7b4e07a07b2929c17b1569587a8977857a3c7af9775abe127746b30e77210dc976f458da763e52c0756f97c57355090272ebefca7168e670710d8c1d708d871c703e3a6a6ece9a516e295eb96e0f47026cf2dada6cf2899a6cd6c8606c6033e76b7def1f6b71051d6af397156aef6af06a8d8bfc6a2a681b69fc764669df908669cebe9e69c6793a69c10fb568825ff868333a106808ce9367a26e0d675cdf6967506bad66cbbb606613f98e65a3f96a65961224655ad61764e4a61b646f49c663e0daa3639ff5ea6355735762ccf2c4627a80196200f118
  | 7, 5 => 0x97ac487c979656a29752cf4797332a14971b8fdd96ffd3bf96ec295d96d51fb796cdc567965f42d8957ad503956f33f79430861d9250f5f59113a2ba90faa9728ff1716e8f0439188ef38f198eb24bdd8e112fb38da333cb8da15e9c8d6196138d44168d8d3765298d31ab898c3df0498c384a368ac96ee18aa6c8a88a6c67b389a815928972a068896c9c9e890870db88de689b880948ff87e64047879cb8be868e90528676cf71857d0f5785325e8684948c638494356b848f9194847892e484648dad842f35f4842ce8478418d0d183d55b4e8395fa12834dc40282f8317e82bdd06b82af60f1828bbd5d82649a2082268c018225cf0181ae02be8159c9f0
  | 7, 6 => 0xb57b861fb50de9bfb4c678f3b398956eb374fb76b34acaf8b2de4f3db1ea7882b1e43c6cb17be717b12b8a76b0c05a58b067c973b03607c1b0040d53af607fceaf52cb6aae532b4aadc0bf04ad3ce00bac9d4b7eac52b293ac1fcc24ac124d99abfe9dd5abb50135aafa63baaa5ff9dcaa1d5a1ca92d13a9a84df81ca6f92080a5efcd55a5b70c88a56db6dba4dddfcfa37e9414a29e7d11a2836283a20951b7a1bba7cca13bc272a11191f4a0ab992ea08300a5a05b11ed9f73db939ef5815a9ee8402f9ebf4db09e71833a9dede79d9d66ebda9d5e24d09c5450049c542b6c9afabf3e9abc16a09a552cae9a3e72399a383f6a9a1ae87b98a2e01a97acbdb1
  | 7, 7 => 0xd202a09cd1d9204fd18a5fd0d130158dd02833bad0201f3dcfd87c68cf426a46ce2061b1ce143b7dce135fd6cdd1fc9ccd88a925cd886acdcd679067cd3f3d95cd3d5fe9cc731093cb503a95ca9be243ca413250ca3cff01c9e741a6c9bb2ccdc952a32ec8c49cb4c861f688c84616bcc6b0a363c639282cc5ee5549c5c05a0ac45af3f8c40fef96c30144a4c244f79fc1ef4465c19019f2c1609695c1498822c11c134cc047c27ec03691f8bfee87bcbf9f4a40be47eddbbd816734bd339cbebae5d9d9bab069ccb9012b50b8e1ccfeb8d73c9cb8c5fb2db8adcae5b89f86c5b7dc52c9b7ae08a2b7a1f54db78e6097b777c4cfb60cddb8b5f12616b5a174f8
  | 7, 8 => 0xeba62559eb5b6847eb4332a8eab87239e9f30323e9a35f3de84f7ceae81538b7e7f61a17e74ea068e6be85d3e6b13fbde65905a8e6422b07e5fd3d0de53cb0e6e519b546e4e67999e4cb9d88e485ba91e43dce63e3d9d697e3c57f71e2bad37ce2443485e238abade123dac1e02ea024df87101adf7e4a35df0df2f6deea97d0de8d753adde30552dda7b50cdd1950dedd0386cadbf4f892dbef145fdb57c61adae8fa02da7d8061da208f12d9ec8cf9d969bdaed9653f2fd92f797bd9245769d8c02ba6d82b1f97d7afbafdd7547389d72631afd6e62819d633f60ad5cdfea4d4e71ac7d4a27a0dd46a395dd3e96be5d3bf3db6d39c51fed382c126d28a48fc
  | 7, 9 => 0xffd52eb8ffa4c84dff8e117afeda9194fed634b2fed01455febaaa94fdf39789fde618fefd9c6aa0fcead502fc5978d2fc29c4fafaa106b5faa06856f9b12052f92eead1f90d2aacf8b10098f86e9ce7f78595cbf6c39d6ef5e99d22f5a8419df59009adf4d3bca8f494a606f48dc47df3e928d1f2c921e4f22a66b7f2086d66f1deea0af10f8f43f0f93e04f0efa983f0af8180f06e3af4f01e2c64efc1157eef8b692aeee682d4ee573222ee4b3756ed755617ecd6a87fec0c0acfebe9a055ebbf6fd7
  | 8, 0 => 0x1bfa5e071b7a5e6c1afe2ed51a8a871e19d9378519cec221191da051179e92531795e897168f19c1165c071915d5932115c9f8f41526407d13d5d67113753dcd13741cbf12afea6012859ef012621fea11f56dd811f2fca41134d98b10fb98ac0fc3b1df0f3fa5900f0eb80d0e0815b50dcb36fc0c773f860c61d3620c0d30c80bfe0a830b15f2c70b0609310ab35a530a944c7d0a7c280e0a39349c0a1fa6d609d68ccf09b19a35090539cd08f35af20833f08107db97c807c4f17b074f518406e1b524069910f8068a02260542e9eb053879fc04f8aa7204d926380449746d039fa6b50335e21d02c61e3b025d084f01dbcf08011ae94c00ddf2a30028e6e6
  | 8, 1 => 0x36a4a3bc367490733665029135758c3a353ad8eb3517af4534f24128343d60ba340a2dc332f7a62632ebe777326090e2321af59831f62cad31e4c1ee31cd2cc231caa44b3157935130f8a76830be63352fb4642a2efa42272eaf12402e8161812e4d59812e33970b2de250752dc2dfc42dbc729b2d8fa4172d85324f2d5db3a82c54b4db2b6edaf12b61d0852a92cbe42a709c1529c14690299e18fb298a64c928e43b1e28d33cda28c93b4a281f543527b71d742603f20d254a64ef24ebbc0224b741472406283b23d66c012337f35b22a83ace227957f720e98c7920d53b2f209f67771f233dd11f1de2f31e7b260f1d6cc1251cca14431c726da01c4f9d40
  | 8, 2 => 0x51e8ca485146eedb4fb656414f47666b4ee79c974d60ad1d4d1f0d0a4b8bd0864b7de2204b1a6c944ad6c4c94979bcf248f2133348c49ed0485d335648262bfc479eb2bf479b573f475dbbe84750e8494732c7a14719203d46710d2045f2116544bce07c44a1f9124464ac9d43ce3f714328eb0143007ac44273a13c426ce24241bedf3841a5e61041579f7d4127055140c24e17404f1c0b404bf1994004bb263f6bf1183f3c68383f2081f13ef803273ea9d6383dd5d1c13d79f0be3d4653de3d421e443cecc7523c82caf53c5a87423c1a0eb13b7a38d33ab903833a93fdb639d18c613958a0f3394fb8b4394f079338e13390375cae6736c21e2336b8da2f
  | 8, 3 => 0x694327da6905f1de67fd978d670c27f966a83bea6673a3f36633c4bb65ac0cb865a9e554658d4dec6589e6d0653f8376650d018564fe0ced640b0b2163e0daa3632cf89862fdb38362e4a82462df2e22623d59bb61f6fab761ef8f4561acaf40619d587e616e6cfb615fcb71615cecf961437d3a611f4c9560e2837260800df65faa0f485f9c88fb5f0070025ed814615df356535cd9d4965ccd19515c4f4d0e5b9300ff5b642e405ab1743c5aa362225a718fc25a659f51586cdc5d5843cc145709eed657071c3856f6dacc56cab36256bc14ea55ca6f1f54faa4b654e7127f54acda40547a381d53af9a6d53a138d5536d36bc52d9dbb35288adbf5259d3f6
  | 8, 4 => 0x7cc8d37b7c5b23ec7c5139427bf5a68f7be7163e7be224367ba151157b9511f57b71e4607b34b1e67b0689127a915ed17a7d51517a73dcc57a72d5957a4f051779fcbc3979eed83c79e8677d78dc266778bbf1df789c2ad67761408c775fe21d76f5200b76ccd572769239d87656ba3b757993917506df3b744b2fc67432ac4a73f5bfea723112c2716e180b712eded37124643070c409cc709f29e0709007b36ffb47d66ff842d26efb5b9c6ecbe70b6e9f6f316dc9ac696db13d6a6d9071996d7021b16d097f346ce1db266c6fb5386c3fb0cc6c0355d96be59fe46bdfc9916ba28d866b6945db6aa615616a49ed7c69f4777369a020e96992b6f76990f250
  | 8, 5 => 0x92251e769222e77090bdf752904481bd8f7e85b78f7b7f1a8e8a72468e6174548dbb17a38d7050208d6196138d217f1f8cf9d90f8cf5db518cac0e998ca426748ca08ee28c564a1f8bfe1f158bf9ac1f8b313f378a80765f8a59084f8a31c075896c9c9e887fc317879cb8be873e452386ca8c49862c0e7885f394f385e9baae855fe176848e7339847d64f5847427a6845f52cd84515c628418d0d183a7510f838f1173834f78638335bccb82bdd06b81a96b4a81825f168166b812813494a080f867438065600a805cdfa17fd0a08c7fc58d287f4e6f717f3218677edfe1557eb1fcf27e66cd0b7e29b6107e1a41d17e1902957df89e587d7af2fe7cd1c313
  | 8, 6 => 0xaf18598aadb40031ad2b887fac03c689abfe9dd5aba938e9ab8343f3aa8f5ebaaa83b7faaa57ed2baa179779a9dcb0daa9167427a87d0737a854886da8249728a7d6ccb2a7b45779a7451c10a69ea38aa6132c8fa4219285a3bc95ada31aba40a2856c09a1f93924a1b7ccb9a11191f4a08a9f8fa0580e3aa02f27be9ea809f79e937c8b9e7fde839e2ebeaa9d99e6009d7dd3be9d74f3089d1eedb49c2db8489b2729919af4a6149a6fb1559a64342499e605dd9980045f9953801d980b9786973ed5bb971576b396d0746a96c7ac3d96bfd52d96207c3895dafd7595a5e4029579d74f9510fdda93ed392e92e0a5cc92b76c1d9292db56924c0e4492271bc3
  | 8, 7 => 0xc6961c3bc5d12534c5b466f5c56e85b2c520b378c4fea445c404d970c401c7bcc3b2d527c397ce49c35c2706c2f82f95c2838668c25b793ec24ca125c24a4dcbc2054b3fc1c961a3c1a17268c1905420c1162fb5c0b1d38bbf203be4beaa9bedbe9151c1be46a967be3cff8dbe137c31bd29a123bca76cc7bc99bf6dbc61b383bc493651bc1bf5eebbfe3380bbe65413bb73ec4ebaf6b536bac7e909b9a9397fb91526ddb8fca74cb89f86c5b787051bb777c4cfb6b87180b68da774b54ee1f2b4005fd8b3a73663b398956eb36f1e86b359fd8cb34acaf8b30751c1b2f317fab288bb04b1c03c6db1b9b89cb1835a13b0def860b0ba412eafb0ccd5af3dcd76
  | 8, 8 => 0xe052c65fe02ff8c6dff6d8e6dfae7212df752a01df632782dec9a6b6de2301cdddcd7784ddcd5c28dcdb46dbdcae7700db22e5a3da40aaa2da3e4308da3bba91d9ce1a0cd8a058a1d85ec19bd7202886d70629ebd6d9413cd64c5e49d6416443d5a17579d56e1b5dd54d50f2d4faffb6d4e71ac7d4950c5cd3360f72d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed170931fd1300d07d12c9509d0a58c92cf3c511ccf2bfc21cee4c0d7cdfdc547cd2c68a3cd087d4bccf7257bcbf8a2e1cbc2a3a1cb56f0a8cb4cccc0caff024acacc134fcaada87dca247a61c9dc7472c93813c2c88e04d1c8056c20c7b2b977c78ef939c74fc98cc749d4ecc6ff1725
  | 8, 9 => 0xf98822def98187cef9305a69f8213c27f7e6f7f4f6b1a46cf6775773f65a6128f589f083f50052a3f4ea3e47f4d53b27f498f3c6f4985f28f4063ffcf3f7ad9df3b5d1abf3481209f2d2750bf2a17b2cf284aa95f2721ab8f2355aabf1b3c92ff1585dc2f110d2ecf0fd7c3cf0cb414af0ca0198f0af7675efced22eee43f5cfed4cb68ced407379ecdca221ec49cb77ebbf6fd7eb94363ceb6e52dfeb387d72ea52f08fe9b0e5b2e98d012ee92179cde90c618ae7919837e7484ecae682d354e605e7c2e5b9d19ce5b3348ae548998ee4f1973be48b24f7e42de242e3e7eb29e3db6be9e39c45fae2b31bb3e28d7487e2699555e1daa23be1b418c1e18cd7c5
  | 8, 10 => 0xff4ee851feb4916afea82cddfe02d276fdcbb131fdae81a5fbb07c3ffb8c9ad2fb7f6cb6fb443382fb10db2cfaea3f8cfad91c3efa8ae9a3fa15893b
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4cd087d4bc2f82f95b2f317faaa179779a31aba409222e7707b9511f5586cdc5d475dbbe83f2081f13d421e44343d60ba31caa44b2eaf124019d9378515d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc2060000000c00050818000000400180208000000180000003801001060000000a0040441f100a903054c020300180206d82048132a601018000000240980406c001880c0000000b00122038298040658054819b0a0901800c01056c02a406980548198005101c60c1206c49804061a30080c0000000058c0203
  | 1 => 0x6001c40795300810000a08380105103001022080032041c0007083800121040001420e0004840c0003083000151060002c20800054410000308200006107000042060005841800010830000e1040002420c0050440c0007083000151030001420c003044180000004000121070001c2060000841c000b08380016103
  | 2 => 0x35440c004a881800801060020020800100418000508200002104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x184888420046801e34505103868c1628209021c0880e182840608080
  | 6, 1 => 0x2204131610680040470c240468b08482041010812183428d020468c
  | 6, 2 => 0x72a10714
  | 7, 0 => 0x20610a426351a242647193480f9a2e6499c3c74e1b3468c922c60b96
  | 7, 1 => 0x4abce2e34b4b133c3561956a80931a94d19524d29a50692914e6d325
  | 7, 2 => 0x2e70c9e4a358ac429cc80407901a38699b11a812ab3c3591962c0ea5
  | 7, 3 => 0x288b9e247129962346846479ba91ab14172cd95a24ad532e6011a1e
  | 7, 4 => 0x3864d233c4d2b9324c6a83234e992ec8e2c60c86817068d172ed0692
  | 7, 5 => 0x609499a2674c9730a0b8d32e06a13c4d2973890d361a9589e1a35925
  | 7, 6 => 0x3858e3938f041e021009034e4981767919e6e34d3a608509c4c352ba
  | 7, 7 => 0x588d81002fc29d266098d32c599d6eacf0d7c951103ef520d388538d
  | 7, 8 => 0x325c6a480c89ab6cc8f1c2694b923c346b94a8c99e469cc9c68649a5
  | 7, 9 => 0x6a998254eecf17327a0842c4c91334ec9a114d091c26850285aa0f2e
  | 7, 10 => 0x3204c8d4c698196e952391a954ab18e219c60d9a0d388a1251a94d41
  | 7, 11 => 0x26bdb8d0234ba52e0469960799a76e70d0d3cd1c991ad8817744cd19
  | 7, 12 => 0x3c84c9a1a4de0d3500c96249408132049c132206a12e3571702b8b99
  | 7, 13 => 0x1a8cf1c766521739012a502c12ba3a6578d469068d38416993e5c6ae
  | 7, 14 => 0x6e212a53ac94c0387cc9034a1aa638662163035e19330209e3cb5c9b
  | 7, 15 => 0x234b256294e0d2704b903a959a65ca4cba0269d874e357a64c35d1e
  | 7, 16 => 0x6a499906e7961e3e790a04ef13a2025e0905ce988d3c9069c6c95da5
  | 7, 17 => 0x1a6499c1a05a342e35d161a052bc645d8361acc21e26b9cb82e9592b
  | 7, 18 => 0x1ae49a50868c0d1ae102f42dc9811a84cb73c64d134a691333e04d99
  | 7, 19 => 0x241634e3c20946991a6959b34e0d2d
  | 8, 0 => 0x706959a38360362068d19385cc993ce5b9e3270e1c34940991ae182d
  | 8, 1 => 0x1a040a534346a538a4d194a70d1966d4f26387929e3271c9a3884c9c
  | 8, 2 => 0x5c7929e48e46993c0469938b92193cc0e1c02352a58278d253c65da1
  | 8, 3 => 0x326599932b4d1c4a64c971a6c6993c78d1a2e70f01325d29c3278e0d
  | 8, 4 => 0x1a7069c4ce4e1a2e34e192e64c9c3c70f193c352b03478d458064f40
  | 8, 5 => 0x1ae57c102f20b052ecc1976692a56a94d2638c4e19320529c3879790
  | 8, 6 => 0x1a792172c68f192cc0f3c3278cac5a70f0d4a64f9b3cdc6993c7989e
  | 8, 7 => 0x4c686b71a64d013c88f196664e1944659993e68f1934c8f1e5ce4c99
  | 8, 8 => 0x380600d5664e1e349179a40692995258f0102786af1a9cc992e8d2b5
  | 8, 9 => 0x1a7201a34806991ab0ca538797b43c35e1a34ccd1e70f0e256278e25
  | 8, 10 => 0x78b4c996464e3b36c971c3c7cd9e5864d24306909a387cf193c64e21
  | 8, 11 => 0x3c651251a69d993868c933e34f1734646813c34f253280c9c3278d1c
  | 8, 12 => 0x3294cb33468f1c40a4f137064d204ad4ca63c95d9c6864e1c8278d25
  | 8, 13 => 0x3274cb7345cf1a3434e2c1acd0a232b0d2056c46994ac4c192c9cf1c
  | 8, 14 => 0x346cd303c74f133c5cc933c7898d4a68e233c79919386529a64b8834
  | 8, 15 => 0x3294c9c2670d392cd809a32352a74a85ca54a8cc9934c0f192e6941e
  | 8, 16 => 0x4a94e191ad0e0d30dcd1a3270c9c323511932946a84ae159c4e6869b
  | 8, 17 => 0x487919732d929a38651b1825981d3278e1d3264d4638e0f193c94c99
  | 8, 18 => 0x5870c9a32c91963234f283cc601c50dcea54274ca52e7923c5888f19
  | 8, 19 => 0x38ecf1a34dd91e56706995094c99327111a3264e1a34646a538a13a5
  | 8, 20 => 0x71a361a7209c6c84c961a70e1c
  | 9, 0 => 0xe1c3470d193864c993268e1e3878f1a3264f1e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 6 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 7 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 8 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 57 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 57 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 491 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 491 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 449 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 449 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366920876793138689441043744555008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [15, 4]⟩, ⟨.or, [14, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_103120__k11_aux

theorem PEqualNP.Outside.V_meta_103120__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920876793138689441043744555008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920876793138689441043744555008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103120__k11_aux.upper, PEqualNP.Outside.V_meta_103120__k11_aux.lower⟩
