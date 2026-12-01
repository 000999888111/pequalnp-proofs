import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111233__k11_aux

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

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcf00000c0c00000fcf00000c0c00000fcf00000c0c00000fcf00000c0c00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffcc00cc00cc00000000000000ffffffffcc00cc00cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfcf00000e0c00000fcf00000e0c00000fcf00000e0c00000fcf00000e0c00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffee00ee00cc00000000000000ffffffffee00ee00cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffccc0cc00fcf00000c0c00000ffffffffccc0cc00fcf00000c0c00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffeec0ee00fcf00000e0c00000ffffffffeec0ee00fcf00000e0c00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 22), (14, 30), (18, 22), (20, 22), (20, 52), (26, 30), (26, 58), (28, 30), (28, 60), (36, 52), (38, 54), (42, 58), (44, 60), (46, 62), (48, 52), (50, 54), (50, 58), (56, 58), (56, 60)]
def r1sG : List Nat := [6, 14, 18, 20, 20, 26, 26, 28, 28, 36, 38, 42, 44, 46, 48, 50, 50, 56, 56]
def r2sG : List Nat := [22, 30, 22, 22, 52, 30, 58, 30, 60, 52, 54, 58, 60, 62, 52, 54, 58, 58, 60]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [30898938065942, 55096280487476]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000aaaa0000aaaa000154015401540154028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00f83f98e7881bcd9ac67
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff50fffffce78a7bdfbacef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 74), (26, 58), (26, 90), (32, 96), (34, 98), (40, 104), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (64, 96), (66, 74), (66, 98), (72, 74), (72, 104), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120)]
def r1sG : List Nat := [10, 26, 26, 32, 34, 40, 42, 42, 48, 50, 50, 56, 56, 64, 66, 66, 72, 72, 80, 82, 82, 88, 88]
def r2sG : List Nat := [74, 58, 90, 96, 98, 104, 58, 106, 112, 58, 114, 58, 120, 96, 74, 98, 74, 104, 112, 90, 114, 90, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [90375141870176, 90272465313866]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4d7b0e5f
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28002800280028002800280028002804040404040404040404040404040404a0a0a0a000000000a0a0a0a0000000141400001414000014140000141400020002000200020002000200020002005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x318c7398c6d7003ff1f07c1800063ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad73b9ced7ad7ff5f07d194a563fff5bd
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (13, 29), (14, 30), (15, 31), (18, 22), (19, 23), (20, 22), (20, 52), (21, 23), (21, 29), (21, 53), (25, 29), (26, 30), (26, 58), (27, 31), (27, 59), (28, 29), (28, 30), (28, 60), (36, 52), (37, 53), (38, 54), (39, 55), (42, 58), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (48, 52), (49, 53), (50, 54), (50, 58), (51, 55), (51, 59), (56, 58), (56, 60), (57, 59), (57, 61)]
def r1sG : List Nat := [6, 7, 13, 14, 15, 18, 19, 20, 20, 21, 21, 21, 25, 26, 26, 27, 27, 28, 28, 28, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57]
def r2sG : List Nat := [22, 23, 29, 30, 31, 22, 23, 22, 52, 23, 29, 53, 29, 30, 58, 31, 59, 29, 30, 60, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 52, 53, 54, 58, 55, 59, 58, 60, 59, 61]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [62788482635322, 23206567745053, 30898954902806, 23309244308788, 23309747625238]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb3b9d8994522d55317e82c14
  | 6, 0 => 0xf61649e1d43a869fb749d50ab03b1c5f5c6222725a785beb4df67c84272ba4ae
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000f0f0f0f0f0f0f0f0ee00ee00ee00ee00ffff000000000000ff00ff00ff00ff00f0f00000f0f00000ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00ff00ff00ff0f0f0f0f0f0f0f0f33333333333333330000ffff0000ffffffffffffaaaaaaaacccc0000cccc0000ff000000ff000000ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x892105876515432105
  | 6, 0, 0 => 0x87610f687310e687360d683610c68796106b8736168736a068732106
  | 7, 0, 0 => 0x8736106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc00fffe0003cfe0f9fc03b01f01cffc0000000f03f0ff01c00000e0f800f33c1e07bccaaa19e56
  | 0, 1 => 0xfc0f00fe3ffc301f060f0cc3e1f84003ff0001ffffff19e560f0001e060f0000ff000fffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffa5fcfebfffda3b07f41cfffff94900fa3f0ff41ca5fcfebfff5f33c5e2fbccaaa39e56
  | 0, 1 => 0x5c0f00be35a03014000a0cc3a1d040000000000fffffbdf565f33c5e2fbfa3f0ff41cfffff94900
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe92497e1b91fed18a7eb8b5269904ec93e51fe3b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(9, 73), (10, 74), (11, 75), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (72, 73), (72, 74), (72, 104), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (88, 89), (88, 90), (88, 120)]
def r1sG : List Nat := [9, 10, 11, 25, 26, 26, 27, 27, 32, 33, 34, 35, 40, 41, 42, 42, 43, 43, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 64, 65, 65, 66, 66, 67, 67, 72, 72, 72, 80, 81, 81, 82, 82, 83, 83, 88, 88, 88]
def r2sG : List Nat := [73, 74, 75, 89, 58, 90, 59, 91, 96, 97, 98, 99, 104, 105, 58, 106, 59, 107, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 96, 73, 97, 74, 98, 75, 99, 73, 74, 104, 112, 89, 113, 90, 114, 91, 115, 89, 90, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [89305711790688, 91376288686154, 96873947482442, 56192454451258, 62789608169530, 91505137705033, 90340798974304, 73852421487200]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x940fb1f
  | 5, 0 => 0xe5fdbf90a9507935729cc1e33ab84d8728ca7545
  | 6, 0 => 0xd717d1f4cd1a0691ca5e17e692263c097c12de16739f5dad61c9809d6145fd4c6119fd63569c0c2d41e4e9c020203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c00000c0c0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f00000f0f00000f0f00000f0f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f000000000f0f0f0f00000000e000e000e000e000e000e000e000e00c0c00000c0c00000c0c00000c0c0000f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0000000000000f0f00000000000000000000f0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000f3030303030303030303030303030303f000f000f000f000f0000000f000000f0f0f0f000000000f0f000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef000f000f000f000f000f000f000f00
  | 0, 2 => 0xf0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0ff0000000f0000000f0000000f000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0ac000c000c000c000c000c000c000c00f0f0f0f0f0f0f0f0f0f00000f0f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x3590c0552086028d090814683980a3288805
  | 6, 0, 0 => 0xa8ca821986821a8061a2643018654248061a081301a432a080619511301870410c061bd043018a8219c0619486681865419806
  | 7, 0, 0 => 0x65410c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e0780f000f019866ccb2acdffc00ffc00f81e0780f3ccf600000fffff0000000c03e0ff1e0000f000f0fffff0000000
  | 0, 1 => 0xffc0000fffff00000ff1fc7f0fc0f00e1f87f0c3309e0380f0000f800000ffc00001f87ecfbeeffe0380f03f0ff
  | 0, 2 => 0xfffffff003ff003ff07e0000f0000f819866fffffcd00000003c0f6fffffffc00f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e1785f3ccf6398e6ccb2acdffc00ffd40f85e1785f3ccf695655fffff506a9aad53e0ff5e0005f140f0fffffaaebfaf
  | 0, 1 => 0x95400ffd40506a9aa00000af154550ac0f00a1e87a0c3309eabaaf53f0ff95655fffff507f9fedfbeeffeabaaf53f0ff
  | 0, 2 => 0x5514050003ff002bf07ea800f5140f8bdef7fffffdd4a128553c0f6ffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x821714f2
  | 6, 0 => 0xdf0605d77dacd9be60d528e8595bf14b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 22), (10, 74), (14, 30), (14, 78), (18, 22), (20, 22), (20, 52), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 112), (50, 54), (50, 58), (50, 114), (56, 58), (56, 60), (56, 120), (64, 96), (66, 74), (66, 98), (68, 100), (70, 78), (70, 86), (70, 102), (72, 74), (72, 104), (76, 78), (76, 108), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 116), (88, 90), (88, 120), (92, 94), (92, 124)]
def r1sG : List Nat := [6, 10, 14, 14, 18, 20, 20, 26, 26, 26, 28, 28, 32, 34, 36, 36, 38, 38, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 50, 56, 56, 56, 64, 66, 66, 68, 70, 70, 70, 72, 72, 76, 76, 80, 82, 82, 82, 84, 84, 88, 88, 92, 92]
def r2sG : List Nat := [22, 74, 30, 78, 22, 22, 52, 30, 58, 90, 30, 60, 96, 98, 52, 100, 54, 102, 104, 58, 106, 60, 108, 62, 110, 52, 112, 54, 58, 114, 58, 60, 120, 96, 74, 98, 100, 78, 86, 102, 74, 104, 78, 108, 112, 86, 90, 114, 86, 116, 90, 120, 94, 124]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [77163824560736, 28983382651926, 77164225126474, 101353814122548, 55371158394420, 61685865275450, 55174329144890]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 6
  | 6 => 65
  | 7 => 34
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc8ffec42aebe9da2573827a24e5e7f472dfd644223a0e713
  | 6, 0 => 0xfba30329fb8257c8fb022fcef14685faf0caa90fef1d8f74df4eefe4de441b76d935c62ed53f521ed3864eabd37497c9ccbbaca8c4481111c00f77b2bd6a906fb9965a73b98c1234b6213bcdaffe837bae5a0ed7adb1ba19abe7c392a7c69533a419e3219de31a8996551587950589cf944b43918870eb767ebd19ab7853b01477c76deb74da41bc72d87951721a0e6b718be26f6d2ecc82661446856309d9c15e9aa0925de9309559c88df7572f81a6556cd20e5204903b4f2827404235f0ab365b9890321fc6b131349e7b2f2285752cc3c1982c0bc92f2863fb7d24ddc689233de51b1fd30ae51c041e2e17bcb809136f458b0b71c0cb0794ed70017b4d0d
  | 6, 1 => 0xfdfd1678
  | 7, 0 => 0xfb022fceef1d8f74df4eefe4dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1be7047f6a95904f9a6db65159f0900429ea5623e989b57019629d1cc91edaff88ed5037677c76deb7435522363fab46e635d6ed160b05f564900c2cb45cf79b544996c48407e18383b20f4e134e3af232ebb9d352cdfff61183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888800008888000111100001111000011110000111100002200220022002200220022002200220055555555000000005555555500000000aa00aa00aa00aa00aa000000aa00000141400001414000014140000141400002222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0x2222222222222222222222222222222354455445544554455445544554455446aaa80002aaa80002aaa80002aaa800050505050404040405050505040404040aaaa000088880000aaaa00008888000141414141414141414141414141414142aaaaaaa800000002aaa80000000000055005500550055005500550055005500
  | 0, 2 => 0xaaaaaaaa00000000aaaaaaab11011101110111011101110111011102aa800002aa800002aa800002aa8000055005500550055004400440044004400aa008800aa008800aa008800aa008801414155554141555541415555414155540002aaa80002aaa80002aaa80002aaa80000000000000005555555555555555
  | 0, 3 => 0x88008800880088008800880088008955540001414000015554000141400002aaaa2222aaaa2222aaaa2222aaaa22255445544554455445544554455445544aaaaaaaa88008800aaaaaaaa880088015401540154015401540154000000000002a802a802a802a802a802a802a802a85050505050505050505050505050505
  | 0, 4 => 0xa0a00000a0a00000a0a00000a0a000155555555555555555554000155540002a802a80220022002a802a8022002200555555554444444455555555444444448888888800000000888888880000000155555401555554015555540155555402a8000002a8000002a8000002a80000011551155115511551155115511551155
  | 0, 5 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a150015001500150015001500150015002222220022222200222222002222220054540000545400005454000054540000aaaaaaaaaaaa0000aaaaaaaaaaaa000155540000000000015554000000000002aaaaaaaaa802a802aaaaaaaaa802a8055005500000000005500550000000000
  | 0, 6 => 0x155555555555555551111111111111112aaaaaaaaaaaaaaaaa802a802a802a8055555555505050505555555550505050aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155554141555541415555414155554142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555555555555555555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10d30501442ca140524808101442021c0510218501440c20405
  | 6, 0, 0 => 0xd20a3d7018010d68a0406004348481018040434a059600d201617018010d20a5806004548281018034920a0406010108281458010d2815006004348287018010d4ca040601010d2811580108481440601010d20a3d8010d38a0406
  | 6, 0, 1 => 0xd20a057018090d20a8c06004202051018012284a04060042c8281018010d281800600434a05f018010d0811406004788281018034a0595c06004748286018010d2023c0600435c285018020a0515c066c434a04501c034a0455c06
  | 6, 0, 2 => 0x434a3d9018010a045440602ba88281018010d0586406029368281018010828f44060103482815d8010d2019c06004201611018010d2853c06004988081018010d94a0406004341158018010d20f6006004342059018090434a1406
  | 6, 0, 3 => 0x434a18501803480815c0600434a059018010d0ca04060042020460180108281440600434a045018010db8a0406004221081018010a05944060043482ad018010d20a3c0601010d202058012a202040600434e28f0180108b0a0406
  | 6, 0, 4 => 0x4043480586
  | 7, 0, 0 => 0x10dcc828101c498d20a040712234828101c43482813c0701010d20a0584c8d20a040710d23128101c4348281440790434828101f010d20a040710d20a06301c4348281640710d70828101c4348bca040700434828101843482811407
  | 7, 0, 1 => 0x434a04501ab10d20a040700434828f01843482b6040710d20a05701c010d201600610d20a04601c4348a0a040710d22128101c437520a0407a4434828101c010d2020406d0434828101c436a20a040711d34828101c03482815c06
  | 7, 0, 2 => 0x434a05901801082814406
  | 8, 0, 0 => 0x10d20a0406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x383b0e0000e400e0003800039000000006600e3800001fffff000f03c0700003e033000000000c600383b0e66c8e7fffffe00000000
  | 0, 1 => 0xfc7c4f19937183f1f13c7fcdfeeffc007f8003fc0000e001e3c00d038007f8000e4330cf001e3cc6d000007f8000003c0f01c1fc0f8e
  | 0, 2 => 0xfffff800003ffc000e0019b038ffc000700003f83c0f000198038ef0000706603e3b30ffe01fffc6f003ff807ffc03c00001ffffffff
  | 0, 3 => 0x383b0e00c804730001fe000c60ffc3b7fe6cbfffcefedf9ff2f9f000007ffffce3bc0f01c1fc00000fc3f8f80fc1c4cf30ffe1c3392
  | 0, 4 => 0x33c007f8000e43ffffffe000ff000000707f00e380e0edfffff39f000000e66c8003fff01fffc0ffef0000700003e03ffffffe67fc71
  | 0, 5 => 0xfffff8078f31b700c0001f80f8e038000e6600e7b3e00038000ff0ffc007ffffffc000001fe000000f03c07fffffe3800001c1fc0000
  | 0, 6 => 0x3ffffe399b239fffffff07f03e3b30cf1fffffc6dfc3fc707ff3fbfffcf1ffe3cffdcfb3f0e7efbfffffffffffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5797b1e66c9efd5e040788907b551149146601e3aa9a9bfffff940f13c9747f03e3b320408aa14cf55797b1e66c9efffffff2556b20a
  | 0, 1 => 0xa8684e19936103e5f37d7fcdfceffc107faa53fd732cf08be3ccfdffc107faa53fd732cf08be3ccfdaa6a6fffffe503c4f25d1fc0f8e
  | 0, 2 => 0x55959000001afd565e4599b07bffd81076aa53fd7c4f2551dc078ef1149746e03e3b32ffe8bf7fcff003ef8055ac02800000daa94df5
  | 0, 3 => 0x68320a00c80c7bb041fea94df5ffd7b7feedbfffdefedf9ff2fbffb7effffffff3bc4f25d1fc0b0a0ec368b80fc1c4cd30f741c3302
  | 0, 4 => 0x334005d0200c03ffffffffffffff13c9747f03e3bfffffffffffff020221e66c8403fff65fffd4ffff1000742a03e12bbadbae67f871
  | 0, 5 => 0xfffffebfdffbff44d24d1f80f8e579591e6641eff7e040faa94ff5ffeb6fffffffd6a9001fea94940fb7effffffff3a80a01d1fc0900
  | 0, 6 => 0x3fffff7ddfb7bfffffffd7fafe3bbbefbfffffdfdfdbfd76fff3fffffcf1ffebcffddfb7f3efefbfffffffffffffb4a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 55 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 55 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 55 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 55 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 24
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfba11f5bfaa842a3e0379701cf097fc5cbfa0de6c9dcc0d1a44baa919c7740ca98e58ac4989b570192c0d0b08d5c9d228bcd310f8329b9df7829dace66e4770a4900c2cb47d0e34d3238b51c20b6c2f51f376cbd15f839c614e06d240114de3f
  | 7, 0 => 0xffa47019ce630649c4b9451aafb03a389eb586be8a8e20287d9312506b3ea2115f4485972faee1db27880699
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x400008000000000000000000401000000000000000000000000000000000000000000002000040000000010000000004000000001
  | 7, 0 => 0x100002000040000000000000200000000080000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 65 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 65 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 34 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 34 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (9, 73), (10, 74), (11, 75), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 22), (19, 23), (20, 22), (20, 52), (21, 23), (21, 29), (21, 53), (25, 29), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 30), (28, 60), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 100), (69, 77), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 73), (72, 74), (72, 104), (76, 77), (76, 78), (76, 108), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 90), (88, 120), (92, 93), (92, 94), (92, 124)]
def r1sG : List Nat := [6, 7, 9, 10, 11, 13, 13, 14, 14, 15, 15, 18, 19, 20, 20, 21, 21, 21, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 66, 67, 67, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 76, 76, 76, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 85, 85, 85, 88, 88, 88, 92, 92, 92]
def r2sG : List Nat := [22, 23, 73, 74, 75, 29, 77, 30, 78, 31, 79, 22, 23, 22, 52, 23, 29, 53, 29, 89, 30, 58, 90, 31, 59, 91, 29, 30, 60, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 104, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 112, 53, 113, 54, 58, 114, 55, 59, 115, 58, 60, 120, 59, 61, 121, 96, 73, 97, 74, 98, 75, 99, 100, 77, 101, 78, 86, 102, 79, 87, 103, 73, 74, 104, 77, 78, 108, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 116, 87, 93, 117, 89, 90, 120, 93, 94, 124]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [93678925668404, 93661547795997, 48774105484128, 93678491802902, 56192253124666, 78268048498762, 101461443286602, 91444605503840, 101353830965556, 28983399488790, 93575311922717, 62789671870522, 101353095121248, 93652621353545, 77164241969482, 30903249810454, 93661549565492]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 12
  | 6 => 151
  | 7 => 724
  | 8 => 517
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf5da66d1f122b20de630f743b348fee58cacc4628aff73d86fe36453607557255de0ec62595b6a1d39c38e9d1fac9df0
  | 6, 0 => 0x6f2ace976e429ebf695f58f567fc944667b553d066c8c2b3656c6a5f626e760560993c645fdc88e85a74356b5818673f540e400652616e885164a3b94f828ed94e4d42784b0544ed4aa5fac048d366fe4871570842c31e7240cf6af03e4314313c8f49153c2d25dd3bd974523bc2e1743adc59eb3ad69e4139e9a5c53607c31f35ea11a833d8c03e2db2f07e2c30d99229021a742869864f25f9be63243a279322640763221e16f921378f70206f75b41dde851e1d7b9eeb1ca7590f1c62f8a41a781b5617f6bf5a17e2cd7f14bcc1df12483b000f71c42d0e5bd0df0be3e03b0a4060120863b3ff06b4c6d0065000ee0645593103eb20ac02eae9f9022aa825
  | 6, 1 => 0xd88192fbd8587106d833a914d5af3361d3a0bc42d17fd4a5cdb522c6cbdd043fc9439cb4c8af0178c86872e6c405e489c292d5ecc0bffa09bece6184be7f4daaba5d81d2b8c443e1b5a5cd0eb461ca33b2ea3b2cb0b9bd7baf1ebb04aeecb106acea3d17abf0c0e1abc28b4bab326287aab41244a5edc968a51131a6a46f69069f43e4c09e5d5d379abcffb89988c66b977d9be1970795099595dd9f929c4c05924bf6668ffe184d8cdb9e198c7de18b8be4b7da8bbd712a8ba635cb84e8e3e6835097b881ecfdb57fac09407f87e1a37d97460d7ad7727479f0eaeb796e947f789afcba77cc19e6758f651e75190c137341870570a76c157009635a6f5b1094
  | 6, 2 => 0xff2d3127fe46a99ef97212d2f9317988f8d22f5bf80c42edf7f5a189f3765b33f151f458f0c07036efd9e8adef8673c7eb71d44ce9c1e7f7e81c4b53e8106a64e7ac0757e704dad0e6b08319e5cd3bb1e42fb8f1e3d62c65dd4e67a4
  | 7, 0 => 0x13093ac912d43c9012c994d31164664f11427efe112d10cb10ffcc9c10fa4001107ee1450fa57d720f1eed950efd1d8f0e9ae28d0e977a600e6fa2b50e657e930e4917a70e3120a60e150fb00de4d8cc0d634f9d0cf472090c72c9d30bbba5cf0b4e86960b4507a70ae790840ac3c2f00ac27edd0a606dbb0a35e04f091053d108b4d95c087b508f0877c898085d631f083dc174082e292d07f0224907afb533079798d60778739c075b52c506e6a5af06a874ac05ec455c05b5f86d05936841049c212e047e33be044f8bc203d8d982038237f102ed7fe902c62f3202c0323a0285c8da01c0a2e7018444850104198300ed565700b040de009cca1d005c8f53
  | 7, 1 => 0x2b4bddb42ae907422a71b0ff29ffda8d29c92c4f28e7344628a985ec2879f2b527805611272ca48627081a1826dddf6726d21f0125d7aa5325c134f6259602d1258993a22559c8a3254128a7252dcab1251c576523daaaca23a126b0234d7525233bb58922ee679722bed46022776461224692d0221dd0b4210ec14920de174e20c11e662086e9f0200418631fb56d7a1f83d1e61f5c86281f0d534a1efb0e661e6a2cb51e40eba91e22fe391e0400751d54a8761cbc460c1c9b82401c98c68b1c67affa1b4ae3291b1bdf051ae00c811a3cd7d119f6988819011df91885cd54172286eb16e0664516af9674165ad6cc15e7beba13cca60e13675ed81361064e
  | 7, 2 => 0x422a4e42421a610e41e127b141551bd74128b858406732c93fd297383f8ec7693f2e5e1d3ec585cf3e60d2653e4b1ee13e2400eb3df1af803dbcd7213db3300b3d6d90453d45f12b3d2edc593cf23fa03cd70c963c40632e3c26095c3b4f2ebc3af7f12a3a12801f395d73d2392b66a4390150a338fb62d737246ae436b1bf2b368c4a3b365c1b03354c3743352a871634c0a98033a2557d3352c396330d7fb4328181fc327dfa0532607e9c32593d7330cb4cad3096061d30166e862fd41c552f591bec2f4f3ae72ebf4c122ea2529b2e5b0b2a2e1cd4c82e08965c2dd1e7c02db23faa2d3c4e342d2404f52cc663a72c98fdbc2bb276332ba14e5f2b895bc0
  | 7, 3 => 0x533f520a5300cffb5275974e523ac7af521abe45520bfec051d91ac9510e3f3a5100fc8c502950cc500b2b29500047f24f52bb704f475a144ef101be4e2ccf5f4e04f6154deb255e4db234114daf738d4d6c88044d5e94d14cafc42b4c4c2cf64c0247bc4bec6c984be9b81f4bdef1464bd606374b4a51b34b0544ed4a7a9e7b4a50ca294a394cfa49dd75b7488435bb48471d16483e998a47ea74944776b23b472b46ac46eb99b4467018b6466de1674643079e46401453462bb23746168c2a4611317c45f90d0d45f52fd445553f884537fad144e90a1544c3d0ab4417dafc436df6ca434e2aa442d1484942943b9b428bfec1427382b7424d1e5142308009
  | 7, 4 => 0x708c04e0705a60a2700a19c56f18b6bf6efbebc06e93a4626e6c0d696e3b7b5f6cfe579d6c30ddd46bd7c96d6b5c883c6b40a50a6add04ea6a7750716a70e4696a5d6d8d6a09992e69d17f0b69a3cd4069944ca769745b96690c891668cee2c268bb24ff689060b36885b8f667d199da6770f194673f4c28661cab1863e67dd562f2ad8e6205ebd861b207b260927ba8606b45c55fa1511e5f5351005eb4d85a5d94d46e5d557ca95d378f395d2251fb5cab9ecd5bfa40e15bcfa0de5aa9b1995a18f8a0594ce2995830b5a357efe95c574a2e1a571f67065596417f54b18e32549a8550549072755476faa35462dc1653d021ab53a4f4655392541d536a91e2
  | 7, 5 => 0x845e76be83fe0d7283b573f683b3d10983517c8582afd579828287ca8215a08081c1eef581a401858168d1ec80b0623380acc0b2801ede117fbbfeb07f6653577eaf71887ea358697e8e2aa37dd0fff87d76847c7d65569f7d475ee27cd4847c7c5a822b7c09507f7c06d0a07b7c66037b4e07a07ad042277ab94d377ab75ba979fba61679f6d08479a807f87911f3f07907e91678c338dd78a92ffc78756459783dceec77919002776d562d7713c9a176f2570576e2099a76d65419753cd87c74ca009b7480cfe873f1e25e7332ee94730b2b2e727c228272562a0c721be5d971f0a60171b223f271a4de58713c407e7131f8f070dab2b3709c30a47093c980
  | 7, 6 => 0x998c1a009982f66d98d7655998a7d2229886f9ef9856b995984822e49841accc9823d74397462e2196e4dc7b95ae6ec995a69de295a3c70c94750ca2936090b09329b46892da636592cbdb9a92a543ce9248a4349247986191e919b9916abb3b913362cd9113a2ba90e9361a90d4fcc88ef38f198eea1bbb8eb62a0d8e8f31768e6ecb168e4095808e09cf738d96acd98d61ca3b8d321c798cd964bb8cadea3e8c5bedf68c4661908aa9e6148a891d648a3541e589f3052f892ffc6e892a42ff88e230d888b31da2886bd39d884a06e7883da61f883a1e28880948ff875cc5a7875bae168715f0ed86e9adc2868b433b8644c27a85c7d2a28543150a848f9194
  | 7, 7 => 0xb20a6775b2050e1db1c24a7fb0c7f7c4b0b93c27afa095e0af489187ae6d698aadcaebecacabc3d2ac9d4b7eac132a3dab74cbc3ab339e1aaaf7b587aa9420a4aa908ed3aa5056b2aa06d6bfa9f31830a999d69aa98b533fa92d2baba84c7657a833fadca71f4004a6eefa16a681b707a66ecf14a537e67ba5037e37a30fcab5a2c9a55ca2af6169a28f9fb3a1bba7cca1996e1ba14c6bb9a0fd57dfa0fb21b0a0c6f477a0c698b2a020cf0b9ff826e09ed032089e5494c79e26c4749e0341399dede79d9dba3eba9d2c109c9d16fe069cdb8c079cc6dd299cbc98229cb6c4159c8253ef9c811ab29c2a058a9b196dfa9b0d9c679a552cae99c3a88c998d9e2a
  | 7, 8 => 0xcbaf31f0cb529d26cb37e1d1cb214f4fcad31befca8e7499ca3cf40bca0ae725ca0578e5c98e3e2dc94813a0c945605bc8f9ff40c85e9510c7b4df4bc7acca24c76e04fac6adc326c67ed741c654369ac61e73d1c59c36dbc56630fac55a2346c5330afec5321e52c47e3942c3aba13ac39c7124c398714fc1d8c557c1ae50e5c11c134cc047c27ebfcc71d9bcb49530bc8f5deebc346a2ebc2d3522bbe8989fbbc864ccbb70eca8bb144307bb0557aaba0d184db9e16fceb94cd0e8b9375b9fb874fc83b84159ecb84044e4b78e6097b75f0935b64e9fcbb5e996d6b55bb435b5582c3eb5438b37b4098ec8b3e5304db272050ab2433ca9b20f071eb20d161f
  | 7, 9 => 0xe5abbc3ae575d4bfe485ba91e453c108e3d9d697e3aa4360e36cade1e2ecde1be1ab3b5ce062fcdbe02ea024dfdd4bbcdda7b50cdd455094dd17d239dc16dd87dc05a8dadbf01d07dbbbd8b2db57c61adb503990dae8fa02da222d67d9ec8cf9d969bdaed944bbf7d6cb5601d600bbaed600ba5dd40d082cd3cffe8dd39f0defd33e7a6bd3208cfbd2deebe0d2bf91f9d275bea4d2665c2ed24c4994d2218c4dd202a09cd1f036bad1d9204fd1a91410d17fd4a5d0cf9e62d066fb3cd0563805d04b88d9d030d76ad02833bacf363497cf188632cf007eb0ce2483ecce143b7dcdefde81cde4a846cd274301ccab3dd9cc709eafcc478247cc3ff22ccbc5e90b
  | 7, 10 => 0xf9bc3bd3f9b12052f9573119f9335969f8d54773f8aa079bf86b858cf85763bff7f60feef7ec2881f76914c4f75b0221f73acc14f71b6b13f6f0d14df6bee892f622c0f7f5e99d22f5aa601df4f61812f4cad83af4ba3161f494a606f4920bdcf48dc47df48c562bf2f00546f2437fedf23e7812f1efce62f1eb37aef19ff405f117b025f0d9db14f0b3f493f05a6807ef538f17ef241b62eed6e28bee9f484bee587d50ee232b98edfdd0efedb1d2a7ed8889f2ed853575ed003f12eca9b022ec1a5c24ebc656c8eb50b2f4eaec18d4eab87239ea9cd0eaea2a57a9ea14b0c9e9d2a346e8ce0b23e8c36366e7c94e67e772088ce74bdd42e668c321e5c35f4f
  | 7, 11 => 0xfff9a920ff7f6ccdff797c13ff3a73d5fee102d9fe8e9fb3fd9b6b34fd58f673fd44abd8fc7440fdfc67ec09fc5978d2fc015feffbc92630fbc6e395fb5e3d05fb48fb2efb3a3182fb1b8d44fa6d2ca9
  | 8, 0 => 0x23c8f7f1239cfdf3237cdf752337f35b22643afd211ed87820e76f1520d44a15209f67771ebe6d631d29cf891cf51ab41c92f1f71c21cf931ac0a6871a80a4a91a69146e19cec221194af0fa191da05119056fde17e236e61795e8971783eafc168f19c116410bfc1526407d14e4c638144d75e413d5d67113741cbf1344524f12afea6012034bf411f56dd81133706110fb98ac10cf47f7100673930ebc67fb0dadfa5a0c5d09e50c3965cf0c0d30c80b0609310a944c7d0a7c280e0a1fa6d609362f25091c8009090539cd089092cb0833f081072f7f9a04d926380455b23904372296039fa6b502c61e3b02364b0c0207384501203cb5011ae94c00672439
  | 8, 1 => 0x45f6b3fe45ec0c41454ab35b44a1f912431145a44210a9cf41bedf3841a5e610416b83fa41579f7d4129e34b4127055140bb7374404bf1993fa2db913f3c68383d4653de3cecc7523c47a3c83b6409d3394fb8b4392c4c5d379bce51378e462f3758d8c13665029135d682b2351f4ba534a6bbf3348ca9593415ef49337f06c13271372f31b11721316461b03158e5f73157935130f8a76830dfb2f8306723462eeb9d9e2ecb0af82d8fa4172d85324f2d137bb42c54b4db2c07c3d52b1fd4852b18875c2a134ad929cf964b299e18fb28e43b1e28d3e30728c93b4a28c111d327dc96a027b71d74251245d025050bbd24582c84243a279323d66c0123d4433c
  | 8, 2 => 0x5fe8db155fdbcaf95f9c88fb5f09e6af5e76f40d5e46c38d5e10b92b5df314645d2251fb5cf92bd15cd9d4965ccd19515c6d87de5c09abb45b9c324c5b104e755ab1743c5a4f1bf45a3189ca595bcad858d9d41758afec95587c40115843cc1456d70d6f56cab362566fec935628883b55b56957555817c9551c322b54faa4b6536d36bc53580fea52f4ce4052d9dbb352d7e4e852c74340529774c25288adbf528823fa5259d3f651e8ca4851b693ab5193eedc4fd860234f18773d4ef8d9b44e0283ef4d654bd94d5b0f1f4d54562f4d2c78994d1f0d0a4ceeee9e4b7de220493fdda948ecdfec48c49ed048812873479eb2bf4747e7a84729fcca462e36a1
  | 8, 3 => 0x7b560a617b4f81ea7b34b1e67a7d51517a4dbe1a7a4a86af799058d578bbf1df78684b4e7824a8177761408c775fe21d7718055976f5200b769239d875ae762f7579939174b531aa744b2fc6739aba4d72f0848b712eded371246430709f29e0709007b3702538917014b70e6ffb47d66fdfd4706e9f6f316ddf9bf86dd35ccc6ce1db266ccba2d86c7230226bc50eb06ba28d866b6945db6aad1ab569a020e968cac9576845dcd767f4ec4c66a00faf6696369666337e2b661c891c65cf86ba65c297b665a9e55465a3f96a6589e6d0657e3cb162e4a8246256236e6252acaa623d59bb61c4ca0961aab76f619d587e6182ff0961437d3a610435b360de9ed7
  | 8, 4 => 0x9d88b8ae9d5b548d9d4346a79c8471599c5f7a039c2db8489abe4f199a6fb1559a412a469a1ae87b99f3538199e605dd999d40fd984fc93297c1956c97a08bf0971b78fa96bfd52d95f6170295a5e402948b205493ef512a93ed392e92e0a5cc924c0e4490f3b9b09016997d8fd5b8278dbb17a38d7050208cf9d90f8ca08ee28bf9ac1f8b313f378a80765f8a59084f8836d17687d44ae6878bfb77869920c38679d8ee863e8dca84554d6183f51b858379858d82912c53815e91d781544ac580f8674380a4cea980761e00805cdfa17f4e6f717eb1fcf27e6cc9217e439ce07e29b6107dbe67387c6652a27c5b23ec7bf5a68f7be224367b71e4607b699484
  | 8, 5 => 0xbceb6dddbc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584ba09eb20b91526ddb8a6039ab87c35b6b7f3667ab77b7096b6e81122b55cf615b4e46663b4ca53c9b4c678f3b3a73663b36f1e86b359fd8cb3294770b2eae545b2aee19fb270e6dfb1969067b1835a13af29480eae97cbcaadb40031ad512624ac88f15aac857047aba938e9ab8343f3ab5143c1aaab0016aa2928b5aa048108a9167427a8836763a81a4110a7b45779a7a34756a7451c10a69ea38aa6132c8fa5979a20a54897d8a53e5d47a4d49b60a445f1fca3bc95ada390573ea2dc573ea22ad984a1f93924a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9e80c2f39d99e600
  | 8, 6 => 0xded08536de1a2cf5dd999779dd2676c2dcae7700db9cc1d4db22e5a3db1011a3da67937eda117184d9997548d980a4dad92f797bd8bf007fd76b586dd7575791d744e4e4d714b7dfd6324223d5d1d8d7d5a17579d56e1b5dd46d5c29d4289873d3e96be5d395ba5ad3803890d303e22ad2cc32a8d220727dd1f2a976d1d1994cd18f0176d170931fcf7e006acee4c0d7ce88a557ce077de0cdfdc547cd6a2309cd1d64afcd1adb1fccb1442ecc69665ecb9ed109cb64243acaa8a944ca6f605dc8ddcc02c871ab81c7b2b977c74fc98cc749d4ecc665ab70c4c3a943c397ce49c23db30dc1c7c6d9c0b1d38bc0847af0c01f313fbe9151c1bdadf2e6bdab94d2
  | 8, 7 => 0xfc566e63fc53be82fc278b8cfbd7cab9fbb7c077faea3f8cfa8ae9a3fa3b72c5fa15893bf9cf5244f9305a69f855826cf8213c27f7e6fda7f7705476f6ba45b7f65a6128f5d284e5f50052a3f3a764faf3481209f2d80fa1f2510bcaf2355aabf1551f9cf09436cef062e301efd70c9eefa22a00ef463ff4eef0d408ee936416ee4e9137ed407379eb9a0147eb9773f1eb937f53eb6e52dfeb629153ea5ac554e9b0e5b2e98d012ee87f2d23e8083267e7ab06f8e6c9add1e60659a2e6004226e5b3348ae5947c78e591dc4ae5443967e5439b84e4ee52bee3c899bae39c45fae2699555e1b418c1e152439de0197569df632782df333469df3041e7deea97d0
  | 8, 8 => 0xff42f187fe751494fe1aa226fdae81a5fcfd74c7
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eaa83b7faaa179779867a875885e9baae823aeeab7be7163e4d8b8bdc4328eb013d421e4436c21e23343d60ba30be63352efa42272a92cbe412859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffffff00ff00ee00ee00ff00ff00ee00ee00cccc0000cccc0000cccc0000cccc0000ffffffff00000000ffffffff00000000f0f00000f0f00000f0f00000f0f00000ee00ee00ee00ee00ee00ee00ee00ee00cccccccccccccccccccc0000cccc0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ee00ee00ee00ee00ee000000ee000000f0f0f0f0f0f0f0f0f0f00000f0f00000ff000000ff000000ff000000ff000000fffffffffff0ff00f0f00000f0f00000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee00ee00ee00ee00ee00aa00ee00aa00
  | 0, 2 => 0xcc33cc33cc33cc33cc33cc33cc33cc33eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaff00ff00ff00ff00ff00ff00ff00ff00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0000000000000000ffffffffffffffff3333ffff3333ffff3333ffff3333ffffffffffff00000000ffff00000000000011ff11ff11ff11ff11ff11ff11ff11ff
  | 0, 3 => 0xff00ff00ff00ff00ff000000ff000000fcf00000f0f00000fcf00000f0f0000033333333cccccccc33333333ccccccccffffffffaaaaaaaaffff0000aaaa0000ffffffffffffffffffff0000ffff0000fcfc0000fcfc0000fcfc0000fcfc0000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 4 => 0xffff0000ffff0000ffff0000ffffffffffffeeeeeeee0000000000000000cccccc00cccccc00cccccc00cccccc00ff00ff00aa00aa00ff00ff00aa00aa00ffffffffffaaffaa0000000000000000333333333333333333333333333333330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff0000ff00ffff00ff0000ff00ff
  | 0, 5 => 0xcccccccccccc0000cccccccccccc0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000f0f0fffff0f0fffff0f0fffff0f0ffffee00ee00ee00ee00ee00ee00aa00aa003333cccc3333cccc3333cccc3333ccccffff0000eeee0000ffff0000eeee0000
  | 0, 6 => 0xffffffffff00ff00000000000000000000ff00ff00ff00ff00ffffff00fffffff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ccccffffccccffffccccffffccccffffffffee00ffffee00ffffee00ffffee00ee000000ee000000ee000000ee000000ffffffffaaaaaaaaffffffffaaaaaaaaeeee0000eeee0000eeee0000eeee0000
  | 0, 7 => 0xffffffff0000ffffffffffff0000ffffffff00000000ffffffff0000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0fff00000fff00000fff00000fff00000f0f0f000f0f0f000f0f0f000f0f0f00011111111111111111111111111111111ffffffffee00ee00000000000000000033333333333333333333ffff3333ffff
  | 0, 8 => 0xffffffff00000000f0f0f0f000000000ff00ee00ee00ee00ff00ee00ee00ee00fefe0000fefe0000fefe0000fefe0000ff000000ff00ff00ff000000ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffcccc3333cccc3333cccc3333cccc3333fef00000fef00000fef00000fef00000f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 0, 9 => 0xcccc0000cccccccccccc0000ccccccccffffffffee00ee00ffffffffee00ee00ff00ff0000000000ff00ff000000000033330000333300003333000033330000ffffffffaaaaaaaaffffaaaaaaaaaaaaeeeeeeeeeeeeeeeeeeee0000eeee0000ffff00000000ffffffff00000000ffffffff0000f0f00000ffff0000f0f00000
  | 0, 10 => 0xcc00cc00cc00cc00cc00cc00cc00cc00cccccccc33333333cccccccc33333333ffffffffeeeeeeeeffffffffeeeeeeeeffff000000000000ffff000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ee00ee0000000000ee00ee0000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0e000f0f0e000f0f0e000f0f0e000
  | 0, 11 => 0xffffccccffffccccffffccccffffcccc00ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ff00ff00ff00ff00f000f000f000f00033cc33cc33cc33cc33cc33cc33cc33cc00ffff0000ffff0000ffff0000ffff00ffccffcceecceeccffccffcceecceecc
  | 0, 12 => 0xcccccccccccccccccccccc00cccccc00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaa00ff00ff11ff11ff00ff00ff11ff11ffffffffffffff0000ffffffffffff00000f0f00000f0f00000f0f00000f0f0000
  | 0, 13 => 0xffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00ffffffff00000000ffffffff0000ffffffffffffaaffaaffffffffffaaffaaffffaaffaaaaaaaaaaffaaffaaaaaaaaaa00000000550055000000000055005500aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffccffccffccffccffccffccffccffcc
  | 0, 14 => 0xfefefefefefefefefefefefefefefefeff11ff11ff11ff11ff11ff11ff11ff111111555511115555111155551111555500000000555555550000000055555555ffffffffff00ff00ffffffffff00ff0000ff00ff55ff55ff00ff00ff55ff55ff11001100110011001100110011001100fffffafaaaaaaaaafffffafaaaaaaaaa
  | 0, 15 => 0xeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaeeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaaffff3333ffff3333ffff3333ffff3333ffffaaaaaaaaaaaaffffaaaaaaaaaaaaf0f0fff0f0f0fff0f0f0fff0f0f0fff0fcfcfcfc00000000fcfcfcfc000000000000cccc0000cccc0000cccc0000ccccfffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 0 => 0xff00ee00ff00ee00ff00ee00ff00ee00f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0eeeeeeeeeeeeeeeeee00ee00ee00ee00ffffffffaaaaaaaaffaaffaaaaaaaaaa00ffffff00ffffff00ffffff00ffffffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeecc00cc00ff00ff00cc00cc00ff00ff00ffffff00ffffff00ffffff00ffffff00
  | 1, 1 => 0xf0f000f0f0f000f0f0f000f0f0f000f0ffffffffeeaaeeaaffffffffeeaaeeaaeeeeee00eeeeee00eeeeee00eeeeee00ffcc0000ffcc0000ffcc0000ffcc0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffff0000ffffffffffff0000ffffffffff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000
  | 1, 2 => 0xffeeffeeeeeeeeeeffeeffeeeeeeeeeeffaaffaaeeaaeeaaffaaffaaeeaaeeaafffffffffffffffff0f0f0f0f0f0f0f0aaffaaffaaffaaffaaffaaffaaffaaffccccccccccccccccccc0ccc0ccc0ccc033ff33ff33ff33ff33ff33ff33ff33ff0f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000
  | 1, 3 => 0x11551155115511551155115511551155aaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccccccccccc0c0c0c0f0f03030f0f03030f0f03030f0f03030ccccccc0ccccccc0ccccccc0ccccccc0eeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaa
  | 1, 4 => 0xffffffff11111111ffffffff111111110f0f0f0f0f0f00000f0f0f0f0f0f0000cccc000000000000cccc0000000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffaaaaeeeeaaaaffffaaaaeeeeaaaaccccccccccccccccccccffffccccffff33333333222222223333333322222222eeeeeeee00000000eeeeeeee00000000
  | 1, 5 => 0xeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0aaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff0fff0fff0fff0fff0ffff0000ffff0000f0f00000f0f00000ffff0000ffff0f0fffff0000ffff0f0fffff0000fafa0000ffff0000fafa000000000000ffffffff00000000ffff0000ffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 1, 6 => 0xffffffaaaaaaaaaaffffffaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ffff0000cccc0000cccc0000eeffeeffeeffeeffeeffeeffeeffeeff00000000ffff000000000000ffff00000000fcfc0000fcfc0000fcfc0000fcfceeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
  | 1, 7 => 0xffffffffffaaffaaffffffffffaaffaaffffffffaaaaaaaafafafafaaaaaaaaa0000333300003333000033330000333300000000000000000000ffff0000ffffffff0000ffff0000fcfc0000fcfc0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffff0000fff00000ffff0000fff00000
  | 1, 8 => 0xff00ffffffffff00ff00ffffffffff33333300333333003333330033333300ffffff00aaaaaa00ffffff00aaaaaa00eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaa00000000111111110000000011111111ee00aa00ee00aa00ee00aa00ee00aa00ccccffffccccccccccccffffccccccccffff0000ffff0000ffff0000f0f00000
  | 1, 9 => 0xffffffffffffffffee00ee00ee00ee00eeeeeeeeee00ee00eeeeeeeeee00ee000303ffff0303ffff0303ffff0303ffffff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ccffccffccccccccccffccffccccccccffffffffffffffff0000ffff0000fffffffc0000fffc0000fffc0000fffc0000
  | 1, 10 => 0xffffffffffffffffffffffff00000000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00ccccccccffffeeeeeeeeeeeeffffeeeeeeeeeeeeeeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaacccccccccccccc00cccccccccccccc00ffeeffeeaaaaaaaaffeeffeeaaaaaaaa
  | 1, 11 => 0xffffffffff00ff00fff0fff0ff00ff00aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeebbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff33ff33ff00ff00ff33ff33ff00ff00
  | 1, 12 => 0xfff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0fffafffaaaaaaaaafffafffaaaaaaaaa11111111555555551111111155555555ffffffffffffffff0000000000ff00ff33333333333333333333000033330000ffffffffffccffccffffffffffccffcccc000000cc000000cc000000cc000000
  | 1, 13 => 0xffff0303ffff0303ffff0303ffff0303ffff0000ffff0000ff000000ff000000ffffffffaaaaaaaaff00ff00aa00aa00ffff0000ff000000ffff0000ff000000ee00ee00aa00aa00ee00ee00aa00aa00ffffffff33333333ffffffff3333333333333333000000003333333300000000ff00ff00ff00ff00fc00fc00fc00fc00
  | 1, 14 => 0xaaafaaafaaafaaafaaafaaafaaafaaaffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ee00ee00ee00ee00ee00ee00ee00eeccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccff00aa00aa00aa00ff00aa00aa00aa00ffffffffffffffffffff000000000000
  | 1, 15 => 0xffffffff00000000ff00ff0000000000ffccffccaa88aa88ffccffccaa88aa88ff00ffffff00ff00ff00ffffff00ff00ccccccccddddddddccccccccddddddddf0f00000f0f0f0f0f0f00000f0f0f0f0ffffffffccccccccfcfcfcfccccccccceeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaff00000000000000ff00000000000000
  | 2, 0 => 0xffffffffffffffffff00ff00ff00ff00eeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeaf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc0000ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000fcfc0000ffff0000fcfc0000fff00000f0f00000fff00000f0f00000ffffffffffffffffff000000ff000000
  | 2, 1 => 0xf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000fccccccccccc0ccc0ccccccccccc0ccc0ffffeeeeaaaaaaaaffffeeeeaaaaaaaafefefefeaaaaaaaafefefefeaaaaaaaaffffffff00000000fffff0f000000000eee0eee0eee0eee0eee0eee0eee0eee000330033003300330033003300330033
  | 2, 2 => 0xff00ff00ff00ff00ff00f000ff00f0000000ffffffffffff0000fffffffffffffcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0ffffffffffffffffcccc0000cccc0000ffff0000ffff0000ffff000000000000000000ff000000ff000000ff000000ffaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffeeeeaaaaffffffffeeeeaaaa
  | 2, 3 => 0xeeeeeeee00000000eeeeeeeecccccccc88888888cccccccc88888888ccccccccccccccccccccc0c0ccccc0c0fcf00000fcf00000fcf00000fcf00000ffffffff00000000ffffcccc00000000fff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaea
  | 2, 4 => 0xaabbaabbaabbaabbaabbaabbaabbaabbfe00fe00fe00fe00fe00fe00fe00fe0000550055555555550055005555555555ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc0000000000005555555555550000555555555555
  | 2, 5 => 0xff00ff0000000000ff00ff00000000333333330000000033333333f0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00ff000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ffccff00ffccff00ffccff00ffccff00ffff0000ffcc0000ffff0000ffcc0000
  | 2, 6 => 0xffffffffff00ff00cccccccccccccccccccccccccccc0000ffffffffffffffffeeeeeeeeeeeeeeee0000ffff0f0fffff0000ffff0f0fffffffff0000aaaa0000ffff0000aaaa0000333333ff333333ff333333ff333333ffaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffff
  | 2, 7 => 0xcccfcccfcccfcccfcccfcccfcccfcccfffffffffffffffffccccccccccccccccff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000333f333f333f333f333f333f333f333f33303330333033303330333033303330ffffffffffffaaaaffffffffffffaaaa
  | 2, 8 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fef0fef0fef0fef0fef0fef0fef0fef0eeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeafff0fff000000000fff0fff00000000033333333ffffffff33333333fffffffffcfc0000f0f00000fcfc0000f0f00000
  | 2, 9 => 0xcccccccccc00cc00cccccccccc00cc00ffffffffffffffff00000000ffffffffff00ff00ff00ff00ee00ee00ee00ee00f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3000000000000ffff000000000000ffffff00ff00ff00ff00ff00ff00aa00aa00ffeeffeeffeeffeeffeeffeeffeeffeeffffffff00000000cccccccc00000000
  | 2, 10 => 0xffccffccff00ff00ffccffccff00ff00f0fff0fff0fff0fff0fff0fff0fff0ff000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccffffffffffffffff3333333333333333cc00cc0000000000cc00cc0000000000ffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 11 => 0xf0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ff00ff00ff00ff00ff00ff0000000000ffccccccffccccccffccccccffccccccffffccccccccccccffffccccccccccccffffffffffffffff00ff00ff00ff00ffffffffffff000000ffffffffff000000000f000f000f000f000f000f000f000f
  | 2, 12 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0ffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f
  | 2, 13 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fffffcfcfffffcfcfffffcfcfffffcfcff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffccccffffffffffffcccc0303030303030303030303030303030300000000000000003333333333333333ff00f000ff00f000ff00f000ff00f000ffffffffffffffffff00ff0000000000
  | 2, 14 => 0xfffffffffafafafafffffffffafafafaffffffffffffff00ffffffffffffff00fffff0f000000000fffff0f000000000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000
  | 2, 15 => 0xffffffffffffffffffffffffaaaaaaaaf0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffcc00cc00cc00cc00f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffff0fffffff0fffffff0fffffff0ccccccccccccccccc0c0c0c0c0c0c0c0ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc
  | 3, 0 => 0xcccccccccccccccccccccccc00000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00000000000000000000ff00ff00ff00ffff00ff00f000f000ff00ff00f000f000ffffccccffff0000ffffccccffff0000
  | 3, 1 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00ff000000ff00ff00ff000000ffccffccccccccccffccffccccccccccffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffff0fff0fff0fff0
  | 3, 2 => 0xffffffffffffffffffffffffcccccccccccccccccccccccccc00cc00cc00cc00ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x9810060202a810060209001422030102800a0401814200050203c0405002810060e050014080d0101400a040602c140950200c100100280c040503801408060181400a040180802005
  | 6, 0, 0 => 0x20642a0b05025832200c028120060c8601410038018081b0c0080a0060205406020280183203010280e006020300602050018081f0185014006020543c0a04801832150c0243a006020702a03050018081b018081400602068300205001808190c05c1200602054061600801808150185002006
  | 6, 0, 1 => 0xf80c140903801808190c0a8140060205430091480182a03008240e0060207c060104801808280c00814006020641a0205001808190c008140060206430080080180818010884e006020640c1811001808190c008142660c860040503801808190c0084a0060206448180508d808190108842006
  | 6, 0, 2 => 0x20646a0205001808190c028200060206430021a001808330c0c814006188442a03050018081907808140060c8600422038018080318008140060206430021780180815018b80a0060a80c280503801826040c008142760981032060c02985a190c00858006020ac040a13801826040c80814216
  | 6, 0, 3 => 0x20541e1402801808190a8f41426602064060a080018083c0c00814006020644818050dd80803010c81400602064760205001808190c020140060205406051d001808190c008143960986430020501d808150182470006020643002050dd80815068500a0060200c14091b001808190c03814006
  | 6, 0, 4 => 0x20648c1805001862040a80c0200602018300a13801808450c008140062200c14090380180802050844e006020640c0a1080182203050248600602054304204801808190c0142000608854060911001808410c0081400608854800a0480182a03050247e0060a86014091f00180819018080a006
  | 6, 0, 5 => 0xc008142703801832060c0280e0060206430220800183202050840e0060206430022600180819030f414006258442a03050018081501928140060206406021100180819200081400624854300a0480180004018080a0050207c760a04801808191580814006188103e0305001890152382812006
  | 6, 0, 6 => 0x98103218010158081f018244400602064300209001826040c860141060200c02092180180844018281200627064305205001808480c00814006020a02a1805099826040c80c040a6020643002288018081928008140060c84430020500180803010280a0060a80c9e090380189c192686014006
  | 6, 0, 7 => 0x20f0b60a04801826040a80c2805602054064f0480180828030601400602054061409001808190306014006020640c1805099808190c024b40060206014092c80182215018501400602064b0182b801832150c158120060200c2805218018aa040a80c0a00602150060205001808190c008a6006
  | 6, 0, 8 => 0x20641410108018c2540c008140060200c040a13801808190300c140060887c060a048018081901028c0006020647a020500185a1903060580060217c3002028018321805024bc00602174300a04801808030a0080a00608854060104801808190c008020060206430022e001826040c86004226
  | 6, 0, 9 => 0x818010144e006020640c18028018081901014420060206014101380180818010d04e00602030060a048dd808190c028c4006
  | 7, 0, 0 => 0x102a180a0884e00700010326b0a860440070001032150c028d40070001032150c028d20070001032680c008140070001032150c05014267000103218180081400700010321405084860070001032150c19c1200700010cc1805024ca007000c42a180509c0e007000102a18320284e0070015408190a828420070001032150c0b80a0070001032150c18c4a007000642a180a0140e007
  | 7, 0, 1 => 0x64221501828120070001030140510c4e007000103215068501400700010326b0c028860070001032240c028ae007000c40815018280a00700010e0190a8601400700010de150c0c01400700010dc150c014120070001032150c058140070001032150c18c14007001b432150c028120070015408150c0284e0070001036150180412007001b008190a860140070001032151282442007
  | 7, 0, 2 => 0x102a0305024f20070004c62040c854060a70001014091090c4e00700010f0190c008140070001032151206044007000c432110a860140070001032770c008140070001032760c05014007000102a18128244e0070001032150c028ea0070001050150c0501400700010321505084e8007001cc081912060140070001032150c028e4007000102a09110844e0070001032150c028e2007
  | 7, 0, 3 => 0x64300a408240e0070006c2a03050240e007000543418050240e00700011001f0c028120070001032240c02886007000c408480a860140070004c083c0a860140970001032150c1fc14007000102a180509ce800700010361f01828120070001032150c1f81400700010fa1501828120070004c087c0c854300a7000102a7b050244e0070004c08190a8ec14097000b432153d06012007
  | 7, 0, 4 => 0x102a2b0a0284e0070001032150c214140070001032151582444007000541803050240e0070001032840a86014007000110018050250600700011000c05024420070004c08190a850142170001032680c050ae0070001032150c029040070001032150182874007000102a181a024f2007000103218050246c007000102a0d050244e00700011000c0c050140070004c08190a860040a7
  | 7, 0, 5 => 0x102a030a0c0140070001032890c028120070022032150c02812007000642a18320280e0070018422150c0281200700010321520024440070001032150c0505e00700010322b05024860070001032870c050140070004c08150c050142770004c081935854300a70015408190a8f414007000b432150c050580070001032682b824420070001032150c02470007000c408190aa1814007
  | 7, 0, 6 => 0x10320304888860070015432150c0280e007000103215078501400700011181501828120070001032150c014740070004c081505024422770001032150c0b844007000642a180a0880e0070001032400502486007000b432151602442007000103215458284200700010d0182b8244e00700011141501828120070001066190c00814007000c408540a80c140070001036150c09412007
  | 7, 0, 7 => 0x103218010c8140070001120150c0281200700010328f0502486007000642a18128240e007000c408190c08886007000642a09110840e007000b42a18160244e007000102a18458284e00700010321817028860070006430140510c0e0070004c08190a890300a700010321401028420070023808190a8601400700000221501828120060001032150c234140070001032150680412007
  | 7, 0, 8 => 0x1032150c2601400700010321f06828120070001032970a860140070005430091109c0e0070001032960a860140070001032154a97012007001cc324d0c050140070001032150c25044007000b4081501814120070001032150c24c120070001032150c050680070006414091090c0e007000103014010284e0070001032060c050140070001032680c025240070001032150502522007
  | 7, 0, 9 => 0x1032150c050143770001032150c0293c007000102a030282444007000642a18050247e0070004c08190a8ac14097001cc324d05024420070001032150c0293a007000b4081903060140070006014092189c0e007000642a0d050240e0070001032150c270120070001032154d824440070001032151a85014007000102a0f050244e0070001032150c268120070001032150c26414007
  | 7, 0, 10 => 0x2001818050240e0070004c08190a8605c0a700010321505025480070004c32150c050140770001146190a860140070018408190c0081400700010321505024423770004c08190a80c122270001032150c288120070006422150c02444007001cc9a18050244e00700010060a02824860070004c08190a900140970001032150c029420070015432150c280140070001032150c0293e007
  | 7, 0, 11 => 0x1090180502486007000648818050240e007000102a18050244e377000c408aa0a8601400700064d0182b8240e007000642a18050255200700010f8540a80c140070004c62040c854302270004c081901828124370001032150c2a0140070029c08190a860140070001090150c0244400700010be150c22c0a0070006422180502486007000103215050254c007000102a030529412007
  | 7, 0, 12 => 0x10be150181412007000102a03052d4120070001032150c2d014007002282a180502566007000102a1805025640070001032150c2c41400700010321558028120070001032150c2bc140070004c62040c860144370001032150c0295c0070001032ad2d8281200700000081901808140060004c321505024420770001036150c2b0140970001156150c028120070001032150180412007
  | 7, 0, 13 => 0xc4085f0a8600a007000102a030502424007002e82a18050257200700010321801028200070004c2a18050244e0770001170150c028120070001032151d850140070004c08190a86014947000642a18458280e007000116e190a86014007000c408190a8600200700054560a0489c0e0070001032b60c0081400700010be1507814120070001032180520412007000c408190a860b8007
  | 7, 0, 14 => 0x1180150c02812007002fc08191206014007000c408190a828c000700010f8190a828420070001032155f06014007398b432150c0b012008000102a18028257a007000102a030502578007000c408190a8f414007000103218050e88600700010321f018281200700010a8152002812007000102abb0c02812007000643014010280e0070000008190c028200060001078150c05014007
  | 7, 0, 15 => 0x102a3b050244e007000c40815018284e00700010321501028420070001032150c029860070001032150c3081400700010a8030502486007000103215018500a0070001032150c304120070000008190c0080a006000c408190f8601400700010320305250860070013808190a8601400700184a8150182812007000642a0f050240e0070004c0815018280a09700010a8150182444007
  | 7, 1, 0 => 0x12c32110a86014007001b008190c02886007000102a18010284e0070004c08480a8601409700010321503060140070001032150c128140070001032150c328120070015408190a86014267000102a0305025920070001190150c02812007001cc3218050258e0070001032150c0258c007000118a190a860140070001032150c310140070018462540a8601400700010f8150c0284e007
  | 7, 1, 1 => 0x10d6150c0284e007000102a450c050140070004c08190a860143a7000642a18050240e3770001032153d828120070001032d00a86014007000000815018041200600010fa1501824440070001032186780814007000102a14050844e00700010326b0a828420070001032150c094120070015408280a860140070001032150c33814007000102a18050259a0070001032cc0c02596007
  | 7, 1, 2 => 0x11ac1805025aa007000642a186a0240e00700011000c0c0941200700011a6190a86014007000642a18278240e007000b432150c1905800700000081f01828120060001036151d828120070001032150c34814007000c4081b0a80c14007000c408150d060140070004c08540a80c140970001032150c344120070001078150c17012007000103215120284200700010fa150c02498007
  | 7, 1, 3 => 0x4c08190c0244443700010321505025ba0070001032180102874007001545a190a86058007000000815018500a0060001032150c029b80070001032150c36c120070001032151585014007000642a18053680e0070001032150c029b2007000102a240c0284e0070001032d80c02812007000c408190a860142370035c08190c008140070001032180520886007000103218010280a007
  | 7, 1, 4 => 0x1032150185044007000f02a18050240e0070000008190c008440060038408190c15c12007000102a030538012007000103215200501400700184f8540a86014007001f032150c0280e007000642a3b050240e007000c43215018280e0070001032df0c028120070001032150c029bc0070001032150199014007000102a0c1d82812007000c408150600c14007001cc08190c17012007
  | 7, 1, 5 => 0x1032150c05098007003a832150c025d20070001032e80c02812007000102a1805025ce007000102a1805025cc007000102a0305004120070001032030a028860070001032e50a860140070001032150c029c80070001032150c02812e3700010321800824860070001032182e024860070001032150c025c4007000642a18010280e0070015408190a80c140070001032440c02812007
  | 7, 1, 6 => 0x10320a0498086007000c408190a8884200700011e0150182812007000102a40050244e007001540819030601400700011de150c0281200700010321f0c02444007000102aee018281200700010321517028420070001032157686014007000642a14050840e007000103215018941200700010be18028248600700010321504888c000700011d81501828120070001032150c3ac14007
  | 7, 1, 7 => 0xc408150c0884e00700010060a0490c4e00700010de190c0081400700010321879825e40070001032540c00814007000c408190a86014267000c408190508486007000102a18170284e0070005430140509c0e00700064d6150c0280e0070001032184a0888600700184a8150c0244400700010321501828e8007000102a03048884e007000c408190a8604a0070001032157886014007
  | 7, 1, 8 => 0x102af801828120070001032150c08942007000102a030a0280a0070001032150c029ee007000c408180510c4e007000c408190a83414007003d8321523828120070001032157a828120070005414091089c0e0070001032180a01486007000103218052748600700010321505250420070001032180a029e8007000b408190c008140070015408190a8600a00700184a8180502486007
  | 7, 1, 9 => 0x4c08190a80c280a70001032150c050a2007000b408150d060120070000026040c860040a600010321801028440070006422150c050140070004c08190a860b80970001032150c3f01400700010be150c02424007000102a18052504e007000c408280a86014007000642a240c0280e007000642afb050240e00700010321805278860070001032157d060120070001032150c3e4b8007
  | 7, 1, 10 => 0xc4088006060140070001032150c4181400700064221505024420070001032680195c12007000103215828281200700012081501828120070001032150c40c140070001090150c050140070001204150c028120070004c085f0a8600a0970001202150c02812007000102b000182812007001cc32ff0c0281200700011000c01828120070001032fe0a8601400700011fa18050244e007
  | 7, 1, 11 => 0x1032185a028860070001034180502486007000b43215018b01200700010321501a2c14007000442a18050244e007000102a0305025720070004c62040c85414217000642a2b050240e0070001032150c050240070001032580a86014007000c4081934060ae00700010361501824440070001033070c00814007000102a1a0c024440070004c08190a828126070001036152002812007
  | 7, 1, 12 => 0x1032182b82610007000102a0c01824440070001032150c35012007000b462190a860580070004c08190a860280570001032030a0081400700184a81520028120070001032150c13c12007000642a40050240e007000102a030295c12007000c40815158284e007001cc080c01828120070004c08190c029284370004cc2540a860140970004c081501828122770001036030502486007
  | 7, 1, 13 => 0x103215858601400700064060a0490c0e0070001032150c190440070042832150c02812007000101803050248600700010a81501850140070001032150c050a600700010cc150182812007000642a18170280e007000103215050e8420070001032150c029b40070001032150c42414007000642a03048880e0070001032151d8941200700010be190c008140070004c62040a86014277
  | 7, 1, 14 => 0x44008190a860140070006422150c004120070001032180a08886007000102b0f050244e007000121c150c02812007001cc324d018281200700010321865024860070001032150c434120070015408190a860440070001218190a86014007000c432180510c0e007000102a18050e84e00700010321832028860070001032180a02820007000c408190a83c14007000c432150c0880e007
  | 7, 1, 15 => 0x1032150c088e8007000102a18051a44e00700011000c1d828120070001032158a82812007000103218128248600700010320911084860070004c08150d06014097000102a030545012007001cc62192686014007000122615018281200700010181805026240070015408190c02886007000c4081903060140070001032180a0080a007000642a18052500e007000102a18054444e007
  | 7, 2, 0 => 0x4c321501828120770001032150c46014007000103218010280e0070001033170c028120070004c08150600c14097000c408190a860143770001032180510ce80070001030091110c4e0070001032150682444007000103218010284e00700064221f0c02812007000102a03050262c00700054060a028240e0070001078154a828120070001032150182812377003d808190c00814007
  | 7, 2, 1 => 0x1032150c4741200700011000c0c024440070004c08190a860282270004c62190a8601407700010320c0c028123770004c08190a860c80a7000102b1c0c028120070001032150c364440070046c32150c02812007001202a18050240e0070001032d80c02444007001cc324d0c0281237700010331a0a8601400700010321801028580070001033190c0281200700010320d0502486007
  | 7, 2, 2 => 0x1032150c058020070001032150c050020070004c08190a8604a0970001032150c050b8007000642a18920264600700010324d0c008140070004c08190a824442170006644150c02812007000642a18050e80e007000642b210c028120070001032150c02a400070004c08190c05014437000642a180501e3e00700010f8190a80c140070004caa040c854300a70015408190a8623c007
  | 7, 2, 3 => 0x4c08190a86014747001502a03050240e00700010321c0a860140070004c08150c024442770001036190c0081400700010be150c0500a007000c4083c0a8601400700010321850008140070001032150c22c440070001032150c3e414007000102a2b048884e0070004c08190502442437000102a0d050141200700010321501808140070013808190c00814007000c408190a8ec14007
  | 7, 2, 4 => 0x10321801148140070015408190c0081400700010be1502824420070001033260c050140070001032950c008140070004c081805024862770001032180a00844007000b4321816024860070001032150a028c0007000103218458288600700010560a0490c4e00700000081901028420060006c2215018281200700010321500824420070001032151e850140070001032150c02a4a007
  | 7, 2, 5 => 0x102a030a0284e00700010326b0a80c1400700010320c0c0081400700010332b0a860140070001032180502654007000000818010284e0060001032ad0c008140070001032150782444007000102a18008244e0070001033290c15c120070001250150c02812007000102a182e0244e00700000081903060140060001032150c0282000700010321f0c050140070001032150c02a4e007
  | 7, 2, 6 => 0x1032151200c140070001032150a01442007000103e18050244e00700010332c0c02812007000102a180a0d04e007001cc324d0c0244400700010320a4a084860070004c0880060601409700184a8150502442007000102a0a049804e0070001032150c0080a00700010320f050248600700010321f05024420070006430091110c0e00700184a8150c050140070001096190a86014007
  | 7, 2, 7 => 0x1032150c02a62007000102a180502660007000649a18050265e0070001032680c0b8ae0070004c5a190a860580970004c08190a861160a70001032150c024443770004c08151582812277000102a180a0144e0070001032fd0c02812007000642a18160265c00700010300a4a10c4e0070004c081934060ae0970001032159682812007000c40815050844e007001cc326b2686014007
  | 7, 2, 8 => 0x64221506828120070004c08190a83c14097004dc08190a860140970001100190c008140070001032150c4d8120070001032189a80814007000102a180502668007000c409330a80c140070004c32150c024440770001036150185014007000102a1a0c050140070004c08190c050040a70001032150c026640070001032180502486377001842a18050262c007000102a0f0501412007
  | 7, 2, 9 => 0x3218010280e006000102a0c0185014007000642a18008240e007000642a182e0240e007000103218014f814007002282a03050240e007000102a1f018281200700010333d0c02812007004f0321805026760070001032150c02674007000c408190a8ac140070004c321805024860770001032150c0267200700010321f0c004120070001022150182812007004e009330a86014007
  | 7, 2, 10 => 0x1032150c50c14007001cc33420c02812007000b432150c0268200700010f8190a860440070001032151d82444007001cc083c0c028120070017c2a18028240e00700010cc0305024860070004ce6192686014097000c408190a80c44007000102ab0050244e007000103215018b814007000c408190a90014007000642a030a0280e007000102b400c028120070001032150c4fc12007
  | 7, 2, 11 => 0x1032150c00844007000b432150c520120070001032150c02a8e0070001090154a8281200700010f8190c0288600700010323b0502486007000c408190182886007000668c18050268a007000642a0a049800e0070001033440c00814007000102a0305025060070001078150c024440070001036150c0500a007001cc08190c00814007000102a0305025aa0070001032150c02a3e007
  | 7, 2, 12 => 0x1032150a0884200700064300a4a10c0e00700010321801028860070001032760c0287400700054060a0489c0e00700010321501829280070001032150c02a22007001502a180502696007000102a03458280a007000c43215050840e0070001032158782812007000c40819a506014007000103215320284200700010781805024860070001033490c00814007000643e18050240e007
  | 7, 2, 13 => 0x1032150c0504a0070001032180a53414007000103215a602812007000102a18608244e007
  | 8, 0, 0 => 0x1032150c028133b00400062040c854300a8f002000040c855fe180502401000020642a1805026460080001032cc0a860122200400000040c860122221801c00040c854300a2882401000021f032540a860140080001032150c050040a004000e6190a860140903802000040c854300a04af401000020642a1805294120080001032150c490140900400008190a8601409a7002000190a86014570481c0100018810be190a86014008
  | 8, 0, 1 => 0x1032540a860122200400009540c854300a04802000040c8543009a988801000020642a180554812008001cc321526860140900400008190a86014095e0020001934054300a0481c01000020642a1805024240080001032150c02aa2090040000819a8054300a04802000040d8642a0d0502401000020642a180553c12008000102a18050244eb9004000085f0c854300504802000040c854300a5a824010000c854300a0490c0e008
  | 8, 0, 2 => 0x1e032150c0281207004000081515860140913802000040c856ac180502401000020642a180502592008000b408190c028124300400008190a80c142c04802000040c854300a29824010001881032150c0284e0080001032540c028124300400008190a80c1409038020002d020642a180488801000020642a1805026aa008003d862040c854300a004000c2192a054300a0480200013020642a180501413000020642a03050244e008
  | 8, 0, 3 => 0x1032150c028135a00400008190a934060a0480200000020642a182e02400e00021f432150c02444008001cc0819838601409004002b2040c854300a04802000040c854300a04ba4010000004c08190c02812437000103218050244443004000c2040c854301405002000040c854300a04d60010000004c08190a860122270001032ad0aa54140900400062040c854300a16002000040cd5c2a1805024010001881032150c0280e008
  | 8, 0, 4 => 0x8190a8281260003800c2040a86014091380200004ad8642a180502401000023582a18050244e0080001033070c0281243004000081b0c854060a04802000040c85434180502401000020642ab60c05014008000c408190a934300a00400000042f854300504801c0000020642a030a02800e00020660e150c024440080018408190a828122100400000000206430020500180000020642a180082400e000220032150c09412008
  | 8, 0, 5 => 0x15462040c854300a00400000040c860149421801c00042f864300a0490c010001881032154a86014008000103215ae860140900400000612a054300a04801c00040c85418030502401000000102a03050244e0070000062040c8541421003800262d020642a180502600000020643e180502400e000217c32150c02444008000c4081b0c854300a00400026040c9502a1805026000040cd702a180502401000020642a18050265c008
  | 8, 0, 6 => 0x1032150c028020900400008190a860145c0480200031020642a18051d0010000258832150c02812008000642a18050240eb30040000819b0854300a04802000040c854300a04d8001000020642a1805380120080001032150c028135f00400026040c854300a0488a000040c856bc18050240100018810321506060140080000062040a860142700380062040cab42a1805002000040aad8300a0489c010000001032150c0500a007
  | 8, 0, 7 => 0x81b0a80c140900380000040a868300a04801c00f602064300a0490c01000020642a18048884e0080001032f00a8601409004001c2040c854300a04802000040c85430ac05024010001681032150c0b012008003d808190a860122200400008190abb8300a04802000040c854300a04d90010000217c2a1805014120080058c08190a860140900400008190a860122226002000610206c2a18050240100002065d8150c02812008
  | 8, 0, 8 => 0x8150600c140900380008190abe0300a04802000d7020642a180a02801000020642a039f02812008000c408800c854300a00400008190c028580921802000040c8543014050140100002064300a0490c0e0080001032150c0b0122200400008800c854060a04802000610c854300a0481c0100002064300a0490c4e0080001032150c024440700400008190a8601409a5802000130217c32150c0281300002066ca150c02812008
  | 8, 0, 9 => 0x11001906060140900400000310c854300a03801c00d7020642a0a04884010000206430f305024860080000008190a860c80a00380032155b060140903802000040c854060a2b82401000020642a0a02824420080001032150c050143a004000e6040c934300a04802000040a860680a0489c01000020642b680c02812008000c408190a8627c0a004002ce040c854300a04802000000c854060a0481c00e00b301032150c02812008
  | 8, 0, 10 => 0x103215b4860140900400000040c860280a21801c00040d8642a180488801000398c408190a8601400800010324d0c0281243004001ae040a860140913802000002a81032150c02800e0002054300a028244e008000c408190a8601457004000081982054300a0480200000020642a180a08800e0002064d6152686014008000115a3c0a860140900400008190ac00300a0480200073020642a030502401000020642a4d0c02444008
  | 8, 0, 11 => 0x81905024424300380062040c854300a218020007302064181805024010003981032ad0c028120080001032154a860122200400026040c854300a0489e000040d864300a0490c01000020642a1805026d60080000008190a8604a0900380008190a8601409b5002000040c854300a04ae40100002064300a0490e7600800010321515828122700400000040c854122210801c00040c854060a0490c0100009bd808190a86014098
  | 8, 0, 12 => 0xc4081934054300a00400008190a860156d04802000000206014092189c00e00020655a18050248600800010cc190a860140900400026040c854300a16026000040ca54300a0490c010000001032150c028e800700010321506060122200400000040a860122213801c00040cab42a180488801000020642a1823828120080001032680a80c140900400026040c854300a0481e000040c85430052b82401000b601032150c02812008
  | 8, 0, 13 => 0x1033560c028124300400008190a860140984002000040c854300a04acc010000220032151d8281200800010321515860140900400008192a05414091080200004b70642a18050240100002054300a0489daa0080001032150c02812650040005a040c854301405002000040aad834180502401000020642a180502624008001cc08190a86014091bc000086f0c854301405002000040c830300a0490c0100002064a8150c05014008
  | 8, 0, 14 => 0x10321505024442100400008190a8601409a08020000002064d0182b82400e00168102a18050244e0080001032150c02a2809004000081989854300a04802000042a054300a0489c01000020642a1804889d200800000088006060140900380062043c0642a1805002000000981032150c05014e000206684150c028120080001032150c050142200400026040c8549a18050260002d020642a0a04884010000206c2a180501412008
  | 8, 0, 15 => 0x103215b7860140900400026040cab42a1805026000040a86014091109c01000000b432150c0b0120070000008190a861160a00380008800c8543009110020000002054560a0489c00e00020642a1805520120080001032150c0281316004000081983854301405002000d70c854300a0481c0100002064300a04d6886008000b408190a8627c0900400032150c0280a0903802000040c854300a12824010000004c08190a82812217
  | 8, 1, 0 => 0x102a18050244e79004000085f0c854301405002000000c85430091101c00e00025c832150c02812008000668c150c028120700400008190a8627c0911002000000206430140102800e00020642b710c028120080001100190c0281243004000081983854140910802000f6021202a1805024010001681032150c15c120080001033700a860140900400026040c854181805026000040cb582a1805024010000004c08150c02812277
  | 8, 1, 1 => 0x10be150c028122700400000730c934300a04801c00040c8f02a1805024010003981032180502486008005d008190a860140900400008190c028ae0921802000040c854300a04bc801000025cc32150c02812008001cc08190a8601222004000085f0c854140910802000000c86014092181c00e00020642a182b82444008000120e150c028122700400008190c4f8140921802001381881032150c028010003981032180515c12008
  | 8, 1, 2 => 0x5d808190a86014090040000819340601409218020013c020642a180502401000020642a18050bc12008003d808190a860280a0040002604400642a18050260002d0c854300a160240100002064d0150c02444008000b432150c0281207004000361908854300a04802000040c854300a04cbc010000c9502a18050240e0080001032680c028ae0900400008190a9e8300a04802000040c85430091110c01000025d432150c02812008
  | 8, 1, 3 => 0x3a808190a860140900400008190a828122113802000043c0642a1804888010005f8c408190a860140080001032150c050142c00400008190a860157a04802000040c85430140501c01000020642b790c028120080018408190a80c140900400000130c854300a0481dc00040cde02a1805024010000c854300a048880e008005dc62040c854300a0041cc5a040c854300a04802400040c85430140509c010001881032151206014008
  | 8, 1, 4 => 0x1032150c02812cb00400000043e0642a1805001c00001881032150182800e00020642a1817028ae0080001032150c0d0140900400008190adf0300a0480200004bd8642a1805024010000cc1c2a18050240e008000103215050b0122100400008780c860140921802000040cca42a180502401000020642a0a048840e0080004ce6040c854300a04c001ec040a860140913802000611881032150c028010000981032150c028ae098
  | 8, 1, 5 => 0x4c081934054300a04c00008190a8601409c1002000040c857021805024010000260032150c028120080017c32150c0281207004002fe31020642a180500200000020642a180102800e005d0102a18050244e008000c408190aad8300a00400008190a934301405002000040a860142c0489c010000001078150c02812007000642b7e0c028120700400026040c854300a0490e000040a86014091381c01000020642a18055f412008
  | 8, 1, 6 => 0x1032ad0a860280a00400000040c9ac2a1805001c008a0c854300a0481c01000020549a18050244e0080001032150f860140900400009830c854300a04802000040d8642a0a04884010002a81032150c050140080001033460a860140900400008190aa54301405002000040c8442a1805024010000001032150a02842007000c4081999854300a00400008190a934140910802000040d8642a180a02801000020642a180a28014008
  | 8, 1, 7 => 0x102a950c028122700400008190c028124332802000040c854300a04a0c01000020642a1805025aa00800010321506028122100400008190a860b60a04802000000205414091089c00e002a8b408190a8601400800010cc190c0281243004000081b0a860140913802000040cb302a1805024010000261032150c028120080001032150c029284300400026043c0642a1805026000040c85418180a02801000000102a180a0284e007
  | 8, 1, 8 => 0x35c08190a80c140900400008190a80c140504802000040c854300ac3824010000261832150c02812008000102a1805025922700400032150c02858090380200185020642a1805024010000c854300a0481e8a0080001032150c028135300400032150c028122703802000040a830300a0489c01000020642a18458280a008000115a150c0281227004001ec190a86014090380200004370642a1805024010000001032151206014007
  | 8, 1, 9 => 0x1032ad0a860b809004000081924054300a048020006102064300a0490c010000c8543124050240e0080001032150c02812c70040005a040c8556c1804802000190a8601409a701c010000220032150c05014008000c5ae040c854300a00400008190a8626a140500200031020642a180501401073020642a18050b0120090018408190a860122200400000040c854560a04801c00040ce202a1805024010000206c32150c00412008
  | 8, 1, 10 => 0x62808190a860140900400008190a860280a2b802000001881032150c08800e0000010320305024860070001032155b060122200400032150c028120791802000040c857121805024010000206c321f0c028120080000008190a8605c0a00380000190a860280a03801c00043e8642a18050240100002200321505024420080001032150c028127900400032152686014090380200000020642a030488800e00020642a180a4f814008
  | 8, 1, 11 => 0x655a150c028120700400000040c854300a4a001c00040cd242a180a0280100002054313e050244e0080001032150515c122100400032154a860140903802000040c860140921bc801000c581032150c02812008000103215bf0601409004000003102064300a21801c0073020642a180a02801000020656c18050248600800000321505024420700380008800a860140913802000040c8567c0a04884010000d8642a18050240e008
  | 8, 1, 12 => 0x10321505024424300400000040a80c140504801c003102064a8150c02801000020642a180a0c0140080004cc2040c854300a04c000e6040a8601409138020002d020642a030502401000020642b8e0c02812008000102a180515c122700400008190ae34300a04802000040c9502a030502401000020642a180a02886008000642a0c0c0281207004000e6040c854140910802000040ce302a18050240100000054300a0489c0e007
  | 8, 1, 13 => 0x11001b0a8601409004001d4040c854300911002000040c9a02a0a04884010000004c08190a80c140970001032150c028129200400008150c028124313802000040c854060a04888010000006422150c0281200700010328c0a860140900400278040c860140921802000040c8543064050b001000168c408190a860140080018408190a9001409004000088a0c854300a0480200004c78642a18050240100002064d0150c05014008
  | 8, 1, 14 => 0x11001506060140900400009910c854300a04802000040c85430091132c01000020660e150182812008000103215be060122200400320040c854300a04802000040d8642a950c028130001681032150c0141200800010d0150c028122700400008190a860140926002000043c0642a180a028010000004c62040c854300a7000c408190a860142200400026040c8556c1805026000040c854ee180a028010000001090150c02812007
  | 8, 1, 15 => 0x10be190a83c1409004001ec040c8552a0a04802000042f8642a0305024010000c854313e050240e00800010f0150c028122700400174040c854300a04802000040c854300ac9824010006b81032150c024440080001032680a860ae0900400008190a8600a0911002000040c857241805024010000001032150c028740070018408540a860140900400062040cc1c2a1805002000800c854300a0481c01000020642a18050268a008
  | 8, 2, 0 => 0x20642a1879828120080000008540a80c1409003801ae040c860140921802000040c86014050490c01000ca01032150c02812008
  | 9, 0, 0 => 0x21e032150c0281200802064d0150c02812008020642a1805024860083981032150c02812008020642a180515c12008000642a18050240e007020642a189f028120080220032150c02812008020642a0c0c02812008000102a18050244e007020655a150c02812008020642a950c0281200800010321505024420070206c32150c028120080001032150c05014007020642a4d0c02812008
  | 9, 0, 1 => 0x20642a18050244e0087b01032150c028120080217c32150c02812008020660e150c028120080004c08190a86014097020642a1805024440081681032150c0281200802064a8150c0281200800010321805024860070001032150c024440076b81032150c02812008020642a180501412008000c408190a86014007020642ab60c0281200800010321501828120073081032150c02812008
  | 9, 0, 2 => 0x20642a18050b012008020642a18050240e008
  | 10, 0, 0 => 0x1032150c02812007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffc0000000000fffffff80000000001f801fff8000ff01ff0007e00000003f000000007e0300000000000007fffffffffe0000000e3e000000000000000000e01f00000000000001c001f9f0000ff01ff0007e00fc7803f000000007e03001ffffffffff800000000000000000
  | 0, 1 => 0xe3e0003f0000003c00f00e01f3c180000000001c0000000000ff000038f8038ff8000000000003807c001f8000000007e000000001ffc0000ffe00fc00000000000000e01f000000fc01f8f007e1e1e7860fc07e6c0e7180e366e38ccccb32871f2cec0000000000700066640003fc0674
  | 0, 2 => 0x3e07000e1c003fc3c0f31f9f3cc01cff01fefdc7f99996650ffe79dbf0003f0000fc00fffc003ff80ff8073fc07fbf71fe7e7df9c3ff9fff00000000003ffffffffffffffffffff03fffffff81ffffffff03f9ffc0000000000ffff00000000000001ffffffffff8fff8183fffc03f803
  | 0, 3 => 0xfc000fc0003f000000000ffe000071f000000000000000000700f8000007e00fc78fc0f0f0c3cc7e03f360738c071b37fff800000038f9000ffffffffffffffc000000ffffc0071ffc00000007e00000007fcfe003ffffc00000ffff0000003ffff001c7c01c7fc000007f81fe1c03e7e3
  | 0, 4 => 0xfffffc0003ffffff00003ff81cff01fefc000000000000000000007e00000003f0f0f00007e03f3000000000007e007ffe00038c0674ff9c6ff8d98000000000000000007ff03fe070ff81e1e1879f03f8190707fc7007fffff00fc03c7f8303807ffe07ffffe007ffe000003f803
  | 0, 5 => 0x1f80000000fc3c3cf0c1f80c0001ce301c6cdc719f9f6650ffe5ff8007e00fc78ffffffffffc7e03f36000000000001f87879e180000000e3e00fffffc0003ffffffe01f3ff80000000001c001f9f0000e3019d3ff81c0fc78fc0ff0f3c3381fcf36073fc000007fff80000003ff9800
  | 0, 6 => 0xfc000fc00000000000000000000001fff81fffe07ffffffff800fffff8f8000ff000000fc03f03807cfc6003f1fffff81f87fffffe3f01ffffffff000003fffff3e000ffffffe00000000001c0000000000ff000000e7180e366ffffffffffc71f2cec073fc0000071fe00000003ff9800
  | 0, 7 => 0xffffffffffc0003ffffffffffffffffff8000000001ffffffffffe0000e0000ff000000ff03fc00070fc7ffc00000007e000000001fffe000e3e00e000000003fc0000e01f3f07e300fe01023806060818f00180000000000000000000000000000001ffc0ff81c3fe07fffffffc0fe7ff
  | 0, 8 => 0x3fc0ff0000000000000000001f801f9f0000ff01ff38fff800000e3fc0000003ffff001f8001f80007e000000001ffc07fc03fff03fffc0ffc000fff001fc01800fc7e070e07e01e18798fc061938f80000000e0000000003fffc001c7c000000000007f81fe1c03e000
  | 0, 9 => 0x1f803f1e00fc00000001f80fcd80000000001ffffffffff8ff01ff00000000000fc00fffc0000000001ffc0e000007e078000001c0fe000039c6038d9bffff332cca1c7cb3b01cff01fefdc7f80000000ffe600000003fffffffff00000000000fffc7c00000007fff8000001c03e000
  | 0, 10 => 0x3c3c0001f803cc7ff03fe070e07e1e1e786703f81900e7f80ff7effffffffffc7ff3ffe00000000007fff800000000000000000003f0000fc3c3cf0c00003c180000000001c001f9f00000000000007e00fc0003f0f003c007e03f07c7c000000000007e00001c03e7e0
  | 0, 11 => 0xfffff03f1e3ffffc3cf0cfffffcdfe0007e000007fe0007fffff01ff3f00000fffffc000003fffff800060000007e0000007879e003f0079bfc000fc00000003fc0000e0003f07e0fc7ff8f1ffe01e1f867030619c0fffff000003fffffc000007fff8003f007e3c7ff87fffe183fc1fff
  | 0, 12 => 0x1f803f1e00fc3c3c0001f80fcc7ffff81fffffffe0007ffffffe00c0fffc0000003ff0000000007f0000738c071b371fe7e7df9c38f9676039fe038d9b8ff3f3ecca1ffcfff7fffffffffe07fe0007fff00fe00fffffc00000fffffffffffffff000383fe000007fff80000003fc1800
  | 0, 13 => 0xfffff03fdfbfffff3efceffffffffffff800001ffffe1e0007ffffe600000000000ffffffffffc0000ffe07ffe07fffffffffffffe38ffe77039c6038d9bfe33fffcca1c7cb3b7e0007e0000000000000071c006200e7180ff7ee38cfcfbf3871f2ffff83f1ffe3c7ff87fffe19ffc1fff
  | 0, 14 => 0xe3ffee3fffb8ff3ffeffeffffffffe300fe0103f807fff818fff19ff3f1807f1c991c033334cd7800c313f8c73f8e4c80000000001c706989fc000fc0003ffffffffffffe03fe7fffffffffe07fe0007fff1cfe62ff0003f00001c00030400380000000738c071b37fffffe5ff438f9676
  | 0, 15 => 0x39c6038d9b8e33332cca1ffcb3b01ce301c6cdc7f9f9f7e70ffe5ffbffffff0387ffff0f0c3cfffff0c80738c071b37fffe66599438f9676e3e00fffe000003fffff0e01f3ff8000000000007e1ffe7fe00000000000000fc780000f0f3c300000f37fffffc7fc07fffff81fe1fffffe3
  | 1, 0 => 0xfc000000003f003f3e000ffe03fe71f0001c6000001fe07f8700f99880e7f80ff7ee000fcf80007f80ff80738c071b37fc67fff99438f967603ffffffffc0fffffffff001ffff81cff01fefdc7f99997e70e3e79dff0003f00000000f0f0003ff80ff9ffffff80007ffffffe001ffffffc
  | 1, 1 => 0xe3e0003fe000000000ff0e01f00181ce301c6cdffffffffff8ffe5ff80e7f800000e3fcfcf80007ff3ff9f83f0000007ff80000001ffc1800039fe038d9b8ff3332cca1ffcf3b7fffffffffffffe0000007ffffffff0003f0000fc00f0f0003ff80f3000000000007ffffffe0000000000
  | 1, 2 => 0x39fe03fdfbfff3ffffce1ffcfff81ce301c6cdff19fffe650ffe5ffbffffffffff0000ff03fc3807cfc607ffe07ffff1ffe665ffe38ffe77001f803f1e00003c3cf001f803cdffffffffffffffe1e1ffff03fe19c707fc7007fffff00000007f83001ffffe000007e000000001fffe000
  | 1, 3 => 0xfc639fc726471cc0c1335e00340081ce301c6cdc7ff9997ff8e3e59d80fffc0e366e3ffcccb32871ffcec003f007e3c01f87879e180000783e3e00e00e0000003c00f0e01f030000fc01f80007e1e1e7800fc07e6c0e7f80ff7ee3fcfcfbf3871f2cec073fc07fbf71c67e7d9943ff97fe
  | 1, 4 => 0xfc601fc0207ffffffffffe0030000e0ff800001fffe01f8078ff06000000000000003f000000000000000383fe0003c7fff80780183fc1818039fe038d9bffff332cca1ffcf3b000fc01f8f007e1ffffff8fc07ffc0e01800306fc0f0f0c3cc01f00c8000000000071fe7e7df9c0000000
  | 1, 5 => 0x39fe03fdf80003f00fc0001c3f181ce301c6cdc7ff9997ff8e3ff9dfff803fff80fc00fffffc3fffcfffffffe0000000000000001c03e000fffff1c01fffffc000000ffffc0e71fe3000001fffe0000007e3fc003ffffffffff00000000003ffff0000738c071b300007f81fe00038662
  | 1, 6 => 0x39c6038d9bfffffffcca1c7cb3b71ffc71fff007e1ffe7fe7fcfffefffffc0000003f000000007e0300007ffe07ffff1fffe7dffe3fffffffffff0000000000000000ffffc000000071fff00001ffe7fe00001fec0e7180e366e3fccccb32871f2cedc7c01c7ffc00007ff9ff9c03e7fb
  | 1, 7 => 0xff9c6ff8d9bfffffffffffffcbff01ce301c6cdc719ff97fd0e3e59d800003f038700000f0c3cc00000c8000000000000007fffffe00007fffffff0000000fc0000000ff9fc00000007fffffffffffffff80001ffc00000000000000ffffffc0000001ffc00000007fff8000001fffe000
  | 1, 8 => 0xffffffffffc0ffc000fffffffffffff03fe0001f81e1e1800703f81900e71800000fffffffc00071f2ce80738c071b371c67e7d99438f9676fc601fc02040000000000e00300000000000001c0019990000ff019d0007e00fc7803f0ffffffc7e03f37ffffe000007fff8000001c03e000
  | 1, 9 => 0xfffffffffff8003f3e0001fe03fe00000000001c7f9f9f7e70ff01ff07001fffffffc0fffffffc0180fffffc0ff81c3fe07fffe1e7fffe7fcfc000fc0003f0003c3000e060032000fc01f8f007ffe1e7ff8fc07e6fffffffffff0000ffffffc0000fffffff0000007ff80000001ffff800
  | 1, 10 => 0xfffffffffffffffffffff00000007e0007ffffff801fffffffff01ffc00003f00000000fffc0000000ff8003f007e3c000078780003f01f9b039fe03fdfbfffff3efce1ffcfff81cff01c6cdc7f9f9f7e70ffe79d8007e00000003f0f0f3c307e03f300738c071b37ffe7ffff9c38f9676
  | 1, 11 => 0xfc000fc0003f003fffff0ffe03fe01ce301ffffc7199997ff8e3e59dc707fc70000ffff00fc0007f830380738c071b371c67fffffe38f97ff001f803fffc0fc3c3cfff1f80fcd81cff01fefdc7199996650ffe7ffc0e7180e366ff8fcfcf3ec71f2cedf8001f80007e07fffe1e7ffc07fc
  | 1, 12 => 0xfffe000003fffff000003ff8000071ff000001ffffff80001f8c0e7180e366ff8cfffffe871f2cedf8c73f8e4c8e018182063c706989ffffffffffc0000000000001fc01fff03fe070ff81e000000703f8003f07e3ffc78fffffffffffff83ffe0000000000000000000003f00000
  | 1, 13 => 0xfffff1c001ffffc003003ffffc027ffff800001f8000000007ff000000e7180e366fc00fffc0007180ce9f8000000007fff8000001ffc0000000000000038003f3e0001c6033a7ff03fe070ffffffffffff03f81900000000000fc0f0f0c3cc0000001f8001f800000007ff8001ff007f8
  | 1, 14 => 0x39ff038dff8fff332ccf1c7cf3b71f0071ff01fffffffffff00f9f8f8f8038ffff0000ff03fff807cfc6073fc07fbf01fe0001f9c003980303fff03fffc0fffc3cfff1f9ffcd800fc01f8f007e00007860000600c0000000000fc00ccc80007180ce9ffffffffffffff80000000000000
  | 1, 15 => 0x3f003fff0000000000000e001c0c1ffe1ffff860e3059dbf0003f0000fc00fffffffff80ff9f8ff3ffe7c81f87879e19ff07f9be3e00e3fe000000000000e01f3f1800fc01f8f007e1ffe7fe0fc07e6c0e7180ff66e38cfcfbf287ff2ffe00000000007e0000000000000000
  | 2, 0 => 0xffffffffffff003fff000ffe03fe01ce301fecdc7f9f9f7e70e3e5fdf8f803fffff0000ff03fc3807cffe003f0000007fff80000003f01800039c6038d9b8ff3f3efce1c7cb3b71ffc000001fffe0000007fcfe0038f80000000fc000000003807c001fffffffffffe000000001ffc0000
  | 2, 1 => 0xe3e00e3fe000003ffffffe01f3f1fffff8000fffffe000007ffffe000000000fc0003f0f0f3c307e00f360738c071b37ffffe7df9c38f9676039c6038d9b8ff3ffeffe1c7cb3b00000000001fffffe07f8000000000e0000ff00e000fcfbf007ff0ffe07c0e001c3800780001e6003e000
  | 2, 2 => 0xfc000fc0003f003fc0000ffe03f07fffffffffe0001ffffffffffffff8f8038ff800000fff3fc3807cfc7ffffffffff81f800000003f01800fffff000003fffc00000000000000000001fffe00000007ff8000000c0e7180e366e38cffffffc71f2cec073fc071b37fffffffffe3ff9e76
  | 2, 3 => 0x39fe03fdf800000000001ffcfff800e001c0c007e1e1e7860e005848007e00fc7803f0f003c007e03f07c7c000000000000000001ff3e00000000000003ffffc3cf0c000000001c0001c601f801fffff80e3e19dbf0003f0000fc00fffffffff80ffe073fc07fbf71c67e65f9438f97f7
  | 2, 4 => 0x3fc7038f9f8e3f332cfb1c7fb3b70000700001c001fff0007ff01ff3f18e7f1c9900730000cd78e0d313ffffffffff81f87879e19fffffff001f803f1e000000000001f80fcd80000000001f801fffff800000000000000000003f0fff3ff00000001f8c73f8e4c8000199a66bc706989
  | 2, 5 => 0x3fff03fffc0000000000001fc01fff03fe070e0000000000703f81938f8038ff800000fffffff807cffff8001f80007e007ffe001ffc0000039c6038d9bfe33332cca1c7cb3b01fff81fffe07fe000000000fe003f07e3f0000fff0fffc003ff83ff9f83f0000007fff8000001ffc1800
  | 2, 6 => 0x3ffffffffffffe03fe000fc01f8f007e1e1e7860fc06003ffffffffffe3fcfcfbf387ff3ffe383fffffff80007fffffe3fc1fff039c6000003fffc0000001c7c8007ff03fffffff81e1e1ffff03f819c0e7180e366ffffccff33c7ff3cfc003fffffff81ffffffffe0001fff
  | 2, 7 => 0x1ff03f1fc0fffc3cf0f1f80fcdffffffffffe07e1e1e7860fc07e6ff0003f0000fc00fffc0038000fc007ffe07fffffffffffffe003f803000000000000ffc000fff00000007fffffe07fffffe1e187ff03fe193ff803f0380fc000f0c3c381fc0c9ffffe071b37ffffffffffffffe76
  | 2, 8 => 0x3fff03ffff8e33332cca1c7ff3bffffffffffff801fff8007ffffffff0003f000000000000003ff80ff9c7c01c7fc070007ffdfe1fffe7ff039fe03fd9b8ff3f32fca1ffcffb80000000001f801fffff800000003fffffffffffc0f0f0c3cffffffffc7c000000001f80000001c03e000
  | 2, 9 => 0xfc3c3cf0c1f803cc7fffffffffe00000000007ffffffff0003f0000e000fcf80007f80ff9c7c01fffc380007f87fe7c03e7e700000fffffc000000000000003fffe0007e0001f801fff8000e3019d3fe7fbfff7efffcfffff3bfff3ffe000000000001f87879e180000000
  | 2, 10 => 0xfc000fc0003ffc3ffff0cffe03fe71ffff1fffe07fffe07fff00fff8c707fc7007f000000000007f83039fffffffe3c7fffffffe19fffffffffffffffffff03c3c30f3e07f032000000000000001e1e00000000003ffffffffff03f0f0f3c300000001ffff1ffffc7ff87fffff9fffffff
  | 2, 11 => 0x3fffc03f00f1fe0c0e71ffc71ff0007e1fe07f87fcfff8ff0003f0000fc00fffc0000000001f83f007e3c7ff87879e19ffc1f9b001f803f1e3ffffc3cf0c1f80fcdffffffffffe07fe0007ff800fe00ff000000000fffffffffffff80000003fe0003f81ff800001e0001800
  | 2, 12 => 0xfffffffffffffffffffffe01f3f1ffffffffffffffffffffffff01ff3ff8038ff80fc00ff03fc3fffcfc6000000000000000000001fffffffffe00fffe03ffffffffffffff3fffffff800001fffffff8007fffe0038f8038ff80fc00fffffc3807cfc6000003803f8000007e01e000001c
  | 2, 13 => 0xe3e00e3fe000003ffcff0ff9f3fdffffff1fff1ffffffe7fe7fffffeff0003f00000000f0f00007e00f31ffffe07e3c7fffffffffffffff9b1c0071c001ff03c003003006000200000000001f81e1e1879f03f8193f000380000fc00ff00003ff80fc1fffffffffffe007ffe0000000000
  | 2, 14 => 0xe3fc6e3ff9bfffffffffffc7fbfbffffffe0001fffffffffffffffff00000000000ffffff03fc0000000000000000007fffffffffe3f00798fffffffffffffffc3cf0cfffffcd80000000001ffffe1e78600000003ffffffffff03f0fff3ff3fe7fff600000000007ff87fffe180000000
  | 2, 15 => 0xfffffffffffffffffffff1c7cb3b7fffffffffe0001fe07f87fffffffffffffffff0000f0f00007e00f31ffc0ffffc3fe07ff87fe7c0fe7e7ffffffffe03fffffffff0fffffff800fc01f8f00001e0078000001e0c0000000000fc00fffc0007e00f31fffffffffffff87fffe19ffc1fff
  | 3, 0 => 0x1f803f1e00fc3c3cf0c000000000000000001fffffff80000000003fffffffffffffffffffffffff001ffffffffffffffff81fe1fffffe3fc000fc0003fffffff000ffe03fe0000000000007fe0007ff800fe00f8000380000fc00fffc0038000fc1ffffe000007ffff879e19ffff800
  | 3, 1 => 0xe3e00e3fe03fffffc0ff0e01f3f1f00007000000001ffe0007fc01fe3f000000000fc00fffc003ff80000003f007e3c7ff87fffe183f01f9b001f8000003ffffffffff1f80c0071ffc71fff1ffffffffffffcfffef8f8038ff8003f0fff3ff3807cfc7fffffffffffe007ffffe1fffe7ff
  | 3, 2 => 0x1ffffffffffffffffffffe3f01f9b001f803f1e00003c3c0001f803cc7e000000001f801e1e0007ff01e63fffffffffffffffffc003ffffff9fffffc7fc07fffffffffffffffe3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dada6db4a8000000000076edffffe8497e4a55fa41fff8007ff41ff122fe00480027f050514017e1750724a4b2496afffffffffff1224000e3e480120012255540550e4bfd51b6849364a55ca41f9f0003ff41ff122fe12fc7827f0f0f3c317e17f37ffffffffffc925555755e248055c
  | 0, 1 => 0xe3e4843f0012257d40f50e4bffd1b6849364a55ca41f9f0003ff41ff38f9238ff804895ff03fc392fffc7fa124000007e902aa8001ffd02a0fffffffffff6b7ffebffff6fffffa45fc25f8f04fe1e1e7862fc2fe6c9e7189e366e38ccccb328f1f2cecda124d929572907e7c000ffd07fc
  | 0, 2 => 0x4a495489ab494bfc3c0f35f923cc37dff37fefdcff9f9f7e73ffefffff424bf252afd20fffc003ffa0ff8df7fcdffbf73fe7e7df9cfffbfff00000000001b6d5554550edbfd51dba03ff6fffb01f5f5d7fd03d15f249496492d5ffffffffffe244800125edb26d6a8d6f8183fff002f803
  | 0, 3 => 0xfd092fc94abf483fff000ffe83fe71f24009000db6aaaa2a876dfea8f6bb7766eadd80f0f0c3cf5a5ff376fbcf6f9fbfffffffffff7afd676fffffffffffffffffffffffffffff5ffc009000dfeaaaa2a87fdfea8fffffc04800ffff5551543ffff547c7c91c7fc0244aff81fe1c97ffe3
  | 0, 4 => 0xfedffc0002aabaaf00002ae7ffffffffff2495555d578920157122fe126c2827f0f0f14017e17f376a105690917e907ffe0017ad0674ffdf7ffdffe492aaabaaf12402ae5ba03da070fb01e1e1879d03d0190706dc7007fb76a00fc03c6d0003921491224007e907ffe001120b803
  | 0, 5 => 0x48bf80361409fc3c3cf0c5f85d41b7ceb37ceddcf59f9f6653ffe5ffb6bff76fefdfffffffffff7e5ff36002400482813f87879e181200000e3e48fffffd2257febfffe4bffffb6849364a55ca41f9f0001fb41df2dd01d2b478d80fa5a297281e8a71ffffe024007fffaaa8aa1ffffaa3
  | 0, 6 => 0xff5b7fedffe492aaabaaf12402ae017b681b5aa05be0007ff800be00f8f9218ff004895fd03f4392fffc6917f1fffff93f87d7ff5ebf0bfdffffff6db4abfffff7e550fffffffb6849000001ca40a8a0003ff40a82df79edf3f7ffffffffffef5facecdf7fc0240073fe2a28a80fffbaa3
  | 0, 7 => 0x6dada6db4a8000000000076edfffb6d6d49b5aa0001555d57bb76ea8f8f9238ff804895ff03fc392fffc7ffdb4024007edaaaa8aa1ffffaa3e3e48e1b4012257fc0550e4bfff1c8200c801023006060818c0010003fd6dffb7ff924aaaaeabc4900ab96e80f681c3ec0787861e740f4064
  | 0, 8 => 0x92525924b576b7ffebfff80120007e849364a55fa41fbf0007ff41ff3bfff804800effd5551543ffff547fa124d92957e902aa8001ffd07fc02f6d036b540b7c000fff0017c01a45fc5a970e4fe0b4bad1afc2eb1fbfb6804800edb55551543ffff547c7c9106d40244aff81fe1c97faa3
  | 0, 9 => 0x48bf849b0a09fc14145005f85fcdffadbff6ffffffffffffffffd1ff24000240000fd20fffc00224000016e80e000006c0782800a140f4020b7de7b7cfdfffffffffffbd7eb3b37dff37fefdcff9f9f7e73ffefffe49495b252affff55515422448ab9e7eda024007fffaaa8aa1db7faa3
  | 0, 10 => 0x480904890a09483c3c0005f803cc128911322a44fe1e1e78614b40193ffffffffffffffffffffffffffff24a4a000007fffaaa8aa1122400040b6843f1409fc3c3cf0c4d85fc180000000001ca41f9f0000480000122fe10fc0027f0f053c017e17f07c7c90c3680244afe80aa1c97ffe3
  | 0, 11 => 0xfffff4bf1e3ffffd7cf5cfffffddb7adbb76ffe05be0007ffbb7d1ff3f4248092d5fd205552abfffa0540915b097e1412d87879e00bf0bf9bfd092fc94ab6003feb000f6e83fe5adb55bb2a5b5a01e1f865036e19c0bdb7f6d2a02dfaaad540005fabffb7f5ffebd7ff87fffe19ffdbfff
  | 0, 12 => 0x48bf84bf1e09fc3c3cf0c5f85fcdfffff81b5abfffeaaa7ffffffea8c0bdb40480002df0001540005f0064f3cc4f9bb73fe7e7df9c7af96766fbfe6fbdbb9ff3f3edca7ffdfff817b681b5aa05be0007ff800be00fffffe4dad5fffffffffffffff5463836e000005bb500280003680000
  | 0, 13 => 0xfffff6ffdfbfffff7efdeffffffffffffa4d851ffffebe2a87ffffeee49496492d5ffffffffffe24480016ffdf6fdfbfffffffffff7affe77b79c6b78d9bfeb3fffccabd7cb3b240082408100000000000214006209e719bf77ee38cecebb38f1f2efdfb7f5ffebd7ff87fffe19ffdbfff
  | 0, 14 => 0xefffeeffffbbff7ffeffeffffffffea49fe4b57fa47fff818fff51ff24100761499180323248d600082109043090604000000000008502989ff5b7fedffffffffffffffffa3fe257bea5bdba05be0007ffa14be62e40002400001800030400200000016fbcf4f9f37fffffedff57afd676
  | 0, 15 => 0x6f9d6278d9b9eb3736cca7ffcb7b37cfb37eefdcff9f9f7e73ffe5ffbffffed4b87ffff5f5d7cfffff5cf6fbce4f1b37fffeeedbb57afd676e3e48fffea92257febff0e4bffffc12904125a0dfebffe7fe44890000000012b4780000a0a28300000a31fffffc7fc07fffffa9fe1fffffe3
  | 1, 0 => 0xfd0926c94abf483f7e000ffe83fe71f2451f700912bfe07f8725ffb8dbeff9bff7ee768fcfaa39ffa0ff96fbcf6f9fbfff77fffddf7af967602f6dfffffc0b7eaabfff0017eaf93df713f6edc7b99997e71e3ef9ddb4249b252a2520f0f0001ffa0ff9ffffffb6957ffffffeaa1fffffff
  | 1, 1 => 0xe3e48036a012255540ff0e4bfd51ffefbffefffffffffffffffff5ff9beff9b6d2ae7fcfcf9501fff7ffffb7f4024007ff82aa8a01ffdbaa36fbfe27ad9b9ff3736dca7ffdf7bfffffb6da55fffeaaa2a87ffffffff424bf252afd20fffc003ffa0ff924a4b2496afffffffffff1224000
  | 1, 2 => 0xffbfefffdfbfff3ffffcefffdfffffceb7fceddff59fffe657ffe5ffbffffffffffdadfffaffffdbffffe4ffde4fdfbf1efe665ffe78ffe7748bf84bf1e09fc3c3cf0c5f85fcddbfb7dbb7afb5be1e1fffd03fe19c706dc7007fb76a00fc03c6d00039ffffe024007fffaaa8aa1ffffaa3
  | 1, 3 => 0x90629906244614c0c1335800340093ef393e7efc7bf9997ff9e3f59d89ffbc9eb66e3dfcccb768f1ffcee917f097e3c13f87879e18bf0bf9be3e48a12e0122557c05f0e4bfd71a45fc25f8504fe1e1e7802fc2fe6dbeff9bff7ee7fcfcfbf38fdf2efcdf7fcdffbf73f67e7dd9cfff97fe
  | 1, 4 => 0x92525924b57ffffffffff89120000e0db8800ab6ed401f8078da00000004800000027f0505140024000003836e1003c5bb500780183680018fffff27ad9bffff776ddafffff7ba45fc25f8f04fe1e1e7862fc2fe6edd01ed0387d80f0f0c3ce81e80c8042480492a73fe7e7df9c1220000
  | 1, 5 => 0x6fbfe6ffdfb0b73f2afce76fdfff93ce313c6cdc73b9996ed1e3ff9dfffb6bfffaafdb5fffffc3fffffffffffe024006d6faa80aa1edffaa3fffff0d20abfffd554550ffffd5ffbff7809001fffeaaa2a87effea8db6b69b6d2a00000000001dbb7fff6fbcf6f9fbed6fffd7fff68fd676
  | 1, 6 => 0xb7de7b78d9bfffffffddabd7eb3b75ffc75fff0dfebffe7fe7fdfffefffffc04800b7fa50514017f17506dfffedfffff3fffe7dffefffffff6dada012000000000000076edd5180000756ff00001554556000015609e7989e366e7fcdcdb728f5f2cedc7c91d7ffc244affd1ff9c97fffb
  | 1, 7 => 0xffdf7ffdffffffffffffffffebff5bef3dbe7eff7bfffdfffde3f59d800002d038700000a0c28c00000880000000000000000000000000000fffff012003fffd554550ffffd51c9292ff6fffffffffffffc489157000002492d50000aaaeabc0000001ffffe024007fffaaa8aa1ffffaa3
  | 1, 8 => 0x6ffff6ffffc0b7c000fff76fffffdba03da0205b01e1e1828503d0192df79ed6122fffffffd542f5facec4f38c4f1b373d67e7d9947af9676000000000000000000000000000036849124245ca41b9b0003ff41bd122fe36fefd27f0faffebd7e17f37ffffe024007fffaaa8aa1ffffaa3
  | 1, 9 => 0xfffffffffffddabfbfaaf7fe83fe378db376efdcff9f9f7e73ffc1ff05001ffb7ff900aaaaeabc0100ab9fe92ff93d7fe97fffe1e7fff47fcb5002b4040b60003c3000a068032257fea5fdfa4fffe1e7ffafcbfe6fffffffffff924aaaaeabc4900ab9ffff4024007ffaaaa8aa1ffffaa3
  | 1, 10 => 0xfffffffffffffffffffff9b522ae7e8497f6ffffa41fffd57fff41ff000003f252a0000aaac0000000ab8915b09361412907878000bf0bf9bfffff6ffdfbfffff7efdefffffffb7dff13f6edcff9f9f7e73ffefbdd22fe12fc7827f0f0f3c317e17f376f3cd6f9bb7ffe7ffff9d7af9676
  | 1, 11 => 0xff5b7fedffffffffffffffffa3fe13ce313e7efc7199997779e3e59d8706dc7002ab76a00fc0006d000384f38c4f1b371c6666599478f967648bf84bfbf49fc3c3cfaf5f85fcdb7def37deddc7199996653f7efffedf71ede3e7fb8fcfcf3eef1facedfe92ff93d7fe97fffe1e7fff47fc
  | 1, 12 => 0xfedea80002aabaa000002ae00000796faa0001555d5780001502df71adf3e6ffbdfffffeaf5facedb0c33b06448c0181820638506989ffffffffffe492aaabaaf1245eafdba03da070fb01e1e1879d03d0193fffffffffffffffffffffffffffe901200000012902828000bf00280
  | 1, 13 => 0xfffff15201ffffd557553ffffd53fffff809001fed4aaa0007ff40a82df79edf3f7ff6afffeabef5a0ce9feb6e000007fffaaa8aa1fff42a02508224848b9483f3e0003d6833a5ba93db27afffffffffffd4bd01924901640285d80f0f0c3ce0048001fa125f92957e907ffe001ffd07fc
  | 1, 14 => 0x279e7278ddf8f3b332ccf3c7cb3b79fb6f9ffabfffffffffff6dfff8f8f9238ffd54895ff03fff92fffc6056d806d2a016e0001f9c002b8034affd4bfbf49fffc3cfff5f97fcd805b401b0a005a00007860002e00ed420892122fd20ddd8002f5a0ce9fffffffffffffffffffff36a455c
  | 1, 15 => 0x92525924b57fdabfffaaf89000005acf15be2e5ffe1ffff865eb659dbf424bfb7fffd20fffeabfffa0ff8917f097e3c13f87879e18bf0bf9be3e4861b4012255540550e4bfff1ed7feedfdfbffffffffffefcbfe6dbef79bff6ee7bcfcfbf29fff7fff20000000007e902aa80011200000
  | 2, 0 => 0xffffffffffffdabfffaafffe83fe33df733feedcff9f9f7e73efeffdf8f923bffaa4895ff03fc392fffffb5ffa024007fffaaa8aa1bf2fa83b7de7b7cfdfdffbfbffef3d7cb3b7dffe809001fffeaaa2a87fdfea8fcf92004800fdb55551543b6ff547ffffffffffffb57fff55fffd07fc
  | 2, 1 => 0xe3e48f3ff552257febfffe4bfff1fffff8090abfffeaaa2afffffea8d22fe12fc7827f0f0f3c317e17f376fbce4f9bb7ffffefdfbd7afd676a7de6a7cfdbbff7ffeffebd7eb3b49292c925abffffffffffc4890001beb69bff2ae5b4fcfbf01fff7ffe0480a00142800780001e60024000
  | 2, 2 => 0xfd092fc94abf483fff000ffe83fe36d6d7ffffe0001555d57bb76ffff8f9238ff806db5fff3fc3b6fffc7ffffffffffdbfd7d7ff5ebf8bfdffffff012003fffd5545509b52000000000125aa0000000557800000009e71adf3f7e38ceeefbbcf1f2cedfffff6fdfbfffffffffffffffef7
  | 2, 3 => 0x6dada6db4a8000000000076edfff804f001e0e04fe1e1e7860e82584922fe12fc7827f0f0f3c317e17f37d7db00240036daaaa8aa1ff7faa392525924b57ffffffffff89120005be615be745fb6bfffff85ebf59dbf424bf252afd20fffc003ffa0ff8df7fcdffbf71ee7e75f9cfdfbfff
  | 2, 4 => 0x27dc7278f9f8e3f332cfb3c7eb3b76849764a55da41fff0007ff41ff1218e521c9900530000cd50a0d312db7f4dfebd13f87879e18ffdbfff48ad849b0a000000000005685fcdc9292c925abffffffffffc489000249496492d5ffffffffffe244800090431b0e4c8000111244a8502989
  | 2, 5 => 0xa4801200000000000000005c01928011202040000000000103401938f9238ff804895ff03fc392fffc7fa125f92957e907ffe001ffd07fcb79c6278d9bfeb3776ccabd7cb3b017b681b5aa05be0007ff800be00ff6febf6d2afff0fffd403ffb7fffffffe024007fffaaa8aa1ffffaa3
  | 2, 6 => 0x1b6d5554550edba150245fc25f8f04fe1e1e7862fc2fe6ffffffffffff7fefefffbdfff7ffe18125fdbff8000555755e248055cb7de7010003fffd554550bd7e9115ba03db27afb01e1e1d7fd03d01909e7189e366e7acccdb328f5f2cec0024bfdbff8125555755e000055c
  | 2, 7 => 0x48bfd4bf1f49febc3cf0f5f85fcdfffffffffff6ff5f5ffd7afe2ff7ff424bf252afd20fffc003ffa0ff925edb26d6afffffffffff122f80302525024b540b7c000fff00120005ba93da07afb49e1e187fd03d0192dd00ad0382d8050f0c3c281e80c9fffff6fdfbfffffffffffffffef7
  | 2, 8 => 0x27bce27ad9b8e33332cca3c7df3bfed6d7eda55fa41fff8007ff6fffdb4249b252a00000000001dba0ff9dfdb5dffd576dafffdfe1fffffff6fbfe67fd9b9ff3f36fca7ffdffbc9200492501fb6bfffff844890003ffb7ff6fafd80f0f0c3cfdbfffffc7ed00240037faaaa8aa1db7faa3
  | 2, 9 => 0x481b04ad1e09fc3c3cf0c5f803cc7ffffffffff2495555d57bb76fffff424bf252af520fefc001ffa0ff9c7c91effc3a44aff87fe7c97ffe7000006c94a8000000000000002ae7e8497e4a55fa41fff8005fb41df3feffbfff7efffcfffff3bfff7fff24a4b2496adbfd7d7ff5e1200000
  | 2, 10 => 0xfd1b2fed5ebffc3ffff0cffe83fe71fb6f1ffaa95bffe07fff25fff8c302483002a000000000004900039fffffffebd7fffffffeb9ffffffffffffffffff693ebebaffb27a2be000000000004a41e1e00004800003ffffffffffb7fafaffebc6d00ab9ffff5ffffd7ffaffffff9fffffff
  | 2, 11 => 0x9480014000090000075ffc71ff00dfebfea7f87fdfff8ff424bf252afd20fffc0026d00ab9fb7f497e3c7ff87af9e19ffdbfbbdaffd4bf1e3ffffd7cf5cdf97fcdfffffffffff25bf555fff892bf57ffd6de492d5fffffffffffffe85400024a0002a8125000001e0000000
  | 2, 12 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffd1ff3ffb6b8ff80fdb5ff53fc3fffffc6000000000000000000000c95baa3fffffffffffffffffffffffffffffffffc89001fffffffaa87fffea8fcf923cff80fdb5fffffc3b6fffc6000003803f8000005601e000001c
  | 2, 13 => 0xebed8ebfea1b6d7ffcff0ffbfffdffffff5fff1ffffffe7fe7fffffeff424bf252ab520fafc0017f00fb9fffffb7f7effffffffffffffffbb1400714001e4028003003004000200000000000900a0a0028501d0083f424b82500fd20ff50003ffa0fc1ffffffffffffb57fff55f368055c
  | 2, 14 => 0xf7feff7ffdffffffffffffdffffbffffffffffffffffffffffffffffe4949609280ffffff53fc22448001b4b6bb5b7efffffffffffbf24798ffffffffffffffffffffffffffffc92928120a1ffffebe7ae44890003ffffffffffffffffffffffffffff20241248287ff87fffe191200000
  | 2, 15 => 0xfffffffffffffffffffffbf7ebbf77f6d77ff54912bfe07f87b7fffffffffffffffb76afafeabd7f00fb9efc9feffc3ec4fff87fe7c9fffe7ffffffffeabfffffffff0fffffffa45fc25f8f005a1e147862b42fe6f6024362428fd20fffc0037e00f31fffffffffffffd7ffff5fffdbfff
  | 3, 0 => 0x48bf84bf1e09fc3c3cf0c1b0028c49292c80001fffffffaa844890003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5b7fc94abfffffff550fffa3fe00000000000012a0002a8000be00fc4003c2500fd20fffc003b6a0fc1ffffe06c287ffffaf9eb9ffffaa3
  | 3, 1 => 0xf3f6de3fe03fffffd4ff0edbfff1f4848744a50da41ffe0007fd41fe3f424a40000fd20fffc003ffa0541b17f1b7e3c7ff87fffe19bf0bf9bdaffd936b57ffffffffffdf97d41fdffefdfffbffffffffffffdfffef8fda38ffd06ff5fff3ff3b6fffc7ffffffffffffffffffffffffffff
  | 3, 2 => 0x1fffffffffffffffffffffbfaffdf48bf84bf1e09d83c3ca0c5f803cc7e849244851fa41ebe0007ff41ee3fffffffffffffffffffffffffffffffffe7feaffffffffffffffffe3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 405 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 405 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 405 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 405 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 56
  | 7 => 489
  | 8 => 462
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe73f704ae466a9a4e3bf5862a57ec2678c7de18b
  | 6, 0 => 0xfdb72b8dfc98f84bf30b4596f117b025ee1c2cb4dd388ccbd2690e5cd2665c2ed03ec016ccab3dd9c9bd7a7fc8afd646c6e4b3d9c63d6297c04dffedb694c7d7af92ad63ad360727aa56d0f2a63d40679fd797259c84085199d5b27296a5ab39928d44868f342f998d96acd988d40c7087fccc9c820d69f281531d5e7d19212a785431dc73f1e25e7184d7666efbebc0690c891663a5f72b630861a45f5351005b951c7759ecbf155100fc8c4f5865c34961bdcb42943b9b3ed88b2f2e22f9592cbc4ad725d7aa53246458112071186815ed4b2711502f5210b8965f01219ede
  | 7, 0 => 0x237cdf75231151c222c533c922508b8921833ea121811b9d2141864720e5525020b904b8205b4efb202c095d2014f6c61e6fda161e164d8a1cd9d5571c1b4f211bf5e1041b8667f21b6db82a1931313f185335d217b4472e178e88c91775f570166030cc146ac20b13db80c4130290281268faa012373fbc12344f22120d0f3e10d0e74110a1038e0f944e600f3ec5f50f3a550c0f2360c70dac57240ced781e0c51f0e90b9916730a448bfe0975d7d2094af2620894db8b0891d3ec07b708d80703f3cf06e2624606b831c80693111506702c4b05cb050504f27c6e04c274a204bc7839049854cd02d6b5970286d2bd0217f6ea01c8edaf01701e9d00e34541
  | 7, 1 => 0x4090221340857a5640560b373f341a963f0ca2f23e1326ac3db5a0413d7d44913d0d0d823cd5f34f3c1464d73ba5cbe53b8dcaae37d726b936e9b4de367e9fd235d2ac59341521d8337f06c133153461321c086431fa49f931d1dc0f31cb1f3231b1172130e893b330e2f8b830c1874830be6335306723462f3605002f30353c2eecde952e2d98992e0a8a5a2dcdf0c92d8fa4172d4b4a562d134fae2cf997152c46766c2bdfc8002bc41b672b92157d2b18875c2b00915b2aa9d01f29ec03e729e348752934204d28c82b4228727a442829122c278b7ca5276fbca3274327e3268b5817265736292604191425b1f571248f15d7243a279323f4142323d66c01
  | 7, 2 => 0x6446204963e0daa362d1bbfe62ccf2c4610723526105ed176101f15c60ad96c6606293f3603d677f5f57bf115ef794da5ef28c9d5e7a48b85e0501665c5e381e5bc1c96e5b50d13e5a82492a5a3f1ea55a25d205598fc8a559775ad4587c4011586b5a9a580f9c8b57bbc010576a25dd5738a9f557105f8756a319c956887ab055e5f96d55b68b6b5463fdb55402e19b53b74a9a52f646eb517d8ba050ffbcde509dcead505c8c795030d89950145d9c4ea8df604d77ae3e4d5727714cdeec904c1cf3cc4b9e033e4af7ca6349b1e55249680422489bf204480d3d3746163cbf45f6b3fe45ec0c4145d30e8d449cab7f446036eb42bf322f41d6f37d41ac3231
  | 7, 3 => 0x846045eb8447b5258422344c8395fa12837e504a83276b4f831cc3928255a15a823aeeab81d3c32f81ab1ba08159c9f07f570ff07eeebb767ebd748f7e0913087d0305217cff4c067c53bca77b4e4f277b0f8c157a618aea799058d57923b56e78e72dcc78bfb359780e3b13775bb929770b5dba765476527603029975fda0f175e9fdec759330d27516bf6674d11cd37429c6ea7415c8647318b350731551ac71b92228715367b17047e4446f776f6e6efde4a66ee49ddb6ed9ebf36e3149cd6e295eb96dff6f096d97da976cf2899a6ce9a7256b2975c86ac05b686a9dabb86989a0f668493ead68195819679e9220670364cb65f834e664e7d4c564e4a61b
  | 7, 4 => 0xaa66fef0aa1d5a1caa048108a92d13a9a920185fa8050626a7a34756a7643be9a71f7285a659ee14a640357ba637c91aa626a7f1a543fac6a4dddfcfa3120dc9a2d4b0bba23cb56b9f73db939f22f3a69ef5815a9ee8402f9e5b78069d693aad9d382ad59d1992669c7455d99b3bcf879a757b5a9a53094c99ffa31e99a96ef6993a630597047a5c96ec295d962e593b9621f42294b45690923e8a8f916f65b49114064c90faa9729063591e905fae468f212ce38f1371988deb1aab8d4c72af8d32f1478cc4c84d8c492e8e8b333b408ac96ee18a6c67b389aaf21e89a81592896d434e87ef607b87a89a1d878ee18486a4b7d6867a875885caad4c847892e4
  | 7, 5 => 0xcdf784aecdd1fc9ccd886acdcd679067cd3d5fe9cc8c178bcbedf5bbcb64243aca6dabcfca2fd9bfc89ee897c861f688c81d73e1c7e56ff2c7668962c6db6c58c6ac3bd8c616139fc5fd924fc5fd5b5ec5c6048cc49e94e4c491dd22c2cd0c77c1ef4465c1e6d52bc18604b2c1609695c0ad224fc03691f8bf4c849dbf40bc43bdd57c3cbdab94d2bda6d551bd816734bd67066dbd57b953bc9c0c5fbc09c92fbb22517ab9b17a84b9042b79b89a4bd5b7ae08a2b7a1f54db777c4cfb7599c14b6c11026b5f18713b5a4d64fb5179399b398956eb2df2d80b21132e4b17be717af533944ae5f719fadc0bf04ac82173dac65e7a8ac5bd2c7abbbaa1baba21d90
  | 7, 6 => 0xeb7c2e94eaf38a52ea5ac554e92cd22be7e1bd1ee776c717e630e206e618b202e5d3c32de4f43369e4d3fea7e2e25028e2d2a4e7e2a182a8e2269ec9e13de105e0f8803fe0cbc117e0c3e70de02dea8ddfc005fcde635fcdde1a2cf5dd8c6fafdd41dc4add1950dedd191330dc9f5b07dc71d6f2dc185a64dbef145fdb8b9fa6db4e918ddb126aabdac3ef8bda78f9f4da706628da328475d9c529f5d98405e5d962ace9d9521e35d8c02ba6d74b9fccd72631afd6dac6d3d633f60ad5d34a53d4f9c91cd4d75b0cd4b36f30d43ee6d4d40fa247d3c8e790d3c5372bd3984e2ad3014440d28a48fcd23315a7d1b12bfdd09a36e9d06b46eccfb91ec9cf1008b0
  | 7, 7 => 0xff91ba4cff79cee1fef5b678fe955d54fdd85e3dfd9c6aa0fd3cf676fcef2995fc5b1017fc161237faa06856fa7ade33f9fde3c6f9ceb346f90e82a9f8e60afef8c43025f87c35dcf7efff24f7bcc0f1f7aedcd5f72cb833f5ef83e5f51d45bdf4a67251f496adaaf3cf99bdf3704b79f3077764f264f621f223f13bf12a388cf0e04fd2ef085f30eed2b9b3ee936416ee5ea42fee5d2287ee573222ed44dcb7ed0991ef
  | 8, 0 => 0x20413c611f6c42e51f598dcd1e4a28f41dedaf2f1d6cc1251c4f9d401b7a5e6c1b23c1681afe2ed51aea0a4d18d249fc17beeb92179e9253165c071915ecdf7b15c9f8f4143b447a13e03d4013172ba7127e084311aa665d1088948f100ddd370fd78a7a0f5790440f3ad1d20f2555520f0eb80d0e0815b50dcb36fc0d1f0d050cf90b1c0ca67d530c96cc030c8c6ab90c773f860c6a0e1c0bfe0a830ab35a530a7b81a90a6e173a0a39349c0a332f510958a75707db97c8074f616d06eb5efe069910f8068a02260650719205dedabf053879fc05133d140449746d030b9f2e02aad2c5029f3d0301dbcf080163536b00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x3dc259163d5b38783d421e443c82caf53c72e43a3ac240543ab903833a5d6d8d3a3de66b39b5888338b5980338334b8d37db8c5937839df3375cae6736b8da2f36703f89360b263135758c3a353ad8eb351f28e73517af4534f2412834b61b21342fa729340a2dc333fa8a6f3380ffa7331bd8e2326090e2321af59831cf51d531a90883315b8c38304d10ac2ee480802ed6cecf2e8161812e5ad0f42dc2dfc42d194d4a2b7606152b6edaf12b61d0852b57d14a2adb030f2a709c152a4383fa29c146902993b03c298a64c92946da27292cd5a027700177265163082629e4ba2603f20d25cf8ed2254a64ef252c39f924ebbc022406283b22a83ace224ab559
  | 8, 2 => 0x6633c4bb65a07173658d4dec650d0185640b0b2163e0daa3632cf89861ba2ea6611f4c9560e283726067bfc35f0070025ec4e5225d9313835d7a95f95d220a4f5c99a7b05c2fe5c95b642e405abc8ed05aa50f235a659f5159d44cdb57071c3856f6dacc56bc14ea547a381d5464510053af9a6d5169f3c25148bef55146eedb5024b8534fb656414f67b15a4f47666b4f3dc68f4f23b3f54c976bcf4c197ce34beff0934b8bd0864b68370a4982a83a48729a874824f9f147aa86504732c7a14719203d460f7327455186bb45189047451304ac44cc331244bce07c4273a13c41063c8740fbaa51404f1c0b3ff68f7c3ea9d6383e95daab3e8e344a3e70b658
  | 8, 3 => 0x85d2e5c485618e7785096e75847d64f584515c62835820f58269d1828245fc6c81a0fddb81825f1680bf2f29808328c38059a252800163fe7fd0a08c7f3218677e66cd0b7e1a41d17d7af2fe7cd45cc07b0410d47a915ed17a73dcc57a72d59579eed83c79eac4a4796de2c7789c2ad6781bbe887703944876c6f065768084537656ba3b7610422375a338447546e97a7433b9e77432ac4a73f2d57473d6544573c806ee731551ac723112c2722f1a60716e180b6ff842d26fe334a96def1a866dc9ac696d7021b16c3fb0cc6c2af9786c21c35c6be756ea6be59fe469f7689d6990f250698745fb696c7d4d686b79bd67c38335670c27f9668492776673a3f3
  | 8, 4 => 0xac03c689aba72f48aa8f5ebaa9dcb0daa90c755aa854886da8249728a787170ba7325707a637c91aa51d260fa5131d6fa4b1058ea443ceb6a2856c099f7083209f665d639eb37de09e87d3649e7fde839e6b37349d7dd3be9d74f3089c8387569c702a6a9b3bcf879af4a6149a24df7599ef25fd99563c299953801d98cdf0cd98a02c339856c76d980b9786973ed5bb971576b395cf9faa9575775e93b4f31692b76c1d92251e76916cbbed90bdf752904481bd8ed83cbc8d8d8c8c8d6196138cf5db518c564a1f8c2c63ac8bd5dd3d8b44b64e8af104c38ac9c9408abc432d8a31c07589aaf21e891d8b73890870db89002969887fc317878f7c00873abcfc
  | 8, 5 => 0xcfe6bf07cfa4cb5dcf2bfc21cf2a06eacd221a8ccd087d4bcb4cccc0cad798a1c93813c2c88e04d1c8056c20c7d6cdfec7a1eb60c78ef939c6961c3bc5abd254c550af1cc4fea445c401c7bcc3c94e1ec35c2706c31a71ffc28895cfc25b793ec24a4dcbc1c961a3c1a17268c174ce48c007f3c7bf932072bf6ba5fcbeaa9bedbe46a967be3cff8dbd919daabd29a123bcb08eaabbe65413ba6412eaba5dd02cba193071b94a71c2b91fb8a3b917cd8fb8d96746b7304f88b6b87180b5f3d32ab2de2e72b29d1a79b21132e4b1c7f7b8b1b9b89cb12b8a76b0ba412eafe6373aaec60e88ae9e95c5ae320383ae13f666acade3f4ac905a35ac6a2aeaac0707d9
  | 8, 6 => 0xf4a87c20f42190f3f2d294c6f2d2750bf2806609f16dda4df110d2ecf0ed0e96f0ca0198f0c94cbfef86a911ef83ac5cef56e089ee43f5cfee40ed3bed4cb68cec4d3744ec49cb77ec02065ceada512aea35130dea1cb7a9e955a311e90c618ae7b46f4be7919837e7484ecae6b6c017e646e807e6351d4ae5b9d19ce548998ee4f1973be48b24f7e3e7eb29e3db6be9e2b31bb3e1f7d916e1daa23be052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4df7e4a35dd4e61d9dcdb46dbdc6d9039da3e4308da3bba91d97c6582d962ace9d8a178c2d8a058a1d866e599d64c5e49d4a1fb70d4950c5cd4029aa7d1866965d14d2c02d12c9509d0a58c92d0a04b2c
  | 8, 7 => 0xffdc5800ff4ee851fea82cddfdcbb131fd23babefc481500fb8c9ad2fb7f6cb6f7e6f7f4f6b1a46cf5fca222f589f083f4ea3e47f4d53b27
  | 9, 0 => 0xfbb07c3fdec9a6b6d292fa8ecbc2a3a1be137c31b2f317faac905a35a31aba40a11191f49222e770904481bd7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d475dbbe83f2081f13dd5d1c131caa44b2eaf1240227957f719d9378515d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc4260413014c18820980a7041310c053820988602c4200c0300
  | 6, 0 => 0xc41886a98000150420808000b10040180310d5300000826210080188354804004090040000460d5201003086a90080080008800004c08240200310c02000021884101620c4354c0230621aa60000421042020013020900e00c4354c00004018040118310d53000013020900800c4200800008c1aa40200260412014e0826218080108540808004c08240318310d53000021884101200c4300c00004c0824020063141202
  | 6, 1 => 0x318a09010018435480400c41aa4020004880200001b020901001183548040086210404002000e200001b020901000800188000020988402004110820200188209008004131080400c41aa40200610d5201c41886a9800010841080800842a040588310d5300001b020901600c4354c00004c0824020036041202
  | 7, 0 => 0x100000104404000b02440000621012000008262100800c40088000000000004000010c10100024031000000000000000000142000000000001003106a90080059038800000002420400260412010000000001000001044040000000000000490920000000030808018c5048080000000000000000a1010000000000000000584040000014204000000000000000a08810000a00880000000000040000006101
  | 7, 1 => 0x4208080000038404006218040000304c0200000008608080000000000000901c400000000000000014409000008503880000000000000000016101003006a900001802148000001102400000480e200000000708080012018800000b0144000000000001000000000100080204800000b004400000010c101000240310000000028404008c1aa40000028c42000002c40100000000384040000000000000280e200
  | 7, 2 => 0x95038800006c08240400000d51010000086081000990088000000014202000280220000192071000000010440400c620a400004350c20000000000008000e31080000000000000026041201000000708100000018404006202c4000025406200003106a90000118354800000000000200000161020019203100000c4300800000000c20400360062000032a011000000020040000000000020000104102
  | 7, 3 => 0x1886a900000d810480000001882020000000000000244290000000104404000000000200000c4101000000000000000310404000000c202003110c2000001c6a9000000e008800000000000000058812000000c6a900000000184040000180200000000e1020000c0110000000028400000021820200600852000000005080000000484040000000002000000e102000240310000000038404000000c2040000012100
  | 7, 4 => 0x9080800004304040007024400000004110100000a808100000320404004000c4000016412200001b02090100000504408000000000000000c81010000c091000000000000400c01aa4000025412200000008408100000200400006482440000048c42000000007080800c8310800000000420000000c4101000006a880800003104040000000002000000000000014011000001600880000001082020000000000
  | 7, 5 => 0x6208080000000000002a8144000000000000003006a900001084248000000000002006008520000034401000000a038800000001c20200000d5101000aa0110000000000000000502c4000003802200000000308100119008800000500c40000048d52000002c0110000000104404000010820200001011000013020900000c442480000c0192400003604120200100071000018835480000030044000004802200
  | 7, 6 => 0x2440100000062048000080a004000000150102000b20710000188354800000001c2020000012100000008208100000310404000b00c40000310d520000000840810008020480000002a0204000010c1010021a8610000188304800000718840000000161020013020900800c832480000c41aa40000000000000032884900000d8018800000002420200000000010000064080800005404080060980400000000e101
  | 7, 7 => 0x80424800000000000000000121010000000000800c4354800006c08240000000411020018801100000060088000000190202000000e10200000000010001202880000000142040000012101001320110000000504408000008220200038812000002401100000d9008800002c81c4000000041102000000000000000420408000021820400600c9200000000000100000210404000b01c4000026012200
  | 7, 8 => 0xc0110000000430404000021820400000c8101002188410100012058800000000000000048c420000000000000000004840400002022020000000000003086a9000000000000000000000020002909200000008208100099008800000918840000320c420000190649000000000000000000000000000000000002120110000000028408000001c202000380220000000808808000000000000842124000000012102
  | 7, 9 => 0x184080000100200000010c1020000000000000c40088000000190202004210420200000070808000004840400090044000000000000003108a90000000320404000000000400059092000001407100000d8214800000020820400360412020001c0110000000000000004a9884000000000000000006a8808000a0188000064988400000000000100000208808018032480000091024000000000002
  | 7, 10 => 0x808808000042040000090044000000006101000aa0710000000000004000002420000260412010000000000800001044080000000000000580e200002028010000000028404000502c4000000000000000b207100000d8214800000001c20400038062000001c01100000160188000000014200002008120000000840810000000000800641924000000141102000000b0810000005840800621aa4000000101101
  | 7, 11 => 0xc900880000000000040000016101000140b100000c40088000000108202001640e200000000000000098104804004c004400004210920000000860808000020040000621004000036412200000140910000118354804002c81c40000000c81010010a0510000000008400006202440000048022000000005080800850088000005024400000000a10100032091000000000000000c21924000000101101
  | 7, 12 => 0x4c08240200260152000000086081000d8104808000002c202000480e200000000108000000404404000000c2020004816200000000b08080000000004000001420400200c0200000000000000000000000000018820200000000020000000000000120188000000202202002540a2000000000000000000000080000190202003240a2000000020881000c4028800004a8044000000000001
  | 7, 13 => 0x188409000000001840400002a020400631052000001c84900000c9058800006202c4000000000002000000908100118354800006c10a400000000000100130209008000000000400032124000000108102000146a90000059008800000000000000310c0200000000908080000000000000001420000200812000001401100000d5008800004c81c400000000a101000240b1000005504880000000242040005885200
  | 7, 14 => 0x8088080000058408000019020200000000000001409100000c443080000002822040020002200000008608080000000000006200440000038062000000003081000120088000000000002000010810200000400800000000000000001aa2020005802200000000b080800d8104808004020240000000161010013020900800000284040000218202006541220000000620808000000000800842a04040026412200
  | 7, 15 => 0x610d5201001b02090100000000000000018820200001081020000009081000001044080000000000000600a200
  | 8, 0 => 0x8000003840000002122000000085100000000b08000000104404000002c204000001210000000070800000005840000000042000000100100000002a880000000000040000004200000000610000000070800000002840000000000020000000001000000000000000354400000000000200000c8100000000108000000404400000001c20000001411020000000000000000184000000218200000000a101
  | 8, 1 => 0x428800000004840000000142000000101101000000000080000000008000002c20000000021000000000000800003044000000000000000000e1000000007080800000000080000000002000001610100000000010000004840400000000040000006100000004a880000000284000000082204000000000100000808800000031040000000000000000000001000000708000000000004000000420000000c8100
  | 8, 2 => 0x600800000042440000000000020000105100000004008000000018408000000000200000000020000000000800003244000000000004000000000200000090800000035440000000242000000015100000000708000000054400000000000000000000010000009080000000584000000202202000000a100000000000100000504408000002420000000c910000000000000000001840000000000020000002100
  | 8, 3 => 0x40880000000000040000014200000000000100000a08810000020440000000000040000000001000000908000000000000000001420400001081020000005080000000484000000000000000010010000000090808000005840400000000000000000000000000b080000000484000000000002000000000100000620800000005840000001aa2000000000002000002088100000038408000001c20000000c4100
  | 8, 4 => 0x84081000003204000000082202000000a101000000708000000214400000001c2020000041100000002a88000000018400000000c202000000610000000090800000031440000001aa20000000000020000000000800001544000000000002000000000000000808808000032440000000000000000108100000000000000000000004000001c200000000000100000000010000000000400000000040000012102
  | 8, 5 => 0xb0810000000000400000042000000016101000000000080000000000000000420000001411020000007080000000000000000100200000001210000000868800000000000000002102040000016102000008608000000310400000000c200000000e10100000860810000000000800000000020000002100000000000080000000008000001420000001411020000007080000000000040000202202000000e100
  | 8, 6 => 0x100000028404000012a200000000000200000030800000000000400002122000000000002000000000080000048400000000c202000000000000000400800000004840000000000020000012100000000000080000038408000001c20000000151000000084080000004104080000000002000010110100000030810000000000400000142000000000001000006488000000028400000000c2000000000000
  | 8, 7 => 0x6208080000038408000000000200000000000000000000000003104000000000002000000a101000002088100000018408000001c200000004110000000408800000000000000000242000000016100000000308080000000000000000000200000c41000000003080000000000080000000002000000a100000000708000000424400000002420200000000020000000001000004144000000188200000010d100
  | 8, 8 => 0x908000000000008000002c20200000000020000003080800000000000000014200000000000200000070810000003840800000142000000002100000000b080000000184080000004200000000000000000090810000000000000002022020000016101000004008000000048400000000000200000c5100000000000100000000000000018a2000000000001000006208000000000008000022a200000000a102
  | 8, 9 => 0x5080000000584080000000004000000e10100000400800000005840000000042000000000001000000b08000000000000000022a20000000000010000060080000000000040000000004000001210000000000008000043040400000822020000000002000000000080000048404000000000400000000010000009081000000000040000014202000000000100000620800000000000800000000040000000001
  | 8, 10 => 0x3080000000284000000218200000000a10100000208810000001840000000000020000002100000002a880000000184040000000002000010d1000000000000800000000040000000002000000610000000a08810000021040400000142000000150102000000000100000000004000002c202000000a1000000000000000004204080000004200000000000100000208808000001840000001022000000002100
  | 8, 11 => 0x4a8800000000000400000142000000101101000000000000000008400000000420000000000000000000001000000484040000024204000001610000000010800000000000400000000000000016100000002088080000018408000001c200000000000100000608800000010440000000000020000000002000000508100000058400000001c20000000c410000000808800000000000800001882000000000000
  | 8, 12 => 0xb080000000000040000000004000000e1020000009080000001044080000004200000001210000000000010000001840800000242040000000002000000000100000000008000001c20200000c41000000003080000000284080000000002000000210000000000000000002840400001822000000000002000002088100000000008000002c2000000041101000006208000000000004000001c2020000000001
  | 8, 13 => 0x50800000040040000000042000000002100000000908000000254400000000000000000c41000000000001000000084000000000002000000e10000000090808000000000800001902020000012102000008288000000048400000001c20000000c0100000002088080000310400000010a200000000a100000008a880000000284080000180200000001610200000030800000035440400000142000000000002
  | 8, 14 => 0x2102000000000002000000b08100000018404000021020400000061010000009080800000584000000024200000000a100000000000080000038404000001c2000000000000
  | 9, 0 => 0x400000000040000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000200000000000000000000000000000020000000000000000000000000000000000000000000000000010000000001000000000000000000004000000000100000000008000000000800000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 151 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 151 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 724 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 720 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 724 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720))))))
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
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 517 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 517 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 34 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 34 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366915600970985405395667565674496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111233__k11_aux

theorem PEqualNP.Outside.V_meta_111233__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915600970985405395667565674496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915600970985405395667565674496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111233__k11_aux.upper, PEqualNP.Outside.V_meta_111233__k11_aux.lower⟩
