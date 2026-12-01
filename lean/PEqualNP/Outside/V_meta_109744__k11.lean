import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109744__k11_aux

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

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffff0f0ffff0000f0f0000000000000fffff0f0ffff0000f0f0000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfff0fff0cc00cc00c0c0c0c000000000fff0fff0cc00cc00c0c0c0c000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffff0f0ffff0000f0f0c0c000000000fffff0f0ffff0000f0f0c0c000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ffff0000f0f0000000000000fffffff0ffff0000f0f0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfff0fff0cc00cc00eac0eac000000000fff0fff0cc00cc00eac0eac000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff00ffffcc00aa00aa0000000000ffffff00ffffcc00aa00aa0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0ffff0000faf0aa0000000000fffffff0ffff0000faf0aa0000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0ffffcc00f0f0c0c000000000fffffff0ffffcc00f0f0c0c000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff0ffffcc00faf0eac000000000fffffff0ffffcc00faf0eac000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_116
def pairsG : List (Nat × Nat) := [(16, 80), (20, 52), (20, 84), (36, 52), (36, 100), (48, 52), (48, 112), (64, 80), (68, 84), (68, 100), (96, 100), (96, 112)]
def r1sG : List Nat := [16, 20, 20, 36, 36, 48, 48, 64, 68, 68, 96, 96]
def r2sG : List Nat := [80, 52, 84, 52, 100, 52, 112, 80, 84, 100, 100, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74853300581456]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd114e6ba
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x110011000000000011001100000000800080008000800080008000800084400000044000000440000004400020002000000000002000200000000110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_116 goal_116 := by
    have h0 : isConstB dom_116 goal_116 = false := by decide +kernel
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

end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 5 := S_116.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 38), (10, 74), (14, 46), (14, 78), (34, 38), (36, 38), (36, 100), (40, 104), (42, 46), (42, 106), (44, 46), (44, 108), (66, 74), (68, 100), (70, 78), (70, 102), (72, 74), (72, 104), (76, 78), (76, 108), (96, 100), (96, 104), (98, 102), (98, 106)]
def r1sG : List Nat := [6, 10, 14, 14, 34, 36, 36, 40, 42, 42, 44, 44, 66, 68, 70, 70, 72, 72, 76, 76, 96, 96, 98, 98]
def r2sG : List Nat := [38, 74, 46, 78, 38, 38, 100, 104, 46, 106, 46, 108, 74, 100, 78, 102, 74, 104, 78, 108, 100, 104, 102, 106]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [48439922805286, 83623758014026]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000555500000000aa000000aa000000aa000000aa0141400001414000014140000141422220000222200002222000022225555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00ff00f0f8e0cec6dc0d31ffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaaff5af5f8e5ced7dc5d73ffffaca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440044004400440044004400440044, 36, 38)] (by decide +kernel) (by decide +kernel) low_116

namespace S_124
def pairsG : List (Nat × Nat) := [(16, 80), (20, 52), (20, 84), (24, 88), (28, 60), (28, 92), (36, 52), (36, 100), (40, 104), (44, 60), (44, 108), (48, 52), (48, 112), (56, 60), (56, 120), (64, 80), (68, 84), (68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [16, 20, 20, 24, 28, 28, 36, 36, 40, 44, 44, 48, 48, 56, 56, 64, 68, 68, 72, 72, 76, 76, 96, 96, 96]
def r2sG : List Nat := [80, 52, 84, 88, 60, 92, 52, 100, 104, 60, 108, 52, 112, 60, 120, 80, 84, 100, 88, 104, 92, 108, 100, 104, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [83683887559760, 105743041180772, 83803875070056, 61763246903348, 48500052348980, 74853432191056]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1d41a4be
  | 5, 0 => 0xbb5ea9d1b49fe53cb2968124966cf63a965ff8fb883076ed753f5738
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888c40044004400440044004400440044022222222000000002222222200000001111110011111100111111001111110088880000888800008888000088880004440444000000000444044400000000202020202020202020202020202020211111111111111110000000000000000
  | 0, 1 => 0x1110111011101110111011101110111080808080000000008080808000000000404040404040404040404040404040400000002222222200000000222222220001111000011110000111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x53c105536b05536a05361905561805753615543105
  | 6, 0, 0 => 0x536105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fff8f19ce380ff803c7f3f003c1f8019f00660dedff8000
  | 0, 1 => 0x3f67fe000360733e4247f007fff87c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15292f19ce3d4ffa5bdff7f8afd3fba9bf48e65dedffd5ad
  | 0, 1 => 0xff6ffe31176963344242b005aea0580
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc8c955d7
  | 5, 0 => 0x6946ba643ee094c61eb895280db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 41), (10, 74), (11, 43), (11, 75), (13, 45), (14, 46), (14, 78), (15, 47), (15, 79), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (36, 100), (37, 39), (37, 45), (37, 101), (40, 41), (40, 104), (42, 43), (42, 46), (42, 106), (44, 45), (44, 46), (44, 108), (66, 74), (67, 75), (68, 100), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (72, 74), (72, 104), (73, 75), (73, 105), (76, 78), (76, 108), (77, 79), (77, 109), (96, 100), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107)]
def r1sG : List Nat := [6, 7, 9, 10, 11, 11, 13, 14, 14, 15, 15, 33, 34, 35, 35, 36, 36, 37, 37, 37, 40, 40, 42, 42, 42, 44, 44, 44, 66, 67, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 76, 76, 77, 77, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [38, 39, 41, 74, 43, 75, 45, 46, 78, 47, 79, 41, 38, 39, 43, 38, 100, 39, 45, 101, 41, 104, 43, 46, 106, 45, 46, 108, 74, 75, 100, 101, 78, 102, 79, 103, 74, 104, 75, 105, 78, 108, 79, 109, 100, 104, 101, 105, 102, 106, 103, 107]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [84727447168586, 41107843458660, 108917271701033, 40747651720230, 46510457366888, 83864154745162, 46510457366120, 109278516554022, 40747651442982, 108917273414185, 40987129423460, 84727564609098]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 3
  | 5 => 15
  | 6 => 100
  | 7 => 41
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc867819694fa80e99390a5cd
  | 5, 0 => 0xfb246aa7dd2167b2cc267d95c782de83c73a3376c245ec0faf72c84ea7a7664a644cf1a5463c1cc438cd8359341fa2e9164231310f9e729700b04443
  | 6, 0 => 0x8a9fed2f8a4f9f69887b281584aa63cb7d3153c475e6d6c47401a96573b688747231a0d971c8a30e71347ed76dd542dc6c54ef556c4e00b06bd497416b4b9f9569ce5f6d5e249b865c8c93235c5fc6025b2ea9d55aa6019c5307b9714f1df9b84bbc32994b6feba84b0dafb84a9106df49331d91459a9f66451414ae42c5a4db4167bb8d3d226d743cd0106b3c87393c3bb6c6f53ac1487c398a49cd3912237435570b7034254caa3146c1702ecdf8502c92a7902aa19c13275ed4d9244286ec1f7ea0921cf4c66f1a971b4c19dec49d1762f548175f45c61700baa2164231311343da0012cbb94811d6fcd1102117ad05d224fd05052e5e03679b170071c7a9
  | 6, 1 => 0xfd39cc5af9691ed8f3d698b9ec83576dec0b36b5e87b59cbe5f9c30fe500973bdffc7207dea63e87d4bb51d0d3ebc1ead3134c11d3050af7d28dd89ccfdb77eacf9f697ecb39a8f3ca7e32a3c5c33eadc2c8eaacc26cde7fbdf7dca9b8d61784b1606fc2ad1638eda881267fa63634aca5a6347da3f1d6579bce82d49a7099869a4b67f292ef39918e9527448e5fe969
  | 7, 0 => 0xfca45aa7ee17d85bebaa5577e50ac2afd9e66a7cc853e5fac742b862c63cd4e3b1606fc2b0028674acb924e5a54a46d9a3f1d6579fe18c5796692c988425b93b825c72ab8166842f7ef30aa07974cc85796ac1ab6f7009996bd4974164cd91345aa6019c57a7aa6b552177dd4ec968ed4d5615d9459ad36639d473da39b575da2e54f1832c92a79027bad6fd204bc7c71c7fdeee1a971b4c12cbb9480ff5fcaa0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000fff00000ff000000f0f000000000aa000000aa000000aa000000aa00ff000000ff000000ff000000ff00f0f0000000000000f0f000000000cccc0000cccc0000cccc0000ccccffff000000000000aa0000000000ffff0000ffff0000000000000000
  | 0, 1 => 0x33330000333300003333000033330000000000000000ffff0000ffffaaaa0000aaaa0000aaaa0000aaaa00ff000000ff000055ff000055fff0f00000f0f00000f0f00000f0f000000000ffff000000000000fffffff0000000000000faf000000000ff000000ff000000aa000000aa00
  | 0, 2 => 0xffff000000000000000000000000cccc0000cccc0000c0c00000c0c0fff00000fff00000faf00000faf0ffff000000000000aaaa00000000ffff0000ffff0000aa000000aa00ff000000ff0000000000000000000f0f00000f0f00000f0f00000f0fff000000ff000000aa0000000000
  | 0, 3 => 0xfcfc0000fcfc0000fcfc0000fcfcc0c00000c0c00000c0c00000c0c0ff00000000000000ff0000000000ffff0000f0f00000ffff0000f0f0ffff0000aaaa0000aaaa0000aaaaffff0000ffff0000aaaa0000aaaa00ff000000ff000000ff000000ffffff0000ffff0000ffff00000000
  | 0, 4 => 0xfafa0000fafa0000aaaa0000aaaaccc00000ccc00000ccc00000ccc0aaaa000000000000aaaa000000000f0f0000ffff00000f0f0000fffff0f00000c0c00000f0f00000c0c00f0f0000000000000f0f00000000aaff0000aaff0000aaff0000aaff0000000000000000555500005555
  | 0, 5 => 0xf0f00000f0f00000000000000000ffcc0000ffcc0000ffcc0000ffcccc000000cc000000cc000000cc005555000055550000555500005555ffff0000ffff0000aaaa00000000ffff0000cccc0000000000000000ffff0000ffff0000cccc0000cccccccc0000cccc0000000000000000
  | 0, 6 => 0xff000000cc000000ff000000cc000000000000000000aaaa0000aaaacccc0000cccc0000cccc00000000ffff000000000000cccc00000000fff00000fff00000000000000000aaaa0000ffff0000aaaa0000ffff5500000055000000550000005500ffff0000ffff0000f0f00000f0f0
  | 0, 7 => 0xcccc0000cc000000cccc0000cc00fff00000fff00000f0f00000f0f0f0f00000ffff0000f0f00000ffffeeee0000eeee0000aaaa0000aaaaf0f00000f0f00000f0f000000000f0f00000f0f00000c0c00000c0c0fff00000fff00000fff00000fff0f0000000f0000000f0000000f000
  | 0, 8 => 0x5555000000000000555500000000fff0000000000000fff000000000ffff0000cccc0000cccc0000cccceaea0000eaea0000eaea0000eaeaffff0000cccc0000ffff0000cccccccc000000000000cccc00000000ff000000ff000000ff0000000000ffaa0000ffaa0000aaaa0000aaaa
  | 0, 9 => 0xffff0000aaaa0000ffff0000aaaafafa0000fafa0000fafa0000fafaffaa0000ffaa0000ffaa0000ffaaf0f00000f0000000f0f00000f000ffff0000ff000000000000000000ffff0000ffff0000ff000000ff00f0f00000a0a00000f0f00000a0a0ffff0000ff000000ffff0000ff00
  | 0, 10 => 0xeeee0000eeee0000eeee0000eeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x482100103860414028406080805
  | 5, 0, 0 => 0x384160808060e101822601838304140126001ca82100140040608a005001c5822649400704208805001c1821001400716088005001c5881e01400e0e2c10850e103021a01800716084005001c5821801400b04205005
  | 6, 0, 0 => 0x1c2021a8803000e2c12132018007080869100c0038416090006001c21f3c34030008741821a01800b0434c8a00c0000716084005001c5821a2003000e101821a01801c080c10d00c003841608d806001c58234640300080869114018018082c10d2ec0038416586806
  | 6, 0, 1 => 0x1c20304b003001c1c2021a458007082c12b00c0038416086aa6001c20b523543000e2c10500498007082c12700c0038404948806003838406086b000e105a61a018007080c12500c003841608a006001c5821a6403000e1010d48018007088c10d00c0020b04145006
  | 6, 0, 2 => 0x1c20b0a3c0300082c13214018007163479900c00707082c1056001c582586403000e1058234018007082c13100c0070716086996001c20b044c03000e118021abd8007160929900c003841a3c8806001c202584403000eb85ad1a0180041608d0a00c0038406347806
  | 6, 0, 3 => 0x1c20b343c0300082c1251401800708ec10d00c0038404e8680600383841608d3000ee5c021a0180076e2c10d00c003841609900600383841609b3000e1058242018007082da8d00c00384160840060e10582683403800e105821acd8004160868a00c1c20304340127
  | 6, 0, 4 => 0x1c20b880803001c1c20b04958007060869900c0218417086806001c20b1a3c03000f045821a01800708f410d00c00384160a0006001c20b7e3403001c1c20b04358004163478a00c0020b04b05006001c23e0434030008f410d14018007082c13c00c00704160868a6
  | 6, 0, 5 => 0x1c203046803000e105821b2d8007942c10d24c0038b0414c806001c20b583c03000e124821a0180483a2c10d00c00707082c68f6001c20b051c03000e101052201800e0e1058258c0038416947806011820b043403000e101820a018007082e28d00c003821a44c806
  | 6, 0, 6 => 0x101821a2803000e126021a0180070808d1100c0038b04684006
  | 7, 0, 0 => 0xe1058234340387082c10d2201c3849c2c10d00e1c20b060868070e10f8b043403800e105820a0183cd082c10d00e3838416086807001c5821a6403480e105821a01c384160868f00e1c20b04340177001c2021a4403000e101821a01838416e010d00f0c38416086807
  | 7, 0, 1 => 0x1c20b04b0030708c05821a01c384174010d00e00707082c10d6001c20b04940307082c1421a01c384160869900f3c38416086807001c20b0434030708745821a01c3b9082c10d00e70384160868070f2820b04340380082c10d14018384160868a00e003841608d006
  | 7, 0, 2 => 0x1c20b047868070e105a9043403980e105821a01c38416086805ee1c20b043401270e105821a014387082c12d1a01c3ae082c10d00e0038416347806
  | 8, 0, 0 => 0x38416086806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000ffff80000ff00e0f800000cc00000067400ff00ff007fc000000e0f8000f000f31c077bbff00000000000ffffff0000000
  | 0, 1 => 0xfff0ce3f8844000000fffffffccccca00e6e76ff00ffffff98b00f0fce0f87c300ffff00007ff000000e0f800000ff000000674
  | 0, 2 => 0xff00000000000f000f3000078300fffce0f87f7ff000000e6800ffffff000067400ff000000000ff0f031f0783c00ff000000000
  | 0, 3 => 0xf0f0fffcff7fb0000f00000783000000ff00000fff0fcfffffc3ffccca00e6e76ffffff00e6e76ff00ff00ff803ffffffffff800
  | 0, 4 => 0xccfcfe00e6e760000f01c007bbcc000000e6800ffffff1f07fff0000f0e0f8783ff00001f07800ffccff00ffe77000000ff19189
  | 0, 5 => 0xf0fc0000000f0fff3ff077ff0000001c007b8333335ff19189ffffff00e6800ff00f30000000ffffff1c077bbf000f30000000
  | 0, 6 => 0xff007b800000000e6e76f000f31c07000ff00001c0700000fffc0000000ccffff00e6fff003300ff00188ffffffe0f87c3
  | 0, 7 => 0xf000001c077b800fffce0f87c300ffffe0f87fffcccfb00e6e7600f0fce0f800000f0fc000078300fffcfff87ff00f000e0007c0
  | 0, 8 => 0x330000ff19000000000fff8000ff00f31c077bbccccfa00e6ff7ff00f3fffffbbf000001c0700000ff00ff00000ccffca00e6e76
  | 0, 9 => 0xffcccaffffe76ccfcfee0feff7ccffcaffe6ffe00f000e0f87c0ffff000000000ffffffff007fc00c0c8e0f8642ffff00ffffffc
  | 0, 10 => 0xfcccfb1ce7fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaaacffffad7fffffffafb7eb88cc422544e74aaff53ff44ffc55a0ace8fb2c3f055f35c2f7bbffaaacb7d4a54ffffff9290528
  | 0, 1 => 0xfaa0ca3d08440000006d6fad7ccccca25e6e765500ac48bb08355f0fce8fb7c30055530000528ffaaacffffad7aaff53b744f7c
  | 0, 2 => 0xffaaac9290000f055f3582b7abfffffffffffffffaaacb7f6a56ffffffb7d4f7caaff539200528aa0f03170483caaff53b744f7c
  | 0, 3 => 0xf5f5fffcff7fb5050f0482b783aaaa00ff44ad4fffafcfffffd7ffeeeeb7f6e76ffffffb7f6f7e5500ac00bb003fffffffffffff
  | 0, 4 => 0xddfcfea5f6f76f055f35c2f7bbcc888825e6a56aa5f531704d3c55f0fce8fb7c3aa0a001704814ddccee25ffe770000004809081
  | 0, 5 => 0x55f0fc8090500fafff3ff6ffffa055535c047b8333335da19189ffffffb7f6f7effffff9290528ffffffdebf7bbf055f31000528
  | 0, 6 => 0xaaff53ff44ffc0000002566a56f055f35c2f7bbffaaacdebf293ffffff9290528ccdddb25e6f7e223311da00188fffffffafb7eb
  | 0, 7 => 0xf055f35c2f7bbfffffffafb7eb55f5ffe8fb7ebfcddfb35e6f7e55f0fce8fb7c355f0fcc8bb783fffffffffffff00f050e8407c0
  | 0, 8 => 0x332224da19081ffaaacffffad7ffffffdebf7bbdcdcfa6defff7ffffffffffffff000a05c2f293aaff53ff44ffceeffdbb7e6f7e
  | 0, 9 => 0xffeeeeffffef7ddfcfeedffff7eeffdbffe6ffe55f0fce8fb7c3ffffff9290528ffffffffd4ffc55e0ece8fb6c3fffffffffffff
  | 0, 10 => 0xfcddfb7deffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 81 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 81 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 81 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 81 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
  | 6 => 22
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf64668b1f24f9b30f0db5112e7b38d80e6bb5d6cb0028674a7de80e0a523cb59a33a2b6f9fe18c579a9053da891d60848166842f78edba697177282f57fb54d956d004d54fa64eb14add5f2f44fa0ee939d473da06e92cdc
  | 7, 0 => 0xc224757bad042f439ce3352698d72b3f8d034d1336d61ca9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 100 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 100 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 41 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 41 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 9 := S_111.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(9, 41), (10, 74), (11, 43), (11, 75), (16, 80), (17, 81), (18, 82), (19, 83), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (33, 41), (35, 43), (40, 41), (40, 104), (42, 43), (42, 106), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (56, 57), (56, 120), (58, 59), (58, 122), (64, 80), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (96, 104), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115)]
def r1sG : List Nat := [9, 10, 11, 11, 16, 17, 18, 19, 24, 25, 25, 26, 27, 27, 33, 35, 40, 40, 42, 42, 48, 49, 49, 50, 51, 51, 56, 56, 58, 58, 64, 65, 66, 66, 67, 67, 72, 72, 72, 73, 73, 73, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [41, 74, 43, 75, 80, 81, 82, 83, 88, 57, 89, 90, 59, 91, 41, 43, 41, 104, 43, 106, 112, 57, 113, 114, 59, 115, 57, 120, 59, 122, 80, 81, 74, 82, 75, 83, 74, 88, 104, 75, 89, 105, 104, 112, 105, 113, 106, 114, 107, 115]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [80513912623208, 108968473612362, 80513914775912]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff000ffff000000003ff03ff000fc0f03cfc3fc00f338cb8cecce320d83dab7ffffc0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff900ffff4816a92afff03ff055fd4f4bffc3fc09f338cb8cecce325d97dab7ffffeada2dfa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 40, 41)] (by decide +kernel) (by decide +kernel) low_124

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 36, 38)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 41), (10, 74), (11, 43), (11, 75), (13, 45), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (36, 52), (36, 100), (37, 39), (37, 45), (37, 53), (37, 101), (40, 41), (40, 104), (42, 43), (42, 46), (42, 106), (44, 45), (44, 46), (44, 60), (44, 108), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 114), (51, 55), (51, 59), (51, 115), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (64, 80), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83), (68, 84), (68, 100), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [6, 7, 9, 10, 11, 11, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 35, 36, 36, 36, 37, 37, 37, 37, 40, 40, 42, 42, 42, 44, 44, 44, 44, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 56, 56, 56, 58, 58, 58, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 76, 76, 76, 77, 77, 77, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [38, 39, 41, 74, 43, 75, 45, 46, 78, 47, 79, 80, 81, 82, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 57, 89, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 41, 38, 39, 43, 38, 52, 100, 39, 45, 53, 101, 41, 104, 43, 46, 106, 45, 46, 60, 108, 52, 112, 53, 57, 113, 54, 114, 55, 59, 115, 57, 60, 120, 59, 62, 122, 80, 81, 74, 82, 75, 83, 84, 100, 85, 101, 78, 86, 102, 79, 87, 103, 74, 88, 104, 75, 89, 105, 78, 92, 108, 79, 93, 109, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [40902637015092, 84796166645322, 48508657412390, 78199327903818, 80372350334032, 84967961470538, 48804571533412, 56192253437481, 48629283246388, 84912026243176, 40988171323942, 77095290352976, 48512849301564, 77095523920202, 84882634712617, 40816370919719, 40816372632103, 40807680321065, 108985991177769]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 84
  | 7 => 541
  | 8 => 391
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x157356
  | 5, 0 => 0xd6220d52c5874a16c51a4d729a09bfa9411f6e0416903686
  | 6, 0 => 0xc5a77823be3a786ab96108cfb5473d26b47a9379b282cd4cb0879629b048940baa469d43a8cdfa54a7e54f91a4a4135ba2dd9a9e9f58d5369f5616419a15b961977a168993cd883a8f292fd985da2af77b2f77e07876dc45741d4fef71819bed6e9e80bb658f825b657195fa5f3795095d64d7215c2ac4d0594311d4591270ca57f16cb24a219f00497dace8491f834c47d9890346c599f74124d5893f71750e39e7a4a438f959273826d6cb36a993d1326d0aed2a1feabb236d16b72353598f20a78caa194f860518c8407217f6bf5a17319c19157b325813f3bbb913377a8e12dbdb5f0f5088060e0098a10c4efda00c3a1fe406244820061bcedb01988d9d
  | 6, 1 => 0xfc692e1cfbcb6f79f739adcaf67484caf45bce26f3bf58e5f2955569f28b0779f0b805ece372c3f2df4548b4dbf7df91db9510a2d9b0febcd666a158d27b4ca4d12d4ba0cadce4bbc91085a7c71350df
  | 7, 0 => 0x1e40051e1e3bdd201df8bd821ceaccc41c71e4881baa94c31b6db82a1ad022891aa030a61a5d32e5198ad642191fe1571874ded0179f56e0173fb097166030cc15e1007b14e9bf2213feeb2a13b0aa69138e4896137d159a1360813613563346134c178f12cee1cc122f385d11bc74d3118fba891184775f10c2f50510820ec2103489f20ff63e310f1a56ff0df55ab60c3a54940bda75390b37ca880b36d09d0b1c73410b1545f70a33387009e8b8d7092ba0000929abb7089a90f10827c1c507b3f6a5076ca8b50732c91c0706b2c40703f3cf06ad35a00693111504cf7e7604c274a203037fac02d6b59701e4d96901a020d9019d61e40102bc3600e34541
  | 7, 1 => 0x3f0ca2f23e9e3d9f3e59480b3e0322453c58ab683bac22e33b4a39333a292a32399419c33988666439222a0b38afa2a737e6f41937ccf38237c2a59236ae235836a54b32365c1b033652973f364a855436364f2936269e4a35dbc0e434c298473437b5fd33a2557d33754981323c2d9e319c30d230c18748306c48763056d599300dcf042fa77c282e1f0a0f2dcef4e22d054bb12cc663a72ba9d5592b7c66cd2b53b0b02b2ee6b12a6e6cd029e34875293bf0c228fb3b4428e734462896a42f28727a442799272d274327e326c7b7642688cd3c267858ab265d765726041914252081eb23283cb821a1d7c62158a4ee20ae55402014f6c61fe19e721f413d50
  | 7, 2 => 0x5a9269665a82492a5a5319465a38e507593f69f95843081a57e3cfd957ba3e1f57896fd0575a398056ef226256cf2e8f56be6d8f56b3e7e0567d76b8563011c755ae46e155662b08547a415053fe50225302960f52bede435171bdfd5143c95d50d863834f9b58fd4f56601e4f0acf314edfaee24edadf1c4e5aeb3a4dac8f334cdeec904beab7e04bbd02394b526d134b4d97c54afd6da54a6df7934a426bc8497a9c3e496638ed47d3edab47c2e0ae47bfe51347a7ff084776b23b4606475945911eed44e27ca74490283044376a154434ab20434e2aa4431c03ea42d5da6c42aa23dc428bfec1428814b9427d6d0041f4a30540f22e6a3f71750e3f61959f
  | 7, 3 => 0x788e60a0786ac26e782cf9077759e1837708dc6a76f61fc2767f722f7675243f7591086a7567283f74ef8f1a73fcdb2e73803e2a7377417d72d028f170d4c4cb708c04e07063380a706079157047e4446f41c2ea6ebadec66e9649436e1219f96e0f47026d9f73646d0a1c126cf2899a6cc13a4b6c8a5b1b6bcc5de36b34f9f16a062f5d6937a9b768c831296884795d68825ff8686eb7e968631a7e6810f87c67ed2e82675f9fad675ce0b86747949566bb576e658f825b6412c20e6403b6576368653462e40f5e603392ad602988995f80e1005f4037585f094b695e0501665dca229c5dc0a8245c5e68305bff5dc45bf9ce315b0f29b15a9d9cf05a9addfb
  | 7, 4 => 0x9b0d9c679a8db0ae9a82171b99d39a8b996a544a98f0df7498dce24796cecf1f96c5f82594b4569091d10b0191bbdcff90faa97290c20f4b90864efd90391a6690243caa901b65d28fd751e68ec594d28de4625f8dc0145e8da333cb8d1a424e8cd964bb8a05eba189f3052f89e0e4fd8973e9a488856b3a884a06e786d47613868b433b868151188676cf71861c2e0f852758b6851b1d0784a63bd98494356b8395fa1283631c42834dc4028191f8fd812d36fe806bd0107eeebb767edf79a77ebd748f7e3cba347e0913087e01dd267dcc76ea7d0d2faf7cf4007c7bf5e21c7be8f14c7b205a2c7afc00717a5ea19079945916797f6d957978e7bc796f7775
  | 7, 5 => 0xbbc40b66bba7e2a8bb3b416bbace1b3bba9cd7cbb9012b50b7c8b347b720f2d4b7103733b6d3c395b6a0808bb690892eb67ec999b56d9259b5422f97b372a86ab35d48eab2df2d80b2d23b4ab22b59f7b20d124ab12d927fb098762caff5525cafa095e0af750a15af58c04baeb1f0d4ae2de2e9ae2394f9adbefb81adb20ffaac65e7a8ac1622fbac0bd50babc4f88bab4f7075ab40e85faafa63baaaf7b587aa451f16a8d2b317a7dcc229a7115bb4a6a2b598a641fffca610798ba586cc79a5079c5ca4a4135ba458f83ba385af78a36c212ca3120dc9a2dd9a9e9fe3b1b99f9ce0299e54c8589e4b06549da4174a9d1992669cc30d549c8707669b0e5f31
  | 7, 6 => 0xd40d082cd3e17c61d3c8e790d28a48fcd27663d3d16d7dc2d0e5cc5ed01cb6e7d008803ecf8fac33cf8c4939cf38cdaacf144095ce973472ce7c4248ce6fb730ce229952cd2dcdf1ccd5d24dcc88d239cc493475cc057ca9cbfc2d62cbedf5bbcba5110dcae51e18cadb30b7c945605bc91085a7c813aa97c7d2ad64c793c55ac74c6499c64ed787c5fc4864c5baed76c56630fac55a2346c53bce83c5032ca6c43be9b6c42598aac3b495f9c33fdbf7c2c13aa4c295a66cc1ef4465c18604b2c1609695c0c99b53c0b3447cc0979772c041c7febf9f4a40bf7ad17dbe86551cbe5d8846be5ac951bdd6c696bd816734bd2c47f6bd166e26bc21c0afbc1030f8
  | 7, 7 => 0xf25253aef2467e6df1ee5b8bf19ff405f1814993f17fffb4f05a6807eecbb1d5ee5c41c7ee0f2c2aedbdd211edb1d2a7ed8889f2ed0991efec1a55b1ec112b10eb59dbd0eab89a10eab5526be9d830e4e9d2a346e95de944e8b96856e8a85c02e83bfeede7d97a98e618b202e603d098e6036a68e512fc49e4ae3a4ae485ba91e441dd62e2269ec9e182e072e14ef3e7e08e32fbdfc005fcdfafde5adf386690de619599de50faa1dd8dea65dd6914b1dd5f9754dd596074dd4ce9d6dc198727dbbc3bfddb8b9fa6db8828b0da89dfb6da222d67d9c529f5d9609357d82b1f97d74b9fccd72631afd627f433d6076318d4fca1f7d455c817d44bf036d441a246
  | 7, 8 => 0xfec7887bfeb05e48fe8e9fb3fc792c06fc699d43fc32fd15fbaa49f4facdb0a8fa73d564f9c1622cf9b12052f992519bf9573119f906bdb1f88a6de2f85763bff8076cb5f7bb82e7f78595cbf7481018f6ccbf77f64807a8f55cc17ef54faaddf4a16f80f48dc47df3a53ff6f26eee40f256d183
  | 8, 0 => 0x2603f20d25050bbd2240676921fceae32197367120e98c7920d53b2f20d44a152073dbac20413c611f6c42e51f1de2f31d6cc1251d29cf891cf51ab41c92f1f71bcad37019adf71319056fde188bc8eb183573b717d0b1b815ecdf7b15d1728714e4c63814a557e01472a59a143b447a13e03d4013b9b29913b0aa6913a622901398ef5013172ba7127e08431134d98b107bd7e2100673930dac57240ce9471e0c995b070c96cc030c8c6ab90c5d09e50adca4e30ab35a530a6e173a0a1fa6d60958a75709362f25090539cd08acfdab07783f85072f7f9a0706b2c40703f3cf06eb5efe04c06354039fa6b50335e21d02073845012c952501203cb500274461
  | 8, 1 => 0x56bc14ea5531749d52f4ce4052c743405259d3f6520cb61851fdb13b51b693ab4fd860234f23b3f54ef8d9b44ea4dd984beff0934b7de2204982a83a488161e4485d3356479eb2bf479b573f460f7327454ab35b451c491b446b0d1e4210a9cf41f729fd416b83fa4129e34b40bb73743f6bf1183ee651823ea9d6383e8e344a3d6e44253d4090303ceb48163bef7fd43b256fed3a292a32392c4c5d38b5980337839df33758d8c136703f89360b263135a63ddb3517af4534f2412834ee810e340a2dc331b11721315b8c382ee480802ecb0af82e5ad0f42de250752d9c2f0a2d964cd22cfa0dc62b57d14a2b1fd485292cd5a028e43b1e26c7b7642629e4ba
  | 8, 2 => 0x7ae5581c7a915ed17a32246e7a00961c79eac4a4796de2c778bbf1df781bbe887761408c7718055977039448763302ef75ae762f75a3384475091c447432ac4a73fcdb2e73f2d574724be98d7238ba206ffb47d66f18262b6ece9a516ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696d7021b16caaddd26aef6af06ae51d006a2305c36990f250698745fb6810f87c6633c4bb6589e6d0642c250c63e72fb763794d076256236e61da8d7c61aab76f619d587e61437d3a5ffebdc45fe8db155f42f66a5e76f40d5e76281e5df314645d220a4f5d17af7e5cf92bd15ccd19515c5e68305c09abb45b104e755a659f51583fe4dd5709eed656e4d518
  | 8, 3 => 0xa69ea38aa699b8eba641cd3da51d260fa2816e63a22ad984a1b8c0b1a0580e3aa01ea3699f8dc5079f7083209e7fde839e57715f9ddc40279d7dd3be9d74f3089b2729919af4a6149a24df759a1ae87b99f3538199563c299953801d9856c76d980b9786973ed5bb971b0b0c971576b39579d74f924c0e4492271bc392251e76916cbbed9117501e90bb5efa9016997d8d7050208ca426748b313f378addefd28a59084f8a31c075887fc317878f7c00873a78128679d8ee866762fa8494356b848e733984554d618335bccb82912c5381fd568a8158cd25811449ba8080963d80761e007f4e6f717edf79a77e439ce07dbe67387cc55b347b4f81ea7b0410d4
  | 8, 4 => 0xd4950c5cd4029aa7d382f9b6d2ef3c3dd220727dd2093797d18f0176d1300d07cfe6bf07cee4c0d7ce2f4783cdfdc547cd75390ecb10881bcb0bf4d2caada87dcaa8a944c9eba3e0c9a9074bc95ae30ec949d226c93813c2c92832a7c7d6cdfec78ef939c6160ec4c5abd254c57e8c6bc3a8c66bc397ce49c24a4dcbc1162fb5be9151c1bd29a123bcfc50b1bca76cc7bc99bf6dba6412eab94a71c2b7304f88b6b87180b6ad522db4005fd8b38e477eb270e6dfb21132e4b1b9b89cb12b8a76b0ba412eafe6373aaf3dcd76adeac070ade48d5aadb40031ac857047aba938e9ab8d39dca90a9eb1a8d2b317a7b6a8d1a7451c10a7325707a729c84aa6c36e48
  | 8, 5 => 0xfc519ce6fc481500fc32fd15fc1715cdfbd7cab9fb8c9ad2fab63cc8fa7fc083fa3b72c5f9ebca26f6d70d67f5e3b212f52ca743f4e5aef1f4a87c20f498f3c6f43ab31cf2806609f2301733f16dda4df0f93e04f0af7675f09d6ea6ef463ff4eee682d4ee5db8d9ee18f3a5edc22ff3ec4d3744ec49cb77eb9a0147e9c11186e955a311e92179cde81538b7e7b46f4be6b6c017e65117a9e646e807e605e7c2e5b3348ae4fa4eb6e48b24f7e45009ede3e7eb29e3db6be9e19a597cdffc3c88df333469ded08536de635fcdde2301cdde1a2cf5dd836026dc73032bdb9cc1d4da67937eda3bba91d980a4dad92f797bd8a058a1d76b586dd744e4e4d64c5e49
  | 8, 6 => 0xff6babe3ff27f417feb4916afea82cddfe1aa226fd6648a9fcfd74c7
  | 9, 0 => 0xf7e6f7f4f1b3c92fd54d50f2d292fa8ecd3d5fe9c56e85b2c439c78cb777c4cfb398956eac905a35aa83b7faa71f529ca11191f4904481bd85e9baae6aa615616992b6f75e7a48b85c4f4d0e475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12401b37b02519d9378511f2fca40ebf39420c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f000000000f0f0f0f000000000ffff0000ffff0000ffff0000ffff0000fff0fff0ff00ff00fff0fff0ff00ff00fffffffffffffffff0f0f0f000000000ccccccccccccccccccccccccccccccccffffffff00000000aa00aa0000000000
  | 0, 1 => 0xfff0fff0ff00ff00faf0faf0aa00aa00000f000fffffffff050f050fffffffff0000000000000000fffffffffffffffffff0fff000000000faf0faf000000000ff00ff00ff00ff00aa00aa00aa00aa00ffffffff00000000ffffffff00000000fff0fff0ff00ff00f0f0f0f000000000ffffffffffffffffaa00aa00aa00aa00
  | 0, 2 => 0xf0f0f0fffffffff0f0f0f0ffffffffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fffffffff0f0f0f0aaaaaaaaa0a0a0a0fff0fff0fff0fff0faf0faf0faf0faf00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffffffffffffffff00000000aaaaaaaa00000000fffffffff0f0f0f0fffffffff0f0f0f0
  | 0, 3 => 0xff00ff00ff00ff00aa00aa0000000000000f000f000f000f050f050f050f050f33333333333333333333333333333333ff00ff0000ff00ffff00ff0000ff00fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f000000000f0f0f0f0000000000ff00ff00ff00ff55ff55ff55ff55ff
  | 0, 4 => 0xffffffff00000000fafafafa00000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fff0fff000000000fff0fff000000000f0f0f0f0f000f000f0f0f0f0a000a000ff00ff00ff00ff00aa00aa00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000055ff55ff55ff55ffff00ff00ff00ff000000000000000000
  | 0, 5 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffffffaaaaaaaa00000000ffffffff00000000000000000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000
  | 0, 6 => 0xff0fff0fff0fff0faf0faf0faf0faf0ff0f0f0f0fffffffff0f0f0f0ffffffffffffffffccccccccccccccccccccccccf0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffffffffff00000000ffffccc0ffffcc00ffffccc0ffffcc00
  | 0, 7 => 0xaaaaaaaa00000000aaaaaaaa00000000ffffffff0000000000000000ffffffffff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00000000ffffffff55555555ffffffffaa00aa00aa00aa00aa00aa00aa00aa00ff00ff00ff00ff0000ff00ff00ff00ffffffcc00ffffcc00ffffccccffffcccc
  | 0, 8 => 0xff00ff00ff00ff00ff55ff55ff55ff55aaaaaaaaaa00aa00aaaaaaaaaa00aa0000000000000000005555555555555555cfcfcfcfcccccccccfcfcfcfccccccccffffffffffffffffff00ff00ff00ff00fafafafafafafafafafafafafafafafa00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffaa00aa0000000000
  | 0, 9 => 0xaaaaaaaaffffffffaaaaaaaaffffffffff00ff0000000000ff00ff0000000000aaffaaff00000000aaffaaff00000000aaaaaaaaffaaffaaaaaaaaaaffaaffaafffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaa00aa00ffffffffaa00aa00ffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 10 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ff00aa00aa00aa00aa55555555555555555555555555555555fff0fff0fff0fff0aaa0aaa0aaa0aaa0ffffffffffffffffffaaffaaffaaffaaffffffffaa00aa00aa00aa00aa00aa0055505550555055505550555055505550ccccccccccccccccccccccccffffffff
  | 0, 11 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fff0fff000000000f0f0f0f000000000fafafafaf0f0f0f0aaaaaaaa00000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0cccccccccccccccccccccccc000000000f0f0f0f0f0f0f0f0f0f0f0f00000000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ee00ee00ee00ee00
  | 0, 12 => 0xaaffaaffaaffaaffaaffaaffaaffaafffff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffffffffffffffffffffffffaaaaaaaa000000000000000055555555fffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000ffffffffffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 0, 13 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00f000f000ff00ff00f000f000ff00ff00ff00ff00ffffffffffffffffffffffffff00ff00ffffffffff00ff00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0000f000fffffffff000f000fffffffff55005500550055005500550055005500
  | 0, 14 => 0xff00ff00ff00ffaa00aa0000000000aa00aa00000000000000000000000000aaaaaaaaaaaaaaaa3333333333333333303030303030303055555555505050505555555550505050ff00ff00cc00cc00ff00ff00cc00cc00ccccccccccccccccc0c0c0c0c0c0c0c0aa00aa00aa00aa00aaaaaaaaaaaaaaaa
  | 0, 15 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa55555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500ffffffffeeeeeeeeaaaaaaaaaaaaaaaacccccccccc00cc00cccccccccc00cc00fffffffffafafafaaaaaaaaaaaaaaaaa
  | 1, 0 => 0xccffccffccffccffcccccccccccccccc00000000555555555555555555555555ccccccccccffccffccccccccccffccffaaa0aaa0aa00aa00aaa0aaa0aa00aa00ffffffffffffffffff00ff0000000000aaaaaaaaaaaaaaaaaaffaaffaaffaaff55555555000000005555555500000000ccc0ccc0cc00cc00ccc0ccc0cc00cc00
  | 1, 1 => 0xffffffffffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffccccccccffffffffcccccccc000f000f000f000f0f0f0f0f0f0f0f0fffffffff000f000fffffffff000f000faaa0aaa000000000aaa0aaa000000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaa
  | 1, 2 => 0xff00ff0000000000ff00ff00ffffffffffffffff5555555500000000fffafffa00000000fffafffa00000000000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffff00000000fff0fff000000000fff0fff0f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 1, 3 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cfafafafafafafafa0000000000000000ffffffff00000000ff00ff000000000000ff00ff00cc00cc00ff00ff00cc00ccfaf0faf0faf0faf0aa00aa00aa00aa00f0f0f0f0f0fff0fff0f0f0f0f0fff0fffff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 1, 4 => 0xf0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00aa00aa00ffffffffff00ff00aaaaaaaaaa00aa00ffffffffccccccccaaaaaaaa888888880f0f0f0f0f000f000f0f0f0f0f000f00ffff0000ffff0000ffff0f0fffff0f0faaafaaafaaafaaafaaafaaafaaafaaaf
  | 1, 5 => 0xfffcfffc00000000fffcfffc00000000f0f0f0f0fff0fff0f0f0f0f0fff0fff00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aff00ff00ff00ff00fa00fa00fa00fa003333333333003300333333333300330000000000000000005555555500000000ffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555
  | 1, 6 => 0xfafafafa00000000aaaaaaaa00000000fff0fff0f0f0f0f0fff0fff0f0f0f0f000ff00ff00ff00ff0000000000000000ffffffffff00ff00ffffffffaa00aa00aaaaaaaafafafafaaaaaaaaafafafafaccccccccccccccccc0c0c0c000000000ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 1, 7 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffffffffffffeeeeeeeeeeeeeeee000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffcc00cc00cc00cc00ccccccccccccccccaa00aa00ff00ff00aa00aa00ff00ff000000000000000000ff00ff00ff00ff00cccccccccccccccccfcfcfcfcfcfcfcf
  | 1, 8 => 0xffffffffcccccccc0000000000000000ffffffffffffffff5500550055005500fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000c0c0c0c0ccccccccc0c0c0c0ccccccccffffffffffffffffccccccccccccccccffffffff00000000fff0fff000000000
  | 1, 9 => 0x333333333333333333333333fff0fff0fff0fff000000000000000000000000000ff00ff0000000000ff00ff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f000000000f0f0f0f0f0f0f0f03333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0f
  | 1, 10 => 0xffffffffaaaaaaaa0000000000000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ff00ff00ff33ff33ff00ff00ff33ff33cccfcccfcccfcccfcccfcccfcccfcccffefefefefefefefeaaaaaaaaaaaaaaaa33303330333033303330333033303330aa00aa00aaaaaaaaaa00aa00aaaaaaaa00ff00ff00ff00ff00ff00ff00000000
  | 1, 11 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000f0f0f0f000000000ffffffff00000000cccccccc00000000aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaff00ff00ffffffffff00ff00ffffffff
  | 1, 12 => 0x555555550000000055555555ffaaffaaffaaffaaffaaffaaffaaffaaccccccccccccccccffffffffffffffffffccffccffccffccffccffccffccffccfffcfffcfffcfffcfffcfffcfffcfffc00ff00ff0000000000ff00ff00000000ccccccccffffffffccccccccfffffffffafafafaaaaaaaaafafafafaaaaaaaaa
  | 1, 13 => 0xffffffffffffffffffffffffff00ff0005050505050505050505050505050505fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00aaaaaaaaaaaaaaaaffffffffffffffff00000000333333330000000033333333
  | 1, 14 => 0xfafafafa00000000fafafafa00000000ffffffffff00ff00ffffffff000000000f0f0f0f0f0f0f0f0000000000000000fcfcfcfcccccccccfcfcfcfccccccccc0303030303030303030303030303030300000000000000003333333333333333ffffffffff00ff000000000000000000fffffffffffffffffffffffff0f0f0f0
  | 1, 15 => 0xfcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffccfffffffff000f000fffffffff000f000fcfcfcfc00000000fcfcfcfc00000000ffffffffff00ff00ff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa
  | 2, 0 => 0xfffafffafffafffafffafffafffafffa0f000f000f000f000f000f000f000f00fffffffffffffffff000f000f000f00000f000f000f000f000f000f000f000f0fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000
  | 2, 1 => 0xffffffffffffffffffffffffccccccccfffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40180802005
  | 5, 0, 0 => 0x10020b0701d4000d02030020b5050100602008218000a02024020850200c0a010001d808060101402006
  | 6, 0, 0 => 0x2808050087c0ec0005010020b0f01d800040d82c3a1203b000081c0d80434076000280801058640ec000501002180981d8000403004221703b00014040b00416076000100c05008540ec000205018010581d8000d05010020b09b00008050082c240760003408060280422c0a0200c0a010401dc001002014020b03b00014040780416076
  | 6, 0, 1 => 0x104e1b0082c0ec000201854010d01d8000a020a4020b1430000806138044c0760001036010404840c0006828081b0087d800041286c020b03b000140402804160760001036010c0480ec000501048010581d800040d804461203b0001404110041607600034081b0082c24c00050103601108818000a02004101310300014040600416076
  | 6, 0, 2 => 0x2808340082c0ec000501066010581d8000a02014161d03b00014040087c26076000100c0c008c80ec000682808140082d8000403014020003b00008010584c24076000c4081b0082c5ac0006828081b0082d8000a180180a1a03b00008061780422076000100c05008b85ac000001018010581d4002c0201836010d300014041580434076
  | 6, 0, 3 => 0x280809008e80ec00050100a01040818000a0206c021a1cb0001a0a0206c161d6000c408060d80400c000682870060d8698000a02004161703b000140402804300760001036010f8480ec000682808050082d8000a020046e0b03b00014040082c26076000100c05008440ec00020d8020b0901d8000a0206c6a0b03b00008061100422076
  | 6, 0, 4 => 0x28080b0e84c0ec00020183601200498000403014221d03b00008050084416076050100602008e80ee00020180a351f81d800040306c021a1f300008140082c24076050100c020280410e00020947a010d01d8000d0501036010c300014041b004160760002808060086878c000203002320581d800040d804161203b00008060280476076
  | 6, 0, 5 => 0x10181b0082c0ec00050105e010581d80004030cc021103b00008050084482076
  | 7, 0, 0 => 0x34140403088021a70002808061100490077050100c020280474078000100c3600868240770002808060d8d4340770002808470d80464077000100c1b0091824077000280806009142607700028082900868822870002808062206826077000280843008682620700028081b0082c0e287000100c36008e8240770002808060d8d474077000104a062100434077000280806148683a287
  | 7, 0, 1 => 0x28080602804900770003414040d804742070000014040a004160760002808530d804160770002808060d804a40770002808060d804a20770002808060d94034077000100c360093c2407700010064e0d8043407700034140403014023a70002808060d8049a077000100c1b0093024077000104a060d8047e0770002808060d804960770002808060d80494077000100c1b0092424077
  | 7, 0, 2 => 0x28080600868b40770003414042c86c021a700028081b2c004640770002808060d804ae07700028081b00868ac077000c408060d804aa2d700028080619074260770002808011902c260770002808060d804a8077000280806008e82e0770003408250306c021a70002808430d80464207000100c05008c822077000280806148047e287000c4080611004342d70002808060093c26077
  | 7, 0, 3 => 0x2808060d804c60770002808620d80416077000c408590d804342d70003414040d804340b70018462040306c021a700028081b00980820770003414040d8047441700028080617804640770002808060097c260770002808062f00434077000c4080602804342d70002808060d804ba0770003414040306c025c70003414040306cb61a70002808011904c82077000100c012a84c24077
  | 7, 0, 4 => 0x280806009bc26077000100c6e028043407700010861b00868242070002808060d80422077001b41a0a0206c023a7001b0084e1a00434077001ac1404031a8021a7000c408060d8683a2d70004008060280464077000100c1b00868d207700028080602804d007700028080602804ce077000c408060d96c342d700034140433194021a70019014040d8041607700028081b008b83e077
  | 7, 0, 5 => 0x280806009d4260770002808060d868e80770002808060a004640770002808060d804e6077000341404030046413700010021a09904240770002808720b004340770002808030d80474077000100c05008c82407700028080638868260770002808060082c26077000c4081b00868822d7000100c1b00914240770003414040306c02707000100c1a0e84c240770003414040d80416077
  | 7, 0, 6 => 0xc408060d8047e2d70002808060d804f80770003414040306c024870002808060d804f6077000280806008c8320770002808060d804f4077000280806029e4340770002808061b004740770003414040301402757001b0084e00868260770002808060d804f00770002808060b00464077000280806028045c07700028081b00868ee207000100c1b009d824077000100c2f0086824077
  | 7, 0, 7 => 0x100c1b0097c240770002808060d9fc3a0770002808061b0049e07700028081b008200e2070002808061a004aa07700010360119104240770002808060d804920770002808061b00434077001f808060d80422077000100c011f84c240770002808060280410077000100c4e02804640770002808050095482077000100c1b19074240770001036011902c240770002808060d804fa077
  | 7, 0, 8 => 0x28081b008201607700028081b0082c260770003414040d804ea417000100c3600954240770002808060d8d4aa0770002808060d80504077000100c1b0280422077000c414040d8041607700028080602805020770003408060086826127001b0084e0d8046407700028081b009fc8207700028081b008b88207700028080602a00340770000014040280416076000c408060d804902d7
  | 7, 0, 9 => 0x100c1b009bc240770000014040d82c3a076000100c010d0642407700028081b43868820770002808060d8050c0770002808060d804760770002808050d07482077000280806028d43407700028081b00820820770002808060da14340770002808470d8048a077000100c1600868240770003414040306c0268700028080602805080770003414040306c026770002808064186c02327
  | 7, 0, 10 => 0x2808061100464077000280806009542e077000100c1b009d424077000280859008682607700028081b00a048207700028083400868820770003408060d80464127000104a0600868260770002808060480434077000100c1b38868240770002808470d804340770002808011d04c0e2070002808061a0683a077000100c1b0082c2407700010064e02804340770003414040301402557
  | 7, 0, 11 => 0x2808060d910340770002808011d04c820770002808060086918077000100c0500868220770022c08060d804340770003414040306c027f700028087202804340770003414040306c022e70002808060097026077000104a060d8051407700028080602804ae0770002808060d80512077000100c360d074240770002808062d86826077000100c36028043407700028080600a2026077
  | 7, 0, 12 => 0x2808060d95c3a0770002808590d8046407700034140403014341d7000104a060d804640770002808061a0047e0770003414040306c02087000280806028051c0770003414040d804aa41700028081b00934820770023414040d804160770002808060d8048a0770002808010d02c260770003414040306cf21a7000280805008fc82077000106c010d1042407700028081b1a86882077
  | 7, 0, 13 => 0x280806028042207700028080648804340770003414040306c02817000341404030d0021a70002808061480464287000104a060da403407700040080602804740770002808060d8049e0770002808060d0742e077000100c36008fc240770002808060d8d47e07700028081b0095c8207700028080602a4034077000001a0a0206c020b600034140402804344170002808060d8051e077
  | 7, 0, 14 => 0x3414040d8683a4170003408061b004341270003414040306c6a1a700034140403004741370002808060d8052c0770002808030280474077000100c05008e824077000112a060d8043407700028086632804640770002808430d804160770000014040d80430076000100c1b00869282d7000100c1b00a4c24077000100c1b00869240770002808010d05c82077000100c220086824077
  | 7, 0, 15 => 0x280806008fc2e07700010b21b0086824077000100c050093c240770002808061b004aa07700034140403264021a7000100c270d804640770002808060d8443a07700028081b0084416077000280806220683207700028080600920260770002808050099c82077000100c050086824077000100c9800868240770001036011d0480e207000100c05008692e07700034140403014023f7
  | 7, 1, 0 => 0xc4080600868262d70002808060d80536077000100c2900868242870003414043906c021a7000280814008c8160770003414040306c02577000280806028048c077000100c1b00970240770501006060100434078000100c1b2d868240770000014040d8041020600028081b00844820770002808064d00434077000c414040306c02087000280806008e832077000c408060d8d4342d7
  | 7, 1, 1 => 0x2808060099c26077000280806008693e0770002808060d804649e7000c408060d804ae2d70003414040306c028e7000100c9d0280434077000100c1b27874240770003414040306c0232700010cc65008682407700028081b00869380770019008060d8042207700034140403004341770003414040d8047e4170001036010d02c240770001036011d104240770002808060086832077
  | 7, 1, 2 => 0x3414040306c021170002808a50d804640770002808060d805480770002808060d805460770002808061a1e4340770002808360086882077000c408060d804642d700028080600869440770003414040306d201a70004014040d8041607700028081b009f0820770002808061b0683a0770002942060d8043407700010360127904240770002808060d80540077000280806009a026077
  | 7, 1, 3 => 0x3414040d804ce4170002808060d869560770002808061b0047e077000100c1b009202407700034140403004ea13700028080611004740770002808060d80554077000280806008b8260770002808060d8042a0770003408060d804741270002952060d804340770002808060d80550077000100c05008694e0770003414040306c02a67000100c011904c2407700028081b0082c24077
  | 7, 1, 4 => 0x2808060d804420770000014040082c26076000280806008695a077000341404030d8021a7000104a060d804740770003414040306c0246700000080602804220760002808060d80526077000280806028048a07700028080600820260770003408060d8049e12700028084302804342070002808012a84c820770002808430306c022e70002808ac0d804640770002808063c86826077
  | 7, 1, 5 => 0x100c1b0086962b070002808060d9143a07700028081b0082c8a0770002808061480474287000280806028049e077000100c1b009a02407700040080602804aa077000100c1b0099c240770002808660d80416077000104a060d8043407700028080600a04260770002808290d804160770002808064c00434077000c408060d80422077000115e060d80434077000100cae0086824077
  | 7, 1, 6 => 0x28081b008e80eb5700034140403004aa137000280806198046407700028081b0082c0e2d7000280805008c882077000100c050095424077002d014040d8041607700028081b009148207700028081a0e84c820770002808061a868260770002808140d80416077000100c1b00acc24077000280806028c83a077000280805008c8160770002808060d8051007700028080602ac834077
  | 7, 1, 7 => 0x100c1b009fc2407700028081b0093c82077000100c1b008b824077001b414045c86c021a700028081b1902c3a07700040080602804b80770002808060d93c3a077000104a060d804be07700028082f00868820770002808060d8d4ae0770002808060dae0340770002808060d8056e0770002808061a0046407700028080602804be077000116c060280434077000104a061480434077
  | 7, 1, 8 => 0x40080500868820770002808bc0d804340770003414040306d761a7000100c1b00ae8240770002808011f84c82077000100c270d80434077000100c1b3c8682407700028081b1907482077000100c36008c8240770002808060d8d4640770003408060d804ea127000400806028683a077001b414040d8047407700028087200868260770002808060095c260770002808060095432077
  | 7, 1, 9 => 0x28081b60804160770002808720db0434077000280806029c4340770003414040306c02457000341404030683a1370001180060d8043407700028080602804160770002808064c8046407700028080600a3826077000100c1b00afc24077000100c050d0742407700028080602804de077000100c1b008202407700028081b5f00416077000280865008697a0770001036012a90424077
  | 7, 1, 10 => 0x400806028047e0770002808066200434077000341404030bc021a70002808060d80586077000100c1b00a0424077000100c3400868240770002808720d804640770002808064806826077000100c36610682407700028081b008c8ac07700028080602804ea077000341404008682641700000081b0082c240760002808060d804c00770003414040301402327000100a010d10424077
  | 7, 1, 11 => 0x10361a0e90424077000100c1b1a86824077000100c011d04c240770002808060db0434c770002808010d064820770003414040306c024f7000c408060d804742d70002808060d8058c077000280806149c434287000280806628044c077000280806008c82e0770002808060084426077001b014040d804160770002808060d074320770002808160086882077001b0084e0280434077
  | 7, 1, 12 => 0x28081b008c8300770003414040306c025f700028080611004aa077000100c9900868240770002808013384c820770002808060086990287050100c1b02804100780003414040d804644170003408060d804aa12700034200403014021a7001f814040d80416077000341404030047e1370002808061a0048c077000100c05008fc240770003414040306c641d70003414040d804640b7
  | 7, 1, 13 => 0x34140403058021a7000280806009182607700010e41b00868240770002808060d8045c2d7000100c1b0095c24077000100c36008699807700028081b0280416077000280806008fc320770002808c50d804160770002808060d8059607700034140403328021a70000014040d8043e076000100c012784c24077000340806028043412700028081b0082c4c0770002808060d86992077
  | 7, 1, 14 => 0x3414040306c020b700028081b00869a007700034080627014021a7000280805008e80e2070003408060d8683a1270003414040306c026f70002808061116c34077000100c1b00a382407700034140403004341970002808060d8699e0770002808061480434ce70002808591100434077000104a060d804aa077000100c010d05c240770001036011f90424077000109c1b008699a077
  | 7, 1, 15 => 0x2808066b004340770002808d50d8043407700028082200868820770002808060db50340770002808060296c340770002808061b00464077000100c1b4806824077000280859028043407700028080614804aa287000280806110683a0770002808060d805a607700034081b00868821270002808060d869a4077000100c1b00b44240770003414040306ce21a7000104a060280434077
  | 7, 2, 0 => 0x3414040306c02d97000104a060d8683a07700011b01b008692e0770002808060d804000770002808060da1c340770002808060d80464d770002808060d8057e0770002808050086816077000100c05008fc0e2d7000100c1b6106824077000280805008e8820770002808420d8041607700034d8042706c021a7000100c1b0084424077000100c4e008682e07700028080602804b8077
  | 7, 2, 1 => 0x2808061b30834077000280806110047e07700010360133904240770037dbc040306c021a7000104a1b00868820770000014040d8041607600010cc253280434077000100c1b6e8047e0770003408060d8047e1270002808061a004740770023408060db703407700028081b00b6c820770002808060d805b4077
  | 8, 0, 0 => 0x50100c290d80474078050100c1b00869c4078050100c9d0d804340784682808060280434078000280806028047e07700028081b0d07482077000100c3600868240770002808060d8d434077000280806008e826077050100c420086826078360100c1b0086824078050100c1b008680ed78050100c1b7080434078050100ce00d80434078050100c1b00869620780501036010d04c82078
  | 8, 0, 1 => 0x1882808060d8049007805011cc0600868260780501086060d804aa0787282808060d8043407800034140403014021a7023900c1b00868240780002808064c80434077050100c1b008fc26078050100c0202804340783602808060d8048c07805010cc060d8047407805011c6060d804340781882808060d8047e0783f0100c1b00868240780003414040306c025570201836010d10424078
  | 8, 0, 2 => 0x2808060d8051c077050100c1b00869ce07846828081b00868820780501086060280434078000280806008682e07700028081b008fc820770682808060d80434138050100c05008c834078050100c1b008694e0780002808720d80434077050100c1b008e80e2d80201836050086824078068c414040306c021a8050100c1b008688a0780002808060d804ae077050100c420d80464078
  | 8, 0, 3 => 0x6829bc040306c021a80501086060d8683a078050103601190681607805011cc060d80464078020189c1b0280434078050100c1b008c80e2883582808060d804340780003414040d80434417050100c1b1a8043407805010cc060d804be078050100c1b0093c34078050100c1b008683207805010861b008680e208050100c1b008697a0780003414040306c341d705010cc061480434078
  | 8, 0, 4 => 0x7483414040306c021a800028081b0099c820773602808060d804740780802808060d804aa07806a3414040306c021a8050100c6200868260786f82808060d80434078050100c290d9c4340780003414040306c023f705010a6060d80464078000100c1b008e824077050100c1b00869d007802018841b008682407805010861b00868820780002808060d804220770501036011906882078
  | 8, 0, 5 => 0x3f02808061780434078050100c620d804640780802808060d804b80780682808060d804641a8050100c0500868240780002808061b00434077050116c060d804340780682808060086826078023980c1b0086824078050100c1b00869900780201836010d0480e2880682808060d9a8021a80501086060d8047e078050100c1b00954240780802808060280434078000100c1b0093c24077
  | 8, 0, 6 => 0x3682808060d80434078050100c1b0d074240780682808060d80464078050100cc50d8043407808028081b0086882078050100ced0d80434078050100ce002804340787602808060d80434078050100c1b02804740780802808060d8683a078050100c1b00869280787582808060d8043407805011d4060d804340783202808060d804640780682808430306c021a8050100c1b008680eb58
  | 8, 0, 7 => 0x50100c1b008680ef1805010cc060280434078188280806008682607802018c41b008682407836028084e0d804340780802808060d8047e078050100c290280434078050100c830d804340787802808060d8043407805010cc060d804aa0787782808060d80434078050100c1b00869dc078050100c290d804aa0780501036010d104240780002808060095426077050100c4e0280434078
  | 8, 0, 8 => 0x2808010d04c82077050100cf40d80434078050100c290d8683a0780002808060280464077050100c1b00869e6078068100c1b0086824078050100c05008680e2d8050100c1b00869e40780501036010d105c40780002808060d8048a0770002808060d074260770684014040306c021a80002808430d80434207050100c1b008fc24078050100c1b009540e2d8021984a060d80434078
  | 8, 0, 9 => 0x28081b008c81607705010cc062100434078050100c1b0d0740e2d8050100c010d04c0ef580002808060d8049e0770201836010d0480eb0805010cc1b0086882078050100c1b008e80e288050100c1b008c826078000280806178043407705010521b00868820781882808060d8046407805010cc060d8683a078050100c1b6e804340780682808060d804341283082808060d80434078
  | 8, 0, 10 => 0x100c0500868240773602808060d804aa07805010cc060d8047e078050100c056080434078050104a060d80434078050100c290d8047e07800028081b008c882077050100cf70d804340780682808062706c021a8000100c1b009542407746828080600868260787b02808060d8043407800040080602804340770501036010d1040e2d8000280806008fc260770002808060d8c83a077
  | 8, 0, 11 => 0x2808060b004340777283414040306c021a8050100c1b008fc0e2d836028080602804340787c82808060d804340780201836010d04c24078050100c1b00b70340780682808061486c021a8188100c1b00868240784682808060db04340787c02808060d804340784682808720d80434078000341404030043413705010a6060d80434078050100c05008680e208050100c29008680e288
  | 8, 0, 12 => 0x50100c1b02804aa0780001036010d104240770682808060d804342d80501036c100868820780002808060d80416077000100c4e02804340773f02808060280434078050100c050086882078000100c1b0d07424077023600c1b00868240780002808060086832077050100cfa0d8043407805010860600868260784682808060d804640780682808660306c021a8050100c011906826078
  | 8, 0, 13 => 0x3f028081b0086882078000100c1b008fc240777e82808060d80434078050100c1b008699a078050100cfc0d804340780501086060d80464078001b0084e0d804340770682808060d8047407836028081b00868820783583414040306c021a80682808065c86c021a83202808060d8043407805011f6060d804340783602808060d8683a07805011c80602804340780003414040306c02327
  | 8, 0, 14 => 0x682808060d80434208050103605008688207808028080600868260780003408060d8043412705011fc060d80434078050100c1b008680eb08188100c1b008680e2d80682808060db04021a80682808060d994021a86f83414040306c021a83602808060d8047e078050100c1b028683a078050100c1b008c822078468100c1b0086824078050100c1b008680e9e80501036010d1040eb58
  | 8, 0, 15 => 0x682808060d8043441800028081b008e80e207050100c1b009fc340781882808060d80474078050100cf402804340780210c0c1b00868240780002808060280474077050100c010d04c24078069b014040306c021a8050100c4202804340780201836011906824078050100c1b008680ece80002808061100434077050100c1b7f804340780201836010d049980781882808060d804342d8
  | 8, 1, 0 => 0x682808060d814021a805010841b0086882078050100c1b008c824078050100c990d8043407805011cc060280434078050100c4e00868260780682808e40306c021a8050100c1b00868ee0780002808590d804340770802808060d80464078000104a060d80434077050100c1b028047e078020186c1b0086824078069f814040306c021a8050100c1b008e826078050100c1b009540e288
  | 8, 1, 1 => 0x80100c1b00868240780501036010d1040e288050100c1b1a8680e2d80537808060d80434078050100c4e0d8046407805010cc060086826078050100c1b0d0740e288050100c29008682607800028086632804340770501006060d804340780682808060d804ea07800028081b008681607705011b0060d8043407800028081b008e8820773683414040306c021a80002808061480434287
  | 8, 1, 2 => 0x501202060d80434078050100c1b008fc0e288050100c1b0095c0e2d8050100c1b010043407805010cc060d80464078050100c1b008680f008050100c6202804340780003414040306c023a7050100c010d04c32078050100c290d804640780682808062106c021a83602808060d9e434078000280806008c8260770201836010d0492e078050100c010d04c0e2d8050100c1b008680ef58
  | 8, 1, 3 => 0x50100c1b008680f0280682808e60306c021a806828080602804340780682808060d80434288020189c1b00868240783602808061a0043407805010cc060da4034078050100c1b008c80e2d80501086060d804740780201836e10086824078050100c3600868240780201836010d2c4240780682808060d804aa078050100c1b008c88a078050100c1b0095c340787482808060d80434078
  | 8, 1, 4 => 0x3602808060086826078021980c1b00868240780002808060d804d0077050100c1b00868220780002808060d804ce077050100c1b82804340784682808060b0043407802018521b0086824078050100c360d80434078050100c010d04c0e20805010c41b0086882078000100c010d04c240770501036010d10608078050100cc100868260788182808060d80434078000c408060d804342d7
  | 8, 1, 5 => 0x50120e060d80434078050100c1b008c80e208000100c1b008c8240771882808060d804aa0780201836010d0480e2d8050100c1b60804640783f02808060086826078050100c1b3280464078050100c010d04c820781882808061100434078050100c010d04e0c07800028080602804aa077050100c1b008680ec7806828081b0086882078050100c1b5f004640780682808060d8683a078
  | 8, 1, 6 => 0x8402808060d80434078050100c1b008e8240781882808590d804340780501086060d804de0780003414040306c02757050100c1b008c8160780682808060d8047e0780682808063106c021a80002808060d804fe0770002808060d8045c0773602808060d8046407818828080602804340780802808060d80474078020183601278682407805011c8060086826078050100c1b0095426078
  | 8, 1, 7 => 0x50100c1b008c84c078050100c1b0d074260780000014040d80416076050100c1b0093c240780201836c100868240780201836650086824078000280805008688207705011c8060d804640781882808060d8683a0780501006060280434078000280806028683a0770002808060d804100773f02808060d804640781882808060d96c3407800028081b0095482077050100c1b008c882078
  | 8, 1, 8 => 0x2808060d805020770002808061a00434077050100c1b02804640780201836010d0480e20818828081b0086882078050100cc50d804640788482808060d80434078
  | 9, 0, 0 => 0x50100c420d80434078050100c1b028043407805011c8060d804340783f02808060d80434078050100c1b00868820783602808060d80434078050100c1b008680e208000100c1b0086824077050100c1b6080434078050100c1b32804340780002808060d80464077050100c1b008680e2d805010cc060d80434078050100c290d804340780002808060086826077050100c4e0d80434078
  | 9, 0, 1 => 0x501086060d80434078050100c1b008c8340780003414040306c021a74682808060d804340780002808060d8047e07700028081b00868820770002808060d8683a077050100c1b00868260781882808060d8043407800028080602804340770002808060d804aa0770682808060d80434078050100c620d8043407805011cc060d80434078050100c1b008680e2880002808060d80474077
  | 9, 0, 2 => 0x50100c1b00868240780802808060d80434078
  | 10, 0, 0 => 0x2808060d80434077
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 76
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
  | 0, 0 => 0xffffffffff0000000000000000000007ff80007e007fc007ffe001ff000000000000003c1fc00000000000000000001fffe00001ffffff800000fff0000fc00ffff0fffc003fe7fffffffff8000783f80000000003f00003f0f38f803803bc38f0cf77ffe0000000000000000000000000
  | 0, 1 => 0xfff00000000f07f0ccd80033a7fffffffffffff87c07fffffffffc0000000003fffffffffffffffffe00000000000001e0fe0000000000000fff0000000000000ccd80033a7ff80000007ffffffff8000000000003ffc00000003c1fc0000000001fffffffffe00000000199b000674
  | 0, 2 => 0xffffffffffffff0f80ffffffffff8000007e000000783f87801e01e0fffff03ff000e7001e37300cc0c84001fffff800001e0fe1ffb7f87f7fff03f003fffff0f80f00fc03c1e0007ffffff8000000007fffffffffffc00000000e7001e34000000001ffff81ff81ffffffffffe07f87c3
  | 0, 3 => 0xfff00000000000000000000007ff800001fffff87c07801201e0200ffffc0f0c707fc7fc43c70f3088000001fffff801ff0000007ff803000fc0ffc00000f07f0ff03fc3e1f1c71c719901ce003c6e66d9959dbffc0000003fffc3e03c000000001ffe001ffffffffffffe664fff98b
  | 0, 4 => 0xfff0000000039cf07fd0000000000007e07fe00000003c066019819080000000003f003fffc0000000000001f8000000001e0fe1980000640000fff0000000000000fffc003fe0007e07fe00000783f800000000000000000003ffffffffccc9fff316001ffe0000000000000000000000
  | 0, 5 => 0xe00e3000000f07f0cc03303217fffffffff81ce003c68000000003ffc0000000000000000000000000001fffffffffffffffe000000000ffffc0003f03fff000fff0003fe000001f801f8000783f8007e01e0f3fffffffffc0003c1fc3fc0ff0f86001f81ff80000000000000000000
  | 0, 6 => 0xffffff003fffff0f80fccfc03f3e0007ffffff8000783f87fffffffffffc003f0f38f803803bc38f0cf76001f8000000001e0fe1fe00007c0000fc0ffc00000f07f0cc03303217fffffffff81ce003c6e66d9959dbffffffffffffffffffc0000000000000000001fffe1c001fffffffb8
  | 0, 7 => 0xe380000000039c0078d0000000007ff80000000000000007ffffffffc003ffc00000003c0003fc0000f80001f81ff81fffe1f01e01f80783c000ffffffffc63ff872fffffffff80071c0000000000000666c0019d0003ffc00000ffc01ffc000fff0060000000001fffe1c01dfffffffbb
  | 0, 8 => 0xfff0000fc63ff872fffccd7fef1c71c000001ce003c6e66c0019d00000000003f18ffe1c8cc9335313ffe001f879fffe1f01fe1c7867bbfffffffffffc00ff800fffc003fe71c7fc7ff901ce783feffedff5fdfffc003fffc0ffc01ffc000fff007fffffffffe000000000000000000
  | 0, 9 => 0xe38fffffff039c0078dfffffffff80000000007e007fc000000000003ffc00000000ffc01ffc000000001c71fffc664073800f1bfffe657fee38ffffff2039c0078dccdb32b3b71c71ff19f81ce003c6e67f99f9f8003ffffffc000000003fffffffffc71c71c664073800f1a000000000
  | 0, 10 => 0xfffe38e332039c0078dccdb32b3b7ff8007fff81ce003c6800199400871c71c7337f18ffe1c8cc9335312001fffff80000000f0199b660676ffffffffffff9cfff8dffff32bff7fff1c0000000000000666c0019d000071c7303f003fe1c0cc9330313f80001f879c7c01c01dfffffffff
  | 0, 11 => 0xe38e300000000780ccdb3033b00000000000000783f800000000038e3f03ff000e7001e34000000001c71c01c600073800f1b980660642fc0000fc3ce3e00e00e0000000007ff81f801fffff87c078000000000003ffc0003f003fe000000000000001ffe0001c0001c001f9f0007fc
  | 0, 12 => 0xfffe38ffff03ff007ffccdbfff3b8007ffffe07e007fff87ffffe1ffc003f0000000003c0003fc0000f81fffffffffffffffffff99b6656760000000000fc63ff872ffffffffffe07e07ffe71f07f3ff7ff1ff9fec003ffffffffffffffffffffffffffffc71fffe073800f1b99b665676
  | 0, 13 => 0xe38e38e332000000000ccd80033a0007e000007e007fc007f80001f00003ffc0003fffffffffffffffffffffffe0001ffffffffffff8007fc000fc0ffc0ffffffffffffffffff80000000000000783f87f81fe1f0ffffffffffc0ffc0003fffffffffe00038e0001f801ff000664800188
  | 0, 14 => 0x3ff007ff0003ffc018000000000000000000000000000000000000000e7001e37336ccacec07fffe07860001e0fe01e00780401c71c01cc0fc63ff8723300cc0c080000000007e007fc007870001ee3f00003f0f0000000003c00f00f06001c700000073800f1b99b665676
  | 0, 15 => 0xe38ff8fff2039c0078dccdb32b3b7fff1c71997ffffffffe66d9959d871c71c7337f003fe000cc9000311fffc71c66407fe00fff99b6656761c71c70000fc63ff8723324000c47fff1c7f9f01ce003c6e66d9959dbf0000000038f803803bc38000f71fffff1ffe4073800f1b99b665676
  | 1, 0 => 0xfff000ffffe3e00e00ef0e3c33dd8000e38e66fe31ffc39199266a627f00003ffff8f803803bc38ffff76001c700000000000f0199b000674fffffffffffc00ff80000000000071c71c719901ff803ffe66dfff9dc71c0000003f18ffe1c80000000000000000001c0001c001e1c0007b8
  | 1, 1 => 0xffffffe332039c0078dccdb32b3b71c7fff19901ce003c6e66d9959dbffc003f0f3fffffffffc38f0cf77ffe000007ffffe1f01e01f80783cfff000003ffffffffff000003c0000000000000000003c000000000038e3fff8fcc0e7001e373f7cfbcedfffc7fc67e073800f1b99b665676
  | 1, 2 => 0xfff0000000000000fffc003fe7ffffffffffe31ffc3900000000038e00000003fe73ffff40000000000000000000000000001fffffffffffffffffff039c0078dfffffffff8007ffffe00000000007ffffe1ffc003fffff0c0003c1fc3fc7ff3f8e000001f801c0001c001e1c7807bb
  | 1, 3 => 0xfff000003cffff0f80f00e00301c71c7fc7ff90000000000000000003ffc0000003f003fe000000000001ffe001f87807fe00ffe000786003000ff8ffc0000000000ccd80033a0007e07fff8000783f87f81ffff0c003fffff000003c1fc3fc0ff0f86001ffffffe0001e0fe1fe07f87c3
  | 1, 4 => 0x3f003f00000000000fc03c1e000700718001ce003c6e66d9959d8003ffc0003f003fe003336000ce9fffffe0000073800f1b99b000674fff000fc3c039c0078dc0c3023197ff81f80007fff87c07807e0000f00000000003fffc3e03fffffff079fffc71c67e07fe00f1f99b667e76
  | 1, 5 => 0xfc00000000ffe0ffffe0000000000007ffffe00000783f87ffffe1fffffc0e000cbfffc3e03c03600a068001ffe00000001e0001ffb0007f403ffff00001c1ff1ff10f1c0002200000000007e31ffc3900000000000000000003fffc00003ffffffffe38e00e001bf8c7ff0e466499a989
  | 1, 6 => 0xe380000000039c0078d0000000000007e07fe07e007fff87f81fe1f0fffc003fffc000000000000000001fffffe0001fffffffff99b000674e38ff8fff2039c0078dffdbfebfbfe00007e1e0000000000000000003fffffffffc000000003ffffffffe001ffffffe000000000000000000
  | 1, 7 => 0xe38fffffff039c0078dccdb32b3b7ffffffffff1fe073c7fe7df9dfffffc00000fc0ffc0003c00000f000001ffe0001f801ff001fffffffff0000000000e3e00e00ef0e3c33dd8007ff80000000000007ffe001ff00000000003f003fe003fff000ff9f80001f879fffe1f01fe1ff87fbf
  | 1, 8 => 0xfff000fc3c0000000000000000007ffffffffffe007fc001992000623fffffffffc0e73c1ff7ff6ffafee001f81ff800001e0fe1fffffffff1c71c71ccdfc63ff8720000000000000007e1e0000000007871e19eefffffffffff8f803803bc38f0cf77ffe0000001f801fffe0000000000
  | 1, 9 => 0xfff03c31c1ff1ff10f1c3cc220007ffffe00000000000000000000000003fffc000000000000fff006001f81ff80000000001fe07f87c3e38e38e332039c0078dfffffffff80000000000000783f87f81fe1f0c0ffffc0f0c707fc7fc40000000000000000001fffe1f01e01f80783c
  | 1, 10 => 0xfffe38e3320000000000000000000007e3ffe68000783f87f93febf2c003ffc0f0ff003fe003fff0f3ff9ffe001f87fc7fe1c01fe1c787fbbff8ff8fffe039c0078dccdb32b3b0007ff81e00e0078ff8078e1e01100038e38cc8000000003336ccacedffe001fffe07fe00ffe000000000
  | 1, 11 => 0xfff0000000ffffffffffffffffff80000000007ffffffff8000000003ffc00000000003c1fc0000000001ffe0000001c7c01c01c000000000e38e38fff2039c007fdccdbfeb3bf1c71c7fff81ce003c6e66dfff9df8e000000000e7001e37336ccacec001ffffffff801ff001fffffffff
  | 1, 12 => 0x1c71ccd0000000003324cd4c4f1c7fff1997fce7ffc6ffff995ffbf00003f0f3fffffffffffffffffff81ffff879ffc1ff01dffff867fffc0ffffffcffe0ffffeffffff3fffff800000001ff803ff8000000003f03fffffff8f803803bfffffffffc71c71c6640739e0ffb99b665676
  | 1, 13 => 0xffffffffffffffffffffffc003fe0e38038006fe3187c01001200a023ffff03ff000003c1fc3fc0ff0f87fffffff879fffffffffffff867ffffffffffc0ffffffffffffffc3ff8007ffffe07e007fc007ffe001ff38e38e38ccbfffffffffffffffffe001ffe07860000000001e3879844
  | 1, 14 => 0xe380000000039cf07fd0000000007fffff80007ffffffff8000000003ffc0fc00fc000000000000000001f80001f879c7c1fcffde1c7867bb03f03f00031c1f01801001c00c0200000000000e0ff8ff8878e1e6113fffffc0000000000000000000001ffffffffffffffffffffe07f87c3
  | 1, 15 => 0xfc0fc0fffce3e00e00ef0e3c33ddfffffffffffff07fc077fffe19fffffff000003ffffffffffc0000f81f800000001c7c1fcffc000000000ffffff0000fc00ff800fffc003fe7ffffffffff1f07f3ff7ff1ff9fefffffff8ccbffffffffffffccaffdfffff1ffe5fffffffffffb7fd7f7
  | 2, 0 => 0xe38ffffff2ff9cffffdfffffebff80001f80007e0007c00007e0000f3fffffffffc0003c0003fc0000f80000001ff80000000fe00007f8003ffffc0fffcfffffffffffe3ff3fdfe07e07ffe0000000000000000003fffffffffff003fffc3fffff0fffffff81ff80000000000000000000
  | 2, 1 => 0x3fffffffffffffffffffc38f0cf77ffff81ff81ffffffffe000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff925289440aab6abe942497ff920a7e847fc84fffe001ff09264024a012297d1fd954055058724892492d7fffe80441ffffff8006dbfffb694fdadffffffffd543ffffffffffffed7bfebfb7fdbffffaff00927f0f38f80b827bc38f0cf77fff24925016eb537a92889000254
  | 0, 1 => 0x6dbfffb694fdadffffffffd543ffc9236db6bf812900000555b55f4a00000000001b6b5daefd5525505aedb72492501fb5bffffeaa92a82d7492fff2414b5089b909eefc003be7ffc9249407ffffffffaaa4aa0b5db6fffeda536297f5fdbfed550fd7ffffffffff6eb537a93ddfd57f7c
  | 0, 2 => 0xdb66ff6d7fb75a0b809aafeabe9e124da07f402452fa3fb7a81ea1f0fffff93ff02df7a6ff37b92ee0eacdb7fffffa9fb5bffffffffff87ffdb603f003fb75a0b80900fc03c1e00036db6bf800000000555b55f4a3ffe4924a02df7a6ff351124404adffffc9ff81ffffffffffe97f87d7
  | 0, 3 => 0x492fff2414b5089b909eefc003be4920000015812900000000001e0000ff6d80f0c707f47d843c70f308892524892d7fa11ff212aa9557ad4249fc0ffc048a5f47f6ff03fc3e1f1c71c719913ce097c6e66d9959db6d80900002dd682e0240120000296da001b7d695eec8dec2207ff883
  | 0, 4 => 0xfff9249280fffffffff55495416b924fe07fe00042483e27701dc1d09b6e4924a03f6b7ffffd5525505ae493f816d00914be8fedfe02a87c3492fff2414b5089b909eefc003be124fe07fe02452fa3fb7f81fe1f0c0000000001229590ad8440550106925ffe4829200112001556800528
  | 0, 5 => 0x249f00f38048a5f47f6dd0374361ffffffffffdbef4dfe6f77fddfdfbffe4924a02494a25100000000000000db6dafedb5aed77ffffffffff924fc0242b4a52f4100ff0003fe0124c8dc95fa452fa3fb2adaabebafffffffffff6bdff5fdbfedffffd6493f81ff80000100881540550500
  | 0, 6 => 0xdb6fff243fb75a9b909eefc03fbe124fedffffa452fa3fb7fdbffffafffedb7faf3cfcabd37bc38f0cf76493f816d00914be8fedfe02a87c3249fc0ffc048a5f47f6ff03fc3e1ffffffffffdbef4dfe6f77fddfdfbfffffffffffffffffffffffffffffc8db7fafffffedc57dfffffffbb
  | 0, 7 => 0xe388208200279c12f8d44491012b7ffc924940492944a20000000000124bffc90536003f4403fed000fd0493f81ff804a11058935495505140006db6d7f482164032bbb6efed4a0871c1008128409484e66c0019d124bffc9052429624adaaad550a57b48db6dafffffedc57dfffffffbb
  | 0, 8 => 0x492fff2414fd29ff93bfffc443fef1c71c510813ce097c6e66c8819d800000000012085900c8440110103fec4dbf879eff45f13fe1d7867bfffffffffffff5affd49fffeabffe73cffc7ff937defb7ffffedff5fdedb40036fac0bdc01bd8000fff007ffffffffff6eb537a93ddfd57f7c
  | 0, 9 => 0xe38efbef7f279c12f8deeffbbfbf24949200007e847fc84aaa4000b53df60824a009ffc4bffd1125504afc71df7ce6c4f3825f1bddfe6577eefbffffff6b79c9bfcdeeffbabbf71c71df19f93ce097c6e67f99f9f9043bedb5fc94204a427bbfaafef9c71c71c6644f3825f1b99b665676
  | 0, 10 => 0xffff3cf3b2b7de9bfcdccdb32b3b5b68006df5816b003620001dde00871c71c7337618fb41c8cc9335312db7fffffa96b1937f9bddff7077effffffffffffdefffcdffffbbfff7fff9e59485bad4dea4e66c0019d030c71c73136087b41c8cc9330313f80493f879c7c05c13de1c7867bb
  | 0, 11 => 0x618e38e310258c12f8dccdb3033b36dc9249406c52febfb2a80aa0b0f9e7f83ff009e724bf37b92ee0eadc71c41c6004f3825f1b989660656fc0249fc3ce3e02e09ef0e3c33ddedb01f801fdbad05c04807e01e0f124bffc9053f423fe427fff000ff8925ffe4829ea117f213fdf8007fc
  | 0, 12 => 0xf7de38fbfb27ff12fffccdbfff3bb6dfffffea7ed6ffffffffffe1ffc003f0090012003d0403fc0000f81ffffffffffffffffffffffffffff0000000000482164032110044040fe4fe4fffe75f2ff3ff7ff1ff9fec001b6db5fdb6b5daefffffffffffefbc71f7f64fbc25f9b99b777e76
  | 0, 13 => 0xe38e38e332271812d09ccda22b3a2497f212007e847fc84ffa4001f5124bffc9053f6b7feefffff550fffffffff6d29ffffffffffffaa87ff249fc0ffc06dadf6fffff4bfc3eb80000000002452ba1db2a80aa0b0e491b6db5fc094800002aadaafa5010438e0809b001da000664800188
  | 0, 14 => 0xa5002b6000154001a084100000128409484a224000950000000000096304ae351124404ac07fb6c0786302fa2ec01e28798401c71c41cc0d863ed0723300cc0c0a495b6920a7e847fc84faf4001ff3f00927f0f30b80b025bc28f0cf56821c7040204b182571b99b220676
  | 0, 15 => 0xe79ff8fff2279c92fcdeedbbabbb7fff9e79d97ffffffffeeedbb5bdc71c71c7337610bb4100cc9225311efbc71e7644ffe25fff99b6ed6771c71c71484d863ed0723324440c4ffffbeffdf5bef4dfe6f67dd9ddfbf00926d0538f80b827bc38500f77fffff9ffe56fbd37f9bddb775776
  | 1, 0 => 0xfed249ffffe3f22e4def0e3ebfdd8000618626a410b2019199266a627f00927f5ff8f80b827bc38faff76c31c7144204b1825f1b99b220676ffffffffffff5affd49fffeabffe71c71c719913de897dfe66dbb59dc71c4104203618fb41c8440110102d804936829c3405c13de1c2807bb
  | 1, 1 => 0xfffffff7b6b7de9bfcdeeff32bbf75d7fff39b5bce4dfc6f77f995dfbffedb7faf3fffffffffd7af5cfff24800000564eb405012009007814fff92492abfffffffff554957d6bb0c410410012c6097c6a22488095b8e3aeb8dcc9e704be373b7cebcedf7dc7fc67f6fbc37f1b99fe67e7e
  | 1, 2 => 0x6db2414000000000aab4002947fffffffffed39f6a395ddb77f6a7bee4924a03fef7ffffd5525505ae0000000000000000000000000000ffffffffffb7de9bfcdeeffbbfbf00036db6aa000000000555b5414a0927f4bff0d2297d1fdbfc5ff3f86d80493f829c3405c13de1c7807bb
  | 1, 3 => 0xdb602d003cb75a0b80900e80301e73cffc7ff90108402205549555483ffe4924a03fd6bff5255520005a96da001b55005ee00dec0007ae003659ff8ffd0250892d49eedaa83ba124fe07ff5a452fa3fb7f81ffff0db6ffffff536297f5fdbfedff0fd6493fb7fffe914be8fedff6ffffeb
  | 1, 4 => 0x1b003f00000000000b403c14104700718012c6097c6e62598195924bffc9053f423fe427fff000ff9ffffff6d296fbd37f9bddfa2077efffb6dfebcb7de9bfcde4eb933bf6db01f800a5bad05c04807e0000f249124925affffd0a8a7ffffff029e79c71c6764fbc25f1b99b667e76
  | 1, 5 => 0xfdb9249280ffedfffff55495416b924fedffea2452fa3fb7fdbfe1faf6d80f000cadd682e02403600a068925ffe4829fa11ff213fff8007fc03fdb602801c1fd1f610f1c1402200000000002410b2019088022020649124925affffd00883ffffff00030c00e001bb0c6da06422488a889
  | 1, 6 => 0xe799209280279c92fcd44491012b36dff27fe07ed6fffffffa5fe1f5edb40036fac094801100000aaf001ffffff6d29ffffffffffffaa87ffe38ef8ef72279c12f8deedbbabbb7e0124fe1e61701604b7851e19eaffffffffffe494a25102aadaafa50000db6dafe000000001556d57d28
  | 1, 7 => 0xe38efbef7f279c12f8deeffbbfbf7ffffffffffbff5ffefff7ffdfffe49000000ac09480000000000f000925ffe4829fa11ff213fff8007fc4802492414e1a02e09ef0e1403dda0877d920a128409484f77e001df00000000001b421da4255520005a9f80493f879cfd05d13fe1d7867bf
  | 1, 8 => 0xfffb6dfebc925289440a0a2832947fffffffffed2976a205ddb55f6a3fffffffffffffffffffffffffffe493f81ff80914be8fedfe07f87c31c71c71ccdd863ed0723324cd4c4920124fe1e20501204b7851e19eafffffffffffcfcabd37bebdfaff77fff2492501ffffffffeaa92a82d7
  | 1, 9 => 0x49201430c0d50b210f1c3cc2236dfffffea480044a20555b5414a000000125ac000000000000aaf000000d80da80000000001540550500e38e38e332279c12f8dccdb32b3b124c8049402452fa3fb2a80aa0b0c0ff6d80f0c707f47d843c70f308800000000004a1005012009000014
  | 1, 10 => 0xffff3cf3b2925289440889222a10124fe1ffe6a452fa3fb7f93febf2d24bffc955ff423fe427fff0a3ff9fc8493f87fc7e45c13de1c787fbbff9ff9fffea7dc9afcdeefbbbbbf00dedb01e00e06e8fb0878e1e01110438e184c894204a42733688ace96da001b7d605ee00dec0007ff803
  | 1, 11 => 0xfff9249280fffffffff55495416b800000000036d6bb5dfaaa4aa0b5fffe4924a036bdff5fd9540550587fff2492501e7e55e9bca08280293e79e38fbf227bd12fffccdbfeb3bf1c71c75bd93ce097c6e66dddf9db8e208208009e704be351124404ac925ffedafffa11ff213fffd57ffc
  | 1, 12 => 0xc30c4d00000000022248948475d7fff39b7fce7ffc6ffff995ffbf00927f0f3bfb5faeffd7af5cffffa5ffff879ffd1ff33fffff867fffdbffffffcffedfffffffffff3ffdb68004940017b8037b0000aa000ff01b6ff5ff8f80b827bebdfaff77cf3e71e764df7bedfffbbb6ed6f7
  | 1, 13 => 0xffffffffffffffffffffffffffff8c30038006c82104800001200a023ffff93ff036bdff5fdbfc0ff0f87fffffffd79fffffffffffffae7ffffffffffd4ffffffffffffffc3ffb6dfffffea7e847fea4ffff541ff38e38e38cc9bef5dbeff776ddadee0009240286000000000142851800
  | 1, 14 => 0xe7992092806fbdf6fff55495416bffffffdb4a7fffffffffffeaa1fff6d80fc00fe49482400002d00f051f93693fd79d7cbfcffdebc7ae7fb0360360003141a01801001c00c0200000000000606a859082840a0113fffffeda52494a25102aad000a51ffffffffffffffffffffffffffff
  | 1, 15 => 0xfc9fc9fffce3e0ae4defae3eb3ddfffffffffffffd7feeffffff5ffffffff92da03ffffffffffd2550faff932012501d7cbfcffcaa82a82d3ffffffb694ff5affd49fffc003fe7ffffffffffdfbffbff7ffbffffefffffffdedbffffffffffffddaffffffff9ffe5fffffffffffb7fd7f7
  | 2, 0 => 0xefbffffff6ffbdffffffffffebffa4901f800a5a8405c04807e0000f3ffffffffff694bf5503fedaaffd0492001b780014a00dec0007f8003ffffedfffcfffffffffffebff3fffe4fe4fffe41204422055515594a3ffffffffffffffffffffffffffffffffc9ff8124a512881540550500
  | 2, 1 => 0x3ffffffffffffffffffffffffffffffffc9ff81ffffffffffe97f87d7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 266 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 266 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 266 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 266 then wireAt i else 0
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
  | 5 => 11
  | 6 => 83
  | 7 => 621
  | 8 => 644
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd49a04f3cdc06488cd01e3cdc545579fbca779d4b9e0b70eb504e7bbabe27f9b5c2ac4d0575d53d00a56f96b
  | 6, 0 => 0xbfb486d3bd468b9abcc1d6ddbbcf01e7b66ffb0eb4c708dcb38d8b0faa5f31b0a72f5745a5fe7996a54784979fee2a12999edf0f95614f7e8bce692c8b95494c8aef6b5d8a4ae1f888e89885841fdca883c302c480aff6b77ff175fc7afc00717a88ef777a09c1d7773cba427445402e6f970c036dc89ccd6d0a1c126b494e395ed211ca5cafb21959ed5363588421b957c554ca52d047f6526273255195aaf95109cf394beab7e04694f40c3de5c9b538ef04812d20cf7c298d3aab2928350c2701944926e1d05326a3d23c24c77cf21b3650ad1b0ff2dd19aaef9713bbb6f612cf73c30f1a56ff0d342cc50cf29b780a4ce5ff0520c85f035a4fa202f078cd
  | 6, 1 => 0xfc5d2d93fc32fd15fa16ec7bf733d2a1f1142803ed9da9a9ea049e7de2538373e0b8a0f8e0acd062dd6914b1db78b575d8960560d658f735d3f9d9a6cd86d116cab3bb3cc6150236c60c375f
  | 7, 0 => 0x175808f01735268417115e69163d2d17163885b1160187df14c20e4a14be82ab14a27132146ac20b143938b0140afc8213e7346712f79db5128de7e81268610c124f981e120bfa3c11a83f7a11a581a210b3a9d9106092850eda3acc0eb4685e0e9bbe830e34febe0e150fb00dac57240da73adf0d69f8b30cd2b54b0cd142340cbe7aec0ca25cb90c51f0e90c49e7480c09eee00bffd62a0be626c50a8a9ccb0a448bfe0a35e04f094f681b0909518d08be65ca0891d3ec0845c5390752c67507166def06702c4b060bb54805adbcb60469870f043c606d04311bd2034602490313303702f837d302af43b6023575b501d9bbc601c8edaf00c659e600bd3370
  | 7, 1 => 0x31fa49f931ddb2e431d426d331cb1f3231b1172130e893b330be6335308c6c3030298b252fce003c2f96fda92f8501c02f547a8d2ea2529b2e1b1a982dd1e7c02d3c4e342d0bae422cf0b8ef2bbf38c12ba205482b6264c42b41ce8e2ae907422a9d14172a7509e229a144a829118cb7287f38ec28538302283886fe28370b7227658a0526cf67d3254d36b02465667b24257b6f23daaaca236cd5f922ee679722b3a1fa22290fc921b8a3e120e55250208cfc25202c095d1e54eed61e164d8a1cfaceec1cbc460c1cadccc41c1b4f211bf5e1041bcad3701b61e0a31b37b0251ad7126d1a44a1e419edad7f191b9f8b1911519b18c2ec08183573b7178e88c9
  | 7, 2 => 0x5065356c4fe4f54c4f6337d84f2366ae4eda6ddd4e04f6154da104644d27f2064c83a5fa4bd606374b453a6c4b0369744add0e754a9e889148eba98648d1af474891edbb485aadf048471d1647d2f6ca4634331745a8854c459b6cdd45744023452fd3f844ccbef1446036eb43f0fb0442d148494281e2624269b9eb4128b85840fe280f40b0f8cf4062af313f4384b93ee014d13e96e1f93e87bd2c3e1573a43e06d4c33d6446dd3c3132a73c1464d73b6cdcb23a6dfa2b3a6769953a14a5ed39ac2e7f395d73d237b3f19236cb49de36c9134d36c2c610367e9fd235179ab534fe19b334ee810e3407c4b83347b6d532c06a06328181fc32607e9c3224facd
  | 7, 3 => 0x6ad46cb36a73980167f4f48967886c83678367c86768140265a2e4686599a71c655a9fbd64e4a61b645d12ab644ac5536414c61363e0daa363794d0763336e26628166f961ba7c19614341506105ed1760ad96c6603d677f5fe860e75fc444005fa4a91b5f57bf115e7a48b85e12bb1c5d81b6995d6411ef5d2738d75cafb2195c8022265bc1c96e5b72c7095b5bdba75b4a52075b32f1cc5b2f385c5a9e3d925a25d20559b96e77597b1e445855e66157e3f66c57725e565756bf36572ffa5056fee7b256b5173b56a319c956659ea356606716564a25305525312454ff0d6654c5ed865476faa353e2c52953d69f4a52f635d451d60f3151b27c0b5175f308
  | 7, 4 => 0x868e905285caad4c8494ef12847892e4846045eb83d5cc5e81fd568a8168d1ec8159c9f08150ff198106b2667f7740317f16c98d7ed72b9e7ebcc4717e36f1407dbea5f77d573e807d4e079d7c4788747bf23b3a7b2cdee67b0f8c157ae5581c78b228bb784d66bc78431196771bc9287713c9a1768628ac76547652763e52c0761f99f6761b003276030299759330d2757ec63175220ce474fe44c9746f70fc7431651f742d5f6d73454a7871d4fb0671672635710157bd70f88ce6705096566fe36aab6fb564ed6f61bd9c6e290c286e05440d6d6e40fc6d0f56f16cba44456c3f69166bdbbe3f6bc734426b828e3b6b7f01cc6b78404b6aeacc3e6ae51d00
  | 7, 5 => 0xa626a7f1a5034202a40fe6ada3248fb8a2d4b0bba2cbf171a2202828a1dd55d5a17cfcbda11191f4a0aa04589f25729f9ee8402f9e57715f9ddcb58b9dbfc3e49d950c5d9d693aad9d12b76f9c89ed749c542b6c9c1267809b33c62d9aa5df369a9a9c9d99ffa31e993a6305979656a29787e5309757991a96416d52956b361294e4b07494825f8b94029eb19305119f928f3749927c3e88922dcc2591da45509181ceca9126458f9117501e90f27a0090dcb83e8faa386b8e2df5068e1301d68d4c72af8d3c60b98c8f94688c4661908bd4864e8adf24788ab5742a896d434e896c9c9e88eb1ddf87e64047879cb8be875bae1687446c6886edd9458698f625
  | 7, 6 => 0xc0659019c03691f8bfee87bcbf9eb5febf3a9d18bef2dd22bea80c7dbe898476be7db39cbdbbc94abda6d551bd0f724abcdb1d34bc62989dbbd88bbfbae25455bacb7a69babe8c3ab89c9b0fb89a4bd5b8160f6db7a1f54db789a7bfb777c4cfb7599c14b725aa10b5c738d6b5a4d64fb5a47420b590f1f0b55bb435b532e75fb530286ab5179399b398956eb33107d2b2de4f3db2789a5bb151df95b0cee992b03607c1ae996afaae27b593ad97e07ead5428b2ac52b293ac2c6002abc7603fabae3017ab8d39dcab658904aad7c162aa7b3ef3aa5f31b0aa1d5a1ca9ff5d3ea9f41e6da8e27163a8dc3fafa8b027b2a84c7657a7c9973aa71f529ca6cd37dd
  | 7, 7 => 0xd5fe0f03d59440b6d4f3ebffd4efb751d4a27a0dd4799032d3984e2ad3628168d2cd0fbfd1b51155d19027c3d11087f0d0070b00cfb91ec9cf4b4f55cf007eb0ce6bcf8ace46616dce143b7dcd88a925cd679067cd3d5fe9cd2792d6cceb452accdd5265ccab1497cc8f832ccbeaf9c7cb82671bcb61d204cb214f4fca9d12e7ca5f237fca1cc6bdc9f7080bc9783d58c952a32ec8c84686c88dad80c871f6cbc861f688c83e3575c820d431c70134b2c675a168c661a852c61e73d1c5fce653c5f7f547c5c6048cc580e533c506b13dc439c78cc3f6020bc3d239f0c32d2581c2e4ee56c2d18c7bc24e5a2fc24064f1c1e6d52bc1dcdf04c19019f2c1275bc5
  | 7, 8 => 0xec3446d8ebcdba36ebadf43beb8a2c20eb7388ebe9ba4ae3e8bdf12de8555ecde85339ade825346ae5ddae4ee5cf861ae53031e4e519b546e510ea6fe4d20265e3d9d697e3d1af63e31ab5a9e316bd54e2e37376e2e25028e2a0587de27a0b8ee1e899f6e1d58229e1b1ba0ee0cf0ae9e02ea024e01c9ac7dfdd4bbcdfaac59fdf5c2eabdedfcd84de635fcdde1a2cf5de096a95dda7b50cdd0386cadc2f9540dc1e7956dbc2816ddb7b0d73db620d20db3e4505db33a2eadb126aabdae8fa02dad3b4f7da4d5151d98405e5d9616ea0d8c49050d8b3a6c1d7d4ee3dd772a463d7547389d6ecf6dfd6cee20ad69e9c4fd65b3f0fd654ba97d633f60ad62b2b33
  | 7, 9 => 0xffd52eb8ffb18372ff6babe3ff27f417fefc7330fed42663fed01455fdb3b671fd4ec8acfb7b65c8fb762a92fb44f4a7faa06856fa979d7ffa82cad5f905cab7f80b89c9f80362d7f7aedcd5f7ae3510f766e720f65173b6f5ef30d3f5e3b212f55daa45f4737d4cf3e928d1f3ba0ee0f3b2c976f2d47587f2c921e4f1940522f1707b7cf0f93e04f0efa983f0befecff01e2c64eefdf988eee682d4eeaa9cb3eea400fdee9f484bee5db8d9ee587d50ed36b700
  | 8, 0 => 0x1795e897168f19c1165c07191634e8be15c9f8f4158378621526407d13f1825713741cbf12dcf80212afea601203cd3d12034bf411f56dd811aa665d1133706110fb98ac1046f5440fd78a7a0fc3b1df0f3fa5900f3808bd0f1efb710f011b9a0e0815b50d82bce40d1f0d050d0d0f390cd5cba30ca67d530c773f860c0d30c80bfe0a830b006cfe0a7c280e0a7b81a90a7084620a39349c09de22d109c00ece089092cb0833f08107db97c807c4f17b079c07a0068a02260636a78e0611f02b05c70dc8053879fc05133d1404f0cf2c04e2615e0449746d03b7b653029f3d0302259117018e46f80151f42a011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x326090e2321af59831e4c1ee31cd2cc2316461b0315793512ed6cecf2e8161812e4d59812dc2dfc42dbc729b2dba14ed2d616a342c6412602c54b4db2b7606152b6edaf12b61d0852b25da452adb030f2a709c152a4383fa2993b03c298a64c92948805528c93b4a2795f4ba27700177263c19f425eb3ab625c7729b254a64ef252c39f924ebbc0224b67c9024582c842406283b23c8f7f1237cdf7523511c7e2337f35b224ab55922081eaf210bef7d209f67771f598dcd1f233dd11dedaf2f1d12c60c1cca14431cb620801c4f9d401bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51aea0a4d1a8a871e1a69146e194af0fa18d249fc17f479d317beeb92
  | 8, 2 => 0x4b8bd0864979bcf248c49ed04881287348729a8748262bfc4824f9f147aa86504732c7a14729fcca4719203d46710d20462a81b744fac76444a1f91243ce3f7143007ac44273a13c41bedf3841a5e61041579f7d41082a1640fbaa51404bf1993ff68f7c3f3c68383f22939f3ef803273eeef4383e95daab3e70b6583e26646d3dc259163d5b38783d421e443cecc7523cc69ad73c82caf53c1a0eb13b6409d33ac240543a93fdb63a5d6d8d39b9f00639b588833958a0f3394fb8b438e13390386f3fd63828b64037db8c59375cae6736b8da2f367490733665029135ca05f6353ad8eb351f28e73415ef493380ffa7333debc0330faf9232f7a62632ebe777
  | 8, 3 => 0x65b7cff065a9e55465a3f96a659bd6d4658d4dec657e3cb1653f8376650d0185648b31c7640b0b2163e0daa3638ebfe4632cf89862e4a824623d59bb61c4ca09616e6cfb60de9ed75faa0f485f0070025ee1b02f5ec4e5225e46c38d5e10b92b5dfdfb1f5df503545d9313835c0969285b642e405abc8ed05a718fc25a3189ca59e10fc7599a7f1259140b1a58d9d41758afec95586cdc5d5863acf8582b812f57071c3856f6dacc56e8bb2356cab36256b3b5c655c416e9554b873755432b3054faa4b6547a381d52da947052d9dbb35288adbf52307e335169f3c24fd5168d4fb656414f47666b4f3dc68f4db846f84d654bd94d625a1e4d1f0d0a4c197ce3
  | 8, 4 => 0x7b6994847b42f7367b0689127a7d51517a73dcc57a72d5957a55ec897a4f05177a4a86af789c2ad6777bd8b3775fe21d76f5200b768084537610422375835276757c98e975799391756a51b37506df3b744b2fc67433b9e773d8428573d6544573c806ee739aba4d72de8bd9726fb1a87265fc27723112c2722f1a6071ed8a39716e180b712eded3709f29e0701cc08b6ff842d26fdeeb236f3bee466efb5b9c6dd143dd6d9071996ce1db266ccea5ed6ccba2d86ca5b7746c7230226c2af9786c21c35c6bdfc9916b6945db6ad2bbe86aad1ab56a49ed7c696c7d4d68cac957687be4eb686b79bd67c38335670c27f9668492776673a3f3661c891c65bf9eef
  | 8, 5 => 0x9247594f92239134913ca0a8913b183990ca03d590bdf752904481bd8fd5b8278f76f72b8f532f108f2bc7448f07ff298e6174548e51afca8dbb17a38d8d8c8c8cf9d90f8bfe1f158bd5dd3d8af104c38aebb8cd8abc432d8a80765f896c9c9e891d8b7387d44ae6879cb8be878bfb77873abcfc86ca8c49869920c3863e8dca85618e7785096e75847d64f5845f52cd84515c628379858d834f7863833507758319792382d244e082bdd06b825ef9ea8245fc6c81825f1680bf2f29808328c38059a252800163fe7fd0a08c7f3218677eb1fcf27e66cd0b7e29b6107df89e587d7af2fe7cd1c3137c5139427bf5a68f7be224367be06ce07bb465297ba15115
  | 8, 6 => 0xae320383ade478c5ad2b887facd12ef0ac905a35ac6a2aeaac4113c9ac0707d9ac03c689aba72f48ab8343f3ab658904aaab0016aa8f5ebaa87d0737a854886da8249728a7da70eca7d86a90a7d6ccb2a7c9a9c0a787170ba6132c8fa4b1058ea4219285a3a5a005a381d7eaa2dc573ea1f93924a1227608a02f27be9fdffdca9f796eda9f665d639f61e0849ea809f79e5286c59e2ebeaa9dbed3489d9b0b2d9d99e6009d5b548d9d4346a79c2db8489bab54569a6fb15599e605dd9980045f98a02c33988a940b973ed327971b78fa96d0746a96bfd52d96207c3895f617029575775e95244d0694964da393ef512a93ed392e936e5d7d92e0a5cc92b76c1d
  | 8, 7 => 0xca0f6bfbc9dc7472c963e4c0c8d4d1d4c88e04d1c8056c20c7b2b977c7a1eb60c6961c3bc665ab70c5d12534c57106b6c4fea445c4c3a943c3c94e1ec31a71ffc319c056c28895cfc2838668c2054b3fc1d0a481c1c961a3c1c7c6d9c01f313fc007f3c7bffa6377bf932072bf258e37bf203be4bf043721bef6fdbcbed389eebe46a967be3cff8dbd919daabceb6dddbccc0212bca839f7bc61b383bc493651bbe65413baf6b536bac7e909ba7e2584ba5dd02cba1050b3b917cd8fb91526ddb8d96746b873dd03b7f3667ab77b7096b6e81122b5f3d32ab54ee1f2b3a73663b36f1e86b31d631cb30751c1b2eae545b1c03c6db0def860af18598aae42d19a
  | 8, 8 => 0xe4ee52bee39c45fae2b31bb3e231d891e1e9a166e1daa23be052c65fe02ff8c6dff6d8e6dfdc66f4df752a01df632782df3041e7deea97d0dd4e61d9dd2676c2dcdb46dbdcae7700dc400327db9620ccdb22e5a3da3e4308d9d02d79d98aad38d96314cbd866e599d85ec19bd7575791d7202886d70629ebd6d9413cd5a17579d5785759d56e1b5dd5615f69d4f48d21d33ae6d7d3360f72d3261dd9d303e22ad2ef6187d170931fd134612bd0a04b2cd037d80ccf7e006acf2bfc21cf1e1ca8ce88a557cd2c68a3cd221a8ccd087d4bccf611f9ccaea0ebcbf8a2e1cb9ed109cb644391cb56f0a8cb4cccc0cb22ca65caff024acaea6e3dcacc134fca247a61
  | 8, 9 => 0xff1600c5fdcbb131fdae81a5fbb254fcfba678c4fb7f6cb6fb7dff07fb692170fb615ed6fad91c3efa8ae9a3fa15893bf7e6f7f4f7705476f6ba45b7f6b1a46cf6775773f649ea54f6318ff3f6288c93f5fca222f5d284e5f589f083f50052a3f4985f28f42190f3f3f7ad9df3481209f2d80fa1f2d2750bf29d48ebf2721ab8f1585dc2f1551f9cf110d2ecf0cb414af0ca0198f0c94cbff0c136c1efced22eef83ac5cef56e089edd61869ed560f72ed407379ec02065ceb94363ceb6e52dfea52f08fe9b49d18e9b0e5b2e98d012ee90c618ae7919837e7484ecae6c9add1e682d354e6666fb2e6593239e642a797e5e6e061e5b9d19ce5439b84e4f1973b
  | 8, 10 => 0xffdc5800ff87ae4aff42f187ff26a433
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47dec9a6b6ddcd7784cd087d4bcbc2a3a1c45d8fa7c2f82f95be137c31b2f317faaa179779a31aba409222e7707be7163e7b9511f563e0daa3586cdc5d4d8b8bdc3f2081f1343d60ba2a92cbe4227957f715d5932113753dcd12859ef0120d0f3e0a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x11c4219530100800000004008080000000c4100000000018820120274d8055008000000040080c7108654c040200000001002020000000310402404e9b00aa014809d36015402
  | 6, 0 => 0x20037019350c080000000000000011c654c0302000000012820800028d8054c0800031b00a9810000000000000002108c02a6040000000140414000000000000800dc6550030200238ca980604000000014041400091b00a981000d4654c030200000000000000000000000010008a9b00a98100000000000000003c6c02a60400000000000040000000620800001636015302000004c02a406000000000000000000004008080000411082030013a6c02a60400028d8054c0800842300a9810000000000000
  | 6, 1 => 0x274d8054c08000000000000800000000000100000000000020000000000000000000062080000dc064d430200000000000000000000000000000000062080001083601530200210ca9806040000000200404000000000000000dc6550030200000000000020000000200404000000062080000d82641530200000000000000000000000004000000000000000000000000000000000000000042195300c0800091b00a98100000000000000013a6c02a60400000000000040000000000000000000000000
  | 6, 2 => 0x9805480c00031b00a98100006360153020012a6c02a60400000c031081400841b00a98100000000000010000000100202000010442080c006c2320a9810000000000000001a8ca980604000000031040000000000000080000000c41000003c6c02a604000000014041400001300a9018001636015302
  | 7, 0 => 0x80000015420808000001c05101000000000000600000c622a40400000000184100000000000000000006815202000000001420800000060288080000230649010000000000005000000b18040400000d4354808000000000000000002540a20200000601a8404000000000000400001806a10100000000000030000000000008000000041040c0000000000000000000050105000000000000000000000000000000000000000000030108202000000000000200000000184140000000000000000045115202
  | 7, 1 => 0xa00000c83248080000000000000000006412202000004a82a404000000000841400000000b08200000001041040000000000000000000000000000001b00a901000003601520200000001282080000000000010000018007101000000000000400000000000000000000310400000012a4a1010000062101202000000000000800000003004140000000000000000000000006000000000000a0000000000004000001c051010000000000000000000301c40400000000000180000000000000000000000006
  | 7, 2 => 0x800000000000100000000030820000000000000000000a8144040000016028808000002c031010000000006103000000020820800001080488080000000000000000000000004000000000000000000000000100000000620828000000000005000000a81c404000000001840c00000000000280000048022020000084a10404000000000000000000000a8818000000000004000000520040400000004104100000000000008000001815202000006c02a40400000003104140000000000030000000012105
  | 7, 3 => 0x1841000000000a8818000000000005000000c81c404000000004840c000001c091010000000000004000006c02a4040000000000014000000000000000004210c202000000002c208000000604880800000000000280000000000010000000000006000011802880800000004a0820000025412202000000002a20600000000584100000000840818000000000002000000001420800000002504100000000000020000062105202000000000000600000163008080000000000000000000000004
  | 7, 4 => 0x4841400000000b0820000040012202000006c004404000001903880800000000000180000000000050000000000006000000041040c0000000000030000000006103000006c02a404000000003841400000000000000000000000050000009014404000010d43080800000b28a10100000654c0202000008a22a404000000a4548080000000090828000000000004000000000000600000190488080000000600828000000000004000000a82c404000000e0488080000000000018000000000006
  | 7, 5 => 0xc042080800000324a101000000000000500000caa00404000000000000800001b00a901000002601520300000c422a404000000000000800000004a08200000001041040000000000000000000031040000000000b0820000000016104000000a8244040000000000008000002c09101000003000a202000000000000200000154548080000000000028000000104104000000000000c000010800880800000000308280000000000000000000000000000000000000000001b00a9010000000012103
  | 7, 6 => 0x5840c000000000003000000000a104000006c02a404000000e42080800000248a9010000000000002000000002420a000018c45480800001804a90100000421002020000000000000000000025041000000000000180000000c0105000008c1924040000000000008000000001082800000005010500000ca9804040000000048410000001c01101000000000000000000601a840400000000000000000000000000000000006104000000000000a00000003104140000000000018000060016202
  | 7, 7 => 0x208208000000000000c0000210801010000000006105000004c82440400000c00288080000000620800000000000005000004c02a40600000c83248080000000840818000026015203000006c02a40400000000000080000000820820000000000000000000301440400000d80548080000000000000000000000000000000000000a00000c0038808000023001101000000000000400000c421a4040000095250808000002c601010000000104104000000000000c00000000000040000000000020000036015202
  | 7, 8 => 0x6c02a4040000000048414000002c601010000000002105000000018020a000018c4148080000000620828000000000000000000000000c000001945080800000004a082000000540a202000000302a404000000041040c000002c8410100000000000060000000000000000000025041000000000000000000264d420200000000000000000000310400000000000002000000000000600000600244040000000000018000000000003000000000000100000000000040000000000000000002c011010000036015202
  | 7, 9 => 0x142080000000000000000000060082800004511520200000000000080000000000014000000000000000000000000100000000142060000016038808000000062080000000000610400000000000060000000000010000000005082000000000000600000c212a404000000000001400000000908280000064d4202000000018820000000000284100000000070828000000104103000000d210404000000e4008080000000090820000036015202000000000000200000000000000000000000008000000016104
  | 7, 10 => 0x5841000001300a9018000000108103000000000000c000010800880800000320710100000260152030000000208206000000000001000000000908200000000161040000000210206000000000001000001b00a9010000005900202000000000000000000d805480800001b001101000000640e202000006002440400000000000000000000000030000000000005000000000000800000c0454808000000003082000000000000400000090144040000118054808000000c091010000000000000
  | 7, 11 => 0x6420808000032a601010000026415202000000700440400000d8054808000012a8410100000000c010500000000000000000002028808000000082082000006001620200000000000080000000000018000032a8410100000000000000000000000000000000000001000000324a1010000065500202000000002c2080000095008808000000000003000002641220200000000242080000000038414000000001082800000000000000000000000000000000000018000002a091010000006412202
  | 7, 12 => 0x2ca2840400000c0028808000000c0510100000000c01050000000024208000009503880800000000000000000000c0105000000000c208000000625480800000004a082000004600220200000c421a4040000000048410000012a4a1010000000094104000000012820800000000000000000000000020000036015202000000000000600000d8054808000000000000800000080a202000000000000a000000e4208080000000000028000000000001000000000000600000000000000000034841010000000104104
  | 7, 13 => 0x701440400000000000100000000000028000000000004000004aa004040000015420808000002c8410100000000c4100000000000000c000000041040c0000000070828000000000004000000d02a404000000000841400001326a10100000350d5202000006c02a40400000000000000000000090820000005802202000000018020a000000002840c000000082081800000380a20200000000000080000000028410000000000001800000000000000000842004040000000410410000000c071010000026412202
  | 7, 14 => 0x8000000000000000000326a10100000000c4100000000000000c000018845480800000320910100000000000050000000000000000009505880800000000000000000000000000000000000000000001a4208080000000090818000003900202000000000000800000000000000000000000000000000000000000000520040400001884048080000000820820000036015202000006c02a404000018c414808000000000000000004210c202000000000000a000001945080800000000a8818000000006105
  | 7, 15 => 0xc622a404000000000000000002300a90100000000c41000000000024208000010804880800000000000000000000c41000000000000000000000000000400002108a9010000000080101000000000c2080000000000014000002a07101000000580e202000000900440400001094208080000000050818000000000006000000002c20600000160188080000014801010000000016104000006c02a404000000041041000001300a9018000041108203000000122a40400000d8054808000002c031010000000104103
  | 7, 16 => 0x8c0144040000000000018000000000002000000640e202000000322a404000000005840c0000000050820000000000003000000000000800000164008080000000000008000062105202000000018020a00000000000000000000000020000000000001000000000000a00000c003880800001800910100000000c4100000000000000000001844548080000000820820000026015203000000000000a0000000048414000000000000000000010410400000000000020000000000004000000003081800000580a202
  | 7, 17 => 0x80000000000008000021a861010000000000000000000000000a000011832480800000000000000000264122020000000000002000000000001800001b00a90100000000000060000000000000000000005440c000002a0b1010000003812202000000002c20600000000000100000032091010000000000005000000000000c00000000000180000180841010000036015202000000722a4040000108430808000000062080000000000e1050000000024206000000005840c0000032071010000000006104
  | 7, 18 => 0xb0244040000000058410000000000003000000008010100000000242080000002028808000022a0b101000006011520200000000a020a000000000000400000000000200000000000050000000024208000000000000000000000000000000000000000000000000000000000005841000002000910100000000c0105000000002c208000000000001000000004a0820000000000004000000000000c000000000001800002008a9010000000104104000000000000000000000000100000000000000000000000005
  | 7, 19 => 0x12104000008c82a4040000000000010000000000003000000000a10400000c422a40400000000000140000000000018000001908202000000000000c00000000000100000000000008000000012103
  | 8, 0 => 0x24206000000045440800000000000100000000811020000000200204000000000840c00000000000080000000951020000000000006000000000000c0000000000030000000000004000000021020400000000284100000000840810000000000004000000020820600000000000100000000600810000000000000000000002a204000000000000c0000000000030000000000005000000000000800000000084080000000600828000000012103000000000000800000000000100000000030820000000002102
  | 8, 1 => 0x6000000003840800000000000100000000d5102000000000000200000000000100000000000018000000000005000000002c20400000000000100000000030810000000000006000000018a204000000000000c00000000308280000000000030000000000000000000041040c0000000000028000000000004000000000000600000000000100000000800810000000108102000000000000c0000000000018000000060081000000000a1020000000102204000000030040800000000b0810000000000003
  | 8, 2 => 0x1802040000000000010000000080081000000000a102000000000c20800000000000000000000000018000000100102000000000c20400000000000140000000840810000000108102000000001420600000000384080000000000000000000000006000000018020400000000000100000000000000000000016104000000000420400000000184080000000000030000000000006000000000420400000000000100000000000000000000012102000000000000000000003044080000000070810000000094102
  | 8, 3 => 0x1c20400000000084080000000000010000000000004000000001c204000000000000000000004008180000000061020000000000008000000000000c00000000000200000000161020000000200206000000000000000000000b08100000000c1102000000000000400000000584080000000000020000000015102000000002420800000000000140000000000028000000000004000000000000000000000000080000000000020000000012105000000019020400000004144080000000000028000000012104
  | 8, 4 => 0xa0000000000018000000007081000000000000300000002082060000000000000000000000000000000010c102000000000000a000000001841000000000000300000000801030000000000008000000000000000000000908100000000021030000000000008000000042040800000000000000000000000040000000004206000000000001000000000b08180000000d5102000000000000800000000584080000000428810000000016102000000002a20400000000544080000000000020000000000004
  | 8, 5 => 0x142040000000000010000000009081000000000e102000000002420800000000584080000000600810000000002102000000000000600000000584080000000030818000000000003000000021820400000000000180000000030810000000000003000000000000c00000000000000000000000010000000000003000000000000400000000000100000000000030000000006102000000000000c000000000000800000008008100000000000040000000208206000000000001800000000b0810000000100102
  | 8, 6 => 0x20020600000004204080000000820820000000000000000000022a204000000000840800000000908100000000951020000000000006000000000001800000000000200000000000020000000208208000000042040800000008408100000001001020000000000002000000002841000000006488100000000000000000000014204000000042440800000000000300000001081030000000004204000000002840c0000000010810000000108102000000000000400000000000000000000050818000000000005
  | 8, 7 => 0x210204000000000000000000000708100000000000000000000004208000000003840800000000000200000000161030000000210204000000000000c00000000000100000000000040000000004208000000005840c0000000030810000000006102000000002a204000000041440800000000108100000000121040000000000004000000040440800000000b081000000000e102000000000000000000002504100000000000020000000100103000000000c208000000002840800000000a8810000000006102
  | 8, 8 => 0x4206000000000000800000000000180000000000040000000024204000000000001000000004a881000000000000000000002102040000000000010000000000000000000000a102000000000000200000000544080000000000010000000000005000000000000000000000000000000000050810000000100102000000010a2040000000000010000000005082000000000000200000000000080000000028408000000001081000000000a104000000000420a0000000000010000000007081000000010c102
  | 8, 9 => 0x2c204000000000001000000000000200000000000030000000000004000000000000000000008a0810000000015102000000000c204000000005840c0000000820818000000000000000000002420400000003004080000000070810000000000004000000000000c000000001840c00000000000280000000000000000000000006000000002840800000000000200000000161020000000014204000000041440800000008008100000000c9102000000020020400000000184080000000000020000000000006
  | 8, 10 => 0x1800000000000200000000151030000000000008000000035440800000000a8818000000000006000000002a204000000040040800000000000180000001041030000000000000000000000000400000000a8810000000000005000000000000a00000000000100000000090820000000016104000000000000600000000000040000000070810000000000004000000000000600000000584100000000010818000000000001000000002c204000000000000000000000a8810000000000002
  | 8, 11 => 0x1a8204000000000000000000006a08100000000121020000000210204000000000841000000000b081000000001210200000000aa204000000000001400000006408100000000000000000000000008000000000000800000000000180000000000050000000000002000000000000800000000b081000000000e1050000000200204000000000840800000000000100000000000040000000102204000000002840c00000000000200000000000030000000014204000000000001000000002a881000000000a102
  | 8, 12 => 0x20020600000000000180000000600810000000000003000000020220400000000000100000000070810000000000000000000002c2060000000028408000000003081000000000000300000002082080000000000000000000009081800000000000400000000242040000000000018000000086881000000010d1020000000000008000000000000400000000a881000000000000000000000000000000000054408000000080081800000001610200000000000060000000000004000000000001800000000a103
  | 8, 13 => 0xa000000040040800000000000200000000000060000000014204000000000001400000000a88100000000000050000000014208000000004840800000000000000000000000040000000024204000000000000800000000b08180000000161040000000004208000000042040800000000000200000000000040000000210204000000000001800000000908100000000c0102000000000c206000000031440800000000000280000000c9102000000000c20600000000384080000000000000000000109102
  | 8, 14 => 0xc20800000000000000000000600810000000095102000000010220400000000000100000000070810000000000006000000000c2080000000028408000000000000000000000a102000000000000a0000000018408000000001081000000000e1020000000000006000000000001800000004a8810000000000000000000002c204000000000001800000000000100000000121020000000218204000000041041000000000a881800000000a1020000000004204000000005440c0000000000020000000000003
  | 8, 15 => 0x128204000000005440800000000a88100000000000040000000024206000000045040800000000000180000000801030000000000008000000004840c00000000000300000000000040000000000006000000045440800000000000300000000000050000000000008000000000000c0000000000020000000016102000000002a204000000005841000000000908100000000c9102000000000000a00000000284080000000000018000000108102000000000000800000000000180000000600810000000104104
  | 8, 16 => 0xc000000004840c000000082082000000011510200000001802040000000000010000000000000000000000a1020000000000008000000000000800000008a08100000000000060000000000008000000003840800000000508200000000000050000000000000000000000001000000000000200000000061020000000000008000000000001800000000000180000000061020000000000008000000000000800000000108200000000c1102000000000000800000000284080000000000020000000000002
  | 8, 17 => 0x21a20400000000000000000000090820000000015102000000002a2040000000008410000000009082000000000000000000001a8204000000000000000000000000200000000121020000000000002000000004840800000000000180000000551020000000190204000000001840c00000008008100000000000000000000014206000000001841000000000a8810000000000004000000018020400000003004080000000000018000000012102000000000000c00000000000100000000000020000000000003
  | 8, 18 => 0x31440800000000000200000000000020000000000006000000000001400000000b08100000000000060000000180204000000004840800000008008100000001081020000000000006000000040440800000000a881800000000e1020000000000008000000000000000000000000100000000000000000000000000000000001840c00000000108100000000121020000000000006000000021440800000008408100000000000050000000000006000000002841000000000b0810000000016104
  | 8, 19 => 0xc000000000000c00000000708100000000000060000000128204000000005841000000000000200000000c0102000000022a204000000000000c000000000001800000000000300000000242040000000048408000000000000000000000e102000000002a206000000020040c0000000820820000000000004000000001420400000003544080000000840810000000000003000000000000c000000020040c0000000000020000000000003000000021220400000000184080000000000018000000002102
  | 8, 20 => 0x180000000000000000000000005
  | 9, 0 => 0x6000000000000c00000000000100000000000020000000000004000000000000c0000000000010000000000002000000000000400000000000140000000000020000000000002000000000000400000000000100000000000010000000000004000000000000400000000000100000000000010000000000003000000000000600000000000080000000000010000000000004000000000000800000000000080000000000010000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 5 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 6 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 84 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 541 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 541 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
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
private theorem z8_384 : ∀ i, 384 ≤ i → i < 391 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 384 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 391 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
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

def target (x : Fin 7 → Bool) : Bool := (340282365732515780204434644921305006080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109744__k11_aux

theorem PEqualNP.Outside.V_meta_109744__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515780204434644921305006080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515780204434644921305006080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109744__k11_aux.upper, PEqualNP.Outside.V_meta_109744__k11_aux.lower⟩
