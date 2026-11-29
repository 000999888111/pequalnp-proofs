import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PEqualNP.Outside.L_lib_2611_aux

namespace K2611

abbrev Word := Nat → Fin 3

def step (a z : Fin 3) : Int := if (a.val+1)%3 = z.val then 1 else -1

def walk (s : Word) (l : Nat) := ∑ i ∈ Finset.range l, step (s i) (s (i+1))

def tip (s : Word) (l : Nat) := s 0 = 0 ∧ s l = 0 ∧ ∀ i<l, s i ≠ s (i+1)

def f (r : Nat) := r%6+2

def lo (r : Nat) : Int := 1-(r/6:Nat)

def hi (r : Nat) : Int := lo r + ((r+1)/3 : Nat) - 1

def tone (z : Int) : Fin 3 := ⟨(z%3).toNat, by omega⟩

theorem tone_up (z : Int) : step (tone z) (tone (z+1))=1 ∧ tone z ≠ tone (z+1) := by
  simp only [step,tone,Fin.mk.injEq,ne_eq]
  omega

theorem tone_down (z : Int) : step (tone z) (tone (z-1))= -1 ∧ tone z ≠ tone (z-1) := by
  simp only [step,tone,Fin.mk.injEq,ne_eq]
  omega

def altitude (a i : Nat) : Int := 2*(min i a:Nat)-(i:Int)

def ramble (a : Nat) : Word := fun i=>tone (altitude a i)

theorem rise_before {i a : Nat} (h : i<a) : altitude a (i+1)=altitude a i+1 := by
  simp [altitude, Nat.min_eq_left (show i+1 ≤ a by omega),Nat.min_eq_left (show i ≤ a by omega)]; omega

theorem fall_after {i a : Nat} (h : a ≤ i) : altitude a (i+1)=altitude a i-1 := by
  simp [altitude,Nat.min_eq_right (show a ≤ i+1 by omega),Nat.min_eq_right h]
  omega

theorem ramble_step (a i : Nat) :
    step (ramble a i) (ramble a (i+1)) = altitude a (i+1)-altitude a i ∧
    ramble a i ≠ ramble a (i+1) := by
  by_cases hu : i<a
  · have e := rise_before hu
    simpa [ramble,e] using tone_up (altitude a i)
  · have e := fall_after (show a ≤ i by omega)
    simpa [ramble,e] using tone_down (altitude a i)

theorem ramble_net (a l : Nat) : walk (ramble a) l = altitude a l := by
  induction l with
  | zero => simp [walk,altitude]
  | succ l ih =>
    rw [walk,Finset.sum_range_succ]
    change walk (ramble a) l + _ = _
    rw [ih,(ramble_step a l).1]
    omega

theorem make (pre l : Nat) (v : Int) (a : Nat) (pa : pre ≤ a) (al : a ≤ l)
    (val : 2*(a:Int)-(l:Int)=6*v) :
    ∃ c, tip c l ∧ (∀ i<pre, step (c i) (c (i+1))=1) ∧ walk c l=6*v := by
  have en : altitude a l=6*v := by simpa [altitude,Nat.min_eq_right al] using val
  refine ⟨ramble a,⟨by apply Fin.ext; simp [ramble,altitude,tone], ?_, fun i _ => (ramble_step a i).2⟩,?_,(ramble_net _ _).trans en⟩
  · apply Fin.ext
    change ((altitude a l)%3).toNat=0
    rw [en]; omega
  · intro i hi
    rw [ramble,(show ramble a (i+1)=tone (altitude a i+1) by rw [ramble,rise_before (hi.trans_le pa)])]
    exact (tone_up _).1

theorem clamp (g : Int) (hg : -2 ≤ g ∧ g ≤ 2) :
    ∃ c, tip c 12 ∧ walk c 12 = 6*g := by
  let a := (6+3*g).toNat
  obtain ⟨c,h,_,s⟩ := make 0 12 g a (Nat.zero_le _) (by dsimp [a]; omega) (by dsimp [a]; omega)
  exact ⟨c,h,s⟩

theorem interval (r : Nat) (hr : 2 ≤ r) : lo r ≤ hi r := by simp only [hi]; omega

theorem testPath (r : Nat) (hr : 2 ≤ r) (v : Int) (hv : lo r ≤ v ∧ v ≤ hi r) :
    ∃ c, tip c (f r+r) ∧ (∀ i<f r, step (c i) (c (i+1))=1) ∧ walk c (f r+r)=6*v := by
  let a := ((((f r+r : Nat):Int)+6*v)/2).toNat
  apply make (f r) (f r+r) v a
  · dsimp [a,f,lo,hi] at *; omega
  · dsimp [a,f,lo,hi] at *; omega
  · dsimp [a,f,lo,hi] at *; omega

theorem step_le (a z : Fin 3) : -1  ≤  step a z ∧ step a z  ≤  1 := by
  unfold step; split <;> omega

theorem bounds (c : Word) (pre k : Nat) (p : ∀ i<pre, step (c i) (c (i+1))=1) :
    (pre:Int)-k  ≤  walk c (pre+k) ∧ walk c (pre+k)  ≤  (pre:Int)+k := by
  induction k with
  | zero =>
    have ew : walk c pre=(pre:Int) := by
      unfold walk
      calc
        _ = ∑ i ∈ Finset.range pre, (1:Int) := Finset.sum_congr rfl (fun i hi=>p i (Finset.mem_range.mp hi))
        _ = _ := by simp
    simp [ew]
  | succ k ih =>
    have a := step_le (c (pre+k)) (c (pre+k+1))
    rw [←Nat.add_assoc, walk,Finset.sum_range_succ]
    change (pre:Int)-(k+1:Nat)  ≤  walk c (pre+k)+_ ∧ walk c (pre+k)+_  ≤  _
    push_cast
    omega

theorem clampBound {g : Int} {c : Word} (h : walk c 12=6*g) : -2 ≤ g ∧ g ≤ 2 := by
  have b := bounds c 0 12 (by simp)
  norm_num at b
  omega

theorem testBound {r : Nat} {c : Word} {v : Int} (hr : 2 ≤ r)
    (pre : ∀ i<f r, step (c i) (c (i+1))=1) (eq : walk c (f r+r)=6*v) : lo r ≤ v ∧ v ≤ hi r := by
  have b := bounds c (f r) r pre
  rw [eq] at b
  dsimp [f,lo,hi] at *
  omega
end K2611

namespace K2611
def allowed (r : Nat) (rel : Bool) (w : Int) : Prop :=
 w = lo r - 2 ∨ w = lo r - 1 ∨ w = hi r + 1 ∨ w = hi r + 2 ∨ (rel = true ∧ w = lo r)

def realizable {n : Nat} (r : Nat) (E T : SimpleGraph (Fin n)) (o : Fin n)
    (release : Fin n → Fin n → Bool) (h : Fin n → Int) : Prop :=
 h o = 0 ∧ ∃ base clamp test : Fin n → Fin n → Nat → Fin 3,
 (∀ u v, u < v → T.Adj u v → tip (base u v) 12 ∧ walk (base u v) 12 = 6*(h v-h u)) ∧
 ∀ u v, u < v → E.Adj u v →
   tip (clamp u v) 12 ∧ walk (clamp u v) 12 = 6*(h v-h u) ∧
   tip (test u v) (f r+r) ∧ (∀ i < f r, step (test u v i) (test u v (i+1)) = 1) ∧
   ∃ w : Int, allowed r (release u v) w ∧ walk (test u v) (f r+r) - 6*(h v-h u) = 6*w

theorem menuSpec (r : Nat) (hr : 2 ≤ r) (rel : Bool) (g : Int) (hg : -2 ≤ g ∧ g ≤ 2) :
  (rel = true ∨ g ≠ 0) ↔ ∃ v w, (lo r ≤ v ∧ v ≤ hi r) ∧ allowed r rel w ∧ v-g=w := by
 have hl := interval r hr
 constructor
 · intro h
   by_cases hp : 0 < g
   · refine ⟨lo r, lo r-g, ⟨le_rfl,hl⟩, ?_, rfl⟩
     unfold allowed
     omega
   · by_cases hn : g < 0
     · refine ⟨hi r, hi r-g, ⟨hl,le_rfl⟩, ?_,rfl⟩
       unfold allowed
       omega
     · have he : g=0 := by omega
       exact ⟨lo r,lo r,⟨le_rfl,hl⟩,Or.inr (Or.inr (Or.inr (Or.inr ⟨h.resolve_right (by simp [he]),rfl⟩))),by omega⟩
 · rintro ⟨v,w,hv,hw,he⟩
   unfold allowed at hw
   by_cases h : rel = true
   · exact Or.inl h
   · right
     rcases hv with ⟨lb,ub⟩
     rcases hw with hw|hw|hw|hw|⟨hy,hw⟩ <;> first | omega | contradiction

theorem realize_iff {n r : Nat} (hr : 2 ≤ r) (E T : SimpleGraph (Fin n)) (o : Fin n)
    (hTE : T ≤ E) (release : Fin n → Fin n → Bool) (h : Fin n → Int) :
 realizable r E T o release h ↔ h o = 0 ∧ ∀ u v, u < v → E.Adj u v →
   (-2 ≤ h v-h u ∧ h v-h u ≤ 2) ∧ (release u v = true ∨ h v-h u ≠ 0) := by
 classical
 constructor
 · rintro ⟨ho,base,cl,ts,_,hrow⟩
   refine ⟨ho,?_⟩
   intro u v huv he
   obtain ⟨_,hcl,_,hp,w,hw,hval⟩ := hrow u v huv he
   have bound := clampBound hcl
   refine ⟨bound,(menuSpec r hr _ _ bound).mpr ?_⟩
   have eqt : walk (ts u v) (f r+r)=6*(w+(h v-h u)) := by omega
   exact ⟨w+(h v-h u),w,testBound hr hp eqt,hw,by omega⟩
 · rintro ⟨ho,hrow⟩
   have all : ∀ u v, ∃ (a t : Nat → Fin 3), u < v → E.Adj u v →
       tip a 12 ∧ walk a 12 = 6*(h v-h u) ∧
       tip t (f r+r) ∧ (∀ i < f r, step (t i) (t (i+1)) = 1) ∧
       ∃ w : Int, allowed r (release u v) w ∧ walk t (f r+r) - 6*(h v-h u) = 6*w := by
     intro u v
     by_cases ok : u<v ∧ E.Adj u v
     · obtain ⟨hg,hb⟩ := hrow u v ok.1 ok.2
       obtain ⟨z,w,hz,hw,hd⟩ := (menuSpec r hr _ _ hg).mp hb
       obtain ⟨c,hc,ec⟩ := clamp _ hg
       obtain ⟨t,ht,hp,et⟩ := testPath r hr z hz
       exact ⟨c,t,fun _ _ => ⟨hc,ec,ht,hp,w,hw,by omega⟩⟩
     · exact ⟨fun _ => 0,fun _ => 0,fun hu he => (ok ⟨hu,he⟩).elim⟩
   choose a t hall using all
   exact ⟨ho,a,a,t,fun u v huv he =>
      ⟨(hall u v huv (hTE he)).1,(hall u v huv (hTE he)).2.1⟩,hall⟩

def validColor {n : Nat} (E : SimpleGraph (Fin n)) (release : Fin n → Fin n → Bool)
    (c : Fin n → Fin 3) : Prop :=
  ∀ u v, u < v → E.Adj u v → release u v = true ∨ c u ≠ c v

theorem colorLift {n r : Nat} (hr : 2 ≤ r) (E T : SimpleGraph (Fin n)) (o : Fin n)
    (hTE : T ≤ E) (release : Fin n → Fin n → Bool) (c : Fin n → Fin 3) :
  validColor E release c ↔ ∃ h : Fin n → Int, realizable r E T o release h ∧
      ∀ v, (h v + ((c o).val : Int)) % 3 = ((c v).val : Int) := by
 constructor
 · intro hc
   let h := fun v => ((c v).val : Int) - ((c o).val : Int)
   refine ⟨h,(realize_iff hr E T o hTE release h).mpr ⟨by simp [h],?_⟩,?_⟩
   · intro u v lt adj
     have hu := (c u).isLt
     have hv := (c v).isLt
     refine ⟨by dsimp [h]; omega, ?_⟩
     rcases hc u v lt adj with hr'|hne
     · exact Or.inl hr'
     · right
       intro eq
       apply hne
       apply Fin.ext
       dsimp [h] at eq
       omega
   · intro v
     have hv := (c v).isLt
     dsimp [h]
     omega
 · rintro ⟨h,hh,hm⟩ u v hlt he
   obtain ⟨_,hrow⟩ := (realize_iff hr E T o hTE release h).mp hh
   obtain ⟨bound,hok⟩ := hrow u v hlt he
   rcases hok with r'|hn
   · exact Or.inl r'
   · right
     intro eq
     have a := hm u
     have b := hm v
     rw [eq] at a
     omega

theorem colorsExist {n r : Nat} (hr : 2 ≤ r) (E T : SimpleGraph (Fin n)) (o : Fin n)
    (hTE : T ≤ E) (release : Fin n → Fin n → Bool) :
    (∃ h : Fin n → Int, realizable r E T o release h) ↔
    ∃ c : Fin n → Fin 3, validColor E release c := by
 constructor
 · rintro ⟨h,hh⟩
   have hcond := (realize_iff hr E T o hTE release h).mp hh
   let c : Fin n → Fin 3 := fun v => ⟨(h v % 3).toNat,by
      have hp := Int.emod_nonneg (h v) (by decide : (3:Int) ≠ 0)
      have hq := Int.emod_lt_of_pos (h v) (by decide : (0:Int) < 3)
      omega⟩
   refine ⟨c,(colorLift hr E T o hTE release c).mpr ⟨h,hh,?_⟩⟩
   intro v
   dsimp [c]
   rw [hcond.1]
   simp [Int.emod_nonneg]
 · rintro ⟨c,hc⟩
   obtain ⟨h,hh,_⟩ := (colorLift hr E T o hTE release c).mp hc
   exact ⟨h,hh⟩
end K2611

end PEqualNP.Outside.L_lib_2611_aux

open PEqualNP.Outside.L_lib_2611_aux

theorem PEqualNP.Outside.L_lib_2611 : (
∀ n r : Nat, 0 < n → 2 ≤ r → ∀ (E T : SimpleGraph (Fin n)) (o : Fin n),
  T ≤ E → T.IsTree →
  let V := Fin n
  let f := r % 6 + 2
  let b := f+r
  let lo := (1 : Int) - ((r / 6 : Nat) : Int)
  let hi := lo + (((r+1)/3 : Nat) : Int) - 1
  let menu := fun (rel : Bool) (w : Int) =>
    w = lo-2 ∨ w = lo-1 ∨ w = hi+1 ∨ w = hi+2 ∨ (rel = true ∧ w = lo)
  let step := fun (a z : Fin 3) => if (a.val+1) % 3 = z.val then (1 : Int) else -1
  let walk := fun (s : Nat → Fin 3) (l : Nat) => ∑ i ∈ Finset.range l, step (s i) (s (i+1))
  let tip := fun (s : Nat → Fin 3) (l : Nat) => s 0 = 0 ∧ s l = 0 ∧ ∀ i < l, s i ≠ s (i+1)
  ∀ release : V → V → Bool,
    let physical := fun (h : V → Int) => h o = 0 ∧ ∃ base clamp test : V → V → Nat → Fin 3,
      (∀ u v, u < v → T.Adj u v → tip (base u v) 12 ∧ walk (base u v) 12 = 6*(h v-h u)) ∧
      ∀ u v, u < v → E.Adj u v →
        tip (clamp u v) 12 ∧ walk (clamp u v) 12 = 6*(h v-h u) ∧
        tip (test u v) b ∧ (∀ i < f, step (test u v i) (test u v (i+1)) = 1) ∧
        ∃ w : Int, menu (release u v) w ∧ walk (test u v) b - 6*(h v-h u) = 6*w
    let colors := fun (c : V → Fin 3) => ∀ u v, u < v → E.Adj u v → release u v = true ∨ c u ≠ c v
    (∀ c : V → Fin 3, colors c ↔ ∃ h : V → Int, physical h ∧
      ∀ v, (h v + ((c o).val : Int)) % 3 = ((c v).val : Int)) ∧
    ((∃ h : V → Int, physical h) ↔ ∃ c : V → Fin 3, colors c)
) := by
  intro n r hn hr E T o hTE htree
  dsimp only
  intro release
  exact ⟨K2611.colorLift hr E T o hTE release, K2611.colorsExist hr E T o hTE release⟩
