import {applyMode,partProfile} from './materials.mjs?v=spring1';
const enc=new TextEncoder(), dec=new TextDecoder("utf-8",{fatal:true});
const te=s=>enc.encode(s), td=b=>dec.decode(b);
const fail=s=>{throw new Error(s)};
const check=(v,s)=>{if(!v)fail(s)};
const val=(p,k)=>{check(p.has(k),"Missing 3MF entry: "+k);return td(p.get(k))};
const esc=s=>String(s).replaceAll("&","&amp;").replaceAll('"',"&quot;").replaceAll("<","&lt;").replaceAll(">","&gt;");
const unesc=s=>s.replace(/&(?:amp|quot|lt|gt|apos|#\d+|#x[\da-fA-F]+);/g,x=>({"&amp;":"&","&quot;":'"',"&lt;":"<","&gt;":">","&apos;":"'"}[x]??String.fromCodePoint(x[2]==="x"?parseInt(x.slice(3,-1),16):parseInt(x.slice(2,-1),10))));
const attrs=s=>Object.fromEntries([...s.matchAll(/([\w:.-]+)\s*=\s*"([^"]*)"/g)].map(m=>[m[1],unesc(m[2])]));
const nodes=(s,t)=>[...s.matchAll(new RegExp("<"+t+"\\b([^>]*?)(?:\\/\\s*>|>([\\s\\S]*?)<\\/"+t+"\\s*>)","g"))].map(m=>({raw:m[0],a:attrs(m[1]),body:m[2]??""}));
const tags=(s,t)=>[...s.matchAll(new RegExp("<"+t+"\\b([^>]*?)\\/\\s*>","g"))].map(m=>attrs(m[1]));
const tag=(t,a)=>"<"+t+Object.entries(a).map(([k,v])=>' '+k+'="'+esc(v)+'"').join("")+"/>";
const metadata=(k,v)=>tag("metadata",{key:k,value:v});
const header='<?xml version="1.0" encoding="UTF-8"?>\n';
const I=[1,0,0,0,1,0,0,0,1,0,0,0];
const tx=s=>{if(!s)return I.slice(); const a=s.trim().split(/\s+/).map(Number);check(a.length===12&&a.every(Number.isFinite),"Invalid 3MF placement");return a};
const transform=(p,t)=>[p[0]*t[0]+p[1]*t[3]+p[2]*t[6]+t[9],p[0]*t[1]+p[1]*t[4]+p[2]*t[7]+t[10],p[0]*t[2]+p[1]*t[5]+p[2]*t[8]+t[11]];
const combine=(a,b)=>{const c=[];for(let i=0;i<3;i++) c.push(...transform(a.slice(i*3,i*3+3),b).map((x,k)=>x-b[9+k]));c.push(...transform(a.slice(9),b));return c};
const uuid=()=>crypto.randomUUID();
const fmt=n=>Number(n.toFixed(9)).toString();
const REL="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel";
const RELNS="http://schemas.openxmlformats.org/package/2006/relationships";
const XMLNS='xmlns="http://schemas.microsoft.com/3dmanufacturing/core/2015/02" xmlns:BambuStudio="http://schemas.bambulab.com/package/2021" xmlns:p="http://schemas.microsoft.com/3dmanufacturing/production/2015/06" requiredextensions="p" unit="millimeter" xml:lang="en-US"';
const IDMAT="1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1";
const MAX=100*1024*1024;
const crcTable=Uint32Array.from({length:256},(_,i)=>{let c=i;for(let j=0;j<8;j++)c=(c&1)?0xedb88320^(c>>>1):c>>>1;return c>>>0});
function crc32(a){let c=0xffffffff;for(const b of a)c=crcTable[(c^b)&255]^(c>>>8);return(c^0xffffffff)>>>0}
export async function unzip(a){
 if(a instanceof ArrayBuffer)a=new Uint8Array(a);
 check(a.length<=MAX&&a.length>=22,"3MF is empty or exceeds 100 MB");
 const d=new DataView(a.buffer,a.byteOffset,a.byteLength),u=(i)=>d.getUint16(i,true),U=(i)=>d.getUint32(i,true);
 let e=a.length-22;while(e>=Math.max(0,a.length-65557)&&U(e)!==0x06054b50)e--;check(e>=0&&U(e)===0x06054b50,"Invalid ZIP / 3MF archive");
 check(u(e+4)===0&&u(e+6)===0,"Multi-volume ZIP is unsupported");let i=U(e+16),count=u(e+10),total=0;const result=new Map();
 check(count>0&&count<2000,"Unsupported archive entry count");
 for(let k=0;k<count;k++){
  check(i+46<=a.length&&U(i)===0x02014b50,"Invalid central directory");const flags=u(i+8),method=u(i+10),crc=U(i+16),compressed=U(i+20),size=U(i+24),n=u(i+28),ex=u(i+30),comment=u(i+32),local=U(i+42);
  const name=td(a.subarray(i+46,i+46+n));i+=46+n+ex+comment;
  check(!name.startsWith("/")&&!name.split("/").includes("..")&&!result.has(name)&&!(flags&1),"Invalid or encrypted archive entry");
  total+=size;check(total<=MAX,"Uncompressed 3MF exceeds 100 MB");
  check(local+30<=a.length&&U(local)===0x04034b50,"Invalid local ZIP record");const start=local+30+u(local+26)+u(local+28);
  check(start+compressed<=a.length,"Truncated archive entry");
  let bytes=a.slice(start,start+compressed);
  if(method===8){
   check(typeof DecompressionStream==="function","This browser cannot decompress 3MF. Use current Chrome, Edge or Safari.");
   const reader=new Blob([bytes]).stream().pipeThrough(new DecompressionStream("deflate-raw")).getReader();
   const chunks=[];let length=0;
   while(true){const {done,value}=await reader.read();if(done)break;length+=value.length;if(length>size){await reader.cancel();fail("Invalid ZIP size")}chunks.push(value)}
   bytes=new Uint8Array(length);let offset=0;for(const c of chunks){bytes.set(c,offset);offset+=c.length}
  }else check(method===0,"Unsupported ZIP compression");
  check(bytes.length===size&&crc32(bytes)===crc,"Corrupt 3MF entry: "+name);result.set(name,bytes);
 }
 return result;
}
export function zip(entries){
 let offset=0;const locals=[],directory=[];let ds=0;
 for(const [name,data] of entries){const b=te(name),crc=crc32(data),l=new Uint8Array(30+b.length),c=new Uint8Array(46+b.length),a=new DataView(l.buffer),d=new DataView(c.buffer);const s=(v,i,x)=>v.setUint16(i,x,true),L=(v,i,x)=>v.setUint32(i,x,true);
 L(a,0,0x04034b50);s(a,4,20);s(a,6,2048);s(a,12,33);L(a,14,crc);L(a,18,data.length);L(a,22,data.length);s(a,26,b.length);l.set(b,30);
 L(d,0,0x02014b50);s(d,4,20);s(d,6,20);s(d,8,2048);s(d,14,33);L(d,16,crc);L(d,20,data.length);L(d,24,data.length);s(d,28,b.length);L(d,42,offset);c.set(b,46);
 locals.push(l,data);directory.push(c);offset+=l.length+data.length;ds+=c.length}
 const end=new Uint8Array(22),ed=new DataView(end.buffer);ed.setUint32(0,0x06054b50,true);ed.setUint16(8,entries.size,true);ed.setUint16(10,entries.size,true);ed.setUint32(12,ds,true);ed.setUint32(16,offset,true);
 const result=new Uint8Array(offset+ds+22);let pos=0;for(const b of [...locals,...directory,end]){result.set(b,pos);pos+=b.length}return result;
}
function bounds(v){const lo=[Infinity,Infinity,Infinity],hi=[-Infinity,-Infinity,-Infinity];for(const p of v)for(let k=0;k<3;k++){lo[k]=Math.min(lo[k],p[k]);hi[k]=Math.max(hi[k],p[k])}return {lo,hi,dim:hi.map((x,i)=>x-lo[i])}}
function split(vertices,faces){
 const parent=vertices.map((_,i)=>i);function root(i){while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i]}return i}
 for(const f of faces){const [a,b,c]=f.ids;parent[root(b)]=root(a);parent[root(c)]=root(a)}
 const groups=new Map();
 for(const f of faces){const r=root(f.ids[0]);if(!groups.has(r))groups.set(r,[]);groups.get(r).push(f)}
 return [...groups.values()].map(fs=>{const used=[...new Set(fs.flatMap(f=>f.ids))],map=new Map(used.map((id,i)=>[id,i])),vs=used.map(i=>vertices[i]);return {v:vs,f:fs.map(f=>({...f,ids:f.ids.map(i=>map.get(i))})),...bounds(vs)}});
}
const near=(a,b,t)=>a.every((x,i)=>Math.abs(x-b[i])<=t);
const TOL=.0012;
const expected=(p,L)=>[p[0]+p[3]*L,p[1]+p[4]*L,p[2]];
function match(shell,ref,L){
 const v=shell.v.map(p=>p.map((x,i)=>x-shell.lo[i])),cell=.004,grid=new Map(),key=(a,b,c)=>a+","+b+","+c;
 for(let i=0;i<v.length;i++){const k=key(...v[i].map(x=>Math.floor(x/cell)));if(!grid.has(k))grid.set(k,[]);grid.get(k).push(i)}
 function nearest(p){const q=p.map(x=>Math.floor(x/cell));let best=-1,dd=Infinity;for(let x=-1;x<=1;x++)for(let y=-1;y<=1;y++)for(let z=-1;z<=1;z++)for(const i of grid.get(key(q[0]+x,q[1]+y,q[2]+z))??[]){const d=v[i].reduce((s,a,k)=>s+(a-p[k])**2,0);if(d<dd){dd=d;best=i}}
 return dd<=TOL*TOL?best:-1}
 for(const a of ref.anchors)check(nearest(expected(a,L))>=0,ref.name+": shape does not match the selected SlideLock reference");
 const idx=new Map(shell.f.map((f,i)=>[f.ids.slice().sort((a,b)=>a-b).join(","),i])),paint=new Set();
 for(const tri of ref.paint){const ids=tri.map(p=>nearest(expected(p,L)));check(ids.every(i=>i>=0),ref.name+": a painted vertex could not be matched");const i=idx.get(ids.sort((a,b)=>a-b).join(","));check(i!==undefined,ref.name+": a painted triangle could not be matched");paint.add(i)}
 check(paint.size===ref.paint.length,ref.name+": ambiguous painting result");return paint;
}
// Accept the aligned four-object Bambu reference files as well as MakerWorld exports.
function joinAligned(entries,root,objects,items,configs,plate,options){
 const copy=new Map(entries),vertices=[],triangles=[],slots=new Set();
 for(const item of items){
  const o=objects.find(x=>x.a.id===item.objectid),cfg=configs.find(x=>x.a.id===item.objectid);
  check(o&&cfg&&tags(o.body,'component').length===1&&nodes(cfg.body,'part').length===1,'Expected four single-part objects.');
  const comp=tags(o.body,'component')[0],path=comp['p:path'].replace(/^\//,'');
  const t=combine(tx(comp.transform),tx(item.transform));
  check(near(t.slice(0,9),I,.00001),'Use the original plate orientation for pre-split objects.');
  const doc=val(entries,path),mesh=nodes(doc,'object').find(x=>x.a.id===comp.objectid);
  check(mesh,'Missing mesh');copy.delete(path);
  const off=vertices.length;
  for(const a of tags(mesh.body,'vertex')){
   const [x,y,z]=transform([+a.x,+a.y,+a.z],t);
   vertices.push(tag('vertex',{x,y,z}));
  }
  for(const a of tags(mesh.body,'triangle')){
   for(const key of ['v1','v2','v3'])a[key]=Number(a[key])+off;
   triangles.push(tag('triangle',a));
  }
  const meta=tags(cfg.body.split(/<part\b/)[0],'metadata');
  slots.add(meta.find(a=>a.key==='extruder')?.value||'1');

 }

 const path='3D/Objects/object_1.model';
 copy.set(path,te(header+'<model '+XMLNS+'><resources><object id="1"><mesh><vertices>'+vertices.join('')+'</vertices><triangles>'+triangles.join('')+'</triangles></mesh></object></resources></model>'));
 copy.set('3D/3dmodel.model',te(root.slice(0,root.indexOf('<resources>'))+'<resources><object id="2"><components><component p:path="/'+path+'" objectid="1"/></components></object></resources><build><item objectid="2"/></build></model>'));
 copy.set('Metadata/model_settings.config',te('<config><object id="2">'+metadata('extruder',[...slots][0])+'<part id="1"></part></object>'+plate.raw+'</config>'));
 copy.delete('Metadata/plate_1.json');
 return copy;
}

export function convert(entries,refs,options={}){
 check(![...entries.keys()].some(n=>/\.gcode(?:\.3mf)?$/i.test(n)),"Use an unsliced MakerWorld project, not a G-code file.");
 const root=val(entries,"3D/3dmodel.model"),settings=val(entries,"Metadata/model_settings.config"),project=val(entries,"Metadata/project_settings.config");
 check(/<model\b[^>]*unit="millimeter"/.test(root),"Only millimeter Bambu 3MF projects are supported");
 check(!/<!DOCTYPE|<!ENTITY/i.test(root+settings),"Unsupported XML");
 const rootObjects=nodes(root,"object"),items=tags(root,"item"),plates=nodes(settings,"plate"),configs=nodes(settings,"object");
 if(items.length===4&&rootObjects.length===4&&configs.length===4&&plates.length===1)
  return convert(joinAligned(entries,root,rootObjects,items,configs,plates[0],options),refs,options);
 check(items.length===1&&rootObjects.length===1&&plates.length===1&&configs.length===1,"Expected a single unsplit SlideLock object on one plate.");
 const item=items[0],old=rootObjects[0],components=tags(old.body,"component");
 check(components.length===1&&item.objectid===old.a.id&&configs[0].a.id===old.a.id,"Unexpected Bambu object structure");
 const comp=components[0],path=comp["p:path"]?.replace(/^\//,"");
 check(path&&path.startsWith("3D/Objects/"),"Missing source mesh");
 const meshDoc=val(entries,path);check(!/<!DOCTYPE|<!ENTITY/i.test(meshDoc),"Unsupported XML");const meshObjects=nodes(meshDoc,"object");check(meshObjects.length===1&&meshObjects[0].a.id===comp.objectid,"Unexpected mesh object");
 const v=tags(meshObjects[0].body,"vertex").map(a=>["x","y","z"].map(k=>Number(a[k])));
 const f=tags(meshObjects[0].body,"triangle").map(a=>({a,ids:["v1","v2","v3"].map(k=>Number(a[k]))}));
 // Determine the revision by exact mesh totals before validating the shells and paint.
 const available=Array.isArray(refs)?{B96:refs}:refs;
 const versions=Object.entries(available).filter(([_,r])=>Array.isArray(r)&&r.reduce((a,p)=>a+p.vertices,0)===v.length&&r.reduce((a,p)=>a+p.faces,0)===f.length);
 check(versions.length===1&&v.every(p=>p.every(Number.isFinite))&&f.every(f=>f.ids.every(i=>Number.isInteger(i)&&i>=0&&i<v.length)),"Mesh does not match a supported SlideLock clip. Use a supported original SCAD export.");
 const [revision,reference]=versions[0];
 // This converter deliberately refuses other revisions or remeshed geometries.
 const groups=split(v,f);check(groups.length===4,"Expected exactly four connected clip components.");
 const ordered=reference.map(ref=>{const a=groups.filter(g=>g.f.length===ref.faces&&g.v.length===ref.vertices);check(a.length===1,"Cannot identify "+ref.name);return {...a[0],ref}});
 const length=Math.round(ordered[0].dim[0]-reference[0].dimensions[0]+80),L=length-80;
 check(length>=80&&length<=250,"Model length is outside 80–250 mm.");
 for(const s of ordered){check(near(s.dim,s.ref.dimensions.map((x,i)=>x+s.ref.growth[i]*L),.003),s.ref.name+": dimensions do not match the selected revision");s.paint=match(s,s.ref,L)}
 const combined=combine(tx(comp.transform),tx(item.transform)); // mesh → plate coordinates
 const z=[combined[2],combined[5],combined[8]],xy=[combined[0],combined[1],combined[3],combined[4]];
 check(near(z,[0,0,1],.00001)&&Math.abs(Math.hypot(xy[0],xy[1])-1)<.00001&&Math.abs(Math.hypot(xy[2],xy[3])-1)<.00001&&Math.abs(xy[0]*xy[2]+xy[1]*xy[3])<.00001,"Unexpected rotation or model scaling. Use the original MakerWorld export.");
 // Validate actual plate orientation and Z placement; preserve all world-space coordinates.
 const world=bounds(v.map(p=>transform(p,combined)));check(Math.abs(world.lo[2])<.004,"Model is not on its printing surface.");
 const originalMeta=tags(configs[0].body.split(/<part\b/)[0],"metadata").filter(a=>a.key&&a.value!==undefined);
 const originalPart=nodes(configs[0].body,"part");check(originalPart.length===1,"Expected one model part");
 const extruder=originalMeta.find(a=>a.key==="extruder")?.value??"1",oldPartMeta=tags(originalPart[0].body,"metadata"),partExtruder=oldPartMeta.find(a=>a.key==="extruder")?.value??extruder;
 const originalSource=oldPartMeta.find(a=>a.key==="source_file")?.value??"Parametric_Model_Maker.obj";
 const result=new Map(entries); result.delete(path);
 // Remove preview/pick thumbnails whose object IDs are no longer valid.
 for(const n of result.keys())if(/^Metadata\/(?:plate_|top_|pick_).*\.png$/i.test(n))result.delete(n);
 const meta=root.match(/<metadata\b[^>]*>[\s\S]*?<\/metadata>/g)?.join("\n")??"";
 const meshMeta=meshDoc.match(/<metadata\b[^>]*>[\s\S]*?<\/metadata>/g)?.join("\n")??"";
 let resources="",build="",config="",links="",instances="",stats=[];
 const proj=JSON.parse(project);
 const dual=applyMode(proj,options.mode||'standard');
 if(!dual && (Number(proj.support_filament)||Number(proj.support_interface_filament))){
  Object.assign(proj,{support_filament:'0',support_interface_filament:'0',support_interface_pattern:'auto',support_base_pattern_spacing:'2.5',independent_support_layer_height:'1'});
  result.set('Metadata/project_settings.config',te(JSON.stringify(proj,null,2)));
 }
 if(dual){
  result.set('Metadata/project_settings.config',te(JSON.stringify(proj,null,2)));
  if(dual.installed)result.set('Metadata/filament_sequence.json',te(JSON.stringify({plate_1:{nozzle_sequence:[],optimal_assignment:[],sequence:[]}})));
 }
  const refSupport={support_bottom_z_distance:"0",support_interface_spacing:"0.1",support_interface_top_layers:"3",support_top_z_distance:"0.1"};
 for(let k=0;k<ordered.length;k++){
  const s=ordered[k],name="SlideLock "+s.ref.name,id=2+k*2,mid=id-1,filename="3D/Objects/object_"+mid+".model",center=s.lo.map((x,i)=>(x+s.hi[i])/2);
  const pos=transform(center,combined),bt=combined.slice(0,9).concat(pos).map(fmt).join(" ");
  const painted=s.ref.paint.length>0,enabled=painted||options.smallSupports!==false;
  const triangles=s.f.map((f,i)=>{const a={...f.a,v1:f.ids[0],v2:f.ids[1],v3:f.ids[2]};delete a.paint_supports;delete a.paint_color;if(s.paint.has(i))a.paint_supports="4";return tag("triangle",a)}).join("\n");
  const verts=s.v.map(p=>tag("vertex",{x:fmt(p[0]-center[0]),y:fmt(p[1]-center[1]),z:fmt(p[2]-center[2])})).join("\n");
  result.set(filename,te(header+'<model '+XMLNS+'>\n'+meshMeta+'<resources><object id="'+mid+'" p:UUID="'+uuid()+'" type="model"><mesh><vertices>\n'+verts+'\n</vertices><triangles>\n'+triangles+'\n</triangles></mesh></object></resources></model>'));
  resources+='<object id="'+id+'" p:UUID="'+uuid()+'" type="model"><components>'+tag("component",{"p:path":"/"+filename,objectid:mid,"p:UUID":uuid(),transform:I.join(" ")})+'</components></object>\n';
  build+=tag("item",{objectid:id,"p:UUID":uuid(),transform:bt,printable:"1"})+'\n';
  links+=tag("Relationship",{Target:"/"+filename,Id:"rel-"+(k+1),Type:REL})+'\n';
  const keep=Object.fromEntries(originalMeta.filter(a=>a.key!=="name"&&a.key!=="enable_support"&&a.key!=="enforce_support_layers"&&a.key!=="bridge_no_support"&&!a.key.startsWith("support_")).map(a=>[a.key,a.value]));
  const support=enabled?{...refSupport,enable_support:"1",support_type:painted?"tree(manual)":"tree(auto)",support_style:"default",support_critical_regions_only:painted?"1":"0",support_on_build_plate_only:painted?"1":"0",support_remove_small_overhang:"1",enforce_support_layers:"0"}:{enable_support:"0",enforce_support_layers:"0"};
  const settingsMap={...keep,...partProfile(k),...support,...(enabled&&dual?dual.settings:{support_filament:"0",support_interface_filament:"0"}),extruder:dual?.model??extruder,name};
  config+='<object id="'+id+'">'+Object.entries(settingsMap).map(([k,v])=>metadata(k,v)).join("")+tag("metadata",{face_count:s.f.length})+'<part id="'+mid+'" subtype="normal_part" uuid="'+uuid()+'">'+Object.entries({name,matrix:IDMAT,source_file:originalSource,source_object_id:String(k),source_volume_id:"0",source_offset_x:"0",source_offset_y:"0",source_offset_z:"0",extruder:dual?.model??extruder}).map(([k,v])=>metadata(k,v)).join("")+tag("mesh_stat",{face_count:s.f.length,edges_fixed:0,degenerate_facets:0,facets_removed:0,facets_reversed:0,backwards_edges:0})+'</part></object>\n';
  instances+='<model_instance>'+metadata("object_id",id)+metadata("instance_id",0)+metadata("identify_id",k+1)+'</model_instance>\n';
  stats.push({name:s.ref.name,faces:s.f.length,paint:s.paint.size,mode:enabled?(painted?"manual":"auto"):"off",dimensions:s.dim.map(x=>Math.round(x*100)/100)});
 }
 let plateMeta=tags(plates[0].body.split(/<model_instance\b/)[0],"metadata").filter(a=>a.key&&a.value!==undefined&&!(dual?.installed&&["filament_maps","filament_volume_maps","filament_map_mode"].includes(a.key))&&!/(thumbnail|top_file|pick_file|gcode_file)/.test(a.key)).map(a=>metadata(a.key,a.value)).join("");
 if(dual?.installed)plateMeta+=metadata("filament_map_mode","Auto For Flush")+metadata("filament_maps","2 1")+metadata("filament_volume_maps","0 0");
 result.set("3D/3dmodel.model",te(header+'<model '+XMLNS+'>\n'+meta+'<resources>\n'+resources+'</resources><build p:UUID="'+uuid()+'">\n'+build+'</build></model>'));
 result.set("3D/_rels/3dmodel.model.rels",te(header+'<Relationships xmlns="'+RELNS+'">\n'+links+'</Relationships>'));
 result.set("_rels/.rels",te(header+'<Relationships xmlns="'+RELNS+'">'+tag("Relationship",{Target:"/3D/3dmodel.model",Id:"rel-1",Type:REL})+'</Relationships>'));
 result.set("Metadata/model_settings.config",te(header+'<config>\n'+config+'<plate>'+plateMeta+instances+'</plate><assemble/></config>'));
 result.set("Metadata/cut_information.xml",te(header+'<objects>'+ordered.map((_,k)=>'<object id="'+(k*2+1)+'"><cut_id id="0" check_sum="1" connectors_cnt="0"/></object>').join("")+'</objects>'));
 // Keep printer, filament and process settings as supplied. Object-level supports override them.
 return {dual,entries:result,revision,length,stats,painted:stats.reduce((s,x)=>s+x.paint,0),bounds:world,printer:proj.printer_model??proj.printer_settings_id??""};
}
